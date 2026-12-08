//! Layer 2.5 Solver (`GadgetSPCascade`):
//! - Upgrade 1: Local Gadget Elimination (peeling low-degree auxiliary clusters -> exact F_2 affine equations)
//! - Phase 1: Bit-packed F_2 RREF + quadratic annihilators + bounded degree-3 S-polynomial closure
//! - Upgrade 2: 1-in-3 Survey Propagation (cavity marginals) + Nogood Repulsion (zero recursive backtracking)

use std::time::Instant;

use crate::algebra::AlgebraicState;
use crate::cutting_planes::run_cutting_planes_dual;
use crate::gadget::peel_gadgets_and_inject_f2;
use crate::instance::{Incidence, Instance};
use crate::ledger::BitLedger;
use crate::solver::{SolveOutcome, SolveResult};
use crate::sp::{NogoodStore, SpWorkspace};
use crate::verifier::{verify_sat, verify_unsat_certificate, UnsatCertificate};

pub struct GadgetSPCascade {
    pub max_restarts: usize,
    pub max_sp_sweeps: usize,
    pub s_poly_factor: u64,
    pub enable_cutting_planes: bool,
    pub enable_flp_and_nogoods: bool,
}

impl Default for GadgetSPCascade {
    fn default() -> Self {
        Self {
            max_restarts: 24,
            max_sp_sweeps: 32,
            s_poly_factor: 16,
            enable_cutting_planes: false,
            enable_flp_and_nogoods: false,
        }
    }
}

pub(crate) enum Layer28PrefixResult {
    Resolved(SolveResult),
    Unresolved {
        root_alg: AlgebraicState,
        inc: Incidence,
        ledger: BitLedger,
        outer_rounds: usize,
        restarts_used: usize,
        t0: Instant,
    },
}

impl GadgetSPCascade {
    /// Layer 2.75 configuration: Gadget Peeling + F_2/Deg-3 Groebner + Bounded Z-Cutting-Planes + 1-in-3 SP.
    pub fn layer275() -> Self {
        Self {
            enable_cutting_planes: true,
            enable_flp_and_nogoods: false,
            ..Self::default()
        }
    }

    /// Layer 2.8 configuration: Layer 2.75 + Root 1-Step Failed-Literal Elimination +
    /// Cross-Restart Implication Nogood Learning + Cluster-Guided WalkSAT Island Polish.
    pub fn layer28() -> Self {
        Self {
            enable_cutting_planes: true,
            enable_flp_and_nogoods: true,
            ..Self::default()
        }
    }

    pub fn solve(&self, inst: &Instance) -> SolveResult {
        match self.run_layer28_prefix(inst) {
            Layer28PrefixResult::Resolved(res) => res,
            Layer28PrefixResult::Unresolved {
                ledger,
                outer_rounds,
                restarts_used,
                t0,
                ..
            } => SolveResult {
                outcome: SolveOutcome::Unresolved,
                assignment: None,
                unsat_cert: None,
                unsat_cert_steps: 0,
                outer_rounds,
                restarts_used,
                runtime_sec: t0.elapsed().as_secs_f64(),
                ledger,
                termination_reason: "MAX_SP_RESTARTS_EXHAUSTED".to_string(),
            },
        }
    }

    pub(crate) fn run_layer28_prefix(&self, inst: &Instance) -> Layer28PrefixResult {
        let t0 = Instant::now();
        let n = inst.n_vars;
        let m = inst.m_clauses();
        let mut ledger = BitLedger::new();

        if m == 0 {
            let assign = vec![0u8; n];
            let vr = verify_sat(inst, &assign);
            return Layer28PrefixResult::Resolved(SolveResult {
                outcome: if vr.is_sat {
                    SolveOutcome::VerifiedSat
                } else {
                    SolveOutcome::Unresolved
                },
                assignment: Some(assign),
                unsat_cert: None,
                unsat_cert_steps: 0,
                outer_rounds: 0,
                restarts_used: 0,
                runtime_sec: t0.elapsed().as_secs_f64(),
                ledger,
                termination_reason: "TRIVIAL_EMPTY".to_string(),
            });
        }

        let inc = Incidence::build(inst);
        let s_poly_budget = self.s_poly_factor * ((m as u64 + 1) * (n as u64 + 1));

        // -------------------------------------------------------------------
        // PHASE 0 + 1 (ROOT): Algebraic Init -> Local Gadget Peeling -> F_2 + Deg-3 Closure
        // -------------------------------------------------------------------
        let mut root_alg = AlgebraicState::new(n, true, &mut ledger);
        let mut root_ok = root_alg.init_from_instance(inst, &mut ledger)
            && root_alg.close(inst, &inc, &mut ledger, s_poly_budget / 2);

        let mut gadget_eqs = 0usize;
        let mut cp_unsat = false;
        let mut flp_unsat = false;

        // Alternating F_2 Gadget-Peel/RREF <-> Z Cutting-Planes fixpoint loop (bounded <= 3 rounds)
        for _fp_round in 0..3 {
            if !root_ok {
                break;
            }
            let prev_fixed = root_alg.fixed.iter().filter(|o| o.is_some()).count();
            let prev_pivots = root_alg.pivot_cols.len();

            let (g_ok, n_inj) = peel_gadgets_and_inject_f2(inst, &inc, &mut root_alg, &mut ledger);
            gadget_eqs += n_inj;
            root_ok = g_ok && root_alg.close(inst, &inc, &mut ledger, s_poly_budget);

            if root_ok && self.enable_cutting_planes {
                let saved_steps = root_alg.proof_steps.len();
                let saved_lemma_id = root_alg.next_lemma_id;
                match run_cutting_planes_dual(inst, &mut root_alg, &mut ledger) {
                    Err(()) => {
                        root_ok = false;
                        cp_unsat = true;
                        break;
                    }
                    Ok(forced_units) => {
                        let _ = forced_units;
                        root_alg.proof_steps.truncate(saved_steps);
                        root_alg.next_lemma_id = saved_lemma_id;
                    }
                }
            }

            let cur_fixed = root_alg.fixed.iter().filter(|o| o.is_some()).count();
            let cur_pivots = root_alg.pivot_cols.len();
            if cur_fixed == prev_fixed && cur_pivots == prev_pivots {
                break;
            }
        }

        if root_ok && self.enable_flp_and_nogoods {
            let (flp_ok, flp_elims) =
                root_alg.run_root_failed_literal_elim(inst, &inc, &mut ledger, s_poly_budget, 4);
            if !flp_ok {
                root_ok = false;
                flp_unsat = true;
            } else if flp_elims > 0 && self.enable_cutting_planes {
                let saved_steps = root_alg.proof_steps.len();
                let saved_lemma_id = root_alg.next_lemma_id;
                if run_cutting_planes_dual(inst, &mut root_alg, &mut ledger).is_err() {
                    root_ok = false;
                    cp_unsat = true;
                } else {
                    root_alg.proof_steps.truncate(saved_steps);
                    root_alg.next_lemma_id = saved_lemma_id;
                }
            }
        }

        if !root_ok {
            let cert: UnsatCertificate = root_alg.build_certificate();
            let cert_steps = cert.steps.len();
            match verify_unsat_certificate(inst, &cert) {
                Ok(()) => {
                    return Layer28PrefixResult::Resolved(SolveResult {
                        outcome: SolveOutcome::VerifiedUnsat,
                        assignment: None,
                        unsat_cert: Some(cert),
                        unsat_cert_steps: cert_steps,
                        outer_rounds: 0,
                        restarts_used: 0,
                        runtime_sec: t0.elapsed().as_secs_f64(),
                        ledger,
                        termination_reason: if flp_unsat {
                            "FAILED_LITERAL_ELIM_UNSAT_VERIFIED".to_string()
                        } else if cp_unsat {
                            "CUTTING_PLANES_Z_UNSAT_VERIFIED".to_string()
                        } else if gadget_eqs > 0 {
                            "GADGET_PEEL_F2_UNSAT_VERIFIED".to_string()
                        } else {
                            "ROOT_ALGEBRAIC_UNSAT_VERIFIED".to_string()
                        },
                    });
                }
                Err(e) => {
                    return Layer28PrefixResult::Resolved(SolveResult {
                        outcome: SolveOutcome::Unresolved,
                        assignment: None,
                        unsat_cert: None,
                        unsat_cert_steps: cert_steps,
                        outer_rounds: 0,
                        restarts_used: 0,
                        runtime_sec: t0.elapsed().as_secs_f64(),
                        ledger,
                        termination_reason: format!("UNSAT_CERT_VERIFY_FAILED: {e}"),
                    });
                }
            }
        }

        // Check if Phase 1 F_2 particular solution already satisfies 1-in-3 SAT
        let f2_cand = root_alg.particular_f2_assignment();
        if verify_sat(inst, &f2_cand).is_sat {
            return Layer28PrefixResult::Resolved(SolveResult {
                outcome: SolveOutcome::VerifiedSat,
                assignment: Some(f2_cand),
                unsat_cert: None,
                unsat_cert_steps: 0,
                outer_rounds: 0,
                restarts_used: 0,
                runtime_sec: t0.elapsed().as_secs_f64(),
                ledger,
                termination_reason: "PHASE1_GADGET_F2_DIRECT_SAT".to_string(),
            });
        }

        // Preserve `root_alg` with proof recording intact for post-SP escalated FLE fallback;
        // disable proof recording only on speculative SP clones.
        let mut sp_base_alg = root_alg.clone();
        sp_base_alg.record_proof = false;
        sp_base_alg.proof_steps.clear();

        // -------------------------------------------------------------------
        // PHASE 2 (1-in-3 SURVEY PROPAGATION + NOGOOD REPULSION) <-> PHASE 1
        // Strictly capped at O(n) restarts & O(n) rounds, ZERO recursive backtracking!
        // -------------------------------------------------------------------
        let mut sp = SpWorkspace::new(n, m, &mut ledger);
        let mut nogoods = NogoodStore::new(n);
        let mut active_vars: Vec<usize> = Vec::with_capacity(n);
        let mut clamps: Vec<(usize, u8)> = Vec::with_capacity(n);
        let max_restarts = self.max_restarts.min(n.max(1));
        let mut total_outer_rounds = 0usize;

        for restart in 0..max_restarts {
            let mut state = sp_base_alg.clone();
            sp.init_surveys(restart);
            clamps.clear();

            for round in 0..n {
                total_outer_rounds += 1;

                active_vars.clear();
                for v in 0..n {
                    if state.fixed[v].is_none() {
                        active_vars.push(v);
                    }
                }

                if active_vars.is_empty() {
                    let assign: Vec<u8> = state.fixed.iter().map(|o| o.unwrap_or(0)).collect();
                    if verify_sat(inst, &assign).is_sat {
                        return Layer28PrefixResult::Resolved(SolveResult {
                            outcome: SolveOutcome::VerifiedSat,
                            assignment: Some(assign),
                            unsat_cert: None,
                            unsat_cert_steps: 0,
                            outer_rounds: total_outer_rounds,
                            restarts_used: restart + 1,
                            runtime_sec: t0.elapsed().as_secs_f64(),
                            ledger,
                            termination_reason: "GADGET_SP_CASCADE_SAT".to_string(),
                        });
                    }
                    nogoods.record_conflict(&clamps);
                    break;
                }

                // Layer 2.8: Propagate any learned unit nogood before SP sweeps
                if self.enable_flp_and_nogoods {
                    let mut ng_ok = true;
                    while let Some((nv, nval)) = nogoods.find_unit_propagation(&state.fixed) {
                        let step_s_budget = (s_poly_budget / (n as u64 + 1)).max(256);
                        if !(state.add_const(nv, nval, 0, &mut ledger)
                            && state.close(inst, &inc, &mut ledger, step_s_budget))
                        {
                            ng_ok = false;
                            break;
                        }
                    }
                    if !ng_ok {
                        nogoods.record_conflict(&clamps);
                        break;
                    }
                    active_vars.clear();
                    for v in 0..n {
                        if state.fixed[v].is_none() {
                            active_vars.push(v);
                        }
                    }
                    if active_vars.is_empty() {
                        let assign: Vec<u8> = state.fixed.iter().map(|o| o.unwrap_or(0)).collect();
                        if verify_sat(inst, &assign).is_sat {
                            return Layer28PrefixResult::Resolved(SolveResult {
                                outcome: SolveOutcome::VerifiedSat,
                                assignment: Some(assign),
                                unsat_cert: None,
                                unsat_cert_steps: 0,
                                outer_rounds: total_outer_rounds,
                                restarts_used: restart + 1,
                                runtime_sec: t0.elapsed().as_secs_f64(),
                                ledger,
                                termination_reason: "NOGOOD_UNIT_CASCADE_SAT".to_string(),
                            });
                        }
                        nogoods.record_conflict(&clamps);
                        break;
                    }
                }

                // Run damped 1-in-3 Survey Propagation sweeps
                let sweeps = if round == 0 {
                    self.max_sp_sweeps
                } else {
                    (self.max_sp_sweeps / 2).max(8)
                };
                sp.run_sp(inst, &state.fixed, &nogoods, sweeps, &mut ledger);

                if ledger.overflow {
                    return Layer28PrefixResult::Resolved(SolveResult {
                        outcome: SolveOutcome::Overflow,
                        assignment: None,
                        unsat_cert: None,
                        unsat_cert_steps: 0,
                        outer_rounds: total_outer_rounds,
                        restarts_used: restart + 1,
                        runtime_sec: t0.elapsed().as_secs_f64(),
                        ledger,
                        termination_reason: "FLOAT_OVERFLOW".to_string(),
                    });
                }

                // Check SP-guided greedy conflict-aware rounding
                let cand = sp.greedy_round(&inc, &state.fixed);
                if verify_sat(inst, cand).is_sat {
                    return Layer28PrefixResult::Resolved(SolveResult {
                        outcome: SolveOutcome::VerifiedSat,
                        assignment: Some(cand.to_vec()),
                        unsat_cert: None,
                        unsat_cert_steps: 0,
                        outer_rounds: total_outer_rounds,
                        restarts_used: restart + 1,
                        runtime_sec: t0.elapsed().as_secs_f64(),
                        ledger,
                        termination_reason: "SP_GREEDY_SAT".to_string(),
                    });
                }

                // Layer 2.8: Cluster-Guided WalkSAT Island Polish when >= 70% frozen
                if self.enable_flp_and_nogoods && active_vars.len() * 10 <= n * 3 {
                    let seed = (restart as u64).wrapping_mul(1009).wrapping_add(round as u64);
                    if let Some(polished) =
                        sp.walksat_island_polish(inst, &inc, &state.fixed, seed, &mut ledger)
                    {
                        if verify_sat(inst, &polished).is_sat {
                            return Layer28PrefixResult::Resolved(SolveResult {
                                outcome: SolveOutcome::VerifiedSat,
                                assignment: Some(polished),
                                unsat_cert: None,
                                unsat_cert_steps: 0,
                                outer_rounds: total_outer_rounds,
                                restarts_used: restart + 1,
                                runtime_sec: t0.elapsed().as_secs_f64(),
                                ledger,
                                termination_reason: "SP_WALKSAT_ISLAND_SAT".to_string(),
                            });
                        }
                    }
                }

                // Clamp single highest frozen-bias variable (with nogood repulsion)
                let Some((clamp_v, clamp_val)) =
                    sp.pick_frozen_clamp(&active_vars, &inc, &nogoods, &clamps)
                else {
                    break;
                };
                clamps.push((clamp_v, clamp_val));

                // Feed clamp straight back into Phase 1 (unit collapse + F_2 + deg-3 closure)
                let step_s_budget = (s_poly_budget / (n as u64 + 1)).max(256);
                let ok = state.add_const(clamp_v, clamp_val, 0, &mut ledger)
                    && state.close(inst, &inc, &mut ledger, step_s_budget);

                if !ok {
                    // Record nogood repulsion and restart (ZERO backtracking tree!)
                    nogoods.record_conflict(&clamps);
                    if self.enable_flp_and_nogoods && !clamps.is_empty() {
                        // Extract minimal binary/ternary conflicting tail subset against root_alg
                        let tail_len = clamps.len().min(3);
                        let tail = &clamps[clamps.len() - tail_len..];
                        let mut test_alg = sp_base_alg.clone();
                        let mut tail_ok = true;
                        for &(tv, tval) in tail {
                            if !(test_alg.add_const(tv, tval, 0, &mut ledger)
                                && test_alg.close(inst, &inc, &mut ledger, step_s_budget))
                            {
                                tail_ok = false;
                                break;
                            }
                        }
                        if !tail_ok {
                            nogoods.add_nogood_clause(tail.to_vec());
                        }
                    }
                    break;
                }

                let f2_c = state.particular_f2_assignment();
                if verify_sat(inst, &f2_c).is_sat {
                    return Layer28PrefixResult::Resolved(SolveResult {
                        outcome: SolveOutcome::VerifiedSat,
                        assignment: Some(f2_c),
                        unsat_cert: None,
                        unsat_cert_steps: 0,
                        outer_rounds: total_outer_rounds,
                        restarts_used: restart + 1,
                        runtime_sec: t0.elapsed().as_secs_f64(),
                        ledger,
                        termination_reason: "GADGET_SP_F2_REDUCED_SAT".to_string(),
                    });
                }
            }
        }

        // -------------------------------------------------------------------
        // PHASE 3 (ESCALATED FLE FALLBACK — ONLY AFTER SP/WALKSAT UNRESOLVED)
        // Protects SAT runtimes while resolving deep F4/F1 UNSAT cores.
        // -------------------------------------------------------------------
        if self.enable_flp_and_nogoods {
            let base_probe_budget = (s_poly_budget / (n as u64 + 1)).max(512);
            let escalated_budget = s_poly_budget.max(32 * base_probe_budget);

            let (mut esc_ok, esc_elims) = root_alg.run_root_failed_literal_elim_with_budget(
                inst,
                &inc,
                &mut ledger,
                escalated_budget,
                s_poly_budget,
                6,
                Some(64),
            );
            let mut esc_cp_unsat = false;
            if esc_ok && esc_elims > 0 && self.enable_cutting_planes {
                let saved_steps = root_alg.proof_steps.len();
                let saved_lemma_id = root_alg.next_lemma_id;
                if run_cutting_planes_dual(inst, &mut root_alg, &mut ledger).is_err() {
                    esc_ok = false;
                    esc_cp_unsat = true;
                } else {
                    root_alg.proof_steps.truncate(saved_steps);
                    root_alg.next_lemma_id = saved_lemma_id;
                }
            }
            if esc_ok {
                let esc_f2_cand = root_alg.particular_f2_assignment();
                if verify_sat(inst, &esc_f2_cand).is_sat {
                    return Layer28PrefixResult::Resolved(SolveResult {
                        outcome: SolveOutcome::VerifiedSat,
                        assignment: Some(esc_f2_cand),
                        unsat_cert: None,
                        unsat_cert_steps: 0,
                        outer_rounds: total_outer_rounds,
                        restarts_used: max_restarts,
                        runtime_sec: t0.elapsed().as_secs_f64(),
                        ledger,
                        termination_reason: "ESCALATED_FLE_F2_DIRECT_SAT".to_string(),
                    });
                }
                let remaining_budget = (32 * base_probe_budget).min(escalated_budget);
                let (rem_ok, rem_elims) = root_alg.run_root_failed_literal_elim_with_budget(
                    inst,
                    &inc,
                    &mut ledger,
                    remaining_budget,
                    s_poly_budget,
                    4,
                    None,
                );
                if !rem_ok {
                    esc_ok = false;
                } else if rem_elims > 0 && self.enable_cutting_planes {
                    let saved_steps = root_alg.proof_steps.len();
                    let saved_lemma_id = root_alg.next_lemma_id;
                    if run_cutting_planes_dual(inst, &mut root_alg, &mut ledger).is_err() {
                        esc_ok = false;
                        esc_cp_unsat = true;
                    } else {
                        root_alg.proof_steps.truncate(saved_steps);
                        root_alg.next_lemma_id = saved_lemma_id;
                    }
                }
            }
            if !esc_ok {
                let cert: UnsatCertificate = root_alg.build_certificate();
                let cert_steps = cert.steps.len();
                match verify_unsat_certificate(inst, &cert) {
                    Ok(()) => {
                        return Layer28PrefixResult::Resolved(SolveResult {
                            outcome: SolveOutcome::VerifiedUnsat,
                            assignment: None,
                            unsat_cert: Some(cert),
                            unsat_cert_steps: cert_steps,
                            outer_rounds: total_outer_rounds,
                            restarts_used: max_restarts,
                            runtime_sec: t0.elapsed().as_secs_f64(),
                            ledger,
                            termination_reason: if esc_cp_unsat {
                                "CUTTING_PLANES_Z_UNSAT_VERIFIED".to_string()
                            } else {
                                "FAILED_LITERAL_ELIM_UNSAT_VERIFIED".to_string()
                            },
                        });
                    }
                    Err(e) => {
                        return Layer28PrefixResult::Resolved(SolveResult {
                            outcome: SolveOutcome::Unresolved,
                            assignment: None,
                            unsat_cert: None,
                            unsat_cert_steps: cert_steps,
                            outer_rounds: total_outer_rounds,
                            restarts_used: max_restarts,
                            runtime_sec: t0.elapsed().as_secs_f64(),
                            ledger,
                            termination_reason: format!("UNSAT_CERT_VERIFY_FAILED: {e}"),
                        });
                    }
                }
            }
        }

        Layer28PrefixResult::Unresolved {
            root_alg,
            inc,
            ledger,
            outer_rounds: total_outer_rounds,
            restarts_used: max_restarts,
            t0,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generators::{
        gen_f1_random_crit, gen_f2_planted_hard, gen_f3_tseitin_expander,
        gen_f4_3sat_high_girth, gen_f5_pigeonhole, gen_f6_hybrid_f2_z_trap, generate_f6_suite,
    };
    use crate::verifier::{prune_certificate_for_lean, ProofStep};
    use std::collections::BTreeMap;

    fn step_kind_name(step: &ProofStep) -> &'static str {
        match step {
            ProofStep::ClauseF2Axiom { .. } => "ClauseF2Axiom",
            ProofStep::F2Xor { .. } => "F2Xor",
            ProofStep::ClauseAnnihilator { .. } => "ClauseAnnihilator",
            ProofStep::DupLiteralZero { .. } => "DupLiteralZero",
            ProofStep::TripleLiteralContradiction { .. } => "TripleLiteralContradiction",
            ProofStep::EquivAnnihilatorZero { .. } => "EquivAnnihilatorZero",
            ProofStep::ConstOneAnnihilator { .. } => "ConstOneAnnihilator",
            ProofStep::ConstZeroAnnihilator { .. } => "ConstZeroAnnihilator",
            ProofStep::SubstAnnihilator { .. } => "SubstAnnihilator",
            ProofStep::ClauseMulAllZero { .. } => "ClauseMulAllZero",
            ProofStep::Deg3TransitivityAnnihilator { .. } => "Deg3TransitivityAnnihilator",
            ProofStep::NegEquivClauseZero { .. } => "NegEquivClauseZero",
            ProofStep::UnitOneForcesZero { .. } => "UnitOneForcesZero",
            ProofStep::UnitTwoZerosForceOne { .. } => "UnitTwoZerosForceOne",
            ProofStep::UnitAllZeroContradiction { .. } => "UnitAllZeroContradiction",
            ProofStep::UnitTwoOnesContradiction { .. } => "UnitTwoOnesContradiction",
            ProofStep::LocalClusterF2Axiom { .. } => "LocalClusterF2Axiom",
            ProofStep::IntegerClauseLift { .. } => "IntegerClauseLift",
            ProofStep::IntegerBoxBound { .. } => "IntegerBoxBound",
            ProofStep::IntegerConstLift { .. } => "IntegerConstLift",
            ProofStep::IntegerEquivLift { .. } => "IntegerEquivLift",
            ProofStep::IntegerCut { .. } => "IntegerCut",
            ProofStep::IntegerContradiction { .. } => "IntegerContradiction",
            ProofStep::FailedLiteralElim { .. } => "FailedLiteralElim",
            ProofStep::IntegerAntiEquivLift { .. } => "IntegerAntiEquivLift",
            ProofStep::IntegerAnnLift { .. } => "IntegerAnnLift",
            ProofStep::IntegerCliqueLift { .. } => "IntegerCliqueLift",
            ProofStep::ZImpliedConstToF2 { .. } => "ZImpliedConstToF2",
            ProofStep::ZImpliedAnnToF2 { .. } => "ZImpliedAnnToF2",
            ProofStep::ZImpliedEquivToF2 { .. } => "ZImpliedEquivToF2",
            ProofStep::ZImpliedEqualityToF2 { .. } => "ZImpliedEqualityToF2",
        }
    }

    #[test]
    fn test_layer28_refutes_frontier_f4_600_and_f1_600_with_verified_certs() {
        let solver = GadgetSPCascade::layer28();
        let cases = [
            gen_f4_3sat_high_girth(600, 20328727),
            gen_f4_3sat_high_girth(600, 20329736),
            gen_f1_random_crit(600, 20310565),
        ];
        for inst in &cases {
            let res = solver.solve(inst);
            assert_eq!(
                res.outcome,
                SolveOutcome::VerifiedUnsat,
                "expected VerifiedUnsat for {}, got {:?} ({})",
                inst.id,
                res.outcome,
                res.termination_reason
            );
            assert_eq!(res.termination_reason, "FAILED_LITERAL_ELIM_UNSAT_VERIFIED");
            let cert = res
                .unsat_cert
                .as_ref()
                .expect("VerifiedUnsat must carry UnsatCertificate");
            assert!(
                !cert.steps.is_empty(),
                "certificate for {} must be non-empty",
                inst.id
            );
            assert_eq!(
                verify_unsat_certificate(inst, cert),
                Ok(()),
                "verify_unsat_certificate failed for {}",
                inst.id
            );

            let mut root_hist: BTreeMap<&'static str, usize> = BTreeMap::new();
            let mut sub_hists: Vec<(usize, u8, usize, BTreeMap<&'static str, usize>)> = Vec::new();
            for step in &cert.steps {
                *root_hist.entry(step_kind_name(step)).or_insert(0) += 1;
                if let ProofStep::FailedLiteralElim {
                    v,
                    forced_val,
                    sub_steps,
                    ..
                } = step
                {
                    let mut sh: BTreeMap<&'static str, usize> = BTreeMap::new();
                    for ss in sub_steps {
                        *sh.entry(step_kind_name(ss)).or_insert(0) += 1;
                    }
                    sub_hists.push((*v, *forced_val, sub_steps.len(), sh));
                }
            }
            eprintln!(
                "HIST {} root_steps={}: {:?}",
                inst.id,
                cert.steps.len(),
                root_hist
            );
            for (v, fval, slen, sh) in sub_hists {
                eprintln!(
                    "  FLE v={v} forced={fval} sub_steps={slen}: {:?}",
                    sh
                );
            }
            assert!(
                prune_certificate_for_lean(inst, cert).is_err(),
                "expected Lean pruner to reject FLE/annihilator steps until Certificate.lean adds them"
            );
        }
    }

    #[test]
    fn test_layer275_lean_prune_compat_preserved() {
        let solver = GadgetSPCascade::layer275();
        let mut solver_no_spoly = GadgetSPCascade::layer275();
        solver_no_spoly.s_poly_factor = 0;

        let targets = [
            (&solver, gen_f3_tseitin_expander(600, false, 20324691)),
            (&solver, gen_f5_pigeonhole(600, 20332763)),
            (&solver_no_spoly, gen_f6_hybrid_f2_z_trap(600, false, 20261125 + 1009 * 13)),
        ];
        for (s, inst) in targets {
            let res = s.solve(&inst);
            assert_eq!(res.outcome, SolveOutcome::VerifiedUnsat, "{}", inst.id);
            let cert = res.unsat_cert.as_ref().expect("missing cert");
            let pruned = prune_certificate_for_lean(&inst, cert);
            assert!(pruned.is_ok(), "prune_certificate_for_lean regressed on {}: {:?}", inst.id, pruned.err());
        }
    }

    #[test]
    fn test_layer28_sat_regression_f2_and_f4_fast() {
        let solver = GadgetSPCascade::layer28();
        let sat_cases = [
            gen_f2_planted_hard(600, 20316619),
            gen_f4_3sat_high_girth(600, 20327718),
        ];
        for inst in &sat_cases {
            let res = solver.solve(inst);
            assert_eq!(
                res.outcome,
                SolveOutcome::VerifiedSat,
                "expected VerifiedSat for {}, got {:?} ({})",
                inst.id,
                res.outcome,
                res.termination_reason
            );
            let assign = res.assignment.as_ref().expect("missing SAT assignment");
            assert!(verify_sat(inst, assign).is_sat);
            assert!(
                !res.termination_reason.contains("FAILED_LITERAL_ELIM"),
                "SAT regression {} unexpectedly hit Phase 3 FLE ({})",
                inst.id,
                res.termination_reason
            );
            let total_ops = res.ledger.total_ops();
            assert!(
                total_ops < 25_000_000,
                "SAT regression op-count blowup for {}: {} ops ({})",
                inst.id,
                total_ops,
                res.termination_reason
            );
            let max_sec = if cfg!(debug_assertions) { 25.0 } else { 5.0 };
            assert!(
                res.runtime_sec < max_sec,
                "SAT regression too slow for {}: {:.3}s (limit {:.1}s, ops={})",
                inst.id,
                res.runtime_sec,
                max_sec,
                total_ops
            );
        }
    }

    #[test]
    fn test_layer28_f6_unsat_trap_s20270206_verified() {
        let solver = GadgetSPCascade::layer28();
        let suite = generate_f6_suite(20261125);
        let (_tn, inst) = suite
            .into_iter()
            .find(|(_, i)| i.id == "F6_hybrid_f2_z_unsat_trap_t300_s20270206")
            .expect("missing F6_hybrid_f2_z_unsat_trap_t300_s20270206 in generate_f6_suite");

        let res = solver.solve(&inst);
        assert_eq!(
            res.outcome,
            SolveOutcome::VerifiedUnsat,
            "expected VerifiedUnsat for {}, got {:?} ({})",
            inst.id,
            res.outcome,
            res.termination_reason
        );
        let cert = res
            .unsat_cert
            .as_ref()
            .expect("VerifiedUnsat must carry UnsatCertificate");
        assert_eq!(
            verify_unsat_certificate(&inst, cert),
            Ok(()),
            "verify_unsat_certificate failed for {}",
            inst.id
        );
    }

    #[test]
    fn test_cutting_planes_dual_multi_call_int_row_offset_sound() {
        // Call run_cutting_planes_dual twice on the same AlgebraicState WITHOUT truncating
        // proof_steps between calls, verifying CutEngine::int_row_offset keeps row IDs sound.
        // Encode PHP_3^4 (4 pigeons, 3 holes) gated by guard z0=38, with F2 chain forcing z0=0 on close().
        let mut clauses: Vec<[usize; 3]> = Vec::new();
        let p = |i: usize, j: usize| -> usize { i * 3 + j }; // 0..12
        let c = |i: usize| -> usize { 12 + i }; // 12..16
        let nc = |i: usize| -> usize { 16 + i }; // 16..20
        let z0 = 38usize;
        let z1 = 43usize;
        for i in 0..4 {
            clauses.push([p(i, 0), p(i, 1), c(i)]);
            clauses.push([c(i), nc(i), z1]);
            clauses.push([nc(i), p(i, 2), z0]);
        }
        let mut slack = 20usize; // 20..38 (18 slacks)
        for j in 0..3 {
            for i1 in 0..4 {
                for i2 in (i1 + 1)..4 {
                    clauses.push([p(i1, j), p(i2, j), slack]);
                    slack += 1;
                }
            }
        }
        // z1 = 0 at init; ClauseMulAllZero forces z0 = 0 during alg.close() (invisible to Z-CP step 3/5):
        // [39, 40, 41] + [z0, 39, 42] + [z0, 40, 43] + [z0, 41, 44]
        clauses.push([z1, z1, 45]);
        clauses.push([39, 40, 41]);
        clauses.push([z0, 39, 42]);
        clauses.push([z0, 40, 43]);
        clauses.push([z0, 41, 44]);

        let inst = Instance {
            id: "multi_call_cp_php34_guard".to_string(),
            family: "test".to_string(),
            n_vars: 46,
            clauses,
            ground_truth: "UNSAT".to_string(),
        };
        let inc = Incidence::build(&inst);
        let mut ledger = BitLedger::new();
        let mut alg = AlgebraicState::new(inst.n_vars, true, &mut ledger);
        assert!(alg.init_from_instance(&inst, &mut ledger));

        // First CP call (before alg.close() extracts x_38 = 0 -> returns Ok, pushes Integer* steps)
        let res1 = run_cutting_planes_dual(&inst, &mut alg, &mut ledger);
        assert!(res1.is_ok(), "expected first CP call before close() to be Ok");
        let steps_after_first = alg.proof_steps.len();
        assert!(steps_after_first > 0);

        // Close derives x_38 = 0 without truncating proof_steps from the first CP call
        assert!(alg.close(&inst, &inc, &mut ledger, 10_000));
        assert_eq!(alg.fixed[z0], Some(0));

        // Second CP call must offset all IntegerCut/IntegerContradiction row IDs cleanly
        let res2 = run_cutting_planes_dual(&inst, &mut alg, &mut ledger);
        assert!(res2.is_err(), "expected second CP call after close() to refute");
        let cert = alg.build_certificate();
        assert_eq!(
            verify_unsat_certificate(&inst, &cert),
            Ok(()),
            "multi-call run_cutting_planes_dual produced invalid row_id offsets"
        );
    }
}
