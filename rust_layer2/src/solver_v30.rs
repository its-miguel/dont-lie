//! Layer 3.0 Solver (`Layer30Solver`):
//! - Preserves Layer 2.8 Phases 0–2 + Escalated FLE fast path (`72/72` F1–F6, `140/140` parity, `18/18` F6)
//! - Phase 3: ProofTree Engine combining Key 1 (Sparse Markowitz LU + Bounded Dual Simplex +
//!   Bidirectional Z <-> F2 Farkas Lifts + Shallow Stabbing Planes) with Key 2 (Top-4 Bounded FLE Lookahead),
//!   tree-wide backward-cone pruning, and full `verify_proof_tree` + `verify_sat` certification.

use std::cmp::Ordering;
use std::collections::{BTreeMap, HashSet};
use std::time::{Duration, Instant};

use crate::algebra::AlgebraicState;
use crate::instance::{Incidence, Instance};
use crate::ledger::BitLedger;
use crate::lp_simplex::{
    gcd_u128, DualPhiCutFinder, IntegerFarkas, LpStatus, SparseBoundedDualSimplex,
};
use crate::solver::{SolveOutcome, SolveResult};
use crate::solver_v25::{GadgetSPCascade, Layer28PrefixResult};
use crate::sp::SpWorkspace;
use crate::verifier::{
    compute_proof_tree_metrics, prune_proof_tree, verify_proof_tree, verify_sat, ProofStep,
    ProofTree,
};

pub struct Layer30Solver {
    pub timeout_sec: f64,
    pub lookahead_k: usize,
}

impl Default for Layer30Solver {
    fn default() -> Self {
        Self {
            timeout_sec: 60.0,
            lookahead_k: 4,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Layer30SolveResult {
    pub base: SolveResult,
    pub proof_tree: Option<ProofTree>,
    pub pruned_proof_tree: Option<ProofTree>,
    pub raw_step_count: usize,
    pub pruned_step_count: usize,
    pub sp_nodes: usize,
    pub sp_branches: usize,
    pub max_depth: usize,
    pub farkas_lifts: usize,
    pub fle_inline_prunes: usize,
    pub f2_fle_leaves: usize,
    pub z_farkas_leaves: usize,
    pub max_int_bits: u32,
    pub max_farkas_int_bits: u32,
}

#[derive(Clone)]
struct Layer3NodeState {
    alg: AlgebraicState,
    next_int_row_id: usize,
    eq_rows: Vec<(Vec<(usize, i64)>, i64)>,
    eq_to_int_rows: Vec<(usize, usize)>,
    ineq_rows: Vec<(Vec<(usize, i64)>, i64)>,
    ineq_to_int_row: Vec<usize>,
    box_lo_id: Vec<Option<usize>>,
    box_hi_id: Vec<Option<usize>>,
    lifted_const_vars: Vec<bool>,
    lifted_equiv_pairs: HashSet<(usize, usize, u8)>,
    lifted_ann_pairs: HashSet<(usize, usize)>,
    active_sp_hyperplanes: Vec<(BTreeMap<usize, i64>, i64)>,
    active_sp_sigs: HashSet<(Vec<(usize, i64)>, i64)>,
    lp: Option<SparseBoundedDualSimplex>,
    best_fle_1var: Option<(usize, i64)>,
}

enum PropResult {
    F2Unsat,
    ZUnsat,
    SatWitness(Vec<u8>, &'static str),
    ForcedSplit {
        coeffs: Vec<(usize, i64)>,
        le_rhs: i64,
        ge_rhs: i64,
    },
    Open,
}

struct SearchCtx<'a> {
    inst: &'a Instance,
    inc: &'a Incidence,
    six_cycles: Vec<Vec<usize>>,
    cut_finder: DualPhiCutFinder<'a>,
    ledger: &'a mut BitLedger,
    deadline: Instant,
    timed_out: bool,
    lookahead_k: usize,
    s_poly_budget: u64,
    sp_nodes: usize,
    sp_branches: usize,
    max_depth: usize,
    farkas_lifts: usize,
    fle_inline_prunes: usize,
    f2_fle_leaves: usize,
    z_farkas_leaves: usize,
    sat_witness: Option<(Vec<u8>, &'static str)>,
}

fn count_int_row_steps(steps: &[ProofStep]) -> usize {
    steps
        .iter()
        .filter(|s| {
            matches!(
                s,
                ProofStep::IntegerClauseLift { .. }
                    | ProofStep::IntegerBoxBound { .. }
                    | ProofStep::IntegerConstLift { .. }
                    | ProofStep::IntegerEquivLift { .. }
                    | ProofStep::IntegerCut { .. }
                    | ProofStep::IntegerAntiEquivLift { .. }
                    | ProofStep::IntegerAnnLift { .. }
                    | ProofStep::IntegerCliqueLift { .. }
            )
        })
        .count()
}

fn canonical_clause_terms(a: usize, b: usize, c: usize) -> Vec<(usize, i64)> {
    let mut acc: BTreeMap<usize, i64> = BTreeMap::new();
    *acc.entry(a).or_insert(0) += 1;
    *acc.entry(b).or_insert(0) += 1;
    *acc.entry(c).or_insert(0) += 1;
    acc.into_iter().filter(|&(_, v)| v != 0).collect()
}

fn push_int_step(state: &mut Layer3NodeState, step: ProofStep) -> usize {
    let rid = state.next_int_row_id;
    state.next_int_row_id += 1;
    state.alg.proof_steps.push(step);
    rid
}

fn get_box_lo_rid(state: &mut Layer3NodeState, v: usize) -> usize {
    if let Some(rid) = state.box_lo_id[v] {
        return rid;
    }
    let rid = push_int_step(state, ProofStep::IntegerBoxBound { v, is_upper: false });
    state.box_lo_id[v] = Some(rid);
    rid
}

fn get_box_hi_rid(state: &mut Layer3NodeState, v: usize) -> usize {
    if let Some(rid) = state.box_hi_id[v] {
        return rid;
    }
    let rid = push_int_step(state, ProofStep::IntegerBoxBound { v, is_upper: true });
    state.box_hi_id[v] = Some(rid);
    rid
}

fn find_or_build_bin_eq_id(
    alg: &mut AlgebraicState,
    u: usize,
    v: usize,
    target_rhs: u8,
    ledger: &mut BitLedger,
) -> Option<usize> {
    if u == v || u >= alg.n || v >= alg.n {
        return None;
    }
    let n_words = alg.n_words;
    let mut target_words = vec![0u64; n_words];
    target_words[u >> 6] |= 1u64 << (u & 63);
    target_words[v >> 6] |= 1u64 << (v & 63);

    if let Some(pu) = alg.pivots[u].as_ref() {
        if pu.words == target_words && (pu.rhs & 1) == (target_rhs & 1) {
            return Some(pu.lemma_id);
        }
    }
    if let Some(pv) = alg.pivots[v].as_ref() {
        if pv.words == target_words && (pv.rhs & 1) == (target_rhs & 1) {
            return Some(pv.lemma_id);
        }
    }
    if let (Some(pu), Some(pv)) = (alg.pivots[u].as_ref(), alg.pivots[v].as_ref()) {
        let mut xored = vec![0u64; n_words];
        for w in 0..n_words {
            xored[w] = pu.words[w] ^ pv.words[w];
        }
        if xored == target_words && ((pu.rhs ^ pv.rhs) & 1) == (target_rhs & 1) {
            let pu_id = pu.lemma_id;
            let pv_id = pv.lemma_id;
            ledger.f2_xor_ops += n_words as u64;
            return Some(alg.push_lin_step(ProofStep::F2Xor {
                lhs: pu_id,
                rhs: pv_id,
            }));
        }
    }

    // General RREF reduction of target_words against pivots
    let mut rem = target_words;
    let mut rhs_acc = 0u8;
    let mut acc_lid: Option<usize> = None;
    loop {
        let mut found_piv: Option<usize> = None;
        for w in 0..n_words {
            let word = rem[w];
            if word != 0 {
                let mut bits = word;
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    let col = (w << 6) + b;
                    if col < alg.n && alg.pivots[col].is_some() {
                        found_piv = Some(col);
                        break;
                    }
                    bits &= bits - 1;
                }
                if found_piv.is_some() {
                    break;
                }
            }
        }
        let Some(pcol) = found_piv else {
            break;
        };
        let prow = alg.pivots[pcol].as_ref().unwrap();
        let pid = prow.lemma_id;
        for w in 0..n_words {
            rem[w] ^= prow.words[w];
        }
        rhs_acc ^= prow.rhs & 1;
        ledger.f2_xor_ops += n_words as u64;
        acc_lid = Some(match acc_lid {
            None => pid,
            Some(prev) => alg.push_lin_step(ProofStep::F2Xor {
                lhs: prev,
                rhs: pid,
            }),
        });
    }
    if rem.iter().all(|&w| w == 0) && rhs_acc == (target_rhs & 1) {
        acc_lid
    } else {
        None
    }
}

fn extract_f2_bin_eqs(alg: &AlgebraicState) -> Vec<(usize, usize, u8)> {
    let n_words = alg.n_words;
    let mut out = Vec::new();
    let mut seen: HashSet<(usize, usize)> = HashSet::new();
    let mut sig_rep: BTreeMap<Vec<u64>, (usize, u8)> = BTreeMap::new();

    for &pcol in &alg.pivot_cols {
        let prow = alg.pivots[pcol].as_ref().unwrap();
        let prhs = prow.rhs & 1;
        let mut tbits = 0u32;
        let mut other = 0usize;
        for w in 0..n_words {
            let word = prow.words[w];
            tbits += word.count_ones();
            let mut rem = word;
            while rem != 0 {
                let b = rem.trailing_zeros() as usize;
                let col = (w << 6) + b;
                if col != pcol {
                    other = col;
                }
                rem &= rem - 1;
            }
        }
        if tbits == 2 {
            let (u, v) = if pcol < other {
                (pcol, other)
            } else {
                (other, pcol)
            };
            if seen.insert((u, v)) {
                out.push((u, v, prhs));
            }
        }
        let mut sig = prow.words.clone();
        sig[pcol >> 6] ^= 1u64 << (pcol & 63);
        if let Some(&(prev_col, prev_rhs)) = sig_rep.get(&sig) {
            let (u, v) = if prev_col < pcol {
                (prev_col, pcol)
            } else {
                (pcol, prev_col)
            };
            if seen.insert((u, v)) {
                out.push((u, v, prhs ^ prev_rhs));
            }
        } else {
            sig_rep.insert(sig, (pcol, prhs));
        }
    }
    out
}

fn rref_knows_parity(alg: &AlgebraicState, odd_vars: &[usize]) -> Option<u8> {
    let n_words = alg.n_words;
    let mut rem = vec![0u64; n_words];
    for &v in odd_vars {
        rem[v >> 6] ^= 1u64 << (v & 63);
    }
    if rem.iter().all(|&w| w == 0) {
        return Some(0);
    }
    let mut rhs = 0u8;
    loop {
        let mut found_piv: Option<usize> = None;
        for w in 0..n_words {
            let mut word = rem[w];
            while word != 0 {
                let b = word.trailing_zeros() as usize;
                let col = (w << 6) + b;
                if col < alg.n && alg.pivots[col].is_some() {
                    found_piv = Some(col);
                    break;
                }
                word &= word - 1;
            }
            if found_piv.is_some() {
                break;
            }
        }
        let Some(pcol) = found_piv else {
            break;
        };
        let prow = alg.pivots[pcol].as_ref().unwrap();
        for w in 0..n_words {
            rem[w] ^= prow.words[w];
        }
        rhs ^= prow.rhs & 1;
    }
    if rem.iter().all(|&w| w == 0) {
        Some(rhs & 1)
    } else {
        None
    }
}

/// Build compensated integer `parents` `(int_row_id, mult)` and reduced `d_out` such that
/// `sum_{(rid, mult)} mult * row[rid] == d_out * target_a` and `sum mult * rhs[rid] == rhs_sum`.
fn build_compensated_parents(
    state: &mut Layer3NodeState,
    farkas: &IntegerFarkas,
    target_a: &[(usize, i64)],
    enforce_d_divisor: bool,
) -> Option<(Vec<(usize, i128)>, i128, i128)> {
    let n = state.alg.n;
    let mut raw_parents: Vec<(usize, i128)> = Vec::new();
    let mut s = vec![0i128; n];
    let mut rhs_sum: i128 = 0;

    for (&eid, &mult) in &farkas.u_full {
        if mult == 0 {
            continue;
        }
        let (up_rid, lo_rid) = state.eq_to_int_rows[eid];
        let (ref lhs, rhs) = state.eq_rows[eid];
        if mult > 0 {
            raw_parents.push((up_rid, mult));
            rhs_sum = rhs_sum.checked_add(mult.checked_mul(rhs as i128)?)?;
            for &(v, c) in lhs {
                s[v] = s[v].checked_add(mult.checked_mul(c as i128)?)?;
            }
        } else {
            let m = mult.checked_neg()?;
            raw_parents.push((lo_rid, m));
            rhs_sum = rhs_sum.checked_sub(m.checked_mul(rhs as i128)?)?;
            for &(v, c) in lhs {
                s[v] = s[v].checked_sub(m.checked_mul(c as i128)?)?;
            }
        }
    }

    for (&iid, &mult) in &farkas.y_full {
        if mult <= 0 {
            continue;
        }
        let rid = state.ineq_to_int_row[iid];
        let (ref lhs, rhs) = state.ineq_rows[iid];
        raw_parents.push((rid, mult));
        rhs_sum = rhs_sum.checked_add(mult.checked_mul(rhs as i128)?)?;
        for &(v, c) in lhs {
            s[v] = s[v].checked_add(mult.checked_mul(c as i128)?)?;
        }
    }

    let d = farkas.d;
    for &(v, c) in target_a {
        s[v] = s[v].checked_sub(d.checked_mul(c as i128)?)?;
    }

    for (v, &dv) in s.iter().enumerate() {
        if dv > 0 {
            let blo = get_box_lo_rid(state, v);
            raw_parents.push((blo, dv));
        } else if dv < 0 {
            let neg_dv = dv.checked_neg()?;
            let bhi = get_box_hi_rid(state, v);
            raw_parents.push((bhi, neg_dv));
            rhs_sum = rhs_sum.checked_add(neg_dv)?;
        }
    }

    if raw_parents.is_empty() {
        return None;
    }

    // Reduce (d, all multipliers) by overall GCD
    let mut g: u128 = if enforce_d_divisor { d.unsigned_abs() } else { 0 };
    for &(_, m) in &raw_parents {
        g = gcd_u128(g, m.unsigned_abs());
    }
    let (parents, d_out, rhs_out) = if g > 1 {
        let g128 = g as i128;
        let ps = raw_parents
            .into_iter()
            .map(|(rid, m)| (rid, m / g128))
            .collect();
        (ps, d / g128, rhs_sum / g128)
    } else {
        (raw_parents, d, rhs_sum)
    };
    Some((parents, d_out, rhs_out))
}

fn emit_z_farkas_contradiction(
    state: &mut Layer3NodeState,
    farkas: &IntegerFarkas,
    ledger: &mut BitLedger,
) -> bool {
    let Some((parents, _d_out, rhs_sum)) = build_compensated_parents(state, farkas, &[], false) else {
        return false;
    };
    if rhs_sum >= 0 {
        return false;
    }
    for &(_, m) in &parents {
        if let Ok(m64) = i64::try_from(m) {
            ledger.record_int(m64);
        }
    }
    if rhs_sum >= (i64::MIN as i128)
        && parents.iter().all(|&(_, m)| m <= (i64::MAX as i128))
    {
        let parent_rows: Vec<usize> = parents.iter().map(|&(rid, _)| rid).collect();
        let multipliers: Vec<i64> = parents.iter().map(|&(_, m)| m as i64).collect();
        let cut_rid = push_int_step(
            state,
            ProofStep::IntegerCut {
                parent_rows,
                multipliers,
                divisor: 1,
                lhs: Vec::new(),
                rhs: rhs_sum as i64,
            },
        );
        state
            .alg
            .proof_steps
            .push(ProofStep::IntegerContradiction { row_id: cut_rid });
        state.alg.inconsistent = true;
        return true;
    }

    // Fallback when multipliers exceed i64::MAX: use ZImpliedConstToF2(v=0, 0) + ZImpliedConstToF2(v=0, 1) -> F2Xor (0 = 1)
    let blo0 = get_box_lo_rid(state, 0);
    let bhi0 = get_box_hi_rid(state, 0);
    let mut p_zero = parents.clone();
    p_zero.push((bhi0, 1));
    let mut p_one = parents;
    p_one.push((blo0, 1));
    let lid0 = state.alg.push_lin_step(ProofStep::ZImpliedConstToF2 {
        parents: p_zero,
        v: 0,
        val: 0,
    });
    let lid1 = state.alg.push_lin_step(ProofStep::ZImpliedConstToF2 {
        parents: p_one,
        v: 0,
        val: 1,
    });
    let _ = state.alg.push_lin_step(ProofStep::F2Xor {
        lhs: lid0,
        rhs: lid1,
    });
    state.alg.inconsistent = true;
    true
}

fn emit_z_to_f2_const(
    state: &mut Layer3NodeState,
    farkas: &IntegerFarkas,
    v: usize,
    val: u8,
    ledger: &mut BitLedger,
) -> Option<bool> {
    let target_a = if val == 0 {
        vec![(v, 1i64)]
    } else {
        vec![(v, -1i64)]
    };
    let (parents, d_out, rhs_sum) = build_compensated_parents(state, farkas, &target_a, true)?;
    let bound_ok = if val == 0 {
        rhs_sum < d_out
    } else {
        rhs_sum < 0
    };
    if !bound_ok {
        return None;
    }
    let lid = state.alg.push_lin_step(ProofStep::ZImpliedConstToF2 { parents, v, val });
    Some(state.alg.add_const(v, val, lid, ledger))
}

fn emit_z_to_f2_ann(
    state: &mut Layer3NodeState,
    farkas: &IntegerFarkas,
    u: usize,
    v: usize,
) -> bool {
    if u == v {
        return false;
    }
    let target_a = if u < v {
        vec![(u, 1i64), (v, 1i64)]
    } else {
        vec![(v, 1i64), (u, 1i64)]
    };
    let Some((parents, d_out, rhs_sum)) = build_compensated_parents(state, farkas, &target_a, true) else {
        return false;
    };
    let Some(two_d) = d_out.checked_mul(2) else {
        return false;
    };
    if rhs_sum >= two_d {
        return false;
    }
    if state.alg.set_ann_raw(u, v) {
        state
            .alg
            .push_ann_step(ProofStep::ZImpliedAnnToF2 { parents, u, v });
    }
    true
}

fn emit_z_to_f2_equality(
    state: &mut Layer3NodeState,
    farkas_up: &IntegerFarkas,
    farkas_lo: &IntegerFarkas,
    coeffs: &[(usize, i64)],
    k: i64,
    ledger: &mut BitLedger,
) -> Option<bool> {
    let neg_coeffs: Vec<(usize, i64)> = coeffs.iter().map(|&(v, c)| (v, -c)).collect();
    let (up_parents, d_up, up_rhs) = build_compensated_parents(state, farkas_up, coeffs, true)?;
    let (lo_parents, d_lo, lo_rhs) =
        build_compensated_parents(state, farkas_lo, &neg_coeffs, true)?;
    let k128 = k as i128;
    let up_lim = d_up.checked_mul(k128 + 1)?;
    let lo_lim = d_lo.checked_mul(-k128 + 1)?;
    if !(up_rhs < up_lim && lo_rhs < lo_lim) {
        return None;
    }
    for &(_, c) in coeffs {
        ledger.record_int(c);
    }
    ledger.record_int(k);
    let eq_vars: Vec<usize> = coeffs
        .iter()
        .filter_map(|&(v, c)| if c.rem_euclid(2) == 1 { Some(v) } else { None })
        .collect();
    let rhs_parity = if k.rem_euclid(2) == 1 { 1u8 } else { 0u8 };
    let step = ProofStep::ZImpliedEqualityToF2 {
        up_parents,
        lo_parents,
        coeffs: coeffs.to_vec(),
        k,
        d_up,
        d_lo,
    };
    Some(state.alg.add_external_f2_eq(&eq_vars, rhs_parity, step, ledger))
}

fn try_build_fle_subproof(
    inst: &Instance,
    inc: &Incidence,
    alg: &AlgebraicState,
    v: usize,
    test_val: u8,
    probe_budget: u64,
    ledger: &mut BitLedger,
) -> Option<(Vec<(usize, u8, usize)>, Vec<ProofStep>)> {
    let n = alg.n;
    let mut root_const_refs: Vec<(usize, u8, usize)> = Vec::new();
    let mut sub_alg = AlgebraicState::new(n, true, ledger);
    let mut assumed_id = 0usize;
    let _ = sub_alg.add_const(v, test_val, assumed_id, ledger);
    assumed_id += 1;
    for rv in 0..n {
        if rv != v {
            if let (Some(rval), Some(rlid)) = (alg.fixed[rv], alg.const_lemma_id[rv]) {
                root_const_refs.push((rv, rval, rlid));
                let _ = sub_alg.add_const(rv, rval, assumed_id, ledger);
                assumed_id += 1;
            }
        }
    }
    sub_alg.next_lemma_id = assumed_id;
    let sub_ok = sub_alg.init_from_instance(inst, ledger)
        && sub_alg.close(inst, inc, ledger, probe_budget.saturating_mul(2));
    if sub_ok || !sub_alg.inconsistent {
        return None;
    }
    Some((root_const_refs, sub_alg.proof_steps))
}

fn find_six_cycles(inst: &Instance, inc: &Incidence, limit: usize) -> Vec<Vec<usize>> {
    let n = inst.n_vars;
    let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
    for (c_idx, &[a, b, c]) in inst.clauses.iter().enumerate() {
        adj[a].push((b, c_idx));
        adj[a].push((c, c_idx));
        adj[b].push((a, c_idx));
        adj[b].push((c, c_idx));
        adj[c].push((a, c_idx));
        adj[c].push((b, c_idx));
    }

    let mut cycles: Vec<Vec<usize>> = Vec::new();
    let mut seen_sets: HashSet<Vec<usize>> = HashSet::new();
    let mut var_order: Vec<usize> = (0..n).collect();
    var_order.sort_by(|&a, &b| inc.degrees[b].cmp(&inc.degrees[a]).then_with(|| a.cmp(&b)));

    for &start in var_order.iter().take(40) {
        if inc.degrees[start] < 2 {
            continue;
        }
        let mut paths_3: BTreeMap<usize, Vec<([usize; 4], [usize; 3])>> = BTreeMap::new();
        for &(v1, c1) in &adj[start] {
            if v1 <= start {
                continue;
            }
            for &(v2, c2) in &adj[v1] {
                if c2 == c1 || v2 == start || v2 == v1 {
                    continue;
                }
                for &(v3, c3) in &adj[v2] {
                    if c3 == c2 || c3 == c1 || v3 <= start || v3 == v1 || v3 == v2 {
                        continue;
                    }
                    paths_3
                        .entry(v3)
                        .or_default()
                        .push(([start, v1, v2, v3], [c1, c2, c3]));
                }
            }
        }
        for (_mid, plist) in paths_3 {
            if plist.len() < 2 {
                continue;
            }
            for i in 0..plist.len() {
                let (p1, cs1) = plist[i];
                for j in (i + 1)..plist.len() {
                    let (p2, cs2) = plist[j];
                    let disjoint_c = cs1.iter().all(|c| !cs2.contains(c));
                    let disjoint_v =
                        p1[1] != p2[1] && p1[1] != p2[2] && p1[2] != p2[1] && p1[2] != p2[2];
                    if disjoint_c && disjoint_v {
                        let cyc = vec![p1[0], p1[1], p1[2], p1[3], p2[2], p2[1]];
                        let mut sorted_key = cyc.clone();
                        sorted_key.sort_unstable();
                        sorted_key.dedup();
                        if sorted_key.len() == 6 && seen_sets.insert(sorted_key) {
                            cycles.push(cyc);
                            if cycles.len() >= limit {
                                return cycles;
                            }
                        }
                    }
                }
            }
        }
    }
    cycles
}

fn candidate_two_hop_pairs(
    ctx: &SearchCtx<'_>,
    alg: &AlgebraicState,
    x_lp: &[f64],
    max_pairs: usize,
) -> Vec<(usize, usize)> {
    let n = ctx.inst.n_vars;
    let mut unfixed: Vec<usize> = (0..n).filter(|&v| alg.fixed[v].is_none()).collect();
    unfixed.sort_by(|&a, &b| {
        ctx.inc.degrees[b]
            .cmp(&ctx.inc.degrees[a])
            .then_with(|| a.cmp(&b))
    });
    let mut pairs: Vec<(f64, usize, usize)> = Vec::new();
    let mut seen: HashSet<(usize, usize)> = HashSet::new();
    for &u in unfixed.iter().take(16) {
        for &(c_idx, _) in ctx.inc.clauses_of(u) {
            for &mid in &ctx.inst.clauses[c_idx] {
                if mid == u || alg.fixed[mid].is_some() {
                    continue;
                }
                for &(c2, _) in ctx.inc.clauses_of(mid) {
                    for &w in &ctx.inst.clauses[c2] {
                        if w == u || w == mid || alg.fixed[w].is_some() || alg.has_ann(u, w) {
                            continue;
                        }
                        let key = if u < w { (u, w) } else { (w, u) };
                        if seen.insert(key) {
                            pairs.push((x_lp[u] + x_lp[w], key.0, key.1));
                        }
                    }
                }
            }
        }
    }
    pairs.sort_by(|a, b| {
        a.0.partial_cmp(&b.0)
            .unwrap_or(Ordering::Equal)
            .then_with(|| a.1.cmp(&b.1))
            .then_with(|| a.2.cmp(&b.2))
    });
    pairs
        .into_iter()
        .take(max_pairs)
        .map(|(_, u, v)| (u, v))
        .collect()
}

fn separate_k4_cliques(
    ctx: &SearchCtx<'_>,
    state: &mut Layer3NodeState,
    lp: &mut SparseBoundedDualSimplex,
    x_lp: &[f64],
) -> Result<bool, Option<IntegerFarkas>> {
    let n = ctx.inst.n_vars;
    let mut cand_vars: Vec<usize> = (0..n)
        .filter(|&v| state.alg.fixed[v].is_none() && x_lp[v] > 0.2)
        .collect();
    if cand_vars.len() < 4 {
        return Ok(false);
    }
    cand_vars.sort_by(|&a, &b| {
        x_lp[b]
            .partial_cmp(&x_lp[a])
            .unwrap_or(Ordering::Equal)
            .then_with(|| a.cmp(&b))
    });
    let mut added = false;
    let mut used_cliques: HashSet<Vec<usize>> = HashSet::new();
    for &u in cand_vars.iter().take(20) {
        let nbrs: Vec<usize> = cand_vars
            .iter()
            .copied()
            .filter(|&w| w != u && state.alg.has_ann(u, w))
            .collect();
        if nbrs.len() < 3 {
            continue;
        }
        let mut clique = vec![u];
        for w in nbrs {
            if clique.iter().all(|&c| state.alg.has_ann(w, c)) {
                clique.push(w);
                if clique.len() == 4 {
                    break;
                }
            }
        }
        if clique.len() >= 4 {
            clique.sort_unstable();
            if used_cliques.contains(&clique) {
                continue;
            }
            let sum_x: f64 = clique.iter().map(|&v| x_lp[v]).sum();
            if sum_x > 1.0 + crate::lp_simplex::EPS_CUT {
                used_cliques.insert(clique.clone());
                let rid = push_int_step(
                    state,
                    ProofStep::IntegerCliqueLift {
                        vars: clique.clone(),
                    },
                );
                let terms: Vec<(usize, i64)> = clique.into_iter().map(|v| (v, 1)).collect();
                let iid = state.ineq_rows.len();
                state.ineq_rows.push((terms.clone(), 1));
                state.ineq_to_int_row.push(rid);
                lp.ineq_rows.push((terms, 1));
                if let Some(triv) = lp.add_ineq_from_orig(iid, true) {
                    return Err(Some(triv));
                }
                added = true;
                if used_cliques.len() >= 6 {
                    break;
                }
            }
        }
    }
    Ok(added)
}

fn check_sat_witness(ctx: &mut SearchCtx<'_>, state: &Layer3NodeState, depth: usize) -> Option<(Vec<u8>, &'static str)> {
    let f2_cand = state.alg.particular_f2_assignment();
    if verify_sat(ctx.inst, &f2_cand).is_sat {
        return Some((f2_cand, "LAYER3_NODE_F2_SAT"));
    }
    if let Some(ref lp) = state.lp {
        if let Some(ref x_lp) = lp.last_x_orig {
            let rounded: Vec<u8> = x_lp.iter().map(|&v| u8::from(v >= 0.5)).collect();
            if verify_sat(ctx.inst, &rounded).is_sat {
                return Some((rounded, "LAYER3_LP_ROUNDED_SAT"));
            }
        }
    }
    let unfixed_cnt = state.alg.fixed.iter().filter(|x| x.is_none()).count();
    if unfixed_cnt * 10 <= ctx.inst.n_vars * 3 {
        let mut sp = SpWorkspace::new(ctx.inst.n_vars, ctx.inst.m_clauses(), ctx.ledger);
        if let Some(polished) =
            sp.walksat_island_polish(ctx.inst, ctx.inc, &state.alg.fixed, depth as u64 + 17, ctx.ledger)
        {
            if verify_sat(ctx.inst, &polished).is_sat {
                return Some((polished, "LAYER3_WALKSAT_SAT"));
            }
        }
    }
    None
}

fn propagate_node(
    ctx: &mut SearchCtx<'_>,
    state: &mut Layer3NodeState,
    depth: usize,
) -> PropResult {
    let n = ctx.inst.n_vars;
    let m = ctx.inst.m_clauses();
    let probe_budget = (ctx.s_poly_budget / (n as u64 + 1))
        .max(512)
        .max(16 * (m as u64 + 1));

    for rnd in 0..6 {
        if Instant::now() >= ctx.deadline {
            ctx.timed_out = true;
            break;
        }

        if !state.alg.close(ctx.inst, ctx.inc, ctx.ledger, ctx.s_poly_budget) {
            return PropResult::F2Unsat;
        }
        if let Some((w, reason)) = check_sat_witness(ctx, state, depth) {
            return PropResult::SatWitness(w, reason);
        }

        // Key 2 Top-4 Bounded FLE Lookahead at round 0 (and shallow depths or small open subproblems)
        if rnd == 0 && (depth <= 4 || state.alg.fixed.iter().filter(|x| x.is_none()).count() <= 60)
        {
            loop {
                if Instant::now() >= ctx.deadline {
                    ctx.timed_out = true;
                    break;
                }
                let mut active_deg = vec![0usize; n];
                for &[a, b, c] in &ctx.inst.clauses {
                    let fa = state.alg.fixed[a];
                    let fb = state.alg.fixed[b];
                    let fc = state.alg.fixed[c];
                    if fa == Some(1) || fb == Some(1) || fc == Some(1) {
                        continue;
                    }
                    if fa.is_none() {
                        active_deg[a] += 1;
                    }
                    if fb.is_none() {
                        active_deg[b] += 1;
                    }
                    if fc.is_none() {
                        active_deg[c] += 1;
                    }
                }
                let mut unfixed: Vec<usize> =
                    (0..n).filter(|&v| state.alg.fixed[v].is_none()).collect();
                if unfixed.is_empty() {
                    break;
                }
                let x_ref = state
                    .lp
                    .as_ref()
                    .and_then(|lp| lp.last_x_orig.as_deref());
                unfixed.sort_by(|&a, &b| {
                    active_deg[b]
                        .cmp(&active_deg[a])
                        .then_with(|| ctx.inc.degrees[b].cmp(&ctx.inc.degrees[a]))
                        .then_with(|| {
                            let da = x_ref.map_or(0.0, |x| (x[a] - 0.5).abs());
                            let db = x_ref.map_or(0.0, |x| (x[b] - 0.5).abs());
                            da.partial_cmp(&db).unwrap_or(Ordering::Equal)
                        })
                        .then_with(|| a.cmp(&b))
                });

                let base_fixed = state.alg.fixed.iter().filter(|x| x.is_some()).count() as i64;
                let mut base_probe = state.alg.clone();
                base_probe.record_proof = false;
                base_probe.proof_steps.clear();

                let k_lim = ctx.lookahead_k.min(unfixed.len());
                let mut best_1var: Option<(usize, i64)> = None;
                let mut did_inline_prune = false;
                let mut forced_split_cand: Option<usize> = None;

                for &v_cand in &unfixed[..k_lim] {
                    if Instant::now() >= ctx.deadline {
                        ctx.timed_out = true;
                        break;
                    }
                    let mut p0 = base_probe.clone();
                    let o0 = p0.add_const(v_cand, 0, 0, ctx.ledger)
                        && p0.close(ctx.inst, ctx.inc, ctx.ledger, probe_budget);
                    let mut p1 = base_probe.clone();
                    let o1 = p1.add_const(v_cand, 1, 0, ctx.ledger)
                        && p1.close(ctx.inst, ctx.inc, ctx.ledger, probe_budget);

                    if !o0 && !o1 {
                        if let Some((rcr, sub)) = try_build_fle_subproof(
                            ctx.inst,
                            ctx.inc,
                            &state.alg,
                            v_cand,
                            0,
                            probe_budget,
                            ctx.ledger,
                        ) {
                            let lid = state.alg.push_lin_step(ProofStep::FailedLiteralElim {
                                v: v_cand,
                                forced_val: 1,
                                root_const_refs: rcr,
                                sub_steps: sub,
                            });
                            ctx.fle_inline_prunes += 1;
                            if !(state.alg.add_const(v_cand, 1, lid, ctx.ledger)
                                && state.alg.close(ctx.inst, ctx.inc, ctx.ledger, ctx.s_poly_budget))
                            {
                                return PropResult::F2Unsat;
                            }
                            did_inline_prune = true;
                            break;
                        }
                        return PropResult::ForcedSplit {
                            coeffs: vec![(v_cand, 1)],
                            le_rhs: 0,
                            ge_rhs: 1,
                        };
                    }

                    if !o0 || !o1 {
                        let test_val = if !o0 { 0u8 } else { 1u8 };
                        let forced_val = test_val ^ 1;
                        if let Some((rcr, sub)) = try_build_fle_subproof(
                            ctx.inst,
                            ctx.inc,
                            &state.alg,
                            v_cand,
                            test_val,
                            probe_budget,
                            ctx.ledger,
                        ) {
                            let lid = state.alg.push_lin_step(ProofStep::FailedLiteralElim {
                                v: v_cand,
                                forced_val,
                                root_const_refs: rcr,
                                sub_steps: sub,
                            });
                            ctx.fle_inline_prunes += 1;
                            if !(state.alg.add_const(v_cand, forced_val, lid, ctx.ledger)
                                && state.alg.close(ctx.inst, ctx.inc, ctx.ledger, ctx.s_poly_budget))
                            {
                                return PropResult::F2Unsat;
                            }
                            did_inline_prune = true;
                            break;
                        } else if forced_split_cand.is_none() {
                            forced_split_cand = Some(v_cand);
                        }
                        continue;
                    }

                    let g0 = p0.fixed.iter().filter(|x| x.is_some()).count() as i64 - base_fixed;
                    let g1 = p1.fixed.iter().filter(|x| x.is_some()).count() as i64 - base_fixed;
                    let sc = (1 + g0) * (1 + g1);
                    if best_1var.map_or(true, |(_, prev)| sc > prev) {
                        best_1var = Some((v_cand, sc));
                    }
                }

                if did_inline_prune {
                    if let Some((w, reason)) = check_sat_witness(ctx, state, depth) {
                        return PropResult::SatWitness(w, reason);
                    }
                    continue;
                }
                if let Some(vc) = forced_split_cand {
                    return PropResult::ForcedSplit {
                        coeffs: vec![(vc, 1)],
                        le_rhs: 0,
                        ge_rhs: 1,
                    };
                }
                state.best_fle_1var = best_1var;
                break;
            }
        }

        // F2 -> Z lifts: constants, binary equivalences (rhs=0 and rhs=1), and annihilator edges
        let mut new_z_rows = false;
        for v in 0..n {
            if let Some(val) = state.alg.fixed[v] {
                if !state.lifted_const_vars[v] {
                    if let Some(cid) = state.alg.const_lemma_id[v] {
                        state.lifted_const_vars[v] = true;
                        let up_rid = push_int_step(
                            state,
                            ProofStep::IntegerConstLift {
                                const_id: cid,
                                v,
                                val,
                                is_upper: true,
                            },
                        );
                        let lo_rid = push_int_step(
                            state,
                            ProofStep::IntegerConstLift {
                                const_id: cid,
                                v,
                                val,
                                is_upper: false,
                            },
                        );
                        state.eq_rows.push((vec![(v, 1)], val as i64));
                        state.eq_to_int_rows.push((up_rid, lo_rid));
                        new_z_rows = true;
                    }
                }
            }
        }

        for (u, v, eq_rhs) in extract_f2_bin_eqs(&state.alg) {
            if !state.lifted_equiv_pairs.contains(&(u, v, eq_rhs)) {
                if let Some(eq_id) =
                    find_or_build_bin_eq_id(&mut state.alg, u, v, eq_rhs, ctx.ledger)
                {
                    state.lifted_equiv_pairs.insert((u, v, eq_rhs));
                    if eq_rhs == 0 {
                        let up_rid = push_int_step(
                            state,
                            ProofStep::IntegerEquivLift {
                                eq_id,
                                u,
                                v,
                                u_minus_v: true,
                            },
                        );
                        let lo_rid = push_int_step(
                            state,
                            ProofStep::IntegerEquivLift {
                                eq_id,
                                u,
                                v,
                                u_minus_v: false,
                            },
                        );
                        state.eq_rows.push((vec![(u, 1), (v, -1)], 0));
                        state.eq_to_int_rows.push((up_rid, lo_rid));
                    } else {
                        let up_rid = push_int_step(
                            state,
                            ProofStep::IntegerAntiEquivLift {
                                eq_id,
                                u,
                                v,
                                is_upper: true,
                            },
                        );
                        let lo_rid = push_int_step(
                            state,
                            ProofStep::IntegerAntiEquivLift {
                                eq_id,
                                u,
                                v,
                                is_upper: false,
                            },
                        );
                        state.eq_rows.push((vec![(u, 1), (v, 1)], 1));
                        state.eq_to_int_rows.push((up_rid, lo_rid));
                    }
                    new_z_rows = true;
                }
            }
        }

        for u in 0..n {
            if state.alg.fixed[u].is_some() {
                continue;
            }
            for v in (u + 1)..n {
                if state.alg.fixed[v].is_none()
                    && state.alg.has_ann(u, v)
                    && !state.lifted_ann_pairs.contains(&(u, v))
                {
                    state.lifted_ann_pairs.insert((u, v));
                    let rid = push_int_step(state, ProofStep::IntegerAnnLift { u, v });
                    state.ineq_rows.push((vec![(u, 1), (v, 1)], 1));
                    state.ineq_to_int_row.push(rid);
                    new_z_rows = true;
                }
            }
        }

        if state.lp.is_none() || new_z_rows {
            let mut lp = SparseBoundedDualSimplex::new(
                n,
                state.eq_rows.clone(),
                state.ineq_rows.clone(),
            );
            if lp.trivial_unsat {
                if let Some(farkas) = lp.trivial_farkas() {
                    if emit_z_farkas_contradiction(state, &farkas, ctx.ledger) {
                        return PropResult::ZUnsat;
                    }
                }
            }
            for iid in 0..state.ineq_rows.len() {
                let (ref lhs, rhs) = state.ineq_rows[iid];
                let is_ann_row = lhs.len() == 2
                    && lhs[0].1 == 1
                    && lhs[1].1 == 1
                    && rhs == 1
                    && state.lifted_ann_pairs.contains(&(lhs[0].0, lhs[1].0));
                if let Some(triv) = lp.add_ineq_from_orig(iid, !is_ann_row) {
                    if emit_z_farkas_contradiction(state, &triv, ctx.ledger) {
                        return PropResult::ZUnsat;
                    }
                }
            }
            state.lp = Some(lp);
        }

        let mut lp = state.lp.take().unwrap();
        let (feas, farkas_opt) = lp.solve_feasibility_with_lazy_cuts(4, 24, ctx.ledger);
        if !feas {
            if let Some(farkas) = farkas_opt {
                if emit_z_farkas_contradiction(state, &farkas, ctx.ledger) {
                    state.lp = Some(lp);
                    return PropResult::ZUnsat;
                }
            }
        }

        let Some(mut x_lp) = lp.last_x_orig.clone() else {
            state.lp = Some(lp);
            break;
        };

        // Check rounded SAT witness from LP solution
        let rounded: Vec<u8> = x_lp.iter().map(|&v| u8::from(v >= 0.5)).collect();
        if verify_sat(ctx.inst, &rounded).is_sat {
            state.lp = Some(lp);
            return PropResult::SatWitness(rounded, "LAYER3_LP_ROUNDED_SAT");
        }

        match separate_k4_cliques(ctx, state, &mut lp, &x_lp) {
            Err(Some(triv)) => {
                if emit_z_farkas_contradiction(state, &triv, ctx.ledger) {
                    state.lp = Some(lp);
                    return PropResult::ZUnsat;
                }
            }
            Err(None) => {}
            Ok(true) => {
                let (feas2, farkas2) = lp.solve_feasibility_with_lazy_cuts(4, 24, ctx.ledger);
                if !feas2 {
                    if let Some(farkas) = farkas2 {
                        if emit_z_farkas_contradiction(state, &farkas, ctx.ledger) {
                            state.lp = Some(lp);
                            return PropResult::ZUnsat;
                        }
                    }
                }
                if let Some(ref x2) = lp.last_x_orig {
                    x_lp = x2.clone();
                }
            }
            Ok(false) => {}
        }

        // Z -> F2 Farkas-certified feedback
        let mut made_z_to_f2_progress = false;

        // (a) 1-var probes on unfixed vars near 0 or 1
        if depth >= 1
            || !state.active_sp_hyperplanes.is_empty()
            || state.lifted_const_vars.iter().any(|&b| b)
        {
            let mut cand_one_vars: Vec<usize> = (0..n)
                .filter(|&v| {
                    state.alg.fixed[v].is_none() && (x_lp[v] < 0.05 || x_lp[v] > 0.95)
                })
                .collect();
            cand_one_vars.sort_by(|&a, &b| {
                ctx.inc.degrees[b]
                    .cmp(&ctx.inc.degrees[a])
                    .then_with(|| {
                        let da = x_lp[a].min(1.0 - x_lp[a]);
                        let db = x_lp[b].min(1.0 - x_lp[b]);
                        da.partial_cmp(&db).unwrap_or(Ordering::Equal)
                    })
                    .then_with(|| a.cmp(&b))
            });
            let max_one_probes = if n <= 260 { 4 } else { 2 };
            for v in cand_one_vars.into_iter().take(max_one_probes) {
                if Instant::now() >= ctx.deadline {
                    ctx.timed_out = true;
                    break;
                }
                let mut obj = BTreeMap::new();
                obj.insert(v, 1i64);
                if x_lp[v] < 0.05 {
                    let (st_u, _val_u, cert_u) = lp.certify_linear_upper(&obj, Some(0), 350, ctx.ledger);
                    if st_u == LpStatus::Infeasible {
                        if let Some(farkas) = cert_u {
                            if emit_z_farkas_contradiction(state, &farkas, ctx.ledger) {
                                state.lp = Some(lp);
                                return PropResult::ZUnsat;
                            }
                        }
                    } else if st_u == LpStatus::Bounded {
                        if let Some(farkas) = cert_u {
                            if let Some(ok) = emit_z_to_f2_const(state, &farkas, v, 0, ctx.ledger) {
                                ctx.farkas_lifts += 1;
                                made_z_to_f2_progress = true;
                                if !ok {
                                    state.lp = Some(lp);
                                    return PropResult::F2Unsat;
                                }
                            }
                        }
                    }
                } else {
                    let (st_l, _val_l, cert_l) = lp.certify_linear_lower(&obj, Some(1), 350, ctx.ledger);
                    if st_l == LpStatus::Infeasible {
                        if let Some(farkas) = cert_l {
                            if emit_z_farkas_contradiction(state, &farkas, ctx.ledger) {
                                state.lp = Some(lp);
                                return PropResult::ZUnsat;
                            }
                        }
                    } else if st_l == LpStatus::Bounded {
                        if let Some(farkas) = cert_l {
                            if let Some(ok) = emit_z_to_f2_const(state, &farkas, v, 1, ctx.ledger) {
                                ctx.farkas_lifts += 1;
                                made_z_to_f2_progress = true;
                                if !ok {
                                    state.lp = Some(lp);
                                    return PropResult::F2Unsat;
                                }
                            }
                        }
                    }
                }
            }
        }

        // (b) Narrow-slab parity lifts on >=3-var active SP hyperplanes & 6-cycles
        let mut slab_targets: Vec<BTreeMap<usize, i64>> = Vec::new();
        for (sp_d, _) in state.active_sp_hyperplanes.iter().rev() {
            if sp_d.len() >= 3 {
                slab_targets.push(sp_d.clone());
                break;
            }
        }
        if (1..=2).contains(&depth)
            && !ctx.six_cycles.is_empty()
            && state.lifted_const_vars.iter().filter(|&&b| b).count() >= 2
            && slab_targets.is_empty()
        {
            let mut scored_cyc: Vec<(f64, &Vec<usize>)> = Vec::new();
            for cyc in ctx.six_cycles.iter().take(12) {
                let unfixed_c = cyc.iter().filter(|&&v| state.alg.fixed[v].is_none()).count();
                if unfixed_c >= 3 {
                    let s_val: f64 = cyc.iter().map(|&v| x_lp[v]).sum();
                    scored_cyc.push(((s_val - s_val.round()).abs(), cyc));
                }
            }
            scored_cyc.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(Ordering::Equal));
            if let Some((_, cyc)) = scored_cyc.first() {
                let mut d = BTreeMap::new();
                for &v in *cyc {
                    d.insert(v, 1);
                }
                slab_targets.push(d);
            }
        }

        for a_dict in slab_targets {
            if Instant::now() >= ctx.deadline {
                ctx.timed_out = true;
                break;
            }
            if a_dict.len() < 2 {
                continue;
            }
            let (st_u, max_v, cert_u) = lp.certify_linear_upper(&a_dict, None, 350, ctx.ledger);
            if st_u == LpStatus::Infeasible {
                if let Some(ref farkas) = cert_u {
                    if emit_z_farkas_contradiction(state, farkas, ctx.ledger) {
                        state.lp = Some(lp);
                        return PropResult::ZUnsat;
                    }
                }
            }
            if st_u != LpStatus::Bounded {
                continue;
            }
            let Some(farkas_up) = cert_u else { continue };
            let u_int = (max_v + 1e-6).floor() as i64;

            let (st_l, min_v, cert_l) = lp.certify_linear_lower(&a_dict, None, 350, ctx.ledger);
            if st_l == LpStatus::Infeasible {
                if let Some(ref farkas) = cert_l {
                    if emit_z_farkas_contradiction(state, farkas, ctx.ledger) {
                        state.lp = Some(lp);
                        return PropResult::ZUnsat;
                    }
                }
            }
            if st_l != LpStatus::Bounded {
                continue;
            }
            let Some(farkas_lo) = cert_l else { continue };
            let l_int = (min_v - 1e-6).ceil() as i64;

            if l_int > u_int {
                continue;
            }
            let odd_vars: Vec<usize> = a_dict
                .iter()
                .filter_map(|(&v, &c)| if c.rem_euclid(2) == 1 { Some(v) } else { None })
                .collect();
            if l_int == u_int {
                let k_parity = if l_int.rem_euclid(2) == 1 { 1u8 } else { 0u8 };
                let known_p = rref_knows_parity(&state.alg, &odd_vars);
                if known_p != Some(k_parity) {
                    let coeffs_vec: Vec<(usize, i64)> =
                        a_dict.iter().map(|(&v, &c)| (v, c)).collect();
                    if let Some(ok) = emit_z_to_f2_equality(
                        state,
                        &farkas_up,
                        &farkas_lo,
                        &coeffs_vec,
                        l_int,
                        ctx.ledger,
                    ) {
                        ctx.farkas_lifts += 1;
                        made_z_to_f2_progress = true;
                        if !ok {
                            state.lp = Some(lp);
                            return PropResult::F2Unsat;
                        }
                    }
                }
            } else if u_int - l_int == 1 && rref_knows_parity(&state.alg, &odd_vars).is_some() {
                state.active_sp_hyperplanes.push((a_dict, l_int));
            }
        }

        // (c) 2-var Z-implied annihilators on top unfixed 2-hop pairs
        if (1..=3).contains(&depth)
            && !made_z_to_f2_progress
            && (n <= 260 || state.lifted_const_vars.iter().filter(|&&b| b).count() >= 2)
        {
            let max_2p = if n <= 260 { 3 } else { 2 };
            let probe_pairs = candidate_two_hop_pairs(ctx, &state.alg, &x_lp, max_2p);
            for (u, v) in probe_pairs {
                if Instant::now() >= ctx.deadline {
                    ctx.timed_out = true;
                    break;
                }
                if state.alg.has_ann(u, v) {
                    continue;
                }
                if x_lp[u] + x_lp[v] < 1.05 {
                    let mut obj = BTreeMap::new();
                    obj.insert(u, 1i64);
                    obj.insert(v, 1i64);
                    let (st_s, _max_s, cert_s) =
                        lp.certify_linear_upper(&obj, Some(1), 350, ctx.ledger);
                    if st_s == LpStatus::Infeasible {
                        if let Some(farkas) = cert_s {
                            if emit_z_farkas_contradiction(state, &farkas, ctx.ledger) {
                                state.lp = Some(lp);
                                return PropResult::ZUnsat;
                            }
                        }
                    } else if st_s == LpStatus::Bounded {
                        if let Some(farkas) = cert_s {
                            if emit_z_to_f2_ann(state, &farkas, u, v) {
                                ctx.farkas_lifts += 1;
                                made_z_to_f2_progress = true;
                            }
                        }
                    }
                }
            }
        }

        state.lp = Some(lp);
        if !made_z_to_f2_progress {
            break;
        }
    }

    PropResult::Open
}

fn apply_direct_branch_hook(
    ctx: &mut SearchCtx<'_>,
    child: &mut Layer3NodeState,
    sp_a: &[(usize, i64)],
    le_rhs: i64,
    is_le: bool,
    branch_iid: usize,
) -> bool {
    let branch_rid = child.ineq_to_int_row[branch_iid];
    let mut y_full = BTreeMap::new();
    y_full.insert(branch_rid, 1i128);
    // Notice `build_compensated_parents` reads `y_full` keyed by `ineq_rows` index `iid`, NOT `rid`!
    let mut y_by_iid = BTreeMap::new();
    y_by_iid.insert(branch_iid, 1i128);
    let farkas = IntegerFarkas {
        u_full: BTreeMap::new(),
        y_full: y_by_iid,
        d: 1,
    };

    if sp_a.len() == 1 {
        let (v, c) = sp_a[0];
        if c == 1 && le_rhs == 0 {
            let val = if is_le { 0u8 } else { 1u8 };
            if let Some(ok) = emit_z_to_f2_const(child, &farkas, v, val, ctx.ledger) {
                ctx.farkas_lifts += 1;
                return ok;
            }
        }
    } else if sp_a.len() == 2 {
        let (u, cu) = sp_a[0];
        let (v, cv) = sp_a[1];
        if cu == 1 && cv == 1 && le_rhs == 1 {
            if is_le {
                if emit_z_to_f2_ann(child, &farkas, u, v) {
                    ctx.farkas_lifts += 1;
                }
            } else {
                if let Some(ok1) = emit_z_to_f2_const(child, &farkas, u, 1, ctx.ledger) {
                    ctx.farkas_lifts += 1;
                    if !ok1 {
                        return false;
                    }
                }
                if let Some(ok2) = emit_z_to_f2_const(child, &farkas, v, 1, ctx.ledger) {
                    ctx.farkas_lifts += 1;
                    if !ok2 {
                        return false;
                    }
                }
            }
        } else if cu == 1 && cv == -1 && le_rhs == 0 && !is_le {
            if let Some(ok1) = emit_z_to_f2_const(child, &farkas, u, 1, ctx.ledger) {
                ctx.farkas_lifts += 1;
                if !ok1 {
                    return false;
                }
            }
            if let Some(ok2) = emit_z_to_f2_const(child, &farkas, v, 0, ctx.ledger) {
                ctx.farkas_lifts += 1;
                if !ok2 {
                    return false;
                }
            }
        }
    } else if !is_le && sp_a.iter().all(|&(_, c)| c == 1) && le_rhs + 1 == (sp_a.len() as i64) {
        for &(v, _) in sp_a {
            if let Some(ok) = emit_z_to_f2_const(child, &farkas, v, 1, ctx.ledger) {
                ctx.farkas_lifts += 1;
                if !ok {
                    return false;
                }
            }
        }
    }
    let _ = y_full;
    true
}

fn probe_branch_progress(
    ctx: &mut SearchCtx<'_>,
    alg: &AlgebraicState,
    sp_a: &[(usize, i64)],
    le_rhs: i64,
    is_le: bool,
    base_fixed: i64,
    base_pivs: i64,
) -> (i64, bool) {
    let mut p_alg = alg.clone();
    p_alg.record_proof = false;
    p_alg.proof_steps.clear();
    if sp_a.len() == 1 {
        let (v, c) = sp_a[0];
        if c == 1 && le_rhs == 0 {
            if !p_alg.add_const(v, if is_le { 0 } else { 1 }, 0, ctx.ledger) {
                return (1000, true);
            }
        }
    } else if sp_a.len() == 2 {
        let (u, cu) = sp_a[0];
        let (v, cv) = sp_a[1];
        if cu == 1 && cv == 1 && le_rhs == 1 {
            if is_le {
                p_alg.set_ann_raw(u, v);
            } else if !(p_alg.add_const(u, 1, 0, ctx.ledger)
                && p_alg.add_const(v, 1, 0, ctx.ledger))
            {
                return (1000, true);
            }
        } else if cu == 1 && cv == -1 && le_rhs == 0 && !is_le {
            if !(p_alg.add_const(u, 1, 0, ctx.ledger) && p_alg.add_const(v, 0, 0, ctx.ledger)) {
                return (1000, true);
            }
        }
    } else if !is_le && sp_a.iter().all(|&(_, c)| c == 1) && le_rhs + 1 == (sp_a.len() as i64) {
        for &(v, _) in sp_a {
            if !p_alg.add_const(v, 1, 0, ctx.ledger) {
                return (1000, true);
            }
        }
    }

    let ok = p_alg.close(
        ctx.inst,
        ctx.inc,
        ctx.ledger,
        4 * (ctx.inst.m_clauses() as u64 + 1),
    );
    if !ok {
        return (1000, true);
    }
    let dfix = p_alg.fixed.iter().filter(|x| x.is_some()).count() as i64 - base_fixed;
    let dpiv = p_alg.pivot_cols.len() as i64 - base_pivs;
    (dfix * 4 + dpiv.max(0), false)
}

fn select_sp_split(
    ctx: &mut SearchCtx<'_>,
    state: &Layer3NodeState,
    depth: usize,
) -> Option<(Vec<(usize, i64)>, i64)> {
    let n = ctx.inst.n_vars;
    let alg = &state.alg;
    let x_lp: Vec<f64> = state
        .lp
        .as_ref()
        .and_then(|lp| lp.last_x_orig.clone())
        .unwrap_or_else(|| vec![1.0 / 3.0; n]);

    let mut active_deg = vec![0usize; n];
    for &[a, b, c] in &ctx.inst.clauses {
        let fa = alg.fixed[a];
        let fb = alg.fixed[b];
        let fc = alg.fixed[c];
        if fa == Some(1) || fb == Some(1) || fc == Some(1) {
            continue;
        }
        if fa.is_none() {
            active_deg[a] += 1;
        }
        if fb.is_none() {
            active_deg[b] += 1;
        }
        if fc.is_none() {
            active_deg[c] += 1;
        }
    }

    let mut unfixed: Vec<usize> = (0..n).filter(|&v| alg.fixed[v].is_none()).collect();
    if unfixed.is_empty() {
        return None;
    }
    unfixed.sort_by(|&a, &b| {
        active_deg[b]
            .cmp(&active_deg[a])
            .then_with(|| ctx.inc.degrees[b].cmp(&ctx.inc.degrees[a]))
            .then_with(|| {
                (x_lp[a] - 0.5)
                    .abs()
                    .partial_cmp(&(x_lp[b] - 0.5).abs())
                    .unwrap_or(Ordering::Equal)
            })
            .then_with(|| a.cmp(&b))
    });

    let mut candidates: Vec<(&'static str, Vec<(usize, i64)>, i64)> = Vec::new();
    let used_sigs = &state.active_sp_sigs;

    let mut add_cand = |kind: &'static str, sp_a: Vec<(usize, i64)>, sp_b: i64, require_lp_cut: bool| {
        let mut norm_map: BTreeMap<usize, i64> = BTreeMap::new();
        for (v, c) in sp_a {
            if c != 0 {
                *norm_map.entry(v).or_insert(0) += c;
            }
        }
        norm_map.retain(|_, c| *c != 0);
        if norm_map.is_empty() {
            return;
        }
        let norm_a: Vec<(usize, i64)> = norm_map.into_iter().collect();
        let sig = (norm_a.clone(), sp_b);
        if used_sigs.contains(&sig) {
            return;
        }
        if require_lp_cut {
            let val: f64 = norm_a.iter().map(|&(v, c)| (c as f64) * x_lp[v]).sum();
            if !(val > (sp_b as f64) + 0.05 && val < (sp_b as f64) + 0.95) {
                return;
            }
        }
        candidates.push((kind, norm_a, sp_b));
    };

    // 1. Key 2's best 1-var lookahead winner + top 1-var candidates
    if let Some((best_v, _)) = state.best_fle_1var {
        if alg.fixed[best_v].is_none() {
            add_cand("1var", vec![(best_v, 1)], 0, false);
        }
    }
    for &v in unfixed.iter().take(6) {
        add_cand("1var", vec![(v, 1)], 0, false);
    }

    // 2. Top 2-var annihilator & difference splits
    let mut pair_seen: HashSet<(usize, usize)> = HashSet::new();
    'outer_pairs: for &u in unfixed.iter().take(6) {
        for &(c_idx, _) in ctx.inc.clauses_of(u) {
            for &mid in &ctx.inst.clauses[c_idx] {
                if mid == u || alg.fixed[mid].is_some() {
                    continue;
                }
                for &(c2, _) in ctx.inc.clauses_of(mid) {
                    for &w in &ctx.inst.clauses[c2] {
                        if w == u || w == mid || alg.fixed[w].is_some() {
                            continue;
                        }
                        let key = if u < w { (u, w) } else { (w, u) };
                        if !pair_seen.insert(key) {
                            continue;
                        }
                        if !alg.has_ann(u, w) {
                            add_cand("2var_ann", vec![(key.0, 1), (key.1, 1)], 1, false);
                        }
                        add_cand("2var_diff", vec![(u, 1), (w, -1)], 0, true);
                        if pair_seen.len() >= 5 {
                            break 'outer_pairs;
                        }
                    }
                }
            }
        }
    }

    // 3. 6-cycle core split
    if depth <= 6 && !ctx.six_cycles.is_empty() {
        let mut best_cyc: Option<&Vec<usize>> = None;
        let mut best_cyc_score = -1isize;
        for cyc in ctx.six_cycles.iter().take(12) {
            let unf = cyc.iter().filter(|&&v| alg.fixed[v].is_none()).count();
            if unf >= 4 {
                let sc: isize = cyc.iter().map(|&v| active_deg[v] as isize).sum();
                if sc > best_cyc_score {
                    best_cyc_score = sc;
                    best_cyc = Some(cyc);
                }
            }
        }
        if let Some(cyc) = best_cyc {
            let s_val: f64 = cyc.iter().map(|&v| x_lp[v]).sum();
            let mut b_cyc = (s_val.floor() as i64).clamp(1, 2);
            if (s_val - s_val.round()).abs() < 0.08 && b_cyc == (s_val.round() as i64) {
                b_cyc = (b_cyc - 1).max(1);
            }
            let terms: Vec<(usize, i64)> = cyc.iter().map(|&v| (v, 1)).collect();
            add_cand("6cycle", terms, b_cyc, true);
        }
    }

    // 4. LP-basis MIR & Dual-phi coordinate descent splits
    if let Some(ref lp) = state.lp {
        for (a_terms, b_val, _) in lp.extract_lp_basis_hyperplanes(3) {
            add_cand("lp_mir", a_terms, b_val, true);
        }
    }
    if depth <= 4 {
        let (_tens, phi_cands) =
            ctx.cut_finder
                .run_dual_phi_cd(&x_lp, &alg.fixed, depth as u64 + 17, 2, 2);
        for (a_terms, b_val, _) in phi_cands.into_iter().take(2) {
            add_cand("dual_phi", a_terms, b_val, true);
        }
    }

    drop(add_cand);
    if candidates.is_empty() {
        for &v in &unfixed {
            let norm_a = vec![(v, 1)];
            if !used_sigs.contains(&(norm_a.clone(), 0)) {
                candidates.push(("1var", norm_a, 0));
                break;
            }
        }
    }
    if candidates.is_empty() {
        return None;
    }

    let base_fixed = alg.fixed.iter().filter(|x| x.is_some()).count() as i64;
    let base_pivs = alg.pivot_cols.len() as i64;

    let mut best_score = (-1i64, -1i64, -1i64);
    let mut best_split = (candidates[0].1.clone(), candidates[0].2);

    for (kind, sp_a, sp_b) in candidates.into_iter().take(12) {
        if Instant::now() >= ctx.deadline {
            ctx.timed_out = true;
            break;
        }
        let (score_l, unsat_l) =
            probe_branch_progress(ctx, alg, &sp_a, sp_b, true, base_fixed, base_pivs);
        let (score_r, unsat_r) =
            probe_branch_progress(ctx, alg, &sp_a, sp_b, false, base_fixed, base_pivs);

        if unsat_l && unsat_r {
            return Some((sp_a, sp_b));
        }
        if unsat_l || unsat_r {
            let surv = if unsat_l { score_r } else { score_l };
            let cand_score = (1_000_000 + surv, surv, 1);
            if cand_score > best_score {
                best_score = cand_score;
                best_split = (sp_a, sp_b);
            }
            continue;
        }
        let lo = score_l.min(score_r);
        let prod = (1 + score_l) * (1 + score_r);
        let kind_bonus = if matches!(kind, "2var_ann" | "6cycle" | "lp_mir" | "dual_phi") {
            1
        } else {
            0
        };
        let cand_score = (lo, prod, kind_bonus);
        if cand_score > best_score {
            best_score = cand_score;
            best_split = (sp_a, sp_b);
        }
    }

    Some(best_split)
}

fn clone_child_state(
    parent: &Layer3NodeState,
    sp_a: &[(usize, i64)],
    le_rhs: i64,
    is_le: bool,
) -> (Layer3NodeState, usize) {
    let mut child_alg = parent.alg.clone();
    child_alg.proof_steps.clear();
    let branch_rid = parent.next_int_row_id;
    let ineq = if is_le {
        (sp_a.to_vec(), le_rhs)
    } else {
        (
            sp_a.iter().map(|&(v, c)| (v, -c)).collect(),
            -(le_rhs + 1),
        )
    };

    let mut new_sp_list = parent.active_sp_hyperplanes.clone();
    if (1..=24).contains(&sp_a.len()) {
        let mut sp_dict = BTreeMap::new();
        for &(v, c) in sp_a {
            if c != 0 {
                sp_dict.insert(v, c);
            }
        }
        new_sp_list.push((sp_dict, if is_le { le_rhs } else { le_rhs + 1 }));
        if new_sp_list.len() > 8 {
            let drain = new_sp_list.len() - 8;
            new_sp_list.drain(0..drain);
        }
    }

    let mut new_sigs = parent.active_sp_sigs.clone();
    new_sigs.insert((sp_a.to_vec(), le_rhs));

    let mut new_ineq_rows = parent.ineq_rows.clone();
    let branch_iid = new_ineq_rows.len();
    new_ineq_rows.push(ineq);
    let mut new_ineq_to_int = parent.ineq_to_int_row.clone();
    new_ineq_to_int.push(branch_rid);

    let child = Layer3NodeState {
        alg: child_alg,
        next_int_row_id: branch_rid + 1,
        eq_rows: parent.eq_rows.clone(),
        eq_to_int_rows: parent.eq_to_int_rows.clone(),
        ineq_rows: new_ineq_rows,
        ineq_to_int_row: new_ineq_to_int,
        box_lo_id: parent.box_lo_id.clone(),
        box_hi_id: parent.box_hi_id.clone(),
        lifted_const_vars: parent.lifted_const_vars.clone(),
        lifted_equiv_pairs: parent.lifted_equiv_pairs.clone(),
        lifted_ann_pairs: parent.lifted_ann_pairs.clone(),
        active_sp_hyperplanes: new_sp_list,
        active_sp_sigs: new_sigs,
        lp: None,
        best_fle_1var: None,
    };
    (child, branch_iid)
}

fn dfs(
    ctx: &mut SearchCtx<'_>,
    mut state: Layer3NodeState,
    depth: usize,
) -> Option<ProofTree> {
    if Instant::now() >= ctx.deadline {
        ctx.timed_out = true;
        return None;
    }
    ctx.sp_nodes += 1;
    ctx.max_depth = ctx.max_depth.max(depth);

    let (split_a, split_b) = match propagate_node(ctx, &mut state, depth) {
        PropResult::F2Unsat => {
            ctx.f2_fle_leaves += 1;
            return Some(ProofTree::Leaf(state.alg.proof_steps));
        }
        PropResult::ZUnsat => {
            ctx.z_farkas_leaves += 1;
            return Some(ProofTree::Leaf(state.alg.proof_steps));
        }
        PropResult::SatWitness(w, reason) => {
            ctx.sat_witness = Some((w, reason));
            return None;
        }
        PropResult::ForcedSplit {
            coeffs,
            le_rhs,
            ge_rhs,
        } => {
            assert_eq!(ge_rhs, le_rhs + 1);
            (coeffs, le_rhs)
        }
        PropResult::Open => {
            if Instant::now() >= ctx.deadline {
                ctx.timed_out = true;
                return None;
            }
            select_sp_split(ctx, &state, depth)?
        }
    };

    ctx.sp_branches += 1;
    let prefix = std::mem::take(&mut state.alg.proof_steps);

    let (mut le_state, le_iid) = clone_child_state(&state, &split_a, split_b, true);
    let le_tree = if !apply_direct_branch_hook(ctx, &mut le_state, &split_a, split_b, true, le_iid)
    {
        ctx.sp_nodes += 1;
        ctx.max_depth = ctx.max_depth.max(depth + 1);
        ctx.f2_fle_leaves += 1;
        ProofTree::Leaf(le_state.alg.proof_steps)
    } else {
        dfs(ctx, le_state, depth + 1)?
    };

    let (mut ge_state, ge_iid) = clone_child_state(&state, &split_a, split_b, false);
    let ge_tree = if !apply_direct_branch_hook(ctx, &mut ge_state, &split_a, split_b, false, ge_iid)
    {
        ctx.sp_nodes += 1;
        ctx.max_depth = ctx.max_depth.max(depth + 1);
        ctx.f2_fle_leaves += 1;
        ProofTree::Leaf(ge_state.alg.proof_steps)
    } else {
        dfs(ctx, ge_state, depth + 1)?
    };

    Some(ProofTree::Split {
        prefix,
        coeffs: split_a,
        le_rhs: split_b,
        ge_rhs: split_b + 1,
        le_branch: Box::new(le_tree),
        ge_branch: Box::new(ge_tree),
    })
}

impl Layer30Solver {
    pub fn solve(&self, inst: &Instance) -> Layer30SolveResult {
        let l28 = GadgetSPCascade::layer28();
        match l28.run_layer28_prefix(inst) {
            Layer28PrefixResult::Resolved(res) => {
                if res.outcome == SolveOutcome::VerifiedUnsat {
                    let cert_steps = res
                        .unsat_cert
                        .as_ref()
                        .map(|c| c.steps.clone())
                        .unwrap_or_default();
                    let raw_tree = ProofTree::Leaf(cert_steps);
                    if let Ok((pruned_tree, raw_cnt, pruned_cnt)) =
                        prune_proof_tree(inst, &raw_tree)
                    {
                        let metrics = compute_proof_tree_metrics(&pruned_tree);
                        let max_int_bits = res.ledger.max_int_bits.max(metrics.max_int_bits);
                        return Layer30SolveResult {
                            base: res,
                            proof_tree: Some(raw_tree),
                            pruned_proof_tree: Some(pruned_tree),
                            raw_step_count: raw_cnt,
                            pruned_step_count: pruned_cnt,
                            sp_nodes: 1,
                            sp_branches: 0,
                            max_depth: 0,
                            farkas_lifts: metrics.farkas_lift_count,
                            fle_inline_prunes: 0,
                            f2_fle_leaves: metrics.f2_fle_leaves,
                            z_farkas_leaves: metrics.z_farkas_leaves,
                            max_int_bits,
                            max_farkas_int_bits: metrics.max_farkas_int_bits,
                        };
                    }
                }
                let max_int_bits = res.ledger.max_int_bits;
                Layer30SolveResult {
                    base: res,
                    proof_tree: None,
                    pruned_proof_tree: None,
                    raw_step_count: 0,
                    pruned_step_count: 0,
                    sp_nodes: 0,
                    sp_branches: 0,
                    max_depth: 0,
                    farkas_lifts: 0,
                    fle_inline_prunes: 0,
                    f2_fle_leaves: 0,
                    z_farkas_leaves: 0,
                    max_int_bits,
                    max_farkas_int_bits: 0,
                }
            }
            Layer28PrefixResult::Unresolved {
                root_alg,
                inc,
                mut ledger,
                outer_rounds,
                restarts_used,
                t0,
            } => {
                let n = inst.n_vars;
                let m = inst.m_clauses();
                let s_poly_budget = 16 * ((m as u64 + 1) * (n as u64 + 1));
                let init_int_rows = count_int_row_steps(&root_alg.proof_steps);

                let mut root_state = Layer3NodeState {
                    alg: root_alg,
                    next_int_row_id: init_int_rows,
                    eq_rows: Vec::with_capacity(m),
                    eq_to_int_rows: Vec::with_capacity(m),
                    ineq_rows: Vec::new(),
                    ineq_to_int_row: Vec::new(),
                    box_lo_id: vec![None; n],
                    box_hi_id: vec![None; n],
                    lifted_const_vars: vec![false; n],
                    lifted_equiv_pairs: HashSet::new(),
                    lifted_ann_pairs: HashSet::new(),
                    active_sp_hyperplanes: Vec::new(),
                    active_sp_sigs: HashSet::new(),
                    lp: None,
                    best_fle_1var: None,
                };

                // Lift all m raw clauses into Z equalities
                for (c_idx, &[a, b, c]) in inst.clauses.iter().enumerate() {
                    let up_rid = push_int_step(
                        &mut root_state,
                        ProofStep::IntegerClauseLift {
                            c_idx,
                            is_upper: true,
                        },
                    );
                    let lo_rid = push_int_step(
                        &mut root_state,
                        ProofStep::IntegerClauseLift {
                            c_idx,
                            is_upper: false,
                        },
                    );
                    root_state
                        .eq_rows
                        .push((canonical_clause_terms(a, b, c), 1));
                    root_state.eq_to_int_rows.push((up_rid, lo_rid));
                }

                // Ensure root_alg is still recording
                root_state.alg.record_proof = true;
                let six_cycles = find_six_cycles(inst, &inc, 24);
                let cut_finder = DualPhiCutFinder::new(inst, &inc);
                let deadline = t0 + Duration::from_secs_f64(self.timeout_sec.max(0.01));

                let mut ctx = SearchCtx {
                    inst,
                    inc: &inc,
                    six_cycles,
                    cut_finder,
                    ledger: &mut ledger,
                    deadline,
                    timed_out: false,
                    lookahead_k: self.lookahead_k,
                    s_poly_budget,
                    sp_nodes: 0,
                    sp_branches: 0,
                    max_depth: 0,
                    farkas_lifts: 0,
                    fle_inline_prunes: 0,
                    f2_fle_leaves: 0,
                    z_farkas_leaves: 0,
                    sat_witness: None,
                };

                let tree_opt = dfs(&mut ctx, root_state, 0);
                let timed_out = ctx.timed_out;
                let sp_nodes = ctx.sp_nodes;
                let sp_branches = ctx.sp_branches;
                let max_depth = ctx.max_depth;
                let farkas_lifts = ctx.farkas_lifts;
                let fle_inline_prunes = ctx.fle_inline_prunes;
                let f2_fle_leaves = ctx.f2_fle_leaves;
                let z_farkas_leaves = ctx.z_farkas_leaves;
                let sat_witness = ctx.sat_witness.take();
                drop(ctx);

                if let Some((sat_assign, sat_reason)) = sat_witness {
                    if verify_sat(inst, &sat_assign).is_sat {
                        let max_int_bits = ledger.max_int_bits;
                        return Layer30SolveResult {
                            base: SolveResult {
                                outcome: SolveOutcome::VerifiedSat,
                                assignment: Some(sat_assign),
                                unsat_cert: None,
                                unsat_cert_steps: 0,
                                outer_rounds,
                                restarts_used,
                                runtime_sec: t0.elapsed().as_secs_f64(),
                                ledger,
                                termination_reason: sat_reason.to_string(),
                            },
                            proof_tree: None,
                            pruned_proof_tree: None,
                            raw_step_count: 0,
                            pruned_step_count: 0,
                            sp_nodes,
                            sp_branches,
                            max_depth,
                            farkas_lifts,
                            fle_inline_prunes,
                            f2_fle_leaves,
                            z_farkas_leaves,
                            max_int_bits,
                            max_farkas_int_bits: 0,
                        };
                    }
                }

                if let Some(raw_tree) = tree_opt {
                    match verify_proof_tree(inst, &raw_tree)
                        .and_then(|()| prune_proof_tree(inst, &raw_tree))
                    {
                        Ok((pruned_tree, raw_cnt, pruned_cnt)) => {
                            let metrics = compute_proof_tree_metrics(&pruned_tree);
                            let unsat_cert = match &raw_tree {
                                ProofTree::Leaf(steps) => Some(crate::verifier::UnsatCertificate {
                                    steps: steps.clone(),
                                }),
                                _ => None,
                            };
                            let max_int_bits = ledger.max_int_bits.max(metrics.max_int_bits);
                            return Layer30SolveResult {
                                base: SolveResult {
                                    outcome: SolveOutcome::VerifiedUnsat,
                                    assignment: None,
                                    unsat_cert,
                                    unsat_cert_steps: pruned_cnt,
                                    outer_rounds,
                                    restarts_used,
                                    runtime_sec: t0.elapsed().as_secs_f64(),
                                    ledger,
                                    termination_reason:
                                        "LAYER3_BIDIRECTIONAL_SP_UNSAT_VERIFIED".to_string(),
                                },
                                proof_tree: Some(raw_tree),
                                pruned_proof_tree: Some(pruned_tree),
                                raw_step_count: raw_cnt,
                                pruned_step_count: pruned_cnt,
                                sp_nodes,
                                sp_branches,
                                max_depth,
                                farkas_lifts,
                                fle_inline_prunes,
                                f2_fle_leaves,
                                z_farkas_leaves,
                                max_int_bits,
                                max_farkas_int_bits: metrics.max_farkas_int_bits,
                            };
                        }
                        Err(e) => {
                            let max_int_bits = ledger.max_int_bits;
                            return Layer30SolveResult {
                                base: SolveResult {
                                    outcome: SolveOutcome::Unresolved,
                                    assignment: None,
                                    unsat_cert: None,
                                    unsat_cert_steps: 0,
                                    outer_rounds,
                                    restarts_used,
                                    runtime_sec: t0.elapsed().as_secs_f64(),
                                    ledger,
                                    termination_reason: format!(
                                        "LAYER3_PROOFTREE_VERIFY_FAILED: {e}"
                                    ),
                                },
                                proof_tree: None,
                                pruned_proof_tree: None,
                                raw_step_count: 0,
                                pruned_step_count: 0,
                                sp_nodes,
                                sp_branches,
                                max_depth,
                                farkas_lifts,
                                fle_inline_prunes,
                                f2_fle_leaves,
                                z_farkas_leaves,
                                max_int_bits,
                                max_farkas_int_bits: 0,
                            };
                        }
                    }
                }

                let reason = if timed_out {
                    "LAYER3_TIMEOUT"
                } else {
                    "LAYER3_UNRESOLVED"
                };
                let max_int_bits = ledger.max_int_bits;
                Layer30SolveResult {
                    base: SolveResult {
                        outcome: SolveOutcome::Unresolved,
                        assignment: None,
                        unsat_cert: None,
                        unsat_cert_steps: 0,
                        outer_rounds,
                        restarts_used,
                        runtime_sec: t0.elapsed().as_secs_f64(),
                        ledger,
                        termination_reason: reason.to_string(),
                    },
                    proof_tree: None,
                    pruned_proof_tree: None,
                    raw_step_count: 0,
                    pruned_step_count: 0,
                    sp_nodes,
                    sp_branches,
                    max_depth,
                    farkas_lifts,
                    fle_inline_prunes,
                    f2_fle_leaves,
                    z_farkas_leaves,
                    max_int_bits,
                    max_farkas_int_bits: 0,
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instance::load_opb_instance;
    use std::path::Path;

    #[test]
    fn test_layer30_breaks_f7_n120_and_verifies_pruned_prooftree() {
        let p = Path::new("../benchmarks/f7/opb/F7_rand_g6_n120_m94_s121001.opb");
        let inst = load_opb_instance(p).expect("load F7 n120 opb");
        let solver = Layer30Solver::default();
        let res = solver.solve(&inst);
        assert_eq!(
            res.base.outcome,
            SolveOutcome::VerifiedUnsat,
            "reason={}",
            res.base.termination_reason
        );
        let raw = res.proof_tree.as_ref().expect("missing raw proof_tree");
        let pruned = res
            .pruned_proof_tree
            .as_ref()
            .expect("missing pruned proof_tree");
        assert_eq!(verify_proof_tree(&inst, raw), Ok(()));
        assert_eq!(verify_proof_tree(&inst, pruned), Ok(()));
        assert!(res.pruned_step_count <= res.raw_step_count);
        assert!(res.max_int_bits <= 4, "max_int_bits={}", res.max_int_bits);
    }

    #[test]
    fn test_layer30_solves_sat_with_verified_witness() {
        let sat_inst = crate::generators::gen_f2_planted_hard(150, 20261124);
        assert_eq!(sat_inst.ground_truth, "SAT");
        let solver = Layer30Solver::default();
        let res = solver.solve(&sat_inst);
        assert_eq!(res.base.outcome, SolveOutcome::VerifiedSat);
        let assign = res.base.assignment.as_ref().expect("missing assignment");
        assert!(verify_sat(&sat_inst, assign).is_sat);

        // Also check small SAT instance
        let small_sat = Instance {
            id: "small_sat".to_string(),
            family: "test".to_string(),
            n_vars: 6,
            clauses: vec![[0, 1, 2], [3, 4, 5], [0, 3, 5]],
            ground_truth: "SAT".to_string(),
        };
        let res2 = solver.solve(&small_sat);
        assert_eq!(res2.base.outcome, SolveOutcome::VerifiedSat);
        assert!(verify_sat(&small_sat, res2.base.assignment.as_ref().unwrap()).is_sat);
    }
}
