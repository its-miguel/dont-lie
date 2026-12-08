//! CLI runner comparing Layer 2 (`HybridGroebnerCascade`) vs Layer 2.5 (`GadgetSPCascade`)
//! vs Layer 2.75 (`GadgetSPCascade` + Bounded Z-Cutting-Planes) across the 140-instance
//! Python parity suite and the 72-instance high-scale suite (n = 150, 300, 600).

use std::collections::BTreeMap;
use std::fs::File;
use std::io::Write;
use std::path::Path;

use monotone_1in3_layer2::diagnostic::profile_frontier_instance;
use monotone_1in3_layer2::generators::{
    gen_f1_random_crit, gen_f3_tseitin_expander, gen_f4_3sat_high_girth, gen_f5_pigeonhole,
    gen_f6_hybrid_f2_z_trap, generate_f6_suite, generate_layer2_suite,
};
use monotone_1in3_layer2::instance::{load_instance_from_path, load_parity_suite, Instance};
use monotone_1in3_layer2::solver::{HybridGroebnerCascade, SolveOutcome, SolveResult};
use monotone_1in3_layer2::solver_v25::GadgetSPCascade;
use monotone_1in3_layer2::solver_v30::{Layer30SolveResult, Layer30Solver};
use monotone_1in3_layer2::verifier::{
    export_lean_certificate, proof_tree_to_json, verify_proof_tree, verify_sat,
};

struct Row {
    solver_name: String,
    suite: String,
    target_n: usize,
    inst: Instance,
    res: SolveResult,
    false_sat: bool,
    false_unsat: bool,
}

#[derive(Default)]
struct Bucket {
    total: usize,
    vsat: usize,
    vunsat: usize,
    unres: usize,
    ovf: usize,
    fsat: usize,
    funsat: usize,
    sum_n: f64,
    sum_ops: f64,
    sum_time: f64,
    max_int_bits: u32,
    max_float_exp: i32,
    max_mem: usize,
}

fn outcome_str(o: SolveOutcome) -> &'static str {
    match o {
        SolveOutcome::VerifiedSat => "VERIFIED_SAT",
        SolveOutcome::VerifiedUnsat => "VERIFIED_UNSAT",
        SolveOutcome::Unresolved => "UNRESOLVED",
        SolveOutcome::Overflow => "OVERFLOW",
    }
}

fn aggregate(rows: &[Row]) -> BTreeMap<(String, usize), Bucket> {
    let mut buckets: BTreeMap<(String, usize), Bucket> = BTreeMap::new();
    for r in rows {
        let b = buckets
            .entry((r.inst.family.clone(), r.target_n))
            .or_default();
        b.total += 1;
        match r.res.outcome {
            SolveOutcome::VerifiedSat => b.vsat += 1,
            SolveOutcome::VerifiedUnsat => b.vunsat += 1,
            SolveOutcome::Unresolved => b.unres += 1,
            SolveOutcome::Overflow => b.ovf += 1,
        }
        if r.false_sat {
            b.fsat += 1;
        }
        if r.false_unsat {
            b.funsat += 1;
        }
        b.sum_n += r.inst.n_vars as f64;
        b.sum_ops += r.res.ledger.total_ops() as f64;
        b.sum_time += r.res.runtime_sec;
        b.max_int_bits = b.max_int_bits.max(r.res.ledger.max_int_bits);
        if b.total == 1 {
            b.max_float_exp = r.res.ledger.effective_max_float_exp();
        } else {
            b.max_float_exp = b.max_float_exp.max(r.res.ledger.effective_max_float_exp());
        }
        b.max_mem = b.max_mem.max(r.res.ledger.peak_memory_bytes);
    }
    buckets
}

fn run_parity_suite<F>(name: &str, cases: &[Instance], solve_fn: F) -> (usize, usize, usize, usize, usize, usize, f64)
where
    F: Fn(&Instance) -> SolveResult,
{
    let (mut sat, mut unsat, mut unres, mut fsat, mut funsat, mut ovf) = (0, 0, 0, 0, 0, 0);
    let mut t_sum = 0.0;
    for inst in cases {
        let res = solve_fn(inst);
        match res.outcome {
            SolveOutcome::VerifiedSat => {
                sat += 1;
                if inst.ground_truth == "UNSAT" {
                    fsat += 1;
                }
            }
            SolveOutcome::VerifiedUnsat => {
                unsat += 1;
                if inst.ground_truth == "SAT" {
                    funsat += 1;
                }
            }
            SolveOutcome::Unresolved => unres += 1,
            SolveOutcome::Overflow => ovf += 1,
        }
        t_sum += res.runtime_sec;
    }
    println!(
        "[PARITY 140 | {name}] VERIFIED_SAT={sat}/101 VERIFIED_UNSAT={unsat}/39 UNRESOLVED={unres} FALSE_SAT={fsat} FALSE_UNSAT={funsat} OVERFLOW={ovf} TIME={t_sum:.4}s"
    );
    (sat, unsat, unres, fsat, funsat, ovf, t_sum)
}

fn arg_value(args: &[String], flag: &str) -> Option<String> {
    args.windows(2)
        .find(|w| w[0] == flag)
        .map(|w| w[1].clone())
}

fn resolve_repo_path(rel: &str) -> std::path::PathBuf {
    let p = Path::new(rel);
    if p.exists() {
        return p.to_path_buf();
    }
    let parent = Path::new("..").join(rel);
    if parent.exists() {
        return parent;
    }
    parent
}

fn write_f7_results_json(
    out_path: &Path,
    rows: &[(usize, Instance, Layer30SolveResult, bool)],
    timeout_sec: f64,
) -> std::io::Result<()> {
    if let Some(parent) = out_path.parent() {
        std::fs::create_dir_all(parent)?;
    }
    let mut f = File::create(out_path)?;
    writeln!(f, "{{")?;
    writeln!(f, "  \"solver_name\": \"Rust_Layer30_Key1_Key2_SP\",")?;
    writeln!(f, "  \"suite\": \"F7\",")?;
    writeln!(f, "  \"timeout_sec\": {:.1},", timeout_sec)?;
    writeln!(f, "  \"per_instance\": [")?;
    for (idx, (target_n, inst, r, tree_ok)) in rows.iter().enumerate() {
        let solved = matches!(
            r.base.outcome,
            SolveOutcome::VerifiedSat | SolveOutcome::VerifiedUnsat
        );
        let comma = if idx + 1 == rows.len() { "" } else { "," };
        writeln!(
            f,
            "    {{\"instance_id\": \"{}\", \"family\": \"{}\", \"target_n\": {}, \"n_vars\": {}, \"m_clauses\": {}, \"ground_truth\": \"{}\", \"outcome\": \"{}\", \"solved\": {}, \"soundness_verified\": {}, \"termination_reason\": \"{}\", \"runtime_sec\": {:.6}, \"sp_nodes\": {}, \"sp_branches\": {}, \"max_depth\": {}, \"farkas_lifts\": {}, \"fle_inline_prunes\": {}, \"f2_fle_leaves\": {}, \"z_farkas_leaves\": {}, \"max_int_bits\": {}, \"max_farkas_int_bits\": {}, \"raw_step_count\": {}, \"pruned_step_count\": {}, \"total_ops\": {}}}{}",
            inst.id,
            inst.family,
            target_n,
            inst.n_vars,
            inst.m_clauses(),
            inst.ground_truth,
            outcome_str(r.base.outcome),
            solved,
            tree_ok,
            r.base.termination_reason,
            r.base.runtime_sec,
            r.sp_nodes,
            r.sp_branches,
            r.max_depth,
            r.farkas_lifts,
            r.fle_inline_prunes,
            r.f2_fle_leaves,
            r.z_farkas_leaves,
            r.max_int_bits,
            r.max_farkas_int_bits,
            r.raw_step_count,
            r.pruned_step_count,
            r.base.ledger.total_ops(),
            comma
        )?;
    }
    writeln!(f, "  ],")?;

    let mut scales: Vec<usize> = rows.iter().map(|(tn, _, _, _)| *tn).collect();
    scales.sort_unstable();
    scales.dedup();
    writeln!(f, "  \"by_scale\": {{")?;
    for (si, &sc) in scales.iter().enumerate() {
        let sub: Vec<&(usize, Instance, Layer30SolveResult, bool)> =
            rows.iter().filter(|(tn, _, _, _)| *tn == sc).collect();
        let cnt = sub.len();
        let solved = sub
            .iter()
            .filter(|(_, _, r, _)| r.base.outcome == SolveOutcome::VerifiedUnsat)
            .count();
        let mut rts: Vec<f64> = sub.iter().map(|(_, _, r, _)| r.base.runtime_sec).collect();
        rts.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let avg_rt = rts.iter().sum::<f64>() / (cnt as f64);
        let med_rt = if cnt % 2 == 1 {
            rts[cnt / 2]
        } else {
            0.5 * (rts[cnt / 2 - 1] + rts[cnt / 2])
        };
        let max_rt = rts.last().copied().unwrap_or(0.0);
        let max_bits = sub.iter().map(|(_, _, r, _)| r.max_int_bits).max().unwrap_or(0);
        let max_fbits = sub
            .iter()
            .map(|(_, _, r, _)| r.max_farkas_int_bits)
            .max()
            .unwrap_or(0);
        let sum_splits: usize = sub.iter().map(|(_, _, r, _)| r.sp_branches).sum();
        let max_dep = sub.iter().map(|(_, _, r, _)| r.max_depth).max().unwrap_or(0);
        let comma = if si + 1 == scales.len() { "" } else { "," };
        writeln!(
            f,
            "    \"{}\": {{\"total\": {}, \"solved\": {}, \"avg_runtime_sec\": {:.6}, \"median_runtime_sec\": {:.6}, \"max_runtime_sec\": {:.6}, \"avg_sp_branches\": {:.2}, \"max_depth\": {}, \"max_int_bits\": {}, \"max_farkas_int_bits\": {}}}{}",
            sc,
            cnt,
            solved,
            avg_rt,
            med_rt,
            max_rt,
            (sum_splits as f64) / (cnt as f64),
            max_dep,
            max_bits,
            max_fbits,
            comma
        )?;
    }
    writeln!(f, "  }},")?;

    let tot = rows.len();
    let tot_solved = rows
        .iter()
        .filter(|(_, _, r, ok)| r.base.outcome == SolveOutcome::VerifiedUnsat && *ok)
        .count();
    let tot_rt: f64 = rows.iter().map(|(_, _, r, _)| r.base.runtime_sec).sum();
    let max_bits = rows.iter().map(|(_, _, r, _)| r.max_int_bits).max().unwrap_or(0);
    let max_fbits = rows
        .iter()
        .map(|(_, _, r, _)| r.max_farkas_int_bits)
        .max()
        .unwrap_or(0);
    let tot_splits: usize = rows.iter().map(|(_, _, r, _)| r.sp_branches).sum();
    let tot_lifts: usize = rows.iter().map(|(_, _, r, _)| r.farkas_lifts).sum();
    let tot_prunes: usize = rows.iter().map(|(_, _, r, _)| r.fle_inline_prunes).sum();
    let max_dep = rows.iter().map(|(_, _, r, _)| r.max_depth).max().unwrap_or(0);
    writeln!(
        f,
        "  \"overall_summary\": {{\"total\": {}, \"solved\": {}, \"total_runtime_sec\": {:.6}, \"mean_runtime_sec\": {:.6}, \"total_sp_branches\": {}, \"max_depth\": {}, \"total_farkas_lifts\": {}, \"total_fle_inline_prunes\": {}, \"max_int_bits\": {}, \"max_farkas_int_bits\": {}}}",
        tot,
        tot_solved,
        tot_rt,
        tot_rt / (tot.max(1) as f64),
        tot_splits,
        max_dep,
        tot_lifts,
        tot_prunes,
        max_bits,
        max_fbits
    )?;
    writeln!(f, "}}")?;
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();

    if let Some(file_arg) = arg_value(&args, "--solve-file") {
        let timeout_sec: f64 = arg_value(&args, "--timeout")
            .and_then(|s| s.parse().ok())
            .unwrap_or(60.0);
        let no_prune = args.iter().any(|a| a == "--no-prune");
        let export_path = arg_value(&args, "--export-cert");

        let inst = match load_instance_from_path(Path::new(&file_arg)) {
            Ok(i) => i,
            Err(e) => {
                eprintln!("[ERROR] failed to load {file_arg}: {e}");
                std::process::exit(1);
            }
        };
        let solver = Layer30Solver {
            timeout_sec,
            lookahead_k: 4,
        };
        let res = solver.solve(&inst);
        let mut tree_ok = false;
        if res.base.outcome == SolveOutcome::VerifiedUnsat {
            if let (Some(raw), Some(pruned)) = (&res.proof_tree, &res.pruned_proof_tree) {
                verify_proof_tree(&inst, raw).expect("raw ProofTree verify failed");
                verify_proof_tree(&inst, pruned).expect("pruned ProofTree verify failed");
                tree_ok = true;
            }
        } else if res.base.outcome == SolveOutcome::VerifiedSat {
            let assign = res.base.assignment.as_ref().expect("missing SAT assignment");
            assert!(verify_sat(&inst, assign).is_sat, "SAT witness invalid");
            tree_ok = true;
        }
        println!(
            "[LAYER 3.0 SOLVE] {} (n={}, m={}) => {} ({}) time={:.4}s splits={} depth={} lifts={} bits={}/{} raw_steps={} pruned_steps={} verified={}",
            inst.id,
            inst.n_vars,
            inst.m_clauses(),
            outcome_str(res.base.outcome),
            res.base.termination_reason,
            res.base.runtime_sec,
            res.sp_branches,
            res.max_depth,
            res.farkas_lifts,
            res.max_int_bits,
            res.max_farkas_int_bits,
            res.raw_step_count,
            res.pruned_step_count,
            tree_ok
        );

        if let Some(out_json) = export_path {
            let out_p = Path::new(&out_json);
            if let Some(parent) = out_p.parent() {
                if !parent.as_os_str().is_empty() {
                    std::fs::create_dir_all(parent).expect("mkdir export parent");
                }
            }
            match res.base.outcome {
                SolveOutcome::VerifiedUnsat => {
                    let chosen = if no_prune {
                        res.proof_tree.as_ref().expect("missing raw proof_tree")
                    } else {
                        res.pruned_proof_tree
                            .as_ref()
                            .expect("missing pruned proof_tree")
                    };
                    let json = proof_tree_to_json(
                        &inst,
                        chosen,
                        res.raw_step_count,
                        res.pruned_step_count,
                    );
                    std::fs::write(out_p, json).expect("write proof_tree json");
                }
                SolveOutcome::VerifiedSat => {
                    let assign = res.base.assignment.as_ref().unwrap();
                    let astr: Vec<String> = assign.iter().map(|v| v.to_string()).collect();
                    let json = format!(
                        "{{\"format\":\"layer3_sat_witness_v1\",\"instance_id\":\"{}\",\"n_vars\":{},\"m_clauses\":{},\"assignment\":[{}]}}",
                        inst.id,
                        inst.n_vars,
                        inst.m_clauses(),
                        astr.join(",")
                    );
                    std::fs::write(out_p, json).expect("write sat json");
                }
                _ => {
                    eprintln!("[WARN] cannot export certificate for non-solved outcome");
                }
            }
        }

        if matches!(
            res.base.outcome,
            SolveOutcome::VerifiedSat | SolveOutcome::VerifiedUnsat
        ) && tree_ok
        {
            return;
        }
        std::process::exit(2);
    }

    if args.iter().any(|a| a == "--bench-f7") {
        let timeout_sec: f64 = arg_value(&args, "--timeout")
            .and_then(|s| s.parse().ok())
            .unwrap_or(60.0);
        let manifest_path = resolve_repo_path("benchmarks/f7/manifest.csv");
        let out_json_path = arg_value(&args, "--out-json")
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|| resolve_repo_path("reports/the_door/rust_layer30_f7_results.json"));
        let cert_dir = arg_value(&args, "--export-cert-dir").map(std::path::PathBuf::from);
        if let Some(ref cd) = cert_dir {
            std::fs::create_dir_all(cd).expect("mkdir cert_dir");
        }

        let manifest = std::fs::read_to_string(&manifest_path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", manifest_path.display()));
        let solver = Layer30Solver {
            timeout_sec,
            lookahead_k: 4,
        };
        let mut rows: Vec<(usize, Instance, Layer30SolveResult, bool)> = Vec::new();
        println!(
            "{:<32} | {:<4} | {:<14} | {:<7} | {:<5} | {:<5} | {:<5} | {:<6} | {:<4} | {:<11}",
            "Instance", "n", "Outcome", "Time(s)", "Split", "Depth", "Lifts", "FLEPrn", "Bits", "Raw->Pruned"
        );
        for line in manifest.lines().skip(1) {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            let cols: Vec<&str> = line.split(',').collect();
            let inst_id = cols[1];
            let target_n: usize = cols[3].parse().unwrap();
            let gt = cols[6];
            let opb_path = resolve_repo_path(cols[8]);
            let mut inst = load_instance_from_path(&opb_path)
                .unwrap_or_else(|e| panic!("load {} failed: {e}", opb_path.display()));
            inst.id = inst_id.to_string();
            inst.family = cols[2].to_string();
            inst.ground_truth = gt.to_string();

            let res = solver.solve(&inst);
            let mut verified = false;
            if res.base.outcome == SolveOutcome::VerifiedUnsat {
                if let (Some(raw), Some(pruned)) = (&res.proof_tree, &res.pruned_proof_tree) {
                    if verify_proof_tree(&inst, raw).is_ok()
                        && verify_proof_tree(&inst, pruned).is_ok()
                    {
                        verified = true;
                        if let Some(ref cd) = cert_dir {
                            let cert_path = cd.join(format!("{}.json", inst.id));
                            let json = proof_tree_to_json(
                                &inst,
                                pruned,
                                res.raw_step_count,
                                res.pruned_step_count,
                            );
                            std::fs::write(&cert_path, json).expect("write f7 cert");
                        }
                    }
                }
            }
            println!(
                "{:<32} | {:<4} | {:<14} | {:<7.4} | {:<5} | {:<5} | {:<5} | {:<6} | {:<4} | {}->{}",
                inst.id,
                inst.n_vars,
                outcome_str(res.base.outcome),
                res.base.runtime_sec,
                res.sp_branches,
                res.max_depth,
                res.farkas_lifts,
                res.fle_inline_prunes,
                res.max_int_bits,
                res.raw_step_count,
                res.pruned_step_count
            );
            rows.push((target_n, inst, res, verified));
        }

        write_f7_results_json(&out_json_path, &rows, timeout_sec).expect("write f7 json");
        let solved = rows
            .iter()
            .filter(|(_, _, r, ok)| r.base.outcome == SolveOutcome::VerifiedUnsat && *ok)
            .count();
        let tot_t: f64 = rows.iter().map(|(_, _, r, _)| r.base.runtime_sec).sum();
        println!(
            "[F7 SUMMARY] VERIFIED_UNSAT={}/{} total_time={:.4}s -> {}",
            solved,
            rows.len(),
            tot_t,
            out_json_path.display()
        );
        return;
    }

    if args.iter().any(|a| a == "--bench-layer30-regression") {
        let solver = Layer30Solver::default();
        let parity_path = resolve_repo_path("rust_layer2/fixtures/python_suite_140.txt");
        let parity_cases = load_parity_suite(&parity_path).expect("load parity fixture");
        let p_res = run_parity_suite("Layer 3.0 (Key1+Key2+L2.8)", &parity_cases, |i| {
            let r = solver.solve(i);
            if r.base.outcome == SolveOutcome::VerifiedUnsat {
                verify_proof_tree(i, r.pruned_proof_tree.as_ref().unwrap())
                    .expect("parity proof_tree verify failed");
            }
            r.base
        });
        assert_eq!(p_res.0, 101);
        assert_eq!(p_res.1, 39);
        assert_eq!(p_res.3, 0);
        assert_eq!(p_res.4, 0);
        assert_eq!(p_res.5, 0);

        let hs_cases = generate_layer2_suite(20261124);
        let (mut hs_sat, mut hs_unsat, mut hs_t) = (0usize, 0usize, 0.0f64);
        for (_tn, inst) in &hs_cases {
            let r = solver.solve(inst);
            hs_t += r.base.runtime_sec;
            match r.base.outcome {
                SolveOutcome::VerifiedSat => {
                    assert_ne!(inst.ground_truth, "UNSAT");
                    hs_sat += 1;
                }
                SolveOutcome::VerifiedUnsat => {
                    assert_ne!(inst.ground_truth, "SAT");
                    verify_proof_tree(inst, r.pruned_proof_tree.as_ref().unwrap())
                        .expect("F1-F5 proof_tree verify failed");
                    hs_unsat += 1;
                }
                other => panic!("unexpected F1-F5 outcome {:?} on {}", other, inst.id),
            }
        }
        println!(
            "[HIGH-SCALE 72 | Layer 3.0] VERIFIED={}/72 (SAT={}, UNSAT={}) TIME={:.4}s",
            hs_sat + hs_unsat,
            hs_sat,
            hs_unsat,
            hs_t
        );

        let f6_cases = generate_f6_suite(20261125);
        let (mut f6_sat, mut f6_unsat, mut f6_t) = (0usize, 0usize, 0.0f64);
        for (_tn, inst) in &f6_cases {
            let r = solver.solve(inst);
            f6_t += r.base.runtime_sec;
            match r.base.outcome {
                SolveOutcome::VerifiedSat => {
                    assert_ne!(inst.ground_truth, "UNSAT");
                    f6_sat += 1;
                }
                SolveOutcome::VerifiedUnsat => {
                    assert_ne!(inst.ground_truth, "SAT");
                    verify_proof_tree(inst, r.pruned_proof_tree.as_ref().unwrap())
                        .expect("F6 proof_tree verify failed");
                    f6_unsat += 1;
                }
                other => panic!("unexpected F6 outcome {:?} on {}", other, inst.id),
            }
        }
        println!(
            "[F6 18 | Layer 3.0] VERIFIED={}/18 (SAT={}, UNSAT={}) TIME={:.4}s",
            f6_sat + f6_unsat,
            f6_sat,
            f6_unsat,
            f6_t
        );
        return;
    }

    if args.iter().any(|a| a == "--diagnose-frontier") {
        let frontier = vec![
            gen_f4_3sat_high_girth(300, 20304511),
            gen_f4_3sat_high_girth(300, 20305520),
            gen_f1_random_crit(600, 20310565),
            gen_f4_3sat_high_girth(600, 20328727),
            gen_f4_3sat_high_girth(600, 20329736),
        ];
        println!(
            "{:<34} | {:<6} | {:<10} | {:<7} | {:<7} | {:<7} | {:<8} | {:<6} | {:<6}",
            "Instance", "GT", "Nodes", "Time(s)", "Fix%", "Froz%", "Water%", "AvgDep", "UniqC"
        );
        for inst in &frontier {
            let d = profile_frontier_instance(inst);
            println!(
                "{:<34} | {:<6} | {:<10} | {:<7.4} | {:<7.1} | {:<7.1} | {:<8.1} | {:<6.1} | {:<6}",
                d.instance_id,
                d.ground_truth,
                d.oracle_nodes,
                d.oracle_time_sec,
                100.0 * d.root_fixed_frac,
                100.0 * d.root_sp_frozen_frac,
                100.0 * d.root_sp_water_frac,
                d.avg_depth_before_conflict,
                d.unique_conflict_vars
            );
        }
        return;
    }

    if args.iter().any(|a| a == "--benchmark-f6") {
        let l2_solver = HybridGroebnerCascade::default();
        let l25_solver = GadgetSPCascade::default();
        let l275_solver = GadgetSPCascade::layer275();
        let l28_solver = GadgetSPCascade::layer28();
        let f6_cases = generate_f6_suite(20261125);

        println!(
            "{:<38} | {:<4} | {:<5} | {:<14} | {:<14} | {:<14} | {:<14} | {:<7} | {:<4}",
            "Instance", "n", "GT", "Layer 2", "Layer 2.5", "Layer 2.75", "Layer 2.8", "L2.8(s)", "Bits"
        );
        let mut csv = File::create(Path::new("../reports/f6_hybrid_results.csv")).unwrap();
        writeln!(
            csv,
            "solver,instance_id,family,target_n,n_vars,m_clauses,ground_truth,outcome,false_sat,false_unsat,termination_reason,unsat_cert_steps,runtime_sec,total_ops,max_int_bits,max_float_exp,peak_memory_bytes"
        )
        .unwrap();

        for (target_n, inst) in &f6_cases {
            let r2 = l2_solver.solve(inst);
            let r25 = l25_solver.solve(inst);
            let r275 = l275_solver.solve(inst);
            let r28 = l28_solver.solve(inst);
            println!(
                "{:<38} | {:<4} | {:<5} | {:<14} | {:<14} | {:<14} | {:<14} | {:<7.4} | {:<4}",
                inst.id,
                inst.n_vars,
                inst.ground_truth,
                outcome_str(r2.outcome),
                outcome_str(r25.outcome),
                outcome_str(r275.outcome),
                outcome_str(r28.outcome),
                r28.runtime_sec,
                r28.ledger.max_int_bits,
            );
            for (sname, r) in [
                ("Layer2", &r2),
                ("Layer2.5", &r25),
                ("Layer2.75", &r275),
                ("Layer2.8", &r28),
            ] {
                let fs = r.outcome == SolveOutcome::VerifiedSat && inst.ground_truth == "UNSAT";
                let fu = r.outcome == SolveOutcome::VerifiedUnsat && inst.ground_truth == "SAT";
                writeln!(
                    csv,
                    "{},{},{},{},{},{},{},{},{},{},{},{},{:.6},{},{},{},{}",
                    sname,
                    inst.id,
                    inst.family,
                    target_n,
                    inst.n_vars,
                    inst.m_clauses(),
                    inst.ground_truth,
                    outcome_str(r.outcome),
                    fs,
                    fu,
                    r.termination_reason,
                    r.unsat_cert_steps,
                    r.runtime_sec,
                    r.ledger.total_ops(),
                    r.ledger.max_int_bits,
                    r.ledger.effective_max_float_exp(),
                    r.ledger.peak_memory_bytes,
                )
                .unwrap();
            }
        }
        return;
    }

    if args.iter().any(|a| a == "--export-f6-cert") {
        let mut solver = GadgetSPCascade::layer275();
        solver.s_poly_factor = 0;
        let out_dir = Path::new("../lean4_layer3/Monotone1in3Layer3/GeneratedCerts");
        let inst = gen_f6_hybrid_f2_z_trap(600, false, 20261125 + 1009 * 13);
        let t0 = std::time::Instant::now();
        let res = solver.solve(&inst);
        assert_eq!(
            res.outcome,
            SolveOutcome::VerifiedUnsat,
            "expected VerifiedUnsat for {}, got {:?} ({})",
            inst.id,
            res.outcome,
            res.termination_reason
        );
        let cert = res.unsat_cert.as_ref().expect("missing unsat_cert");
        let path = out_dir.join("HybridF2Z600Cert.lean");
        let (raw_steps, pruned_steps) =
            export_lean_certificate("HybridF2Z600Cert", &inst, cert, &path).expect("export failed");
        println!(
            "[EXPORT F6] HybridF2Z600Cert ({}): n={} m={} raw_steps={} pruned_steps={} total_time={:.4}s -> {}",
            inst.id,
            inst.n_vars,
            inst.m_clauses(),
            raw_steps,
            pruned_steps,
            t0.elapsed().as_secs_f64(),
            path.display()
        );
        return;
    }

    if args.iter().any(|a| a == "--export-benchmarks") {
        let base_dir = Path::new("../benchmarks");
        let cnf_dir = base_dir.join("dimacs");
        let opb_dir = base_dir.join("opb");
        std::fs::create_dir_all(&cnf_dir).expect("mkdir dimacs");
        std::fs::create_dir_all(&opb_dir).expect("mkdir opb");

        let mut all_cases: Vec<(&str, usize, Instance)> = Vec::new();
        for (tn, inst) in generate_layer2_suite(20261124) {
            all_cases.push(("high_scale_72", tn, inst));
        }
        for (tn, inst) in generate_f6_suite(20261125) {
            all_cases.push(("f6_hybrid_18", tn, inst));
        }

        let mut manifest = File::create(base_dir.join("manifest.csv")).expect("create manifest");
        writeln!(manifest, "suite,instance_id,family,target_n,n_vars,m_clauses,ground_truth,cnf_path,opb_path").unwrap();

        for (suite, tn, inst) in &all_cases {
            let cnf_path = cnf_dir.join(format!("{}.cnf", inst.id));
            let opb_path = opb_dir.join(format!("{}.opb", inst.id));

            // Exact DIMACS CNF encoding of Monotone 1-in-3 SAT:
            // For each clause (a, b, c) with 1-based vars (A, B, C):
            //   (A v B v C) and pairwise (-A v -B), (-B v -C), (-A v -C) (deduping identical vars)
            let mut cnf_clauses: Vec<Vec<i64>> = Vec::with_capacity(inst.m_clauses() * 4);
            for &[a, b, c] in &inst.clauses {
                let va = (a + 1) as i64;
                let vb = (b + 1) as i64;
                let vc = (c + 1) as i64;
                // Positive disjunction
                let mut pos = vec![va, vb, vc];
                pos.sort_unstable();
                pos.dedup();
                cnf_clauses.push(pos);
                // Pairwise at-most-one: if two slots are identical (e.g. a == b), force -a!
                let slots = [va, vb, vc];
                for i in 0..3 {
                    for j in (i + 1)..3 {
                        if slots[i] == slots[j] {
                            cnf_clauses.push(vec![-slots[i]]);
                        } else {
                            cnf_clauses.push(vec![-slots[i], -slots[j]]);
                        }
                    }
                }
            }
            let mut cf = File::create(&cnf_path).expect("create cnf");
            writeln!(cf, "c Monotone 1-in-3 SAT exact CNF: {}", inst.id).unwrap();
            writeln!(cf, "p cnf {} {}", inst.n_vars, cnf_clauses.len()).unwrap();
            for cl in &cnf_clauses {
                for lit in cl {
                    write!(cf, "{lit} ").unwrap();
                }
                writeln!(cf, "0").unwrap();
            }

            // Exact OPB encoding: +1 xA +1 xB +1 xC = 1 ;
            // Combine duplicate variables in a clause cleanly (e.g., (a, a, b) -> +2 xA +1 xB = 1 ;)
            let mut of = File::create(&opb_path).expect("create opb");
            writeln!(of, "* #variable= {} #constraint= {}", inst.n_vars, inst.m_clauses()).unwrap();
            for &[a, b, c] in &inst.clauses {
                let mut counts: BTreeMap<usize, i64> = BTreeMap::new();
                *counts.entry(a + 1).or_insert(0) += 1;
                *counts.entry(b + 1).or_insert(0) += 1;
                *counts.entry(c + 1).or_insert(0) += 1;
                for (v, coeff) in counts {
                    write!(of, "+{coeff} x{v} ").unwrap();
                }
                writeln!(of, "= 1 ;").unwrap();
            }

            writeln!(
                manifest,
                "{},{},{},{},{},{},{},{},{}",
                suite,
                inst.id,
                inst.family,
                tn,
                inst.n_vars,
                inst.m_clauses(),
                inst.ground_truth,
                cnf_path.display(),
                opb_path.display()
            )
            .unwrap();
        }
        println!("[EXPORT BENCHMARKS] Exported {} instances to ../benchmarks/{{dimacs,opb}}", all_cases.len());
        return;
    }

    if args.iter().any(|a| a == "--frontier-l28") {
        let solver = GadgetSPCascade::layer28();
        let frontier = vec![
            gen_f4_3sat_high_girth(300, 20304511),
            gen_f4_3sat_high_girth(300, 20305520),
            gen_f1_random_crit(600, 20310565),
            gen_f4_3sat_high_girth(600, 20328727),
            gen_f4_3sat_high_girth(600, 20329736),
        ];
        for inst in &frontier {
            let res = solver.solve(inst);
            println!(
                "  [L2.8 FRONTIER] {:<34} n={:<4} m={:<4} => {:<14} steps={:<6} ops={:<9} bits={:<2} t={:.4}s ({})",
                inst.id,
                inst.n_vars,
                inst.m_clauses(),
                outcome_str(res.outcome),
                res.unsat_cert_steps,
                res.ledger.total_ops(),
                res.ledger.max_int_bits,
                res.runtime_sec,
                res.termination_reason,
            );
        }
        return;
    }

    if args.iter().any(|a| a == "--export-cert") {
        let solver = GadgetSPCascade::layer275();
        let out_dir = Path::new("../lean4_layer3/Monotone1in3Layer3/GeneratedCerts");

        let targets = [
            (
                "Tseitin610Cert",
                gen_f3_tseitin_expander(600, false, 20324691),
                out_dir.join("Tseitin610Cert.lean"),
            ),
            (
                "Pigeonhole637Cert",
                gen_f5_pigeonhole(600, 20332763),
                out_dir.join("Pigeonhole637Cert.lean"),
            ),
        ];

        for (ns, inst, path) in targets {
            let t0 = std::time::Instant::now();
            let res = solver.solve(&inst);
            assert_eq!(
                res.outcome,
                SolveOutcome::VerifiedUnsat,
                "expected VerifiedUnsat for {}, got {:?} ({})",
                inst.id,
                res.outcome,
                res.termination_reason
            );
            let cert = res.unsat_cert.as_ref().expect("missing unsat_cert");
            let (raw_steps, pruned_steps) =
                export_lean_certificate(ns, &inst, cert, &path).expect("export failed");
            let dt = t0.elapsed().as_secs_f64();
            println!(
                "[EXPORT] {} ({}): n={} m={} raw_steps={} pruned_steps={} total_time={:.4}s -> {}",
                ns,
                inst.id,
                inst.n_vars,
                inst.m_clauses(),
                raw_steps,
                pruned_steps,
                dt,
                path.display()
            );
        }
        return;
    }

    let l2_solver = HybridGroebnerCascade::default();
    let l25_solver = GadgetSPCascade::default();
    let l275_solver = GadgetSPCascade::layer275();
    let l28_solver = GadgetSPCascade::layer28();

    // 1. Parity Suite (140 instances, n = 15, 30, 60)
    let parity_cases =
        load_parity_suite(Path::new("fixtures/python_suite_140.txt")).expect("load parity fixture");
    let p_l2 = run_parity_suite("Layer 2 (HybridGroebnerCascade)", &parity_cases, |i| {
        l2_solver.solve(i)
    });
    let p_l25 = run_parity_suite("Layer 2.5 (GadgetSPCascade)", &parity_cases, |i| {
        l25_solver.solve(i)
    });
    let p_l275 = run_parity_suite("Layer 2.75 (GadgetSP+CuttingPlanes)", &parity_cases, |i| {
        l275_solver.solve(i)
    });
    let p_l28 = run_parity_suite("Layer 2.8 (GadgetSP+CP+FLP+Nogoods)", &parity_cases, |i| {
        l28_solver.solve(i)
    });

    // 2. High-Scale Adversarial Suite (72 instances, n = 150, 300, 600)
    let layer2_cases = generate_layer2_suite(20261124);
    let mut rows_l2: Vec<Row> = Vec::with_capacity(layer2_cases.len());
    let mut rows_l25: Vec<Row> = Vec::with_capacity(layer2_cases.len());
    let mut rows_l275: Vec<Row> = Vec::with_capacity(layer2_cases.len());
    let mut rows_l28: Vec<Row> = Vec::with_capacity(layer2_cases.len());

    let (mut t_l2, mut t_l25, mut t_l275, mut t_l28) = (0.0, 0.0, 0.0, 0.0);
    for (target_n, inst) in &layer2_cases {
        let r2 = l2_solver.solve(inst);
        t_l2 += r2.runtime_sec;
        rows_l2.push(Row {
            solver_name: "Layer2_HybridGroebnerCascade".to_string(),
            suite: "layer2_high_scale".to_string(),
            target_n: *target_n,
            inst: inst.clone(),
            false_sat: r2.outcome == SolveOutcome::VerifiedSat && inst.ground_truth == "UNSAT",
            false_unsat: r2.outcome == SolveOutcome::VerifiedUnsat && inst.ground_truth == "SAT",
            res: r2,
        });

        let r25 = l25_solver.solve(inst);
        t_l25 += r25.runtime_sec;
        rows_l25.push(Row {
            solver_name: "Layer2.5_GadgetSPCascade".to_string(),
            suite: "layer2_high_scale".to_string(),
            target_n: *target_n,
            inst: inst.clone(),
            false_sat: r25.outcome == SolveOutcome::VerifiedSat && inst.ground_truth == "UNSAT",
            false_unsat: r25.outcome == SolveOutcome::VerifiedUnsat && inst.ground_truth == "SAT",
            res: r25,
        });

        let r275 = l275_solver.solve(inst);
        t_l275 += r275.runtime_sec;
        rows_l275.push(Row {
            solver_name: "Layer2.75_GadgetSP_CuttingPlanes".to_string(),
            suite: "layer2_high_scale".to_string(),
            target_n: *target_n,
            inst: inst.clone(),
            false_sat: r275.outcome == SolveOutcome::VerifiedSat && inst.ground_truth == "UNSAT",
            false_unsat: r275.outcome == SolveOutcome::VerifiedUnsat && inst.ground_truth == "SAT",
            res: r275,
        });

        let r28 = l28_solver.solve(inst);
        t_l28 += r28.runtime_sec;
        println!(
            "  [L2.8]  {:<34} n={:<4} => {:<14} ops={:<9} bits={:<2} t={:.4}s ({})",
            inst.id,
            inst.n_vars,
            outcome_str(r28.outcome),
            r28.ledger.total_ops(),
            r28.ledger.max_int_bits,
            r28.runtime_sec,
            r28.termination_reason,
        );
        rows_l28.push(Row {
            solver_name: "Layer2.8_GadgetSP_CP_FLP_Nogoods".to_string(),
            suite: "layer2_high_scale".to_string(),
            target_n: *target_n,
            inst: inst.clone(),
            false_sat: r28.outcome == SolveOutcome::VerifiedSat && inst.ground_truth == "UNSAT",
            false_unsat: r28.outcome == SolveOutcome::VerifiedUnsat && inst.ground_truth == "SAT",
            res: r28,
        });
    }

    println!(
        "[HIGH-SCALE 72] Layer 2: {:.3}s | Layer 2.5: {:.3}s | Layer 2.75: {:.3}s | Layer 2.8: {:.3}s",
        t_l2, t_l25, t_l275, t_l28
    );

    // 3. Emit CSV and side-by-side Markdown comparison report
    let reports_dir = Path::new("../reports");
    std::fs::create_dir_all(reports_dir).expect("mkdir reports");

    let mut csv = File::create(reports_dir.join("rust_layer28_results.csv")).unwrap();
    writeln!(
        csv,
        "solver,suite,instance_id,family,target_n,n_vars,m_clauses,ground_truth,outcome,false_sat,false_unsat,termination_reason,outer_rounds,restarts_used,unsat_cert_steps,runtime_sec,total_ops,max_int_bits,max_float_exp,peak_memory_bytes"
    )
    .unwrap();
    for r in rows_l2
        .iter()
        .chain(rows_l25.iter())
        .chain(rows_l275.iter())
        .chain(rows_l28.iter())
    {
        writeln!(
            csv,
            "{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{:.6},{},{},{},{}",
            r.solver_name,
            r.suite,
            r.inst.id,
            r.inst.family,
            r.target_n,
            r.inst.n_vars,
            r.inst.m_clauses(),
            r.inst.ground_truth,
            outcome_str(r.res.outcome),
            r.false_sat,
            r.false_unsat,
            r.res.termination_reason,
            r.res.outer_rounds,
            r.res.restarts_used,
            r.res.unsat_cert_steps,
            r.res.runtime_sec,
            r.res.ledger.total_ops(),
            r.res.ledger.max_int_bits,
            r.res.ledger.effective_max_float_exp(),
            r.res.ledger.peak_memory_bytes,
        )
        .unwrap();
    }

    let b2 = aggregate(&rows_l2);
    let b25 = aggregate(&rows_l25);
    let b275 = aggregate(&rows_l275);
    let b28 = aggregate(&rows_l28);

    let mut md = File::create(reports_dir.join("rust_layer28_comparison.md")).unwrap();
    writeln!(md, "# Layer 2 vs. Layer 2.5 vs. Layer 2.75 vs. Layer 2.8 Side-by-Side Falsification Report").unwrap();
    writeln!(md).unwrap();
    writeln!(md, "## 1. Parity Suite Validation (140 Instances, $n \\in \\{{15, 30, 60\\}}$)").unwrap();
    writeln!(md, "| Solver | `VERIFIED_SAT` (/101) | `VERIFIED_UNSAT` (/39) | `UNRESOLVED` | `FALSE_SAT` | `FALSE_UNSAT` | `OVERFLOW` | Runtime (s) |").unwrap();
    writeln!(md, "|---|---:|---:|---:|---:|---:|---:|---:|").unwrap();
    writeln!(md, "| **Layer 2 (`HybridGroebnerCascade`)** | {} | {} | {} | {} | {} | {} | {:.4} |", p_l2.0, p_l2.1, p_l2.2, p_l2.3, p_l2.4, p_l2.5, p_l2.6).unwrap();
    writeln!(md, "| **Layer 2.5 (`GadgetSPCascade`)** | {} | {} | {} | {} | {} | {} | {:.4} |", p_l25.0, p_l25.1, p_l25.2, p_l25.3, p_l25.4, p_l25.5, p_l25.6).unwrap();
    writeln!(md, "| **Layer 2.75 (`GadgetSP + CuttingPlanes`)** | {} | {} | {} | {} | {} | {} | {:.4} |", p_l275.0, p_l275.1, p_l275.2, p_l275.3, p_l275.4, p_l275.5, p_l275.6).unwrap();
    writeln!(md, "| **Layer 2.8 (`GadgetSP + CP + FLP + Nogoods`)** | {} | {} | {} | {} | {} | {} | {:.4} |", p_l28.0, p_l28.1, p_l28.2, p_l28.3, p_l28.4, p_l28.5, p_l28.6).unwrap();
    writeln!(md).unwrap();

    writeln!(md, "## 2. High-Scale Side-by-Side Comparison ($n \\in \\{{150, 300, 600\\}}$, 72 Instances)").unwrap();
    writeln!(md).unwrap();
    writeln!(md, "| Family | Target $n$ | L2.5 Solve (S/U/?) | L2.75 Solve (S/U/?) | L2.8 Solve (S/U/?) | L2.8 Avg Time (s) | L2.8 `max_int`/`exp` |").unwrap();
    writeln!(md, "|---|---:|---|---|---|---:|---|").unwrap();

    let families = [
        "F1_random_crit",
        "F2_planted_hard",
        "F3_tseitin_expander_sat",
        "F3_tseitin_expander_unsat",
        "F4_3sat_high_girth",
        "F5_pigeonhole",
    ];
    for fam in families {
        for &tn in &[150usize, 300usize, 600usize] {
            let k = (fam.to_string(), tn);
            let _a = &b2[&k];
            let b = &b25[&k];
            let c = &b275[&k];
            let d = &b28[&k];
            let r_b = 100.0 * ((b.vsat + b.vunsat) as f64) / (b.total as f64);
            let r_c = 100.0 * ((c.vsat + c.vunsat) as f64) / (c.total as f64);
            let r_d = 100.0 * ((d.vsat + d.vunsat) as f64) / (d.total as f64);
            writeln!(
                md,
                "| `{fam}` | {tn} | {r_b:.1}% ({}S/{}U/{}?) | {r_c:.1}% ({}S/{}U/{}?) | **{r_d:.1}%** ({}S/{}U/{}?) | {:.4} | {} / {} |",
                b.vsat, b.vunsat, b.unres,
                c.vsat, c.vunsat, c.unres,
                d.vsat, d.vunsat, d.unres,
                d.sum_time / (d.total as f64),
                d.max_int_bits, d.max_float_exp,
            )
            .unwrap();
        }
    }

    let summary_line = |label: &str, rows: &[Row], t: f64| -> String {
        let sat = rows.iter().filter(|r| r.res.outcome == SolveOutcome::VerifiedSat).count();
        let unsat = rows.iter().filter(|r| r.res.outcome == SolveOutcome::VerifiedUnsat).count();
        let unres = rows.iter().filter(|r| r.res.outcome == SolveOutcome::Unresolved).count();
        let ovf = rows.iter().filter(|r| r.res.outcome == SolveOutcome::Overflow).count();
        let fs = rows.iter().filter(|r| r.false_sat).count();
        let fu = rows.iter().filter(|r| r.false_unsat).count();
        format!(
            "- **{label} (72 high-scale):** `VERIFIED_SAT={sat}`, `VERIFIED_UNSAT={unsat}`, `UNRESOLVED={unres}`, `FALSE_SAT={fs}`, `FALSE_UNSAT={fu}`, `OVERFLOW={ovf}`, runtime `{t:.3}s`"
        )
    };
    writeln!(md).unwrap();
    writeln!(md, "{}", summary_line("Layer 2", &rows_l2, t_l2)).unwrap();
    writeln!(md, "{}", summary_line("Layer 2.5", &rows_l25, t_l25)).unwrap();
    writeln!(md, "{}", summary_line("Layer 2.75", &rows_l275, t_l275)).unwrap();
    writeln!(md, "{}", summary_line("Layer 2.8", &rows_l28, t_l28)).unwrap();
    println!("{}", summary_line("Layer 2.8", &rows_l28, t_l28));
}
