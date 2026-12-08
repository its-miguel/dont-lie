"""Crucial Test: Does FULL PC_3(F_2) refute F1-150 (n=150, m=94, k=56) and/or n=78 g>=4 UNSAT
where Module 1 (track_c_f2_groebner) fails?
"""

from __future__ import annotations

import random
import sys
import time

sys.path.insert(0, "src")
sys.path.insert(0, "reports/open_problem_figures")

from monotone_1in3.bitwidth import BitLedger
from monotone_1in3.generators import exact_dpll_solve
from monotone_1in3.instance import Monotone1in3Instance
from monotone_1in3.tracks.track_c_f2_groebner import _BooleanIdealClosure
from pc_degree_lab import QuotientPCEngine, compute_hypergraph_girth, solve_f2_rref
from pc_inspect_deg2_cancel import load_dimacs_1in3
from pc_unsat_g4_scale import find_unsat_g4_reg


def minimal_unsat_core_size(n: int, clauses: list[tuple[int, int, int]]) -> int:
    """Greedy deletion to find one minimal UNSAT core (MUC) size."""
    core = list(clauses)
    i = 0
    while i < len(core):
        cand = core[:i] + core[i + 1 :]
        sat, _ = exact_dpll_solve(Monotone1in3Instance(n_vars=n, clauses=tuple(cand)))
        if not sat:
            core = cand
        else:
            i += 1
    return len(core)


def main() -> None:
    print("=" * 84)
    print("TEST 1: Module 1 (track_c_f2_groebner) vs FULL PC_3(F_2) on UNSAT g>=4 n=78, m=51")
    print("=" * 84)
    insts = find_unsat_g4_reg(78, 51, count=2)
    for inst, meta in insts:
        ledger = BitLedger()
        mod1 = _BooleanIdealClosure(inst, ledger)
        mod1_sat_consistent = mod1.run_closure()
        muc = minimal_unsat_core_size(78, list(inst.clauses))
        k = meta["k"]
        r2 = QuotientPCEngine(k, 2).run_pc_from_clauses(78, inst.clauses)
        r3 = QuotientPCEngine(k, 3).run_pc_from_clauses(78, inst.clauses)
        print(
            f"n=78 m=51 k={k} g={meta['g']} MUC={muc} | "
            f"Module1_refuted={not mod1_sat_consistent} ({mod1.cert_reason or 'BLIND'}) | "
            f"PC2_ref={r2['refuted']} (nL={r2['new_lin_dim']}) | "
            f"PC3_ref={r3['refuted']} (nL={r3['new_lin_dim']}, dim={r3['basis_size']}/{r3['total_mons']})"
        )

    print("\n" + "=" * 84)
    print("TEST 2: FULL PC_3(F_2) on Real F1-150 Benchmarks (n=150, m=94, k=56)")
    print("=" * 84)
    for fname in [
        "benchmarks/dimacs/F1_random_crit_n150_s20262133.cnf",
        "benchmarks/dimacs/F1_random_crit_n150_s20263142.cnf",
        "benchmarks/dimacs/F1_random_crit_n150_s20264151.cnf",
        "benchmarks/dimacs/F1_random_crit_n150_s20265160.cnf",
        "benchmarks/dimacs/F1_random_crit_n150_s20266169.cnf",
        "benchmarks/dimacs/F1_random_crit_n150_s20267178.cnf",
    ]:
        n, clauses = load_dimacs_1in3(fname)
        inst = Monotone1in3Instance(n_vars=n, clauses=tuple(clauses))
        is_sat, _ = exact_dpll_solve(inst)
        gt = "SAT" if is_sat else "UNSAT"
        ledger = BitLedger()
        mod1 = _BooleanIdealClosure(inst, ledger)
        mod1_ok = mod1.run_closure()

        ok, rank, fvs, _ = solve_f2_rref(n, clauses)
        k = len(fvs)
        t0 = time.perf_counter()
        # Note: C(56,3) = 27720 monomials; we run exact PC_3 in F_2[Z]!
        q3 = QuotientPCEngine(k, 3)
        r3 = q3.run_pc_from_clauses(n, clauses)
        dt = time.perf_counter() - t0
        print(
            f"{fname.split('/')[-1]}: {gt:5s} k={k} | "
            f"Module1_ref={not mod1_ok!s:5s} | "
            f"FULL_PC3_ref={r3['refuted']!s:5s} newLin={r3['new_lin_dim']:2d} "
            f"dim={r3['basis_size']}/{r3['total_mons']} ({dt:.2f}s)"
        )


if __name__ == "__main__":
    main()
