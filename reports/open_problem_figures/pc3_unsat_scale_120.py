"""Test whether genuine UNSAT high-girth (g >= 4) instances at n = 90..120 (k = 30..43)
survive FULL PC_3(F_2), and compare against Module 1 (track_c_f2_groebner)!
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
from pc_diagnose_and_scale import inspect_linear_relations
from pc_exterior_algebra_test import lambda2_rank


def test_scale(n: int, m: int, max_seeds: int = 80, target_unsat: int = 3) -> None:
    found = 0
    for s in range(1, max_seeds + 1):
        rng = random.Random(9000 * n + s)
        clauses: list[tuple[int, int, int]] = []
        pair_used: set[tuple[int, int]] = set()
        adj: list[set[int]] = [set() for _ in range(n)]
        trials = 0
        while len(clauses) < m and trials < m * 200:
            trials += 1
            a, b, c = sorted(rng.sample(range(n), 3))
            if (a, b) in pair_used or (a, c) in pair_used or (b, c) in pair_used:
                continue
            if (adj[a] & adj[b]) or (adj[a] & adj[c]) or (adj[b] & adj[c]):
                continue
            clauses.append((a, b, c))
            pair_used.update(((a, b), (a, c), (b, c)))
            adj[a].update((b, c))
            adj[b].update((a, c))
            adj[c].update((a, b))
        if len(clauses) < m:
            continue
        li = inspect_linear_relations(n, clauses)
        if not li["consistent"] or li["root_consts"] > 0 or li["root_equiv_pairs"] > 0:
            continue
        inst = Monotone1in3Instance(n_vars=n, clauses=tuple(clauses))
        is_sat, _ = exact_dpll_solve(inst)
        if is_sat:
            continue
        k = li["nullity"]
        g = compute_hypergraph_girth(n, clauses)
        l2 = lambda2_rank(n, clauses)
        mod1 = _BooleanIdealClosure(inst, BitLedger())
        mod1_ok = mod1.run_closure()
        t0 = time.perf_counter()
        r2 = QuotientPCEngine(k, 2).run_pc_from_clauses(n, clauses)
        r3 = QuotientPCEngine(k, 3).run_pc_from_clauses(n, clauses)
        dt = time.perf_counter() - t0
        print(
            f"UNSAT n={n:3d} m={m:2d} k={k:2d} g={g} L2_null={l2['l2_nullity']} | "
            f"Mod1_ref={not mod1_ok!s:5s} | PC2_ref={r2['refuted']!s:5s} (nL2={r2['new_lin_dim']:2d}) | "
            f"FULL_PC3_ref={r3['refuted']!s:5s} (nL3={r3['new_lin_dim']:2d}, dim={r3['basis_size']}/{r3['total_mons']}, {dt:.2f}s)"
        )
        found += 1
        if found >= target_unsat:
            break
    if found == 0:
        print(f"n={n} m={m}: no clean UNSAT g>=4 found in {max_seeds} seeds")


def main() -> None:
    print("=" * 96)
    print("SCALING FULL PC_3(F_2) ON GENUINE UNSAT HIGH-GIRTH (g >= 4) INSTANCES (n = 90..120)")
    print("=" * 96)
    for n, m in [(90, 58), (105, 67), (120, 76)]:
        test_scale(n, m, max_seeds=120, target_unsat=3)


if __name__ == "__main__":
    main()
