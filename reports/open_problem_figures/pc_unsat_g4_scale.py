"""Test exact PC_2(F_2) and PC_3(F_2) on genuine UNSAT high-girth (g >= 4) deg-{2,3}
expanding Monotone 1-in-3 SAT instances (0 root constants, 0 root equivalences),
at root and under |rho| = 1, 2 restrictions!
"""

from __future__ import annotations

import random
import sys
import time

sys.path.insert(0, "src")
sys.path.insert(0, "reports/open_problem_figures")

from monotone_1in3.generators import exact_dpll_solve
from monotone_1in3.instance import Monotone1in3Instance
from pc_degree_lab import QuotientPCEngine, compute_hypergraph_girth, solve_f2_rref
from pc_diagnose_and_scale import inspect_linear_relations
from pc_exterior_algebra_test import lambda2_rank


def find_unsat_g4_reg(n: int, m: int, count: int = 3) -> list[tuple[Monotone1in3Instance, dict]]:
    out = []
    for s in range(1, 400):
        rng = random.Random(1000 * n + s)
        clauses: list[tuple[int, int, int]] = []
        pair_used: set[tuple[int, int]] = set()
        adj: list[set[int]] = [set() for _ in range(n)]
        deg = [0] * n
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
            deg[a] += 1
            deg[b] += 1
            deg[c] += 1
        if len(clauses) < m:
            continue
        li = inspect_linear_relations(n, clauses)
        if not li["consistent"] or li["root_consts"] > 0 or li["root_equiv_pairs"] > 0:
            continue
        inst = Monotone1in3Instance(n_vars=n, clauses=tuple(clauses))
        is_sat, _ = exact_dpll_solve(inst)
        if is_sat:
            continue
        g = compute_hypergraph_girth(n, clauses)
        out.append((inst, {"n": n, "m": m, "k": li["nullity"], "g": g, "seed": s}))
        if len(out) >= count:
            break
    return out


def main() -> None:
    print("=" * 88)
    print("EXACT PC_2 & PC_3 ON GENUINE UNSAT HIGH-GIRTH (g >= 4) DEG-{2,3} EXPANDERS")
    print("=" * 88)
    for n, m in [(60, 40), (66, 44), (72, 47), (75, 49), (78, 51)]:
        insts = find_unsat_g4_reg(n, m, count=2)
        if not insts:
            print(f"n={n} m={m} (alpha={m/n:.3f}): none found in 400 seeds")
            continue
        for inst, meta in insts:
            k = meta["k"]
            l2 = lambda2_rank(n, inst.clauses)
            t0 = time.perf_counter()
            r2 = QuotientPCEngine(k, 2).run_pc_from_clauses(n, inst.clauses)
            t2 = time.perf_counter() - t0
            r3_str = "PC3=--"
            fle3_str = ""
            if k <= 27:
                t1 = time.perf_counter()
                r3 = QuotientPCEngine(k, 3).run_pc_from_clauses(n, inst.clauses)
                t3 = time.perf_counter() - t1
                r3_str = (
                    f"PC3={int(r3['refuted'])} (nL={r3['new_lin_dim']:2d}, "
                    f"{r3['basis_size']}/{r3['total_mons']}, {t3:.2f}s)"
                )
                if not r3["refuted"] and k <= 19:
                    rng = random.Random(meta["seed"])
                    rho1_ref = 0
                    for v in rng.sample(range(n), min(10, n)):
                        for b in (0, 1):
                            ok, _, fvs, _ = solve_f2_rref(n, inst.clauses, {v: b})
                            if not ok:
                                rho1_ref += 1
                            else:
                                rr = QuotientPCEngine(len(fvs), 3).run_pc_from_clauses(n, inst.clauses, {v: b})
                                if rr["refuted"]:
                                    rho1_ref += 1
                    # Also test 20 random |rho|=2 probes!
                    rho2_ref = 0
                    for _ in range(20):
                        u, v = rng.sample(range(n), 2)
                        bu, bv = rng.randint(0, 1), rng.randint(0, 1)
                        ok, _, fvs, _ = solve_f2_rref(n, inst.clauses, {u: bu, v: bv})
                        if not ok:
                            rho2_ref += 1
                        else:
                            rr = QuotientPCEngine(len(fvs), 3).run_pc_from_clauses(n, inst.clauses, {u: bu, v: bv})
                            if rr["refuted"]:
                                rho2_ref += 1
                    fle3_str = f" | rho1={rho1_ref}/20 rho2={rho2_ref}/20"
            print(
                f"UNSAT n={n:2d} m={m:2d} k={k:2d} g={meta['g']} L2_null={l2['l2_nullity']} | "
                f"PC2={int(r2['refuted'])} (nL={r2['new_lin_dim']:2d}, {t2:.2f}s) | "
                f"{r3_str}{fle3_str}"
            )


if __name__ == "__main__":
    main()
