"""Diagnose PC_2/PC_3 behavior on high-girth UNSAT Monotone 1-in-3 SAT (n = 36..75)
and test candidate R-operators / pseudo-ideals when L(F) has zero root constants/equivs.
"""

from __future__ import annotations

from collections import deque
from itertools import combinations
import random
import sys
import time

sys.path.insert(0, "src")
sys.path.insert(0, "reports/open_problem_figures")

from monotone_1in3.generators import exact_dpll_solve
from monotone_1in3.instance import Monotone1in3Instance
from pc_degree_lab import (
    QuotientPCEngine,
    compute_hypergraph_girth,
    generate_high_girth_unsat,
    solve_f2_rref,
)


def inspect_linear_relations(n_vars: int, clauses: list[tuple[int, int, int]]) -> dict:
    """Inspect L(F): count root constants and binary equivalences already in L(F)."""
    ok, rank, free_vars, expr_masks = solve_f2_rref(n_vars, clauses)
    if not ok:
        return {"consistent": False, "rank": rank, "nullity": n_vars - rank}
    k = len(free_vars)
    var_mask = (1 << k) - 1
    consts = 0
    for v in range(n_vars):
        if (expr_masks[v] & var_mask) == 0:
            consts += 1
    # Binary equivalences: pairs (u, v) with same linear part (expr_masks[u] & var_mask) == (expr_masks[v] & var_mask)
    by_lin: dict[int, list[int]] = {}
    for v in range(n_vars):
        lp = expr_masks[v] & var_mask
        if lp != 0:
            by_lin.setdefault(lp, []).append(v)
    equiv_pairs = sum(len(vs) * (len(vs) - 1) // 2 for vs in by_lin.values() if len(vs) >= 2)
    # Also check how many clauses have q_C = l_a * l_b ALREADY of degree <= 1 in Z!
    q_deg_hist = {0: 0, 1: 0, 2: 0}
    qeng2 = QuotientPCEngine(k, 2)
    for a, b, c in clauses:
        q = qeng2.mul_linear_forms(expr_masks[a], expr_masks[b])
        if q == 0:
            q_deg_hist[0] += 1
        elif q.bit_length() - 1 < qeng2.deg_end[1]:
            q_deg_hist[1] += 1
        else:
            q_deg_hist[2] += 1
    return {
        "consistent": True,
        "rank": rank,
        "nullity": k,
        "root_consts": consts,
        "root_equiv_pairs": equiv_pairs,
        "q_deg_hist": q_deg_hist,
    }


def generate_clean_high_girth_unsat(
    n_vars: int,
    m_clauses: int,
    min_girth: int,
    seed: int,
    require_no_linear_consts: bool = True,
    max_attempts: int = 800,
) -> tuple[Monotone1in3Instance, dict] | None:
    """Generate UNSAT high-girth instance with min degree >= 1, F2-consistent,
    and optionally zero root linear constants/equivalences."""
    rng = random.Random(seed)
    for attempt in range(max_attempts):
        clauses: list[tuple[int, int, int]] = []
        pair_used: set[tuple[int, int]] = set()
        adj_vars: list[set[int]] = [set() for _ in range(n_vars)]
        trials = 0
        while len(clauses) < m_clauses and trials < m_clauses * 120:
            trials += 1
            a, b, c = sorted(rng.sample(range(n_vars), 3))
            if min_girth >= 3:
                if (a, b) in pair_used or (a, c) in pair_used or (b, c) in pair_used:
                    continue
            if min_girth >= 4:
                if (adj_vars[a] & adj_vars[b]) or (adj_vars[a] & adj_vars[c]) or (adj_vars[b] & adj_vars[c]):
                    continue
            clauses.append((a, b, c))
            pair_used.add((a, b))
            pair_used.add((a, c))
            pair_used.add((b, c))
            adj_vars[a].update((b, c))
            adj_vars[b].update((a, c))
            adj_vars[c].update((a, b))

        if len(clauses) < m_clauses:
            continue

        lin_info = inspect_linear_relations(n_vars, clauses)
        if not lin_info["consistent"]:
            continue
        if require_no_linear_consts and (lin_info["root_consts"] > 0 or lin_info["root_equiv_pairs"] > 0):
            continue

        inst = Monotone1in3Instance(n_vars=n_vars, clauses=tuple(clauses))
        is_sat, _ = exact_dpll_solve(inst)
        if is_sat:
            continue

        g = compute_hypergraph_girth(n_vars, clauses)
        if g < min_girth:
            continue

        return inst, {
            "n": n_vars,
            "m": m_clauses,
            "alpha": round(m_clauses / n_vars, 4),
            "girth": g,
            "seed": seed,
            **lin_info,
        }
    return None


def main() -> None:
    print("=" * 84)
    print("DIAGNOSIS: Why did small instances fall to PC_2, and what happens on clean g>=4?")
    print("=" * 84)

    # Part A: Inspect the n=36, m=25, g=4 instances from before
    print("\n--- Part A: Inspecting n=36, m=25, g>=4 (unfiltered L(F)) ---")
    for s in range(6000, 6020):
        res = generate_high_girth_unsat(36, 25, 4, s, max_attempts=300)
        if res is None:
            continue
        inst, meta = res
        li = inspect_linear_relations(36, list(inst.clauses))
        q2 = QuotientPCEngine(li["nullity"], 2).run_pc_from_clauses(36, inst.clauses)
        print(
            f"seed={s} g={meta['girth']} k={li['nullity']} | "
            f"L(F): consts={li['root_consts']} equivs={li['root_equiv_pairs']} q_deg={li['q_deg_hist']} | "
            f"PC2_ref={q2['refuted']} PC2_newLin={q2['new_lin_dim']} dim={q2['basis_size']}/{q2['total_mons']}"
        )
        break

    # Part B: Generate CLEAN high-girth UNSAT instances (ZERO root linear consts/equivs!)
    print("\n--- Part B: Clean High-Girth UNSAT Instances (0 root consts, 0 root equivs in L(F)) ---")
    configs = [
        (36, 24, 3, 100, 3),
        (42, 28, 3, 200, 3),
        (48, 32, 4, 300, 3),
        (54, 36, 4, 400, 3),
        (60, 40, 4, 500, 3),
    ]
    for n, m, mg, s0, cnt in configs:
        found = 0
        for s in range(s0, s0 + 60):
            res = generate_clean_high_girth_unsat(n, m, mg, s, require_no_linear_consts=True, max_attempts=300)
            if res is None:
                continue
            inst, meta = res
            k = meta["nullity"]
            t0 = time.perf_counter()
            r2 = QuotientPCEngine(k, 2).run_pc_from_clauses(n, inst.clauses)
            t2 = time.perf_counter() - t0
            r3_str = "PC3=--"
            if k <= 20:
                t1 = time.perf_counter()
                r3 = QuotientPCEngine(k, 3).run_pc_from_clauses(n, inst.clauses)
                t3 = time.perf_counter() - t1
                r3_str = f"PC3={int(r3['refuted'])} (nL={r3['new_lin_dim']:2d}, {r3['basis_size']}/{r3['total_mons']}, {t3:.2f}s)"
            print(
                f"n={n:2d} m={m:2d} k={k:2d} g={meta['girth']} | "
                f"PC2={int(r2['refuted'])} (nL={r2['new_lin_dim']:2d}, {r2['basis_size']:3d}/{r2['total_mons']:3d}, {t2:.2f}s) | "
                f"{r3_str}"
            )
            found += 1
            if found >= cnt:
                break
        if found == 0:
            print(f"n={n} m={m} mg={mg}: none found in budget")


if __name__ == "__main__":
    main()
