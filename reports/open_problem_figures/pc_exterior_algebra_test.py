"""Test the Exterior Algebra Characterization of PC_2(F_2) and PC_3(F_2)!

Key exact algebraic facts:
  1. In F_2[Z] / <z_j^2 - z_j> (k = n - rank(L(F|_rho)) free vars), the degree-2
     homogeneous part of q_C(l(z)) = l_a(z) l_b(z) is the decomposable 2-form
         omega_C = l_a_hom ^ l_b_hom  in  Lambda^2(V).
  2. PC_2(F_2) derives ZERO new linear equations beyond L(F|_rho) (and cannot refute!)
     IF AND ONLY IF {omega_C : C in F} are linearly independent in Lambda^2(V)!
  3. At degree 3, if every syzygy sum_C alpha_C ^ omega_C = 0 in Lambda^3(V) is trivial
     (i.e. alpha_C in span{l_a, l_b} for every C), then PC_3(F_2) derives ZERO new
     degree-<=2 polynomials beyond {q_C} (and ZERO new linear equations, and NO refutation)!

This script tests (2) on F1-150, F1-300, F1-600, F4-300, F4-600, and high-girth random
instances, and tests (3) on small/medium high-girth instances!
"""

from __future__ import annotations

import glob
import random
import sys
import time
from typing import Sequence

sys.path.insert(0, "src")
sys.path.insert(0, "reports/open_problem_figures")

from pc_degree_lab import QuotientPCEngine, compute_hypergraph_girth, solve_f2_rref
from pc_inspect_deg2_cancel import load_dimacs_1in3


def omega_bivector_mask(k: int, mask_a: int, mask_b: int) -> int:
    """Compute bitmask of l_a_hom ^ l_b_hom in Lambda^2(F_2^k).
    Pair (i, j) with 0 <= i < j < k has bit index: i * k - i*(i+1)//2 + (j - i - 1).
    """
    var_mask = (1 << k) - 1
    a = mask_a & var_mask
    b = mask_b & var_mask
    ta = [i for i in range(k) if (a >> i) & 1]
    tb = [j for j in range(k) if (b >> j) & 1]
    res = 0
    for i in ta:
        for j in tb:
            if i == j:
                continue
            u, v = (i, j) if i < j else (j, i)
            idx = u * k - (u * (u + 1)) // 2 + (v - u - 1)
            res ^= 1 << idx
    return res


def lambda2_rank(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    restriction: dict[int, int] | None = None,
) -> dict:
    """Compute exact rank of {omega_C} in Lambda^2(V) over F_2."""
    ok, rank, free_vars, expr_masks = solve_f2_rref(n_vars, clauses, restriction)
    if not ok:
        return {"f2_ok": False, "k": 0, "m": len(clauses), "l2_rank": 0, "l2_nullity": len(clauses)}
    k = len(free_vars)
    pivots: dict[int, int] = {}
    zero_omegas = 0
    for a, b, c in clauses:
        w = omega_bivector_mask(k, expr_masks[a], expr_masks[b])
        if w == 0:
            zero_omegas += 1
            continue
        cur = w
        while cur:
            lead = cur.bit_length() - 1
            piv = pivots.get(lead)
            if piv is None:
                pivots[lead] = cur
                break
            cur ^= piv
    l2_rank = len(pivots)
    return {
        "f2_ok": True,
        "k": k,
        "m": len(clauses),
        "l2_rank": l2_rank,
        "l2_nullity": len(clauses) - l2_rank,
        "zero_omegas": zero_omegas,
    }


def check_lambda3_syzygies(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    restriction: dict[int, int] | None = None,
) -> dict:
    """Compute exact dimension of syzygies sum_C alpha_C ^ omega_C = 0 in Lambda^3(V)
    versus the trivial syzygy dimension 2*m (alpha_C in span{l_a, l_b} for each C).
    """
    ok, rank, free_vars, expr_masks = solve_f2_rref(n_vars, clauses, restriction)
    if not ok:
        return {"f2_ok": False}
    k = len(free_vars)
    m = len(clauses)
    var_mask = (1 << k) - 1

    # Index triples (i < j < l) in Lambda^3(V) on demand via dict
    triple_to_bit: dict[tuple[int, int, int], int] = {}

    def get_bit(i: int, j: int, l: int) -> int:
        if i > j:
            i, j = j, i
        if j > l:
            j, l = l, j
        if i > j:
            i, j = j, i
        key = (i, j, l)
        b = triple_to_bit.get(key)
        if b is None:
            b = len(triple_to_bit)
            triple_to_bit[key] = b
        return b

    # Build basis of { z_r ^ omega_C : 0 <= r < k, 0 <= C < m } in Lambda^3(V)
    pivots: dict[int, int] = {}
    total_gens = m * k
    for ci, (a, b, c) in enumerate(clauses):
        la = expr_masks[a] & var_mask
        lb = expr_masks[b] & var_mask
        ta = [i for i in range(k) if (la >> i) & 1]
        tb = [j for j in range(k) if (lb >> j) & 1]
        # Compute pairs in omega_C
        pairs: set[tuple[int, int]] = set()
        for i in ta:
            for j in tb:
                if i == j:
                    continue
                p = (i, j) if i < j else (j, i)
                if p in pairs:
                    pairs.remove(p)
                else:
                    pairs.add(p)
        for r in range(k):
            vec = 0
            for u, v in pairs:
                if r == u or r == v:
                    continue
                vec ^= 1 << get_bit(r, u, v)
            cur = vec
            while cur:
                lead = cur.bit_length() - 1
                piv = pivots.get(lead)
                if piv is None:
                    pivots[lead] = cur
                    break
                cur ^= piv

    l3_rank = len(pivots)
    syzygy_dim = total_gens - l3_rank
    trivial_dim = 2 * m  # assuming each clause has dim(span{l_a, l_b}) = 2
    nontrivial_syz = syzygy_dim - trivial_dim
    return {
        "f2_ok": True,
        "k": k,
        "m": m,
        "total_gens": total_gens,
        "l3_rank": l3_rank,
        "syzygy_dim": syzygy_dim,
        "trivial_dim": trivial_dim,
        "nontrivial_syz": nontrivial_syz,
    }


def main() -> None:
    print("=" * 86)
    print("EXTERIOR ALGEBRA TEST: Lambda^2 Independence (PC_2) & Lambda^3 Syzygies (PC_3)")
    print("=" * 86)

    print("\n--- Part 1: Lambda^2 Independence on Real F1 (150, 300, 600) and F4-600 ---")
    targets = [
        "benchmarks/dimacs/F1_random_crit_n150_s20262133.cnf",
        "benchmarks/dimacs/F1_random_crit_n300_s20286349.cnf",
        "benchmarks/dimacs/F1_random_crit_n600_s20310565.cnf",
        "benchmarks/dimacs/F4_3sat_high_girth_t300_s20284511.cnf",
        "benchmarks/dimacs/F4_3sat_high_girth_t600_s20308727.cnf",
    ]
    for path in targets:
        try:
            n, clauses = load_dimacs_1in3(path)
        except FileNotFoundError:
            continue
        t0 = time.perf_counter()
        res = lambda2_rank(n, clauses)
        dt = time.perf_counter() - t0
        name = path.split("/")[-1]
        print(
            f"{name:45s} | n={n:3d} m={res['m']:3d} k={res['k']:3d} | "
            f"L2_rank={res['l2_rank']:3d}/{res['m']:3d} (null={res['l2_nullity']:2d}, zero_w={res['zero_omegas']}) ({dt:.2f}s)"
        )

    print("\n--- Part 2: Lambda^2 Independence & Lambda^3 Syzygy-Freeness on High-Girth Random ---")
    # Test on girth >= 4 random hypergraphs at critical density alpha ~ 0.625
    for n, m, mg in [(48, 30, 4), (64, 40, 4), (80, 50, 4)]:
        rng = random.Random(42 + n)
        # Build a girth >= 4 hypergraph
        for attempt in range(200):
            clauses = []
            pair_used = set()
            adj_vars = [set() for _ in range(n)]
            trials = 0
            while len(clauses) < m and trials < m * 200:
                trials += 1
                a, b, c = sorted(rng.sample(range(n), 3))
                if (a, b) in pair_used or (a, c) in pair_used or (b, c) in pair_used:
                    continue
                if (adj_vars[a] & adj_vars[b]) or (adj_vars[a] & adj_vars[c]) or (adj_vars[b] & adj_vars[c]):
                    continue
                clauses.append((a, b, c))
                pair_used.update(((a, b), (a, c), (b, c)))
                adj_vars[a].update((b, c))
                adj_vars[b].update((a, c))
                adj_vars[c].update((a, b))
            if len(clauses) < m:
                continue
            r2 = lambda2_rank(n, clauses)
            if not r2["f2_ok"]:
                continue
            g = compute_hypergraph_girth(n, clauses)
            r3 = check_lambda3_syzygies(n, clauses)
            deg = [0] * n
            for a, b, c in clauses:
                deg[a] += 1
                deg[b] += 1
                deg[c] += 1
            shared_pairs = sum(d * (d - 1) // 2 for d in deg)
            excess = r3["nontrivial_syz"] - shared_pairs
            print(
                f"Random g>={mg} (actual g={g}): n={n:2d} m={m:2d} k={r2['k']:2d} | "
                f"L2_null={r2['l2_nullity']} | syz={r3['syzygy_dim']} = 2m({2*m}) + shared({shared_pairs}) + EXCESS({excess})"
            )
            if r2["k"] <= 18:
                pc3 = QuotientPCEngine(r2["k"], 3).run_pc_from_clauses(n, clauses)
                print(
                    f"   -> EXACT PC_3(F_2): refuted={pc3['refuted']} new_lin_dim={pc3['new_lin_dim']} "
                    f"basis={pc3['basis_size']}/{pc3['total_mons']}"
                )
            break


if __name__ == "__main__":
    main()
