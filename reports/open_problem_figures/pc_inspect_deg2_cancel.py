"""Inspect exact PC_2(F_2) linear-combination cancellations on clean high-girth UNSAT instances
and run exact PC_2(F_2) on real F1-150 benchmark instances!
"""

from __future__ import annotations

import glob
import sys
import time

sys.path.insert(0, "src")
sys.path.insert(0, "reports/open_problem_figures")

from pc_degree_lab import QuotientPCEngine, compute_hypergraph_girth, solve_f2_rref
from pc_diagnose_and_scale import generate_clean_high_girth_unsat, inspect_linear_relations


def load_dimacs_1in3(path: str) -> tuple[int, list[tuple[int, int, int]]]:
    """Load monotone 1-in-3 SAT from DIMACS-like file in benchmarks/dimacs/."""
    n_vars = 0
    clauses: list[tuple[int, int, int]] = []
    with open(path, "r") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            if s.startswith("p"):
                parts = s.split()
                n_vars = int(parts[2])
                continue
            lits = [int(tok) for tok in s.split() if tok != "0"]
            if len(lits) == 3 and all(x > 0 for x in lits):
                clauses.append((lits[0] - 1, lits[1] - 1, lits[2] - 1))
    return n_vars, clauses


def main() -> None:
    # 1. Inspect the exact degree-2 cancellation on n=36, m=24, g=3 (clean L(F))
    print("=" * 80)
    print("PART 1: Exact Anatomy of PC_2 Degree-1 Derivation on Clean n=36, m=24, g=3")
    print("=" * 80)
    for s in range(100, 160):
        res = generate_clean_high_girth_unsat(36, 24, 3, s, require_no_linear_consts=True, max_attempts=300)
        if res is None:
            continue
        inst, meta = res
        k = meta["nullity"]
        ok, rank, fvs, expr_masks = solve_f2_rref(36, inst.clauses)
        qeng = QuotientPCEngine(k, 2)
        # Track which subset of clauses produces each polynomial in the INITIAL span of {q_C}
        # (before multiplying any newly derived degree-1 poly by z_j!)
        basis: dict[int, tuple[int, int]] = {}  # lead -> (poly, clause_mask)
        deg1_derived = []
        for ci, (a, b, c) in enumerate(inst.clauses):
            q = qeng.mul_linear_forms(expr_masks[a], expr_masks[b])
            cmask = 1 << ci
            cur, cur_c = q, cmask
            while cur:
                lead = cur.bit_length() - 1
                if lead in basis:
                    p_old, c_old = basis[lead]
                    cur ^= p_old
                    cur_c ^= c_old
                else:
                    basis[lead] = (cur, cur_c)
                    if lead < qeng.deg_end[1]:
                        used = [i for i in range(len(inst.clauses)) if (cur_c >> i) & 1]
                        deg1_derived.append((lead, cur, used))
                    break
        print(f"seed={s} n=36 m=24 k={k} g={meta['girth']}: INITIAL span of {{q_C}} has {len(deg1_derived)} deg<=1 polys!")
        for lead, p, used in deg1_derived[:5]:
            sub_vars = set()
            for ci in used:
                sub_vars.update(inst.clauses[ci])
            print(
                f"  deg<=1 poly (lead={lead}): uses {len(used)} clauses on {len(sub_vars)} vars "
                f"(ratio |V|/|T| = {len(sub_vars)/len(used):.3f}), girth(T)={compute_hypergraph_girth(36, [inst.clauses[i] for i in used])}"
            )
        break

    # 2. Run EXACT PC_2(F_2) on real F1-150 benchmarks!
    print("\n" + "=" * 80)
    print("PART 2: Exact PC_2(F_2) on Real F1-150 Critical Benchmarks")
    print("=" * 80)
    f1_files = sorted(glob.glob("benchmarks/dimacs/F1_*150*.cnf"))[:5]
    if not f1_files:
        f1_files = sorted(glob.glob("benchmarks/dimacs/F1_*.cnf"))[:3]
    for path in f1_files:
        n, clauses = load_dimacs_1in3(path)
        if not clauses:
            continue
        li = inspect_linear_relations(n, clauses)
        if not li["consistent"]:
            print(f"{path}: F2 linear UNSAT")
            continue
        k = li["nullity"]
        if k > 80:
            print(f"{path}: n={n} m={len(clauses)} k={k} (skipping >80 for speed)")
            continue
        t0 = time.perf_counter()
        r2 = QuotientPCEngine(k, 2).run_pc_from_clauses(n, clauses)
        dt = time.perf_counter() - t0
        g = compute_hypergraph_girth(n, clauses)
        print(
            f"{path.split('/')[-1]}: n={n} m={len(clauses)} k={k} g={g} | "
            f"L(F): consts={li['root_consts']} equivs={li['root_equiv_pairs']} | "
            f"PC2_ref={r2['refuted']} PC2_newLin={r2['new_lin_dim']} "
            f"dim={r2['basis_size']}/{r2['total_mons']} ({dt:.2f}s)"
        )


if __name__ == "__main__":
    main()
