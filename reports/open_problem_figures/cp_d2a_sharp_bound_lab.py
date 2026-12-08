#!/opt/homebrew/bin/python3.11
"""Adversarial Gadget Dissection & Sharp-Bound Z3/Python Lab for Lemma D2(a) (Sub-milestone 1A).

Covers all 5 modules:
  1. dissect_tight_gadgets: exact per-vertex / per-clause dissection + primal LP + rem in {1,2}
     (negation & free Z3 check) on (4,7), Gadget(m2,m3), g=2 (3,5), rem=2 (5,7) & (7,10),
     and DualGadget(m2,m3).
  2. run_sharp_threshold_sweep: g in {2,3,4}, beta in [1.40..1.85], rem in {1,2}, combining
     systematic small-m WL-deduplicated enumeration, random Hall-filtered hypergraphs, and
     forced-cycle / gadget-perturbed adversarial topologies.
  3. test_mechanism1_leaf_peeling: constructive joint-rem peeling lemma across sweep witnesses
     + synthetic edge cases (a_p in {-1,0,1}, u_c=1/2) + fixed-rem a_p=-1 counterexamples.
  4. test_mechanism2_asymmetric_discharging: vertex LP lower bounds (4/21, 1/6), algebraic
     non-aggregated counterexamples, Ineq M2-A & M2-B tightness audit, and Lean-formalizable
     inequality ladder in Z3/LP.
  5. test_mechanism3_girth_coupled_flow: 2-hop independent-set audit around a_v != 0 across
     g in {2,3,4} + NoBerge3Cycle / NoBerge2Cycle + HallFlow bound evaluation.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import random
import sys
import time
from collections import deque
from fractions import Fraction

import z3

WORKSPACE = "/Users/miguegut/Documents/antigravity/gallant-rutherford/monotone_1in3_sat"
sys.path.insert(0, os.path.join(WORKSPACE, "src"))
sys.path.insert(0, os.path.join(WORKSPACE, "reports", "open_problem_figures"))

from cp_dual_phi_lab import (  # noqa: E402
    build_g3_4_7_gadget,
    build_g4_m2_m3_gadget,
    clause_incidence_weights,
    compute_hypergraph_girth,
    eval_gap_exact,
    exact_min_subset_expansion,
    has_expansion_hall,
    normalize_u_and_shift_a,
    verify_primal_lp_z3,
)

OUT_JSON = os.path.join(
    WORKSPACE, "reports", "open_problem_figures", "cp_d2a_sharp_bound_results.json"
)


# ---------------------------------------------------------------------------
# Exact Rational Z3 Oracles (Solver Primary + Verified Optimize / Binary Search)
# ---------------------------------------------------------------------------

def tau_threshold(rem: int) -> Fraction:
    assert rem in (1, 2)
    return Fraction(2, 3) if rem == 1 else Fraction(1, 3)


def _z3_to_fraction(val) -> Fraction | None:
    if z3.is_rational_value(val):
        return val.as_fraction()
    if z3.is_int_value(val):
        return Fraction(val.as_long(), 1)
    return None


def z3_check_separates(
    n: int,
    clauses: list[tuple[int, int, int]],
    rem: int,
    timeout_ms: int = 4000,
) -> tuple[str, dict | None]:
    """Primary exact Z3 Solver oracle: checks strict -1/2 < u_j <= 1/2 and G(u,a) < tau(rem)."""
    assert rem in (1, 2)
    m = len(clauses)
    inc = clause_incidence_weights(n, clauses)
    thresh = tau_threshold(rem)

    sol = z3.Solver()
    sol.set("timeout", timeout_ms)
    u = [z3.Real(f"u_{j}") for j in range(m)]
    a = [z3.Int(f"a_{i}") for i in range(n)]
    rp = [z3.Real(f"rp_{i}") for i in range(n)]
    rm = [z3.Real(f"rm_{i}") for i in range(n)]
    k = z3.Int("k")

    for j in range(m):
        sol.add(u[j] > z3.Q(-1, 2), u[j] <= z3.Q(1, 2))
    for i in range(n):
        sol.add(rp[i] >= 0, rm[i] >= 0)
        deg_i = sum(w for _, w in inc[i])
        t_expr = z3.Sum([w * u[ci] for ci, w in inc[i]]) if inc[i] else z3.RealVal(0)
        sol.add(t_expr == z3.ToReal(a[i]) + rp[i] - rm[i])
        bd = deg_i // 2 + 2
        sol.add(a[i] >= -bd, a[i] <= bd)
    sol.add(z3.Sum(a) == 3 * k + rem)
    obj = z3.Sum([z3.Q(1, 3) * rp[i] + z3.Q(2, 3) * rm[i] for i in range(n)])
    sol.add(obj < z3.Q(thresh.numerator, thresh.denominator))

    st = sol.check()
    if st == z3.unsat:
        return "UNSAT", None
    if st != z3.sat:
        return "UNKNOWN", None

    mdl = sol.model()
    u_raw = [_z3_to_fraction(mdl.eval(u[j], model_completion=True)) for j in range(m)]
    assert all(x is not None for x in u_raw)
    a_raw = [mdl.eval(a[i], model_completion=True).as_long() for i in range(n)]
    u_norm, a_norm = normalize_u_and_shift_a(n, clauses, u_raw, a_raw)
    gap, phi_val, _ = eval_gap_exact(n, clauses, u_norm, a_norm)
    assert gap < thresh
    assert sum(a_norm) % 3 == rem
    return "SAT", {
        "u_norm": u_norm,
        "a_norm": a_norm,
        "gap": gap,
        "phi": phi_val,
    }


def _solver_gap_below(
    n: int,
    clauses: list[tuple[int, int, int]],
    rem: int,
    bound: Fraction,
    strict: bool,
    timeout_ms: int = 4000,
) -> tuple[str, list[Fraction] | None, list[int] | None]:
    m = len(clauses)
    inc = clause_incidence_weights(n, clauses)
    sol = z3.Solver()
    sol.set("timeout", timeout_ms)
    u = [z3.Real(f"u_{j}") for j in range(m)]
    a = [z3.Int(f"a_{i}") for i in range(n)]
    rp = [z3.Real(f"rp_{i}") for i in range(n)]
    rm = [z3.Real(f"rm_{i}") for i in range(n)]
    k = z3.Int("k")
    for j in range(m):
        sol.add(u[j] > z3.Q(-1, 2), u[j] <= z3.Q(1, 2))
    for i in range(n):
        sol.add(rp[i] >= 0, rm[i] >= 0)
        deg_i = sum(w for _, w in inc[i])
        t_expr = z3.Sum([w * u[ci] for ci, w in inc[i]]) if inc[i] else z3.RealVal(0)
        sol.add(t_expr == z3.ToReal(a[i]) + rp[i] - rm[i])
        bd = deg_i // 2 + 2
        sol.add(a[i] >= -bd, a[i] <= bd)
    sol.add(z3.Sum(a) == 3 * k + rem)
    obj = z3.Sum([z3.Q(1, 3) * rp[i] + z3.Q(2, 3) * rm[i] for i in range(n)])
    q = z3.Q(bound.numerator, bound.denominator)
    sol.add(obj < q if strict else obj <= q)
    st = sol.check()
    if st != z3.sat:
        return ("UNSAT" if st == z3.unsat else "UNKNOWN"), None, None
    mdl = sol.model()
    u_raw = [_z3_to_fraction(mdl.eval(u[j], model_completion=True)) for j in range(m)]
    assert all(x is not None for x in u_raw)
    a_raw = [mdl.eval(a[i], model_completion=True).as_long() for i in range(n)]
    u_norm, a_norm = normalize_u_and_shift_a(n, clauses, u_raw, a_raw)
    return "SAT", u_norm, a_norm


def z3_optimize_exact_gap(
    n: int,
    clauses: list[tuple[int, int, int]],
    rem: int,
    timeout_ms: int = 8000,
) -> dict:
    """Compute exact minimum G(u,a) for sum(a) % 3 == rem.

    Uses z3.Optimize verifying opt.lower(h) == opt.upper(h) plus UNSAT proof,
    falling back to Solver binary search + exact fixed-a polishing if needed.
    """
    assert rem in (1, 2)
    m = len(clauses)
    inc = clause_incidence_weights(n, clauses)
    thresh = tau_threshold(rem)
    t0 = time.time()

    opt = z3.Optimize()
    opt.set("timeout", timeout_ms)
    u = [z3.Real(f"u_{j}") for j in range(m)]
    a = [z3.Int(f"a_{i}") for i in range(n)]
    rp = [z3.Real(f"rp_{i}") for i in range(n)]
    rm = [z3.Real(f"rm_{i}") for i in range(n)]
    k = z3.Int("k")
    for j in range(m):
        opt.add(u[j] >= z3.Q(-1, 2), u[j] <= z3.Q(1, 2))
    for i in range(n):
        opt.add(rp[i] >= 0, rm[i] >= 0)
        deg_i = sum(w for _, w in inc[i])
        t_expr = z3.Sum([w * u[ci] for ci, w in inc[i]]) if inc[i] else z3.RealVal(0)
        opt.add(t_expr == z3.ToReal(a[i]) + rp[i] - rm[i])
        bd = deg_i // 2 + 2
        opt.add(a[i] >= -bd, a[i] <= bd)
    opt.add(z3.Sum(a) == 3 * k + rem)
    obj = z3.Sum([z3.Q(1, 3) * rp[i] + z3.Q(2, 3) * rm[i] for i in range(n)])
    h = opt.minimize(obj)

    st = opt.check()
    use_solver_fallback = True
    g_opt = None
    u_best: list[Fraction] | None = None
    a_best: list[int] | None = None

    if st == z3.sat:
        lo_f = _z3_to_fraction(opt.lower(h))
        hi_f = _z3_to_fraction(opt.upper(h))
        if lo_f is not None and hi_f is not None and lo_f == hi_f:
            mdl = opt.model()
            g_opt = _z3_to_fraction(mdl.eval(obj, model_completion=True))
            u_raw = [_z3_to_fraction(mdl.eval(u[j], model_completion=True)) for j in range(m)]
            a_raw = [mdl.eval(a[i], model_completion=True).as_long() for i in range(n)]
            if g_opt is not None and all(x is not None for x in u_raw):
                u_best, a_best = normalize_u_and_shift_a(n, clauses, u_raw, a_raw)
                # Confirm strict optimality via z3.Solver()
                chk_st, _, _ = _solver_gap_below(n, clauses, rem, g_opt, strict=True, timeout_ms=timeout_ms)
                if chk_st == "UNSAT":
                    use_solver_fallback = False

    if use_solver_fallback:
        # Solver binary search for exact minimum G in [0, thresh] (or [0, 1])
        lo = Fraction(0, 1)
        hi = Fraction(1, 1)
        st_hi, uh, ah = _solver_gap_below(n, clauses, rem, hi, strict=False, timeout_ms=timeout_ms)
        if st_hi == "SAT" and uh is not None and ah is not None:
            g_hi, _, _ = eval_gap_exact(n, clauses, uh, ah)
            hi = g_hi
            u_best, a_best = uh, ah
        else:
            hi = Fraction(2, 1)

        # Binary search down to denominator <= 240 or 16 steps, then check exact model optimum
        for _ in range(16):
            if hi - lo <= Fraction(1, 10000):
                break
            mid = (lo + hi) / 2
            st_m, um, am = _solver_gap_below(n, clauses, rem, mid, strict=False, timeout_ms=timeout_ms)
            if st_m == "SAT" and um is not None and am is not None:
                gm, _, _ = eval_gap_exact(n, clauses, um, am)
                if gm < hi:
                    hi, u_best, a_best = gm, um, am
                else:
                    hi = mid
            elif st_m == "UNSAT":
                lo = mid
            else:
                break

        # Polish exact optimum for fixed a_best via LP Optimize (which is polynomial-time & exact)
        if a_best is not None:
            opt_lp = z3.Optimize()
            opt_lp.set("timeout", timeout_ms)
            ul = [z3.Real(f"ul_{j}") for j in range(m)]
            rpl = [z3.Real(f"rpl_{i}") for i in range(n)]
            rml = [z3.Real(f"rml_{i}") for i in range(n)]
            for i in range(n):
                opt_lp.add(rpl[i] >= 0, rml[i] >= 0)
                t_expr = z3.Sum([w * ul[ci] for ci, w in inc[i]]) if inc[i] else z3.RealVal(0)
                opt_lp.add(t_expr == z3.RealVal(a_best[i]) + rpl[i] - rml[i])
            obj_l = z3.Sum([z3.Q(1, 3) * rpl[i] + z3.Q(2, 3) * rml[i] for i in range(n)])
            hl = opt_lp.minimize(obj_l)
            if opt_lp.check() == z3.sat:
                lo_lp = _z3_to_fraction(opt_lp.lower(hl))
                hi_lp = _z3_to_fraction(opt_lp.upper(hl))
                if lo_lp is not None and hi_lp is not None and lo_lp == hi_lp:
                    ml = opt_lp.model()
                    ul_raw = [_z3_to_fraction(ml.eval(ul[j], model_completion=True)) for j in range(m)]
                    assert all(x is not None for x in ul_raw)
                    u_best, a_best = normalize_u_and_shift_a(n, clauses, ul_raw, a_best)
            g_opt, _, _ = eval_gap_exact(n, clauses, u_best, a_best)

            # Confirm exact optimality via Solver
            chk_st, uc, ac = _solver_gap_below(n, clauses, rem, g_opt, strict=True, timeout_ms=timeout_ms)
            while chk_st == "SAT" and uc is not None and ac is not None:
                gc, _, _ = eval_gap_exact(n, clauses, uc, ac)
                assert gc < g_opt
                u_best, a_best, g_opt = uc, ac, gc
                chk_st, uc, ac = _solver_gap_below(n, clauses, rem, g_opt, strict=True, timeout_ms=timeout_ms)
            unsat_ok = chk_st == "UNSAT"
        else:
            return {"rem": rem, "status": "TIMEOUT", "elapsed_sec": round(time.time() - t0, 3)}
    else:
        unsat_ok = True

    assert u_best is not None and a_best is not None and g_opt is not None
    g_chk, phi_val, _ = eval_gap_exact(n, clauses, u_best, a_best)
    assert g_chk == g_opt
    assert sum(a_best) % 3 == rem

    return {
        "rem": rem,
        "status": "OPTIMAL" if unsat_ok else "SUBOPTIMAL",
        "gap_exact": str(g_opt),
        "gap_float": round(float(g_opt), 6),
        "phi_exact": str(phi_val),
        "threshold": str(thresh),
        "separates": g_opt < thresh,
        "unsat_verified": unsat_ok,
        "used_solver_fallback": use_solver_fallback,
        "u_norm": [str(x) for x in u_best],
        "a_norm": a_best,
        "elapsed_sec": round(time.time() - t0, 3),
    }


def polish_fixed_a_z3(
    n: int,
    clauses: list[tuple[int, int, int]],
    a_fixed: list[int],
    timeout_ms: int = 6000,
) -> tuple[list[Fraction], list[int], Fraction]:
    """Solve exact dual LP min_{u in R^m} G(u, a_fixed) and normalize into (-1/2, 1/2]."""
    m = len(clauses)
    inc = clause_incidence_weights(n, clauses)
    opt_lp = z3.Optimize()
    opt_lp.set("timeout", timeout_ms)
    ul = [z3.Real(f"ul_{j}") for j in range(m)]
    rpl = [z3.Real(f"rpl_{i}") for i in range(n)]
    rml = [z3.Real(f"rml_{i}") for i in range(n)]
    for i in range(n):
        opt_lp.add(rpl[i] >= 0, rml[i] >= 0)
        t_expr = z3.Sum([w * ul[ci] for ci, w in inc[i]]) if inc[i] else z3.RealVal(0)
        opt_lp.add(t_expr == z3.RealVal(a_fixed[i]) + rpl[i] - rml[i])
    obj_l = z3.Sum([z3.Q(1, 3) * rpl[i] + z3.Q(2, 3) * rml[i] for i in range(n)])
    hl = opt_lp.minimize(obj_l)
    st = opt_lp.check()
    assert st == z3.sat, f"polish_fixed_a_z3 failed with status={st}"
    lo_lp = _z3_to_fraction(opt_lp.lower(hl))
    hi_lp = _z3_to_fraction(opt_lp.upper(hl))
    assert lo_lp is not None and hi_lp is not None and lo_lp == hi_lp
    ml = opt_lp.model()
    ul_raw = [_z3_to_fraction(ml.eval(ul[j], model_completion=True)) for j in range(m)]
    assert all(x is not None for x in ul_raw)
    u_norm, a_norm = normalize_u_and_shift_a(n, clauses, ul_raw, a_fixed)
    g_opt, _, _ = eval_gap_exact(n, clauses, u_norm, a_norm)
    return u_norm, a_norm, g_opt


# ---------------------------------------------------------------------------
# Gadget Builders (Canonical + DualGadget)
# ---------------------------------------------------------------------------

def get_g4_gadget_raw(m2: int, m3: int) -> tuple[int, list[tuple[int, int, int]], list[Fraction], list[int]]:
    clauses: list[tuple[int, int, int]] = []
    for j in range(m2):
        clauses.append((0, 1 + j, 1 + m2 + j))
    p = [1 + 2 * m2 + 2 * j for j in range(m2)]
    q = [1 + 2 * m2 + 2 * j + 1 for j in range(m2)]
    for j in range(m2):
        clauses.append((1 + j, p[j], q[j]))
    n_extra = 3 * m3 - 2 * m2
    assert n_extra >= 0 and m2 > m3
    next_v = 1 + 4 * m2
    extras = list(range(next_v, next_v + n_extra))
    n = next_v + n_extra
    all_slots = p + q + extras
    for k in range(m3):
        clauses.append(tuple(sorted((all_slots[k], all_slots[k + m3], all_slots[k + 2 * m3]))))
    u = [Fraction(1, m2)] * m2 + [Fraction(-1, m2)] * m2 + [Fraction(1, m2)] * m3
    a = [1] + [0] * (n - 1)
    return n, clauses, u, a


def build_dual_gadget(m2: int, m3: int) -> tuple[int, list[tuple[int, int, int]], list[Fraction], list[int]]:
    """rem=2 sharp family: m2 negative clauses sharing 0 (u=-1/m2, a_0=-1) + m3 < m2 positive clauses."""
    clauses: list[tuple[int, int, int]] = []
    for j in range(m2):
        clauses.append((0, 1 + j, 1 + m2 + j))
    p = [1 + j for j in range(m2)]
    q = [1 + m2 + j for j in range(m2)]
    n_extra = 3 * m3 - 2 * m2
    assert n_extra >= 0 and m3 < m2
    next_v = 1 + 2 * m2
    extras = list(range(next_v, next_v + n_extra))
    n = next_v + n_extra
    all_slots = p + q + extras
    for k in range(m3):
        clauses.append(tuple(sorted((all_slots[k], all_slots[k + m3], all_slots[k + 2 * m3]))))
    u = [Fraction(-1, m2)] * m2 + [Fraction(1, m2)] * m3
    a = [-1] + [0] * (n - 1)
    return n, clauses, u, a


# ---------------------------------------------------------------------------
# Module 1: Tight-Gadget & Dual-Gadget Dissection
# ---------------------------------------------------------------------------

def dissect_instance_structure(
    name: str,
    n: int,
    clauses: list[tuple[int, int, int]],
    u: list[Fraction],
    a: list[int],
) -> dict:
    """Exact per-vertex (deg, t_i, a_i, G_i) & per-clause (u_c, leaves) dissection + primal LP."""
    u_norm, a_norm = normalize_u_and_shift_a(n, clauses, u, a)
    gap, phi_val, t_vec = eval_gap_exact(n, clauses, u_norm, a_norm)
    supp_idx = [ci for ci, val in enumerate(u_norm) if val != 0]
    supp_clauses = [clauses[ci] for ci in supp_idx]
    deg = [0] * n
    P_i = [Fraction(0)] * n
    N_i = [Fraction(0)] * n
    M_i = [Fraction(0)] * n
    for ci in supp_idx:
        uc = u_norm[ci]
        for v in clauses[ci]:
            deg[v] += 1
            if uc > 0:
                P_i[v] += uc
            else:
                N_i[v] += -uc
            if abs(uc) > M_i[v]:
                M_i[v] = abs(uc)

    per_vertex = []
    for i in range(n):
        diff = t_vec[i] - a_norm[i]
        gi = Fraction(1, 3) * diff if diff >= 0 else Fraction(2, 3) * (-diff)
        per_vertex.append({
            "v": i,
            "deg_S": deg[i],
            "t_i": str(t_vec[i]),
            "a_i": a_norm[i],
            "G_i": str(gi),
            "P_i": str(P_i[i]),
            "N_i": str(N_i[i]),
            "M_i": str(M_i[i]),
        })

    per_clause = []
    for ci, cl in enumerate(clauses):
        leaves = [v for v in cl if deg[v] == 1 and u_norm[ci] != 0]
        per_clause.append({
            "ci": ci,
            "clause": list(cl),
            "u_c": str(u_norm[ci]),
            "deg1_leaves_in_S": leaves,
            "num_leaves": len(leaves),
        })

    g_hyp = compute_hypergraph_girth(n, supp_clauses) if supp_clauses else 999
    min_exp = exact_min_subset_expansion(supp_clauses) if supp_clauses else Fraction(0)
    primal = verify_primal_lp_z3(n, clauses, a_norm)

    # Check negation (-u, -a) normalized
    u_neg_raw = [-x for x in u_norm]
    a_neg_raw = [-x for x in a_norm]
    u_neg, a_neg = normalize_u_and_shift_a(n, clauses, u_neg_raw, a_neg_raw)
    gap_neg, _, _ = eval_gap_exact(n, clauses, u_neg, a_neg)
    rem_neg = sum(a_neg) % 3
    thresh_neg = tau_threshold(rem_neg) if rem_neg in (1, 2) else Fraction(0)

    # Free Z3 checks for BOTH rem=1 and rem=2
    z3_rem1_chk, _ = z3_check_separates(n, clauses, 1)
    z3_rem2_chk, _ = z3_check_separates(n, clauses, 2)
    z3_rem1_opt = z3_optimize_exact_gap(n, clauses, 1)
    z3_rem2_opt = z3_optimize_exact_gap(n, clauses, 2)
    assert (z3_rem1_chk == "SAT") == z3_rem1_opt["separates"]
    assert (z3_rem2_chk == "SAT") == z3_rem2_opt["separates"]

    return {
        "name": name,
        "n": n,
        "m": len(clauses),
        "clauses": [list(c) for c in clauses],
        "girth_S": g_hyp,
        "min_subset_expansion_exact": str(min_exp),
        "min_subset_expansion_float": round(float(min_exp), 4),
        "canonical_rem": sum(a_norm) % 3,
        "canonical_gap_exact": str(gap),
        "canonical_gap_float": round(float(gap), 6),
        "canonical_phi_exact": str(phi_val),
        "canonical_u": [str(x) for x in u_norm],
        "canonical_a": a_norm,
        "primal_lp": primal,
        "negation_check": {
            "rem_neg": rem_neg,
            "gap_neg_exact": str(gap_neg),
            "threshold_neg": str(thresh_neg),
            "separates_under_negation": gap_neg < thresh_neg if rem_neg in (1, 2) else False,
            "u_neg_norm": [str(x) for x in u_neg],
            "a_neg_norm": a_neg,
        },
        "free_z3_rem1": z3_rem1_opt,
        "free_z3_rem2": z3_rem2_opt,
        "per_vertex": per_vertex,
        "per_clause": per_clause,
    }


def dissect_tight_gadgets() -> list[dict]:
    print("\n" + "=" * 78)
    print("MODULE 1: TIGHT-GADGET & DUAL-GADGET DISSECTION")
    print("=" * 78)
    gadgets: list[tuple[str, int, list[tuple[int, int, int]], list[Fraction], list[int]]] = []

    # 1. (4,7) g=3 beta=7/4
    g47_info = build_g3_4_7_gadget()
    gadgets.append((
        "g3_4_7_gadget",
        7,
        [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5)],
        [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(-1, 3)],
        [1, 0, 0, 0, 0, 0, 0],
    ))
    assert g47_info["min_subset_expansion_exact"] == "7/4"

    # 2. Gadget(m2, m3) for m2 in {3,4,5,6}, m3=m2-1
    for m2 in (3, 4, 5, 6):
        m3 = m2 - 1
        n_g, cls_g, u_g, a_g = get_g4_gadget_raw(m2, m3)
        g4_info = build_g4_m2_m3_gadget(m2, m3)
        assert g4_info["n"] == n_g
        gadgets.append((f"g4_gadget_{m2}_{m3}", n_g, cls_g, u_g, a_g))

    # 3. g=2 (3,5) gadget
    cls_3_5 = [(0, 1, 4), (0, 2, 3), (1, 3, 4)]
    opt_3_5 = z3_optimize_exact_gap(5, cls_3_5, 1)
    gadgets.append((
        "g2_3_5_gadget",
        5,
        cls_3_5,
        [Fraction(x) for x in opt_3_5["u_norm"]],
        opt_3_5["a_norm"],
    ))

    # 4. rem=2 g=3 (5,7) gadget
    cls_5_7 = [(3, 4, 5), (0, 1, 2), (0, 5, 6), (2, 3, 6), (1, 4, 6)]
    gadgets.append((
        "rem2_g3_5_7_gadget",
        7,
        cls_5_7,
        [Fraction(5, 12), Fraction(-11, 24), Fraction(-5, 12), Fraction(-5, 12), Fraction(-5, 12)],
        [-1, -1, -1, 0, 0, 0, -1],
    ))

    # 5. DualGadget(m2, m3) for m2 in {3, 4, 5, 6} (m2=4,m3=3 is the (7,10) gadget)
    for m2 in (3, 4, 5, 6):
        m3 = m2 - 1
        n_d, cls_d, u_d, a_d = build_dual_gadget(m2, m3)
        label = f"dual_gadget_{m2}_{m3}" + ("_7_10" if m2 == 4 else "")
        gadgets.append((label, n_d, cls_d, u_d, a_d))

    # 6. g=2 rem=2 sharp gadgets: (6, 9) at beta=3/2 and (7, 11) at beta=11/7 > 3/2
    gadgets.append((
        "rem2_g2_6_9_gadget",
        9,
        [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 7, 8), (2, 7, 8), (3, 4, 5)],
        [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4), Fraction(-1, 2), Fraction(1, 2), Fraction(-1, 4)],
        [1, 0, 1, 0, 0, 0, 0, 0, 0],
    ))
    gadgets.append((
        "rem2_g2_7_11_gadget",
        11,
        [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 10), (2, 9, 10), (3, 5, 7)],
        [Fraction(-1, 2), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6), Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 6)],
        [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ))

    out = []
    for name, n_g, cls_g, u_g, a_g in gadgets:
        rec = dissect_instance_structure(name, n_g, cls_g, u_g, a_g)
        out.append(rec)
        print(
            f"[{name}] n={rec['n']}, m={rec['m']}, g={rec['girth_S']}, "
            f"exp={rec['min_subset_expansion_exact']} ({rec['min_subset_expansion_float']}), "
            f"rem={rec['canonical_rem']} G={rec['canonical_gap_exact']}, "
            f"neg(rem={rec['negation_check']['rem_neg']}, G={rec['negation_check']['gap_neg_exact']}, sep={rec['negation_check']['separates_under_negation']}), "
            f"free_rem1={rec['free_z3_rem1']['gap_exact']}(sep={rec['free_z3_rem1']['separates']}), "
            f"free_rem2={rec['free_z3_rem2']['gap_exact']}(sep={rec['free_z3_rem2']['separates']})"
        )
    return out


# ---------------------------------------------------------------------------
# Module 2: Adversarial Sharp-Threshold Sweep
# ---------------------------------------------------------------------------

def wl_sig(
    n: int,
    clauses: list[tuple[int, int, int]],
    g_act: int | None = None,
) -> tuple:
    """Deterministic 4-round 1-WL + girth + sorted clause-intersection degree multiset (strong_sig)."""
    v_lbl = [0] * n
    c_lbl = [0] * len(clauses)
    v_adj: list[list[int]] = [[] for _ in range(n)]
    for ci, cl in enumerate(clauses):
        for v in cl:
            v_adj[v].append(ci)
    for _ in range(4):
        c_lbl = [
            int.from_bytes(
                hashlib.blake2b(
                    repr((c_lbl[ci], tuple(sorted(v_lbl[v] for v in cl)))).encode(),
                    digest_size=8,
                ).digest(),
                "little",
            )
            for ci, cl in enumerate(clauses)
        ]
        v_lbl = [
            int.from_bytes(
                hashlib.blake2b(
                    repr((v_lbl[v], tuple(sorted(c_lbl[ci] for ci in v_adj[v])))).encode(),
                    digest_size=8,
                ).digest(),
                "little",
            )
            for v in range(n)
        ]
    if g_act is None:
        g_act = compute_hypergraph_girth(n, clauses)
    c_sets = [set(cl) for cl in clauses]
    inter_degs = tuple(
        sorted(
            tuple(sorted(len(c_sets[i] & c_sets[j]) for j in range(len(clauses)) if j != i))
            for i in range(len(clauses))
        )
    )
    return (n, len(clauses), g_act, inter_degs, tuple(sorted(v_lbl)), tuple(sorted(c_lbl)))


def enumerate_small_m_wl(
    m_max: int,
    min_g: int,
    bnum: int,
    bden: int,
    max_per_level: int = 350,
) -> list[tuple[int, list[tuple[int, int, int]], int]]:
    """Systematic connected WL-class BFS up to m_max clauses passing girth & Hall expansion."""
    levels: dict[int, list[tuple[int, list[tuple[int, int, int]], int]]] = {
        1: [(3, [(0, 1, 2)], 999)]
    }
    for m_cur in range(2, m_max + 1):
        seen = set()
        nxt: list[tuple[int, list[tuple[int, int, int]], int]] = []
        for n_used, clauses, _ in levels[m_cur - 1]:
            cl_set = set(clauses)
            cands: list[tuple[tuple[int, int, int], int]] = []
            for a in range(n_used):
                cands.append(((a, n_used, n_used + 1), n_used + 2))
            for a in range(n_used):
                for b in range(a + 1, n_used):
                    cands.append(((a, b, n_used), n_used + 1))
            for a in range(n_used):
                for b in range(a + 1, n_used):
                    for c in range(b + 1, n_used):
                        cands.append(((a, b, c), n_used))
            for cl, new_n in cands:
                if cl in cl_set:
                    continue
                new_cls = clauses + [cl]
                g_act = compute_hypergraph_girth(new_n, new_cls)
                if g_act < min_g:
                    continue
                if not has_expansion_hall(new_cls, bnum, bden):
                    continue
                sig = wl_sig(new_n, new_cls, g_act)
                if sig not in seen:
                    seen.add(sig)
                    nxt.append((new_n, new_cls, g_act))
                    if len(nxt) >= max_per_level:
                        break
            if len(nxt) >= max_per_level:
                break
        levels[m_cur] = nxt
    out: list[tuple[int, list[tuple[int, int, int]], int]] = []
    for m_cur in range(2, m_max + 1):
        out.extend(levels[m_cur])
    return out


def _compact_clauses(clauses: list[tuple[int, int, int]]) -> tuple[int, list[tuple[int, int, int]]]:
    used = sorted({v for cl in clauses for v in cl})
    mp = {v: i for i, v in enumerate(used)}
    return len(used), [tuple(sorted(mp[v] for v in cl)) for cl in clauses]


def _greedy_extend_hall(
    n_cap: int,
    seed_clauses: list[tuple[int, int, int]],
    min_g: int,
    bnum: int,
    bden: int,
    rng: random.Random,
    m_target: int,
    overlap_bias: float = 0.65,
) -> tuple[int, list[tuple[int, int, int]], int] | None:
    clauses = list(seed_clauses)
    if clauses and compute_hypergraph_girth(n_cap, clauses) < min_g:
        return None
    if clauses and not has_expansion_hall(clauses, bnum, bden):
        return None

    for _ in range(180):
        if len(clauses) >= m_target:
            break
        used = sorted({v for cl in clauses for v in cl})
        if used and rng.random() < overlap_bias and len(used) >= 2:
            # Prefer connecting to existing vertices to create dense cycle pressure
            k_exist = rng.choice([1, 2]) if min_g <= 2 else 1
            if k_exist == 2 and len(used) >= 2 and n_cap >= len(used) + 1:
                a, b = sorted(rng.sample(used, 2))
                c = rng.randrange(n_cap)
                if c in (a, b):
                    continue
                cand = tuple(sorted((a, b, c)))
            else:
                a = rng.choice(used)
                others = [v for v in range(n_cap) if v != a]
                b, c = rng.sample(others, 2)
                cand = tuple(sorted((a, b, c)))
        else:
            cand = tuple(sorted(rng.sample(range(n_cap), 3)))
        if cand in clauses:
            continue
        new_cl = clauses + [cand]
        if compute_hypergraph_girth(n_cap, new_cl) < min_g:
            continue
        if has_expansion_hall(new_cl, bnum, bden):
            clauses = new_cl

    if len(clauses) < 2:
        return None
    nt, ct = _compact_clauses(clauses)
    g_act = compute_hypergraph_girth(nt, ct)
    if g_act < min_g or not has_expansion_hall(ct, bnum, bden):
        return None
    return nt, ct, g_act


def _generate_adversarial_seeds(min_g: int) -> list[tuple[int, list[tuple[int, int, int]]]]:
    seeds: list[tuple[int, list[tuple[int, int, int]]]] = []
    if min_g == 2:
        # Berge 2-cycle, (3,5) g=2 gadget, (6,9) rem=2 beta=3/2, and (7,11) rem=2 beta=11/7
        seeds.append((4, [(0, 1, 2), (0, 1, 3)]))
        seeds.append((5, [(0, 1, 4), (0, 2, 3), (1, 3, 4)]))
        seeds.append((9, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 7, 8), (1, 3, 5), (2, 7, 8)]))
        seeds.append((9, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 7, 8), (2, 7, 8), (3, 4, 5)]))
        seeds.append((11, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (1, 9, 10), (2, 9, 10), (3, 5, 7)]))
    elif min_g == 3:
        # Berge 3-cycle, (4,7) gadget, and DualGadget(3,2), DualGadget(4,3)
        seeds.append((6, [(0, 1, 2), (0, 3, 4), (1, 3, 5)]))
        seeds.append((7, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5)]))
        n32, c32, _, _ = build_dual_gadget(3, 2)
        seeds.append((n32, c32))
        n43, c43, _, _ = build_dual_gadget(4, 3)
        seeds.append((n43, c43))
    else:
        # Berge 4-cycle and Gadget(3,2), Gadget(4,3)
        seeds.append((8, [(0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 5, 7)]))
        n32, c32, _, _ = get_g4_gadget_raw(3, 2)
        seeds.append((n32, c32))
        n43, c43, _, _ = get_g4_gadget_raw(4, 3)
        seeds.append((n43, c43))
    return seeds


def run_sharp_threshold_sweep() -> dict:
    print("\n" + "=" * 78)
    print("MODULE 2: ADVERSARIAL SHARP-THRESHOLD SWEEP (g in {2,3,4}, beta in [1.40..1.85])")
    print("=" * 78)

    beta_grid: list[tuple[str, int, int]] = [
        ("1.40", 7, 5),
        ("1.45", 29, 20),
        ("1.50", 3, 2),
        ("1.57", 157, 100),
        ("1.58", 79, 50),
        ("1.60", 8, 5),
        ("1.65", 33, 20),
        ("1.67", 167, 100),
        ("1.68", 42, 25),
        ("1.70", 17, 10),
        ("1.74", 87, 50),
        ("1.75", 7, 4),
        ("1.76", 44, 25),
        ("1.80", 9, 5),
        ("1.85", 37, 20),
    ]

    rng = random.Random(20261126)
    # Exact Z3 cache keyed by (tuple(clauses), rem)
    z3_cache: dict[tuple[tuple[tuple[int, int, int], ...], int], tuple[str, dict | None]] = {}
    opt_cache: dict[tuple[tuple[tuple[int, int, int], ...], int], dict] = {}
    exp_cache: dict[tuple[tuple[int, int, int], ...], Fraction] = {}

    def cached_z3(nt: int, ct: list[tuple[int, int, int]], rem: int) -> tuple[str, dict | None]:
        key = (tuple(ct), rem)
        if key not in z3_cache:
            z3_cache[key] = z3_check_separates(nt, ct, rem, timeout_ms=4000)
        return z3_cache[key]

    def cached_opt(nt: int, ct: list[tuple[int, int, int]], rem: int) -> dict:
        key = (tuple(ct), rem)
        if key not in opt_cache:
            opt_cache[key] = z3_optimize_exact_gap(nt, ct, rem, timeout_ms=2500)
        return opt_cache[key]

    def cached_exp(ct: list[tuple[int, int, int]]) -> Fraction:
        key = tuple(ct)
        if key not in exp_cache:
            exp_cache[key] = exact_min_subset_expansion(ct)
        return exp_cache[key]

    # Pre-enumerate untruncated small-m WL classes at reference beta thresholds:
    # - g=2: m<=5 at [1.40,1.45]; m<=6 untruncated at [1.50..1.74]; m<=7 untruncated at >=1.75
    # - g=3: m<=6 untruncated at [1.40,1.45]; m<=7 untruncated at >=1.50
    # - g=4: m<=7 untruncated at >=1.40
    base_small_low = {
        2: enumerate_small_m_wl(5, 2, 7, 5, max_per_level=5000),
        3: enumerate_small_m_wl(6, 3, 7, 5, max_per_level=5000),
        4: enumerate_small_m_wl(7, 4, 7, 5, max_per_level=5000),
    }
    base_small_mid = {
        2: enumerate_small_m_wl(6, 2, 3, 2, max_per_level=5000),
        3: enumerate_small_m_wl(7, 3, 3, 2, max_per_level=5000),
        4: base_small_low[4],
    }
    base_small_high = {
        2: enumerate_small_m_wl(7, 2, 7, 4, max_per_level=5000),
        3: base_small_mid[3],
        4: base_small_low[4],
    }

    sweep_rows: list[dict] = []
    # Keep full witnesses keyed by (g_supp, rem) -> list of witnesses
    witnesses_all: dict[tuple[int, int], list[dict]] = {}
    witness_keys_seen: set[tuple[tuple[tuple[int, int, int], ...], int]] = set()
    tightest_non_sep_180: dict[tuple[int, int], dict] = {}
    tightest_non_sep_exp_180: dict[tuple[int, int], Fraction] = {}

    def record_separating_witness(
        nt: int,
        ct: list[tuple[int, int, int]],
        rem: int,
        src: str,
        wit: dict,
    ) -> tuple[Fraction, int]:
        opt_res = cached_opt(nt, ct, rem)
        if opt_res["status"] == "OPTIMAL":
            g_exact = Fraction(opt_res["gap_exact"])
            u_exact = [Fraction(x) for x in opt_res["u_norm"]]
            a_exact = opt_res["a_norm"]
        else:
            a_cand = (
                opt_res["a_norm"]
                if "a_norm" in opt_res and Fraction(opt_res["gap_exact"]) <= wit["gap"]
                else wit["a_norm"]
            )
            u_exact, a_exact, g_exact = polish_fixed_a_z3(nt, ct, a_cand)

        supp_cls = [ct[i] for i, x in enumerate(u_exact) if x != 0]
        assert supp_cls, "Separating witness cannot have empty support"
        g_supp = compute_hypergraph_girth(nt, supp_cls)

        wkey = (tuple(ct), rem)
        if wkey not in witness_keys_seen:
            witness_keys_seen.add(wkey)
            min_exp = cached_exp(supp_cls)
            primal = verify_primal_lp_z3(nt, ct, a_exact)
            assert primal.get("valid") and g_exact == Fraction(primal["primal_gap"]), (
                f"gap_exact {g_exact} != primal_gap {primal.get('primal_gap')}"
            )
            w_rec = {
                "n": nt,
                "m": len(ct),
                "m_supp": len(supp_cls),
                "girth_S": g_supp,
                "min_exp_exact": str(min_exp),
                "min_exp_float": round(float(min_exp), 6),
                "rem": rem,
                "gap_exact": str(g_exact),
                "gap_float": round(float(g_exact), 6),
                "primal_gap_exact": primal.get("primal_gap"),
                "source": src,
                "clauses": [list(c) for c in ct],
                "u_norm": [str(x) for x in u_exact],
                "a_norm": a_exact,
                "primal_lp_separated": primal.get("separated"),
            }
            witnesses_all.setdefault((g_supp, rem), []).append(w_rec)
        return g_exact, g_supp

    for min_g in (2, 3, 4):
        seeds = _generate_adversarial_seeds(min_g)
        for b_str, bnum, bden in beta_grid:
            t0 = time.time()
            beta_frac = Fraction(bnum, bden)
            pool: list[tuple[int, list[tuple[int, int, int]], int, str]] = []
            seen_pool = set()

            def add_to_pool(nt: int, ct: list[tuple[int, int, int]], g_act: int, src: str) -> None:
                key = tuple(ct)
                if key not in seen_pool:
                    seen_pool.add(key)
                    pool.append((nt, ct, g_act, src))

            # (a) Systematic small-m filtered to exact beta
            src_small = (
                base_small_high[min_g]
                if beta_frac >= Fraction(7, 4)
                else (base_small_mid[min_g] if beta_frac >= Fraction(3, 2) else base_small_low[min_g])
            )
            for nt, ct, g_act in src_small:
                if has_expansion_hall(ct, bnum, bden):
                    add_to_pool(nt, ct, g_act, "small_m_wl")

            # (b) Random Hall-filtered (n in [6, 16])
            n_rand = 14 if beta_frac >= Fraction(44, 25) else 8
            n_forced = 10 if beta_frac >= Fraction(44, 25) else 6
            for _ in range(n_rand):
                n_cap = rng.randint(6, 16)
                m_target = max(3, int(n_cap * bden / bnum) + 1)
                res = _greedy_extend_hall(n_cap, [], min_g, bnum, bden, rng, m_target, overlap_bias=0.35)
                if res is not None:
                    add_to_pool(*res, "random_hall")

            # (c) Forced-cycle & gadget-perturbed adversarial topologies
            for s_n, s_cls in seeds:
                if has_expansion_hall(s_cls, bnum, bden) and compute_hypergraph_girth(s_n, s_cls) >= min_g:
                    add_to_pool(s_n, s_cls, compute_hypergraph_girth(s_n, s_cls), "seed_direct")
                for _ in range(n_forced):
                    n_cap = max(s_n + 2, rng.randint(8, 18))
                    # Try both full seed (if expanding) and prefix of seed (to break bottleneck)
                    start_cls = s_cls if has_expansion_hall(s_cls, bnum, bden) else s_cls[:2]
                    if compute_hypergraph_girth(n_cap, start_cls) < min_g:
                        continue
                    m_target = max(len(start_cls) + 1, int(n_cap * bden / bnum) + 1)
                    res = _greedy_extend_hall(n_cap, start_cls, min_g, bnum, bden, rng, m_target, overlap_bias=0.65)
                    if res is not None:
                        add_to_pool(*res, "forced_cycle")

            stats = {
                1: {"tested": 0, "exact_g_tested": 0, "timeouts": 0, "sep_ge": 0, "sep_exact": 0, "min_G": Fraction(2, 3)},
                2: {"tested": 0, "exact_g_tested": 0, "timeouts": 0, "sep_ge": 0, "sep_exact": 0, "min_G": Fraction(1, 3)},
            }

            for nt, ct, g_act, src in pool:
                for rem in (1, 2):
                    st, wit = cached_z3(nt, ct, rem)
                    if st == "UNKNOWN":
                        stats[rem]["timeouts"] += 1
                        continue
                    stats[rem]["tested"] += 1
                    if g_act == min_g:
                        stats[rem]["exact_g_tested"] += 1
                    if st == "SAT" and wit is not None:
                        stats[rem]["sep_ge"] += 1
                        g_exact, g_supp = record_separating_witness(nt, ct, rem, src, wit)
                        if g_supp == min_g:
                            stats[rem]["sep_exact"] += 1
                        if g_exact < stats[rem]["min_G"]:
                            stats[rem]["min_G"] = g_exact
                    elif b_str == "1.80" and 4 <= len(ct) <= 7:
                        cur_exp = cached_exp(ct)
                        prev_exp = tightest_non_sep_exp_180.get((min_g, rem))
                        if prev_exp is None or cur_exp < prev_exp:
                            opt_res = cached_opt(nt, ct, rem)
                            if opt_res["status"] == "OPTIMAL":
                                tightest_non_sep_exp_180[(min_g, rem)] = cur_exp
                                tightest_non_sep_180[(min_g, rem)] = {
                                    "n": nt,
                                    "m": len(ct),
                                    "girth_S": g_act,
                                    "min_exp_exact": str(cur_exp),
                                    "rem": rem,
                                    "gap_exact": opt_res["gap_exact"],
                                    "clauses": [list(c) for c in ct],
                                    "u_norm": opt_res["u_norm"],
                                    "a_norm": opt_res["a_norm"],
                                }

            dt = round(time.time() - t0, 2)
            row = {
                "min_girth": min_g,
                "beta": b_str,
                "beta_exact": f"{bnum}/{bden}",
                "pool_size": len(pool),
                "rem1": {
                    "tested": stats[1]["tested"],
                    "exact_g_tested": stats[1]["exact_g_tested"],
                    "timeouts": stats[1]["timeouts"],
                    "separating_count": stats[1]["sep_ge"],
                    "separating_exact_g": stats[1]["sep_exact"],
                    "min_G_found": str(stats[1]["min_G"]),
                },
                "rem2": {
                    "tested": stats[2]["tested"],
                    "exact_g_tested": stats[2]["exact_g_tested"],
                    "timeouts": stats[2]["timeouts"],
                    "separating_count": stats[2]["sep_ge"],
                    "separating_exact_g": stats[2]["sep_exact"],
                    "min_G_found": str(stats[2]["min_G"]),
                },
                "elapsed_sec": dt,
            }
            sweep_rows.append(row)
            print(
                f"g>={min_g} beta={b_str} (pool={len(pool):4d}): "
                f"rem1 sep={stats[1]['sep_ge']}/{stats[1]['tested']} (exact_g:{stats[1]['sep_exact']}, minG={stats[1]['min_G']}), "
                f"rem2 sep={stats[2]['sep_ge']}/{stats[2]['tested']} (exact_g:{stats[2]['sep_exact']}, minG={stats[2]['min_G']}), "
                f"to=({stats[1]['timeouts']},{stats[2]['timeouts']}) [{dt}s]"
            )

    # Exhaustive untruncated m<=7 WL check at beta=1.57 (157/100) for g>=2, rem=2
    t_exh = time.time()
    wl_157_m7_all = enumerate_small_m_wl(7, 2, 157, 100, max_per_level=15000)
    m7_157_only = [(nt, ct, ga) for nt, ct, ga in wl_157_m7_all if len(ct) == 7]
    exh_to = 0
    exh_sep = 0
    exh_max_exp = Fraction(0)
    for nt, ct, ga in m7_157_only:
        st, wit = cached_z3(nt, ct, 2)
        if st == "UNKNOWN":
            exh_to += 1
        elif st == "SAT" and wit is not None:
            exh_sep += 1
            record_separating_witness(nt, ct, 2, "exhaustive_m7_wl_157", wit)
            exh_max_exp = max(exh_max_exp, cached_exp(ct))
    exh_157_summary = {
        "beta": "157/100",
        "total_classes_m_le_7": len(wl_157_m7_all),
        "m7_classes": len(m7_157_only),
        "rem2_timeouts": exh_to,
        "rem2_separating_m7": exh_sep,
        "max_exp_m7_rem2": str(exh_max_exp),
        "elapsed_sec": round(time.time() - t_exh, 2),
    }
    print(f"[Exhaustive g>=2 m<=7 @ beta=1.57 rem=2] {exh_157_summary}")

    # Summarize observed beta_*(g, rem)
    beta_star_summary: dict[str, dict] = {}
    for g_val in (2, 3, 4):
        for rem in (1, 2):
            w_list = witnesses_all.get((g_val, rem), [])
            # Also include higher-girth separating witnesses that satisfy >= g_val
            w_ge = [w for (ga, r), lst in witnesses_all.items() if ga >= g_val and r == rem for w in lst]
            max_exp_exact = max((Fraction(w["min_exp_exact"]) for w in w_exact_list(w_ge)), default=Fraction(0))
            best_w = None
            if w_ge:
                best_w = max(w_ge, key=lambda w: (Fraction(w["min_exp_exact"]), -Fraction(w["gap_exact"])))
            beta_star_summary[f"g>={g_val}_rem{rem}"] = {
                "total_witnesses_ge_g": len(w_ge),
                "exact_g_witnesses": len(w_list),
                "max_separating_beta_exact": str(max_exp_exact),
                "max_separating_beta_float": round(float(max_exp_exact), 6),
                "tightest_witness": best_w,
            }

    flat_witnesses = [w for lst in witnesses_all.values() for w in lst]
    return {
        "grid_rows": sweep_rows,
        "g2_rem2_m7_157_exhaustive": exh_157_summary,
        "beta_star_observed": beta_star_summary,
        "separating_witnesses": flat_witnesses,
        "tightest_non_separating_180": {f"g>={k[0]}_rem{k[1]}": v for k, v in tightest_non_sep_180.items()},
    }


def w_exact_list(w_ge: list[dict]) -> list[dict]:
    return w_ge


# ---------------------------------------------------------------------------
# Module 3: Mechanism 1 — Leaf Peeling & Core Reduction
# ---------------------------------------------------------------------------

def peel_one_leaf_clause(
    n: int,
    clauses: list[tuple[int, int, int]],
    u: list[Fraction],
    a: list[int],
) -> tuple[bool, dict]:
    """Constructively peel one clause c in supp(u) having >= 2 degree-1 leaves in S.

    Uses the Joint-rem Peeling Lemma (rem in {1, 2}):
      - If (a_p, a_q) = (0, 0): delete c, keep a' = a (Delta G <= 0, rem unchanged).
      - If (a_p, a_q) = (1, 0) & u_c in (0, 1/2]: delete c, a'_p = 0, a'_{v3} = a_{v3} - 1
        (switches rem=1 -> rem=2 with Delta G <= -1/3).
      - If (a_p, a_q) = (-1, 0): delete c, a'_p = 0, a'_{v3} = a_{v3}
        (switches rem=1 -> rem=2 with Delta G <= -1/3).
      - If (a_p, a_q) = (-1, -1) & u_c in (-1/2, 0): delete c, a'_p = a'_q = 0,
        a'_{v3} = a_{v3} + 1 (preserves rem=1 with Delta G <= 0).
    """
    u_norm, a_norm = normalize_u_and_shift_a(n, clauses, u, a)
    g_before, _, _ = eval_gap_exact(n, clauses, u_norm, a_norm)
    rem_before = sum(a_norm) % 3
    assert rem_before in (1, 2)
    assert g_before < tau_threshold(rem_before)

    deg = [0] * n
    for ci, cl in enumerate(clauses):
        if u_norm[ci] != 0:
            for v in cl:
                deg[v] += 1

    target_ci = None
    target_leaves = None
    for ci, cl in enumerate(clauses):
        if u_norm[ci] == 0:
            continue
        leaves = [v for v in cl if deg[v] == 1]
        if len(leaves) >= 2:
            target_ci = ci
            target_leaves = leaves
            break

    if target_ci is None:
        return False, {"peeled": False}

    cl = clauses[target_ci]
    uc = u_norm[target_ci]
    # Pick 2 leaves p, q and remaining vertex v3
    p, q = target_leaves[0], target_leaves[1]
    v3_list = [v for v in cl if v not in (p, q)]
    if len(v3_list) != 1:
        # Degenerate duplicate var clause (not possible for g >= 2)
        raise RuntimeError(f"Non-distinct clause in peeling: {cl}")
    v3 = v3_list[0]

    # Order (p, q) so |a_p| >= |a_q| and a_p comes first if one is 0
    if a_norm[p] == 0 and a_norm[q] != 0:
        p, q = q, p

    u_new = list(u_norm)
    u_new[target_ci] = Fraction(0)
    a_new = list(a_norm)

    ap, aq = a_norm[p], a_norm[q]
    case_label = None
    if ap == 0 and aq == 0:
        case_label = "(0,0)"
    elif rem_before == 1 and ap == 1 and aq == 0 and uc > 0:
        case_label = "(1,0)_rem1_to_rem2"
        a_new[p] = 0
        a_new[v3] -= 1
    elif rem_before == 1 and ap == -1 and aq == 0:
        case_label = "(-1,0)_rem1_to_rem2"
        a_new[p] = 0
    elif rem_before == 1 and ap == -1 and aq == -1 and uc < 0:
        case_label = "(-1,-1)_rem1_to_rem1"
        a_new[p] = 0
        a_new[q] = 0
        a_new[v3] += 1
    else:
        raise AssertionError(
            f"Unexpected separating leaf case: rem={rem_before}, G={g_before}, u_c={uc}, (a_p,a_q)=({ap},{aq})"
        )

    g_after, _, _ = eval_gap_exact(n, clauses, u_new, a_new)
    rem_after = sum(a_new) % 3
    delta_g = g_after - g_before
    assert rem_after in (1, 2), f"Invalid rem_after={rem_after}"
    assert g_after < tau_threshold(rem_after), (
        f"Peeling failed! case={case_label}, G_before={g_before}, G_after={g_after}, rem_after={rem_after}"
    )

    return True, {
        "peeled": True,
        "case": case_label,
        "ci": target_ci,
        "u_c": str(uc),
        "a_p": ap,
        "a_q": aq,
        "rem_before": rem_before,
        "rem_after": rem_after,
        "G_before": str(g_before),
        "G_after": str(g_after),
        "Delta_G": str(delta_g),
        "u_new": u_new,
        "a_new": a_new,
    }


def peel_to_core(
    n: int,
    clauses: list[tuple[int, int, int]],
    u: list[Fraction],
    a: list[int],
) -> dict:
    u_cur, a_cur = normalize_u_and_shift_a(n, clauses, u, a)
    g_init, _, _ = eval_gap_exact(n, clauses, u_cur, a_cur)
    rem_init = sum(a_cur) % 3
    steps = []
    while True:
        ok, info = peel_one_leaf_clause(n, clauses, u_cur, a_cur)
        if not ok:
            break
        u_cur = info["u_new"]
        a_cur = info["a_new"]
        steps.append({k: v for k, v in info.items() if k not in ("u_new", "a_new")})

    g_core, _, _ = eval_gap_exact(n, clauses, u_cur, a_cur)
    rem_core = sum(a_cur) % 3
    supp_clauses = [clauses[ci] for ci, val in enumerate(u_cur) if val != 0]
    deg_core: dict[int, int] = {}
    for cl in supp_clauses:
        for v in cl:
            deg_core[v] = deg_core.get(v, 0) + 1
    v1_core = sum(1 for d in deg_core.values() if d == 1)
    s_len = len(supp_clauses)
    v_len = len(deg_core)
    return {
        "rem_init": rem_init,
        "G_init": str(g_init),
        "steps_peeled": len(steps),
        "steps": steps,
        "rem_core": rem_core,
        "G_core": str(g_core),
        "Delta_G_total": str(g_core - g_init),
        "core_still_separates": g_core < tau_threshold(rem_core),
        "core_S": s_len,
        "core_V": v_len,
        "core_V1": v1_core,
        "core_V1_over_S": round(v1_core / s_len, 4) if s_len else None,
        "core_V_over_S": round(v_len / s_len, 4) if s_len else None,
    }


def _build_m1_synthetics() -> list[tuple[str, int, list[tuple[int, int, int]], list[Fraction], list[int]]]:
    _, cls_d32, u_d32, a_d32 = build_dual_gadget(3, 2)  # n=7, G=0, sum(a)=-1 (rem=2)
    return [
        (
            "synth_ap0_aq0_uc_pos",
            9,
            [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 7, 8)],
            [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(-1, 3), Fraction(1, 12)],
            [1, 0, 0, 0, 0, 0, 0, 0, 0],
        ),
        (
            "synth_ap0_aq0_uc_neg",
            9,
            [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 7, 8)],
            [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(-1, 3), Fraction(-1, 12)],
            [1, 0, 0, 0, 0, 0, 0, 0, 0],
        ),
        (
            "synth_ap1_aq0_uc_half_rem1_to_rem2",
            13,
            [(0, 1, 4), (0, 2, 3), (1, 3, 4), (5, 6, 7), (5, 8, 9), (2, 5, 10), (6, 8, 10), (2, 7, 9), (2, 11, 12)],
            [Fraction(1, 2)] * 3 + [Fraction(1, 3)] * 3 + [Fraction(-1, 3)] * 2 + [Fraction(1, 2)],
            [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0],
        ),
        (
            "synth_apm1_aq0_uc_neg_rem1_to_rem2",
            9,
            cls_d32 + [(6, 7, 8)],
            u_d32 + [Fraction(-1, 6)],
            a_d32 + [-1, 0],
        ),
        (
            "synth_apm1_aq0_uc_pos_rem1_to_rem2",
            9,
            cls_d32 + [(6, 7, 8)],
            u_d32 + [Fraction(1, 12)],
            a_d32 + [-1, 0],
        ),
        (
            "synth_apm1_aqm1_uc_neg_rem1_to_rem1",
            13,
            [(0, 1, 4), (0, 2, 3), (1, 3, 4), (5, 6, 7), (5, 8, 9), (2, 5, 10), (6, 8, 10), (2, 7, 9), (2, 11, 12)],
            [Fraction(1, 2)] * 3 + [Fraction(-1, 3)] * 3 + [Fraction(1, 3)] * 2 + [Fraction(-1, 4)],
            [1, 1, 0, 1, 1, -1, 0, 0, 0, 0, 0, -1, -1],
        ),
    ]


def test_mechanism1_leaf_peeling(gadgets: list[dict], sweep_witnesses: list[dict]) -> dict:
    print("\n" + "=" * 78)
    print("MODULE 3: MECHANISM 1 — LEAF PEELING & CORE REDUCTION")
    print("=" * 78)

    synth_results = []
    for label, n_s, cls_s, u_s, a_s in _build_m1_synthetics():
        res = peel_to_core(n_s, cls_s, u_s, a_s)
        synth_results.append({"label": label, **res})
        print(
            f"[{label}] peeled={res['steps_peeled']}, rem:{res['rem_init']}->{res['rem_core']}, "
            f"G:{res['G_init']}->{res['G_core']} (Delta={res['Delta_G_total']}), "
            f"core_V1/S={res['core_V1_over_S']}, core_V/S={res['core_V_over_S']}"
        )

    # Check g=3, beta=1.74 a_6=-1 counterexample + fixed-rem check on synth_apm1_aq0
    cls_174 = [(0, 1, 4), (0, 2, 3), (1, 2, 6), (2, 4, 5)]
    u_174 = [Fraction(-1, 12), Fraction(1, 3), Fraction(-5, 12), Fraction(1, 12)]
    a_174 = [0, -1, 0, 0, 0, 0, -1]
    g_174, _, _ = eval_gap_exact(7, cls_174, u_174, a_174)
    # Deleting clause 2=(1,2,6) gives remaining clauses [(0,1,4),(0,2,3),(2,4,5)] with rem=1 optimal G:
    rem1_after_del_174 = z3_optimize_exact_gap(7, [(0, 1, 4), (0, 2, 3), (2, 4, 5)], 1)
    rem2_after_del_174 = z3_optimize_exact_gap(7, [(0, 1, 4), (0, 2, 3), (2, 4, 5)], 2)

    # Fixed-rem failure check on DualGadget(3,2) + (6,7,8):
    # On DualGadget(3,2) alone, free rem=1 optimal G vs rem=2 optimal G:
    n_d32, cls_d32, _, _ = build_dual_gadget(3, 2)
    d32_rem1_opt = z3_optimize_exact_gap(n_d32, cls_d32, 1)
    d32_rem2_opt = z3_optimize_exact_gap(n_d32, cls_d32, 2)

    fixed_rem_audit = {
        "g3_beta174_a6_m1": {
            "clauses": [list(c) for c in cls_174],
            "u": [str(x) for x in u_174],
            "a": a_174,
            "G_init": str(g_174),
            "rem_init": sum(a_174) % 3,
            "leaf_6_clause_idx": 2,
            "leaf_6_clause_num_leaves": 1,
            "min_G_rem1_after_deleting_clause2": rem1_after_del_174["gap_exact"],
            "min_G_rem2_after_deleting_clause2": rem2_after_del_174["gap_exact"],
        },
        "dual32_plus_ap_m1_fixed_rem_vs_joint": {
            "base_rem1_opt_G": d32_rem1_opt["gap_exact"],
            "base_rem1_separates": d32_rem1_opt["separates"],
            "base_rem2_opt_G": d32_rem2_opt["gap_exact"],
            "base_rem2_separates": d32_rem2_opt["separates"],
        },
    }
    print(
        f"[Fixed-rem audit] g=3 beta=1.74 a6=-1: G_init={g_174}, after del cl2 -> "
        f"rem1={rem1_after_del_174['gap_exact']}, rem2={rem2_after_del_174['gap_exact']}; "
        f"Dual32 base rem1={d32_rem1_opt['gap_exact']} (sep={d32_rem1_opt['separates']}), "
        f"rem2={d32_rem2_opt['gap_exact']} (sep={d32_rem2_opt['separates']})"
    )

    # Run peel_to_core on all tight gadgets and all Module 2 separating witnesses
    gadget_cores = []
    for g_rec in gadgets:
        u_g = [Fraction(x) for x in g_rec["canonical_u"]]
        a_g = list(g_rec["canonical_a"])
        core = peel_to_core(g_rec["n"], [tuple(c) for c in g_rec["clauses"]], u_g, a_g)
        gadget_cores.append({"name": g_rec["name"], **core})

    witness_cores = []
    total_peeled_steps = 0
    v1_over_s_vals = []
    v_over_s_vals = []
    for w in sweep_witnesses:
        u_w = [Fraction(x) for x in w["u_norm"]]
        a_w = list(w["a_norm"])
        cls_w = [tuple(c) for c in w["clauses"]]
        core = peel_to_core(w["n"], cls_w, u_w, a_w)
        total_peeled_steps += core["steps_peeled"]
        if core["core_V1_over_S"] is not None:
            v1_over_s_vals.append(core["core_V1_over_S"])
        if core["core_V_over_S"] is not None:
            v_over_s_vals.append(core["core_V_over_S"])
        witness_cores.append({
            "girth_S": w["girth_S"],
            "min_exp": w["min_exp_exact"],
            "rem_init": core["rem_init"],
            "rem_core": core["rem_core"],
            "steps_peeled": core["steps_peeled"],
            "G_init": core["G_init"],
            "G_core": core["G_core"],
            "core_V1_over_S": core["core_V1_over_S"],
            "core_V_over_S": core["core_V_over_S"],
            "core_still_separates": core["core_still_separates"],
        })

    print(
        f"[Sweep witnesses peeled] count={len(witness_cores)}, total_steps={total_peeled_steps}, "
        f"all_still_separate={all(c['core_still_separates'] for c in witness_cores)}, "
        f"max(|V1|/|S|)={max(v1_over_s_vals) if v1_over_s_vals else None}, "
        f"max(|V|/|S|)={max(v_over_s_vals) if v_over_s_vals else None}"
    )

    return {
        "synthetic_edge_cases": synth_results,
        "fixed_rem_audit": fixed_rem_audit,
        "gadget_cores": gadget_cores,
        "sweep_witness_cores_summary": {
            "count": len(witness_cores),
            "all_core_still_separates": all(c["core_still_separates"] for c in witness_cores),
            "total_peeled_steps": total_peeled_steps,
            "max_core_V1_over_S": max(v1_over_s_vals) if v1_over_s_vals else None,
            "max_core_V_over_S": max(v_over_s_vals) if v_over_s_vals else None,
            "samples": witness_cores[:20],
        },
    }


# ---------------------------------------------------------------------------
# Module 4: Mechanism 2 — Asymmetric Discharging, M_i Cap, & Lean Inequality Search
# ---------------------------------------------------------------------------

def solve_vertex_agg_lp_exact(beta_num: int, beta_den: int, a_vec: list[int]) -> dict:
    """Exact Z3 LP for aggregated Mechanism 2 system at fixed a_vec."""
    n = len(a_vec)
    opt = z3.Optimize()
    P = z3.Real("P")
    N = z3.Real("N")
    opt.add(P >= 0, N >= 0)
    Pi = [z3.Real(f"Pi_{i}") for i in range(n)]
    Ni = [z3.Real(f"Ni_{i}") for i in range(n)]
    Gpi = [z3.Real(f"Gpi_{i}") for i in range(n)]
    Gmi = [z3.Real(f"Gmi_{i}") for i in range(n)]
    for i in range(n):
        opt.add(Pi[i] >= 0, Pi[i] <= P, Ni[i] >= 0, Ni[i] <= N)
        opt.add(Gpi[i] >= 0, Gmi[i] >= 0)
        opt.add(Pi[i] - Ni[i] == z3.RealVal(a_vec[i]) + 3 * Gpi[i] - z3.Q(3, 2) * Gmi[i])
    opt.add(z3.Sum(Pi) == 3 * P, z3.Sum(Ni) == 3 * N)
    Gp = z3.Sum(Gpi)
    Gm = z3.Sum(Gmi)
    opt.add((2 * beta_num - 3 * beta_den) * (P + N) <= beta_den * (3 * Gp + z3.Q(3, 2) * Gm))
    G = Gp + Gm
    h = opt.minimize(G)
    assert opt.check() == z3.sat
    lo_f = _z3_to_fraction(opt.lower(h))
    hi_f = _z3_to_fraction(opt.upper(h))
    assert lo_f is not None and hi_f is not None and lo_f == hi_f
    mdl = opt.model()
    return {
        "a": a_vec,
        "min_G_exact": str(_z3_to_fraction(mdl.eval(G, model_completion=True))),
        "P": str(_z3_to_fraction(mdl.eval(P, model_completion=True))),
        "N": str(_z3_to_fraction(mdl.eval(N, model_completion=True))),
    }


def evaluate_m2_inequalities_on_instance(
    name: str,
    n: int,
    clauses: list[tuple[int, int, int]],
    u: list[Fraction],
    a: list[int],
    beta_ref: Fraction | None = None,
) -> dict:
    """Compute exact P, N, G+, G-, M_i, M2-A slack, M2-B slack & max feasible beta."""
    u_norm, a_norm = normalize_u_and_shift_a(n, clauses, u, a)
    supp_idx = [ci for ci, x in enumerate(u_norm) if x != 0]
    supp_cls = [clauses[ci] for ci in supp_idx]
    min_exp = exact_min_subset_expansion(supp_cls) if supp_cls else Fraction(0)
    beta = beta_ref if beta_ref is not None else min_exp

    P = sum(x for x in u_norm if x > 0)
    N = sum(-x for x in u_norm if x < 0)
    l1_u = P + N
    t = [Fraction(0)] * n
    P_i = [Fraction(0)] * n
    N_i = [Fraction(0)] * n
    M_i = [Fraction(0)] * n
    for ci in supp_idx:
        uc = u_norm[ci]
        for v in clauses[ci]:
            t[v] += uc
            if uc > 0:
                P_i[v] += uc
            else:
                N_i[v] += -uc
            if abs(uc) > M_i[v]:
                M_i[v] = abs(uc)

    Gp = Fraction(0)
    Gm = Fraction(0)
    rhs_old_sum = Fraction(0)
    rhs_m2b_sum = Fraction(0)
    for i in range(n):
        diff = t[i] - a_norm[i]
        gpi = Fraction(1, 3) * diff if diff > 0 else Fraction(0)
        gmi = Fraction(2, 3) * (-diff) if diff < 0 else Fraction(0)
        Gp += gpi
        Gm += gmi
        base_i = P_i[i] + N_i[i] + 3 * gpi + Fraction(3, 2) * gmi
        rhs_old_sum += base_i
        rhs_m2b_sum += min(2 * M_i[i], base_i)

    G = Gp + Gm
    m2a_lhs = (2 * beta - 3) * l1_u
    m2a_rhs = 3 * Gp + Fraction(3, 2) * Gm
    m2b_lhs = 2 * beta * l1_u
    beta_max_old = rhs_old_sum / (2 * l1_u) if l1_u > 0 else Fraction(0)
    beta_max_m2b = rhs_m2b_sum / (2 * l1_u) if l1_u > 0 else Fraction(0)

    return {
        "name": name,
        "min_exp": str(min_exp),
        "beta_eval": str(beta),
        "P": str(P),
        "N": str(N),
        "l1_u": str(l1_u),
        "G": str(G),
        "Gp": str(Gp),
        "Gm": str(Gm),
        "m2a_lhs": str(m2a_lhs),
        "m2a_rhs": str(m2a_rhs),
        "m2a_holds": m2a_lhs <= m2a_rhs,
        "m2b_lhs": str(m2b_lhs),
        "m2b_rhs": str(rhs_m2b_sum),
        "m2b_holds": m2b_lhs <= rhs_m2b_sum,
        "beta_max_old": str(beta_max_old),
        "beta_max_old_float": round(float(beta_max_old), 6),
        "beta_max_m2b": str(beta_max_m2b),
        "beta_max_m2b_float": round(float(beta_max_m2b), 6),
    }


def _solve_ineq_ladder_lp(
    mode: str,
    rem: int,
    beta_num: int,
    beta_den: int,
    n: int = 8,
) -> dict:
    """Solve exact Z3 MILP/LP for candidate Lean-formalizable Mechanism 2+1+3 relaxations."""
    opt = z3.Optimize()
    opt.set("timeout", 6000)

    if mode in ("L1_M2A", "L2_M2B_umax", "L3_M2B_3slot", "L4_M2B_3slot_NoB2C"):
        P = z3.Real("P")
        N = z3.Real("N")
        umax_p = z3.Real("umax_p")
        umax_n = z3.Real("umax_n")
        umax = z3.Real("umax")
        opt.add(P >= 0, N >= 0, umax_p >= 0, umax_n >= 0, umax >= umax_p, umax >= umax_n, umax <= z3.Q(1, 2))
        opt.add(z3.Or(umax == umax_p, umax == umax_n))
        Pi = [z3.Real(f"Pi_{i}") for i in range(n)]
        Ni = [z3.Real(f"Ni_{i}") for i in range(n)]
        Gpi = [z3.Real(f"Gpi_{i}") for i in range(n)]
        Gmi = [z3.Real(f"Gmi_{i}") for i in range(n)]
        cap = [z3.Real(f"cap_{i}") for i in range(n)]
        ai = [z3.Int(f"ai_{i}") for i in range(n)]
        inp = [z3.Bool(f"inp_{i}") for i in range(n)]
        inn = [z3.Bool(f"inn_{i}") for i in range(n)]
        k = z3.Int("k")
        opt.add(z3.Sum(ai) == 3 * k + rem)
        for i in range(n):
            opt.add(ai[i] >= -2, ai[i] <= 2)
            opt.add(Pi[i] >= 0, Pi[i] <= P, Ni[i] >= 0, Ni[i] <= N)
            opt.add(Gpi[i] >= 0, Gmi[i] >= 0)
            opt.add(Pi[i] - Ni[i] == z3.ToReal(ai[i]) + 3 * Gpi[i] - z3.Q(3, 2) * Gmi[i])
            if mode == "L1_M2A":
                opt.add(cap[i] <= Pi[i] + Ni[i] + 3 * Gpi[i] + z3.Q(3, 2) * Gmi[i])
            else:
                opt.add(cap[i] <= 2 * umax)
                opt.add(cap[i] <= Pi[i] + Ni[i] + 3 * Gpi[i] + z3.Q(3, 2) * Gmi[i])
            if mode in ("L3_M2B_3slot", "L4_M2B_3slot_NoB2C"):
                opt.add(z3.Implies(inp[i], Pi[i] >= umax_p))
                opt.add(z3.Implies(inn[i], Ni[i] >= umax_n))
        if mode in ("L3_M2B_3slot", "L4_M2B_3slot_NoB2C"):
            opt.add(z3.Implies(umax_p > 0, z3.Sum([z3.If(inp[i], 1, 0) for i in range(n)]) >= 3))
            opt.add(z3.Implies(umax_n > 0, z3.Sum([z3.If(inn[i], 1, 0) for i in range(n)]) >= 3))
        if mode == "L4_M2B_3slot_NoB2C":
            for i in range(n):
                for j in range(i + 1, n):
                    opt.add(Pi[i] + Pi[j] <= P + umax_p)
                    opt.add(Ni[i] + Ni[j] <= N + umax_n)
        opt.add(z3.Sum(Pi) == 3 * P, z3.Sum(Ni) == 3 * N)
        opt.add(2 * beta_num * (P + N) <= beta_den * z3.Sum(cap))
        G = z3.Sum(Gpi) + z3.Sum(Gmi)
        h = opt.minimize(G)
        st = opt.check()
        if st != z3.sat:
            return {"mode": mode, "rem": rem, "beta": f"{beta_num}/{beta_den}", "status": str(st)}
        lo_f, hi_f = _z3_to_fraction(opt.lower(h)), _z3_to_fraction(opt.upper(h))
        exact_opt = lo_f is not None and hi_f is not None and lo_f == hi_f
        mdl = opt.model()
        g_val = _z3_to_fraction(mdl.eval(G, model_completion=True))
        assert g_val is not None
        return {
            "mode": mode,
            "rem": rem,
            "beta": f"{beta_num}/{beta_den}",
            "status": "OPTIMAL" if exact_opt else "BOUNDED_TIMEOUT",
            "min_G_exact": str(g_val),
            "min_G_float": round(float(g_val), 6),
            "implies_tau": g_val >= tau_threshold(rem) if exact_opt else False,
            "P": str(_z3_to_fraction(mdl.eval(P, model_completion=True))),
            "N": str(_z3_to_fraction(mdl.eval(N, model_completion=True))),
        }

    # L5_NoBerge3Cycle_2hop_3part (around a_0 >= 1 or a_0 <= -1)
    assert mode in ("L5_NoB3C_2hop_pos_center", "L5_NoB3C_2hop_neg_center", "L6_NoB3C_2hop_single_scale")
    P0 = z3.Real("P0")
    N0 = z3.Real("N0")
    P_ext = z3.Real("P_ext")
    N_ext = z3.Real("N_ext")
    PW_ext = z3.Real("PW_ext")
    NW = z3.Real("NW")
    Gp0 = z3.Real("Gp0")
    Gm0 = z3.Real("Gm0")
    GpW = z3.Real("GpW")
    GmW = z3.Real("GmW")
    GpR = z3.Real("GpR")
    GmR = z3.Real("GmR")
    opt.add(P0 >= 0, N0 >= 0, P_ext >= 0, N_ext >= 0, PW_ext >= 0, NW >= 0)
    opt.add(Gp0 >= 0, Gm0 >= 0, GpW >= 0, GmW >= 0, GpR >= 0, GmR >= 0)

    a0_val: int | None = None
    note_str: str | None = None

    if mode == "L5_NoB3C_2hop_pos_center":
        # Single-nonzero center model (a_i = 0 on W^+ U Rest): rem=1 <-> a0=1, rem=2 <-> a0=2.
        # Multi-vertex a_R != 0 configurations (e.g. a0=1, a_R=1 for rem=2) lie outside single-center L5.
        a0_val = 1 if rem == 1 else 2
        note_str = (
            f"Single-nonzero center (a_i=0 outside v0): a0={a0_val} (rem={rem}); "
            "multi-vertex rem=2 (a0=1, a_R=1) is outside single-center L5."
        )
        opt.add(P0 - N0 == z3.RealVal(a0_val) + 3 * Gp0 - z3.Q(3, 2) * Gm0)
        opt.add(2 * P0 + PW_ext - NW == 3 * GpW - z3.Q(3, 2) * GmW)
        opt.add(PW_ext <= P_ext, NW <= N_ext)
        PR = 3 * P_ext - PW_ext
        NR = 2 * N0 + 3 * N_ext - NW
        opt.add(PR >= 0, NR >= 0)
        opt.add(PR - NR == 3 * GpR - z3.Q(3, 2) * GmR)
    elif mode == "L5_NoB3C_2hop_neg_center":
        a0_val = -1 if rem == 2 else -2
        note_str = f"Single-nonzero negative center (a_i=0 outside v0): a0={a0_val} (rem={rem})."
        opt.add(P0 - N0 == z3.RealVal(a0_val) + 3 * Gp0 - z3.Q(3, 2) * Gm0)
        # 2-hop negative neighborhood W- around v0: every external clause hits <= 1 vertex of W-
        opt.add(PW_ext - (2 * N0 + NW) == 3 * GpW - z3.Q(3, 2) * GmW)
        opt.add(PW_ext <= P_ext, NW <= N_ext)
        PR = 2 * P0 + 3 * P_ext - PW_ext
        NR = 3 * N_ext - NW
        opt.add(PR >= 0, NR >= 0)
        opt.add(PR - NR == 3 * GpR - z3.Q(3, 2) * GmR)
    else:
        # L6: Sound Single-scale (|u_c| = u0) NoBerge3Cycle around a0=1 with explicit V_R^-:
        # |V(S)| <= u0 + 2*P0 + (3*P_ext - PW_ext) + V_R^- * u0, and N_{R-} >= V_R^- * u0.
        a0_val = 1
        note_str = "Sound single-scale continuous L6 with explicit V_R^- negative-only Rest vertices."
        u0 = z3.Real("u0")
        v_Rm_u0 = z3.Real("v_Rm_u0")  # |V_R^-| * u0 >= 0
        N_Rm = z3.Real("N_Rm")
        N_Rp = z3.Real("N_Rp")
        GmRm = z3.Real("GmRm")
        opt.add(u0 > 0, u0 <= z3.Q(1, 2), v_Rm_u0 >= 0, N_Rm >= 0, N_Rp >= 0, GmRm >= 0)
        opt.add(P0 >= 2 * u0)
        opt.add(P0 - N0 == 1 + 3 * Gp0 - z3.Q(3, 2) * Gm0)
        opt.add(2 * P0 + PW_ext - NW == 3 * GpW - z3.Q(3, 2) * GmW)
        opt.add(PW_ext <= P_ext, NW <= N_ext)
        PR = 3 * P_ext - PW_ext
        NR = 2 * N0 + 3 * N_ext - NW
        opt.add(PR >= 0, NR == N_Rp + N_Rm, N_Rm >= v_Rm_u0)
        opt.add(PR - N_Rp == 3 * GpR - z3.Q(3, 2) * GmR)
        opt.add(GmRm == z3.Q(2, 3) * N_Rm)
        # Sound single-scale Hall expansion: |V(S)| >= beta * |S|
        opt.add(beta_den * (u0 + 2 * P0 + (3 * P_ext - PW_ext) + v_Rm_u0) >= beta_num * (P0 + N0 + P_ext + N_ext))
        GmR = GmR + GmRm

    P = P0 + P_ext
    N = N0 + N_ext
    Gp = Gp0 + GpW + GpR
    Gm = Gm0 + GmW + GmR
    opt.add((2 * beta_num - 3 * beta_den) * (P + N) <= beta_den * (3 * Gp + z3.Q(3, 2) * Gm))
    G = Gp + Gm
    h = opt.minimize(G)
    st = opt.check()
    if st != z3.sat:
        return {"mode": mode, "rem": rem, "beta": f"{beta_num}/{beta_den}", "status": str(st)}
    lo_f, hi_f = _z3_to_fraction(opt.lower(h)), _z3_to_fraction(opt.upper(h))
    exact_opt = lo_f is not None and hi_f is not None and lo_f == hi_f
    mdl = opt.model()
    g_val = _z3_to_fraction(mdl.eval(G, model_completion=True))
    assert g_val is not None
    res_dict = {
        "mode": mode,
        "rem": rem,
        "a0_value": a0_val,
        "beta": f"{beta_num}/{beta_den}",
        "status": "OPTIMAL" if exact_opt else "BOUNDED_TIMEOUT",
        "min_G_exact": str(g_val),
        "min_G_float": round(float(g_val), 6),
        "implies_tau": g_val >= tau_threshold(rem) if exact_opt else False,
        "P0": str(_z3_to_fraction(mdl.eval(P0, model_completion=True))),
        "P_ext": str(_z3_to_fraction(mdl.eval(P_ext, model_completion=True))),
        "N0": str(_z3_to_fraction(mdl.eval(N0, model_completion=True))),
        "N_ext": str(_z3_to_fraction(mdl.eval(N_ext, model_completion=True))),
    }
    if note_str is not None:
        res_dict["note"] = note_str
    return res_dict


def solve_l6_sound_1scale_ablation(
    beta_num: int,
    beta_den: int,
    a0_val: int,
    integer_counts: bool,
    leaf_s0: bool,
    ext_subset_exp: bool = False,
) -> dict:
    """Linear s-scaled (s = 1/u0 >= 2) sound L6 with V_R^- testing G < 2/3 (rem=1)."""
    def check_bound(bound_frac: Fraction, strict: bool) -> tuple[str, Fraction | None, dict | None]:
        sol = z3.Solver()
        sol.set("timeout", 4000)
        s = z3.Real("s")
        sol.add(s >= 2)
        if integer_counts:
            m1, m0n, m3, m2 = z3.Ints("m1 m0n m3 m2")
            v_Rm = z3.Int("v_Rm")
        else:
            m1, m0n, m3, m2 = z3.Reals("m1 m0n m3 m2")
            v_Rm = z3.Real("v_Rm")
        mPW, mNW = z3.Reals("mPW mNW")
        sN_Rm, sN_Rp = z3.Reals("sN_Rm sN_Rp")
        sGp0, sGm0, sGpW, sGmW, sGpRp, sGmRp = z3.Reals("sGp0 sGm0 sGpW sGmW sGpRp sGmRp")
        sol.add(m1 >= 0, m0n >= 0, m3 >= 0, m2 >= 0, mPW >= 0, mNW >= 0, v_Rm >= 0, sN_Rm >= 0, sN_Rp >= 0)
        sol.add(sGp0 >= 0, sGm0 >= 0, sGpW >= 0, sGmW >= 0, sGpRp >= 0, sGmRp >= 0)
        sol.add(mPW <= m3, mNW <= m2)
        sol.add(m1 - m0n == a0_val * s + 3 * sGp0 - z3.Q(3, 2) * sGm0)
        if a0_val > 0:
            sol.add(2 * m1 + mPW - mNW == 3 * sGpW - z3.Q(3, 2) * sGmW)
            sPR = 3 * m3 - mPW
            sNR = 2 * m0n + 3 * m2 - mNW
            sol.add(sPR >= 0, sNR == sN_Rp + sN_Rm, sN_Rm >= v_Rm)
            sol.add(sPR - sN_Rp == 3 * sGpRp - z3.Q(3, 2) * sGmRp)
            sGmRm = z3.Q(2, 3) * sN_Rm
            sGp = sGp0 + sGpW + sGpRp
            sGm = sGm0 + sGmW + sGmRp + sGmRm
            sol.add(beta_den * (1 + 2 * m1 + (3 * m3 - mPW) + v_Rm) >= beta_num * (m1 + m0n + m3 + m2))
            if ext_subset_exp:
                sol.add(beta_den * (1 + 2 * m0n + 3 * m3 + v_Rm) >= beta_num * (m0n + m3 + m2))
            if leaf_s0:
                sol.add(mPW + mNW >= m1)
        else:
            sol.add(mPW - (2 * m0n + mNW) == 3 * sGpW - z3.Q(3, 2) * sGmW)
            sPR = 2 * m1 + 3 * m3 - mPW
            sNR = 3 * m2 - mNW
            sol.add(sPR >= 0, sNR >= 0, sNR == sN_Rp + sN_Rm, sN_Rm >= v_Rm)
            sol.add(sPR - sN_Rp == 3 * sGpRp - z3.Q(3, 2) * sGmRp)
            sGmRm = z3.Q(2, 3) * sN_Rm
            sGp = sGp0 + sGpW + sGpRp
            sGm = sGm0 + sGmW + sGmRp + sGmRm
            sol.add(beta_den * (1 + 2 * m0n + 2 * m1 + (3 * m3 - mPW) + v_Rm) >= beta_num * (m1 + m0n + m3 + m2))
            if ext_subset_exp:
                sol.add(beta_den * (1 + 2 * m1 + 3 * m3 + v_Rm) >= beta_num * (m1 + m3 + m2))

        sol.add((2 * beta_num - 3 * beta_den) * (m1 + m0n + m3 + m2) <= beta_den * (3 * sGp + z3.Q(3, 2) * sGm))
        sG = sGp + sGm
        q = z3.Q(bound_frac.numerator, bound_frac.denominator)
        sol.add(sG < q * s if strict else sG <= q * s)
        st = sol.check()
        if st != z3.sat:
            return ("UNSAT" if st == z3.unsat else "UNKNOWN"), None, None
        mdl = sol.model()
        sv = _z3_to_fraction(mdl.eval(s, model_completion=True))
        sgv = _z3_to_fraction(mdl.eval(sG, model_completion=True))
        assert sv is not None and sgv is not None
        gv = sgv / sv
        wit_info = {
            "u0": str(Fraction(1, 1) / sv),
            "m1": str(_z3_to_fraction(mdl.eval(m1, model_completion=True))),
            "m0n": str(_z3_to_fraction(mdl.eval(m0n, model_completion=True))),
            "m3": str(_z3_to_fraction(mdl.eval(m3, model_completion=True))),
            "m2": str(_z3_to_fraction(mdl.eval(m2, model_completion=True))),
            "v_Rm": str(_z3_to_fraction(mdl.eval(v_Rm, model_completion=True))),
        }
        return "SAT", gv, wit_info

    st, gv, info = check_bound(Fraction(2, 3), strict=True)
    if st != "SAT" or gv is None:
        return {
            "scale_mode": "1_scale",
            "beta": f"{beta_num}/{beta_den}",
            "a0": a0_val,
            "integer_counts": integer_counts,
            "leaf_s0": leaf_s0,
            "ext_subset_exp": ext_subset_exp,
            "status_G_lt_2_3": st,
            "closed_ge_2_3": st == "UNSAT",
        }
    lo, hi = Fraction(0), gv
    best_info = info
    for _ in range(18):
        if hi - lo <= Fraction(1, 2000):
            break
        mid = (lo + hi) / 2
        stm, gm, im = check_bound(mid, strict=False)
        if stm == "SAT" and gm is not None:
            hi, best_info = gm, im
        elif stm == "UNSAT":
            lo = mid
        else:
            break
    return {
        "scale_mode": "1_scale",
        "beta": f"{beta_num}/{beta_den}",
        "a0": a0_val,
        "integer_counts": integer_counts,
        "leaf_s0": leaf_s0,
        "ext_subset_exp": ext_subset_exp,
        "status_G_lt_2_3": "SAT",
        "closed_ge_2_3": False,
        "approx_min_G": str(hi),
        "approx_min_G_float": round(float(hi), 6),
        "sample_witness": best_info,
    }


def solve_l6_sound_2scale_ablation(
    u_hi: Fraction,
    u_lo: Fraction,
    lvl_s_hi: bool,
    leaf_s0: bool,
    beta_num: int = 9,
    beta_den: int = 5,
    a0_val: int = 1,
) -> dict:
    """Sound 2-scale (u_hi > u_lo > 0) integer-count L6 with R^+=(R^+_1, R^+_2), v_R_plo_nhi, and V_R^-."""
    assert a0_val in (1, -2), f"Unsupported a0_val={a0_val} in 2-scale L6"
    opt = z3.Optimize()
    opt.set("timeout", 4000)
    m1_h, m0n_h, m3_h, m2_h = z3.Ints("m1_h m0n_h m3_h m2_h")
    m1_l, m0n_l, m3_l, m2_l = z3.Ints("m1_l m0n_l m3_l m2_l")
    pw_hh, pw_hl, nw_hh, nw_hl = z3.Ints("pw_hh pw_hl nw_hh nw_hl")
    pw_lh, pw_ll, nw_lh, nw_ll = z3.Ints("pw_lh pw_ll nw_lh nw_ll")
    v_Rm_h, v_Rm_l, v_h_wl, v_R_plo_nhi = z3.Ints("v_Rm_h v_Rm_l v_h_wl v_R_plo_nhi")
    for v in (
        m1_h, m0n_h, m3_h, m2_h, m1_l, m0n_l, m3_l, m2_l,
        pw_hh, pw_hl, nw_hh, nw_hl, pw_lh, pw_ll, nw_lh, nw_ll,
        v_Rm_h, v_Rm_l, v_h_wl, v_R_plo_nhi,
    ):
        opt.add(v >= 0)
    pw_h = pw_hh + pw_hl
    nw_h = nw_hh + nw_hl
    pw_l = pw_lh + pw_ll
    nw_l = nw_lh + nw_ll
    opt.add(pw_h <= m3_h, nw_h <= m2_h, pw_l <= m3_l, nw_l <= m2_l)
    opt.add(m1_h + m0n_h + m3_h + m2_h >= 1)

    uh = z3.Q(u_hi.numerator, u_hi.denominator)
    ul = z3.Q(u_lo.numerator, u_lo.denominator)
    P0 = uh * m1_h + ul * m1_l
    N0 = uh * m0n_h + ul * m0n_l
    P_ext = uh * m3_h + ul * m3_l
    N_ext = uh * m2_h + ul * m2_l

    Gp0, Gm0, GpWh, GmWh, GpWl1, GmWl1, GpWl2, GmWl2, GpRp1, GmRp1, GpRp2, GmRp2 = z3.Reals(
        "Gp0 Gm0 GpWh GmWh GpWl1 GmWl1 GpWl2 GmWl2 GpRp1 GmRp1 GpRp2 GmRp2"
    )
    N_Rm, P_Rp1, P_Rp2, N_Rp1, N_Rp2 = z3.Reals("N_Rm P_Rp1 P_Rp2 N_Rp1 N_Rp2")
    PW_wl1, PW_wl2, NW_wl1, NW_wl2 = z3.Reals("PW_wl1 PW_wl2 NW_wl1 NW_wl2")
    for v in (
        Gp0, Gm0, GpWh, GmWh, GpWl1, GmWl1, GpWl2, GmWl2,
        GpRp1, GmRp1, GpRp2, GmRp2, N_Rm, P_Rp1, P_Rp2, N_Rp1, N_Rp2,
        PW_wl1, PW_wl2, NW_wl1, NW_wl2,
    ):
        opt.add(v >= 0)

    opt.add(P0 - N0 == a0_val + 3 * Gp0 - z3.Q(3, 2) * Gm0)
    opt.add(PW_wl1 + PW_wl2 == uh * pw_hl + ul * pw_ll)
    opt.add(NW_wl1 + NW_wl2 == uh * nw_hl + ul * nw_ll)

    if a0_val > 0:
        # 2-hop positive neighborhood W^+ = W_h^+ U W_l^+
        opt.add(2 * uh * m1_h + (uh * pw_hh + ul * pw_lh) - (uh * nw_hh + ul * nw_lh) == 3 * GpWh - z3.Q(3, 2) * GmWh)
        opt.add(v_h_wl <= 2 * m1_l, v_h_wl <= nw_hl)
        opt.add(NW_wl1 >= uh * v_h_wl)
        opt.add(ul * v_h_wl + PW_wl1 - NW_wl1 == 3 * GpWl1 - z3.Q(3, 2) * GmWl1)
        opt.add(ul * (2 * m1_l - v_h_wl) + PW_wl2 - NW_wl2 == 3 * GpWl2 - z3.Q(3, 2) * GmWl2)

        PR = 3 * P_ext - (uh * pw_h + ul * pw_l)
        NR = 2 * N0 + 3 * N_ext - (uh * nw_h + ul * nw_l)
        opt.add(v_R_plo_nhi <= 3 * m3_l - pw_l)
        opt.add(v_R_plo_nhi + v_Rm_h <= 2 * m0n_h + 3 * m2_h - nw_hh - nw_hl)
        opt.add(v_Rm_l <= 2 * m0n_l + 3 * m2_l - nw_lh - nw_ll)
    else:
        # 2-hop negative neighborhood W^- = W_h^- U W_l^-
        opt.add((uh * pw_hh + ul * pw_lh) - (2 * uh * m0n_h + uh * nw_hh + ul * nw_lh) == 3 * GpWh - z3.Q(3, 2) * GmWh)
        opt.add(v_h_wl <= 2 * m0n_l, v_h_wl <= pw_hl)
        opt.add(PW_wl1 >= uh * v_h_wl)
        opt.add(PW_wl1 - (ul * v_h_wl + NW_wl1) == 3 * GpWl1 - z3.Q(3, 2) * GmWl1)
        opt.add(PW_wl2 - (ul * (2 * m0n_l - v_h_wl) + NW_wl2) == 3 * GpWl2 - z3.Q(3, 2) * GmWl2)

        PR = 2 * P0 + 3 * P_ext - (uh * pw_h + ul * pw_l)
        NR = 3 * N_ext - (uh * nw_h + ul * nw_l)
        opt.add(v_R_plo_nhi <= 2 * m1_l + 3 * m3_l - pw_lh - pw_ll)
        opt.add(v_R_plo_nhi + v_Rm_h <= 3 * m2_h - nw_hh - nw_hl)
        opt.add(v_Rm_l <= 3 * m2_l - nw_lh - nw_ll)

    # Split R^+ into R^+_1 (P_{hi,v}=0, P_{lo,v}>0, N_{hi,v}>0) and R^+_2 = R^+ \ R^+_1
    opt.add(PR >= 0, NR >= 0, PR == P_Rp1 + P_Rp2, NR == N_Rp1 + N_Rp2 + N_Rm)
    opt.add(P_Rp1 >= ul * v_R_plo_nhi, N_Rp1 >= uh * v_R_plo_nhi)
    opt.add(N_Rm >= uh * v_Rm_h + ul * v_Rm_l)
    opt.add(P_Rp1 - N_Rp1 == 3 * GpRp1 - z3.Q(3, 2) * GmRp1)
    opt.add(P_Rp2 - N_Rp2 == 3 * GpRp2 - z3.Q(3, 2) * GmRp2)
    GmRm = z3.Q(2, 3) * N_Rm

    Gp = Gp0 + GpWh + GpWl1 + GpWl2 + GpRp1 + GpRp2
    Gm = Gm0 + GmWh + GmWl1 + GmWl2 + GmRp1 + GmRp2 + GmRm
    G = Gp + Gm

    if a0_val > 0:
        opt.add(
            beta_den * (1 + 2 * (m1_h + m1_l) + (3 * m3_h - pw_h) + (3 * m3_l - pw_l) + v_Rm_h + v_Rm_l)
            >= beta_num * (m1_h + m0n_h + m3_h + m2_h + m1_l + m0n_l + m3_l + m2_l)
        )
        if lvl_s_hi:
            opt.add(
                beta_den * (1 + 2 * m1_h + (3 * m3_h - pw_hh) + v_Rm_h + v_h_wl + v_R_plo_nhi)
                >= beta_num * (m1_h + m0n_h + m3_h + m2_h)
            )
            opt.add(v_Rm_h + v_h_wl + v_R_plo_nhi <= 2 * m0n_h + 3 * m2_h - nw_hh)
        if leaf_s0:
            opt.add(pw_hh + pw_lh + nw_hh + nw_lh >= m1_h)
            opt.add(pw_hl + pw_ll + nw_hl + nw_ll >= m1_l)
    else:
        opt.add(
            beta_den * (1 + 2 * (m0n_h + m0n_l) + 2 * (m1_h + m1_l) + (3 * m3_h - pw_h) + (3 * m3_l - pw_l) + v_Rm_h + v_Rm_l)
            >= beta_num * (m1_h + m0n_h + m3_h + m2_h + m1_l + m0n_l + m3_l + m2_l)
        )
        if lvl_s_hi:
            opt.add(
                beta_den * (1 + 2 * m0n_h + 2 * m1_h + (3 * m3_h - pw_h) + v_Rm_h + v_h_wl + v_R_plo_nhi)
                >= beta_num * (m1_h + m0n_h + m3_h + m2_h)
            )
        if leaf_s0:
            opt.add(pw_hh + pw_lh + nw_hh + nw_lh >= m0n_h)
            opt.add(pw_hl + pw_ll + nw_hl + nw_ll >= m0n_l)

    opt.add((2 * beta_num - 3 * beta_den) * (P0 + N0 + P_ext + N_ext) <= beta_den * (3 * Gp + z3.Q(3, 2) * Gm))
    opt.add(G < z3.Q(2, 3))
    opt.minimize(G)
    st = opt.check()
    if st == z3.sat:
        mdl = opt.model()
        g_val = _z3_to_fraction(mdl.eval(G, model_completion=True))
        wit_summary = {
            "m1_h": int(mdl.eval(m1_h, model_completion=True).as_long()),
            "m0n_h": int(mdl.eval(m0n_h, model_completion=True).as_long()),
            "m3_h": int(mdl.eval(m3_h, model_completion=True).as_long()),
            "m2_h": int(mdl.eval(m2_h, model_completion=True).as_long()),
            "m1_l": int(mdl.eval(m1_l, model_completion=True).as_long()),
            "m0n_l": int(mdl.eval(m0n_l, model_completion=True).as_long()),
            "m3_l": int(mdl.eval(m3_l, model_completion=True).as_long()),
            "m2_l": int(mdl.eval(m2_l, model_completion=True).as_long()),
            "v_R_plo_nhi": int(mdl.eval(v_R_plo_nhi, model_completion=True).as_long()),
            "v_Rm_h": int(mdl.eval(v_Rm_h, model_completion=True).as_long()),
            "v_h_wl": int(mdl.eval(v_h_wl, model_completion=True).as_long()),
            "P_Rp1": str(_z3_to_fraction(mdl.eval(P_Rp1, model_completion=True))),
            "N_Rp1": str(_z3_to_fraction(mdl.eval(N_Rp1, model_completion=True))),
        }
        return {
            "u_hi": str(u_hi),
            "u_lo": str(u_lo),
            "a0": a0_val,
            "lvl_s_hi": lvl_s_hi,
            "leaf_s0": leaf_s0,
            "status_G_lt_2_3": "SAT",
            "min_G_exact": str(g_val),
            "min_G_float": round(float(g_val), 6),
            "witness_summary": wit_summary,
        }
    return {
        "u_hi": str(u_hi),
        "u_lo": str(u_lo),
        "a0": a0_val,
        "lvl_s_hi": lvl_s_hi,
        "leaf_s0": leaf_s0,
        "status_G_lt_2_3": "UNSAT" if st == z3.unsat else str(st).upper(),
    }


def test_mechanism2_asymmetric_discharging(
    gadgets: list[dict],
    sweep_res: dict,
) -> dict:
    print("\n" + "=" * 78)
    print("MODULE 4: MECHANISM 2 — ASYMMETRIC DISCHARGING, M_i CAP & LEAN LP LADDER")
    print("=" * 78)

    # 1. Exact vertex-level LP lower bounds at beta=9/5
    lp_witnesses = [
        solve_vertex_agg_lp_exact(9, 5, [-1, -1, 0, 0, 0, 0]),
        solve_vertex_agg_lp_exact(9, 5, [1, 0, 0, 0, 0, 0]),
        solve_vertex_agg_lp_exact(9, 5, [-1, 0, 0, 0, 0, 0]),
        solve_vertex_agg_lp_exact(9, 5, [1, 1, 0, 0, 0, 0]),
    ]
    for w in lp_witnesses:
        print(f"[Vertex Agg LP beta=9/5] a={w['a']} -> min_G={w['min_G_exact']}, P={w['P']}, N={w['N']}")

    # 2. Exact algebraic counterexamples to non-aggregated vertex flow
    # rem=1: P=1/6, N=1/2, G=1/3, a=[-1,-1,0,0,0]
    ex1 = {
        "rem": 1,
        "P": Fraction(1, 6),
        "N": Fraction(1, 2),
        "a": [-1, -1, 0, 0, 0],
        "P_i": [Fraction(0), Fraction(0), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6)],
        "N_i": [Fraction(1, 2), Fraction(1, 2), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6)],
        "fp": [Fraction(0), Fraction(0), Fraction(1), Fraction(1), Fraction(1)],
        "fn": [Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        "beta_test": Fraction(9, 5),
    }
    ex1_G = sum(
        Fraction(1, 3) * (ex1["P_i"][i] - ex1["N_i"][i] - ex1["a"][i])
        if ex1["P_i"][i] - ex1["N_i"][i] >= ex1["a"][i]
        else Fraction(2, 3) * (ex1["a"][i] - ex1["P_i"][i] + ex1["N_i"][i])
        for i in range(5)
    )
    ex1_flow_p = sum(ex1["fp"][i] * min(Fraction(1, 2), ex1["P_i"][i]) for i in range(5))
    ex1_flow_n = sum(ex1["fn"][i] * min(Fraction(1, 2), ex1["N_i"][i]) for i in range(5))
    assert ex1_G == Fraction(1, 3)
    assert ex1_flow_p >= ex1["beta_test"] * ex1["P"] and ex1_flow_n >= ex1["beta_test"] * ex1["N"]

    ex2 = {
        "rem": 2,
        "P": Fraction(1, 3),
        "N": Fraction(1, 2),
        "a": [-1, 0, 0, 0, 0, 0],
        "P_i": [Fraction(0)] + [Fraction(1, 5)] * 5,
        "N_i": [Fraction(1, 2)] + [Fraction(1, 5)] * 5,
        "fp": [Fraction(0)] + [Fraction(3, 5)] * 5,
        "fn": [Fraction(1)] + [Fraction(2, 5)] * 5,
        "beta_test": Fraction(9, 5),
    }
    ex2_G = sum(
        Fraction(1, 3) * (ex2["P_i"][i] - ex2["N_i"][i] - ex2["a"][i])
        if ex2["P_i"][i] - ex2["N_i"][i] >= ex2["a"][i]
        else Fraction(2, 3) * (ex2["a"][i] - ex2["P_i"][i] + ex2["N_i"][i])
        for i in range(6)
    )
    ex2_flow_p = sum(ex2["fp"][i] * min(Fraction(1, 2), ex2["P_i"][i]) for i in range(6))
    ex2_flow_n = sum(ex2["fn"][i] * min(Fraction(1, 2), ex2["N_i"][i]) for i in range(6))
    assert ex2_G == Fraction(1, 6)
    assert ex2_flow_p == ex2["beta_test"] * ex2["P"] and ex2_flow_n == ex2["beta_test"] * ex2["N"]

    alg_counterexamples = {
        "rem1_nonagg_counterexample": {
            "P": "1/6", "N": "1/2", "G": str(ex1_G), "tau": "2/3",
            "flow_P": str(ex1_flow_p), "req_P_at_1_8": str(ex1["beta_test"] * ex1["P"]),
            "flow_N": str(ex1_flow_n), "req_N_at_1_8": str(ex1["beta_test"] * ex1["N"]),
            "verified": True,
        },
        "rem2_nonagg_counterexample": {
            "P": "1/3", "N": "1/2", "G": str(ex2_G), "tau": "1/3",
            "flow_P": str(ex2_flow_p), "req_P_at_1_8": str(ex2["beta_test"] * ex2["P"]),
            "flow_N": str(ex2_flow_n), "req_N_at_1_8": str(ex2["beta_test"] * ex2["N"]),
            "verified": True,
        },
    }

    # 3. Audit M2-A & M2-B on all tight gadgets + sweep witnesses + tightest non-sep 1.80 instances
    m2_audits = []
    for g_rec in gadgets:
        ev = evaluate_m2_inequalities_on_instance(
            g_rec["name"],
            g_rec["n"],
            [tuple(c) for c in g_rec["clauses"]],
            [Fraction(x) for x in g_rec["canonical_u"]],
            list(g_rec["canonical_a"]),
        )
        m2_audits.append(ev)
        print(
            f"[M2 Audit {ev['name']}] min_exp={ev['min_exp']}, beta_old={ev['beta_max_old']}, "
            f"beta_M2B={ev['beta_max_m2b']}, M2A={ev['m2a_holds']}, M2B={ev['m2b_holds']}"
        )

    witness_m2a_all_hold = True
    witness_m2b_all_hold = True
    witness_m2_samples = []
    for idx, w in enumerate(sweep_res["separating_witnesses"]):
        ev = evaluate_m2_inequalities_on_instance(
            f"witness_{idx}_g{w['girth_S']}_rem{w['rem']}",
            w["n"],
            [tuple(c) for c in w["clauses"]],
            [Fraction(x) for x in w["u_norm"]],
            list(w["a_norm"]),
        )
        if not ev["m2a_holds"]:
            witness_m2a_all_hold = False
        if not ev["m2b_holds"]:
            witness_m2b_all_hold = False
        if idx < 15:
            witness_m2_samples.append(ev)

    for label, inst in sweep_res["tightest_non_separating_180"].items():
        ev = evaluate_m2_inequalities_on_instance(
            f"nonsep_180_{label}",
            inst["n"],
            [tuple(c) for c in inst["clauses"]],
            [Fraction(x) for x in inst["u_norm"]],
            list(inst["a_norm"]),
            beta_ref=Fraction(9, 5),
        )
        m2_audits.append(ev)

    # 4. Lean-formalizable inequality ladder in Z3/LP
    ladder_results = []
    for mode in ("L1_M2A", "L2_M2B_umax", "L3_M2B_3slot", "L4_M2B_3slot_NoB2C"):
        for rem in (1, 2):
            res = _solve_ineq_ladder_lp(mode, rem, 9, 5, n=8)
            ladder_results.append(res)
            print(f"[Ladder {mode} rem={rem} beta=9/5] status={res['status']}, min_G={res.get('min_G_exact')}, implies_tau={res.get('implies_tau')}")

    for mode in ("L5_NoB3C_2hop_pos_center", "L5_NoB3C_2hop_neg_center", "L6_NoB3C_2hop_single_scale"):
        rem_list = (1,) if "single_scale" in mode else (1, 2)
        betas = [(9, 5), (7, 4), (42, 25), (501, 300)] if "single_scale" in mode else [(9, 5), (7, 4)]
        for rem in rem_list:
            for bn, bd in betas:
                if mode == "L5_NoB3C_2hop_neg_center" and (bn, bd) != (9, 5):
                    continue
                res = _solve_ineq_ladder_lp(mode, rem, bn, bd)
                ladder_results.append(res)
                print(f"[Ladder {mode} rem={rem} beta={bn}/{bd}] status={res['status']}, min_G={res.get('min_G_exact')}, implies_tau={res.get('implies_tau')}")

    # 5. Sound L6 with V_R^- & 3-part ablation (integer_counts, S_tau level-set expansion, Mechanism 1 leaf_s0)
    one_scale_ablation = []
    for bn, bd in ((9, 5), (501, 300)):
        for a0_v in (1, -2):
            for int_c in (False, True):
                leaf_opts = (False, True) if a0_v == 1 else (False,)
                for leaf_v in leaf_opts:
                    r = solve_l6_sound_1scale_ablation(bn, bd, a0_v, int_c, leaf_v, ext_subset_exp=False)
                    one_scale_ablation.append(r)
                    print(
                        f"[L6 1-scale beta={bn}/{bd} a0={a0_v:2d} int={int_c} leaf={leaf_v}] "
                        f"status={r['status_G_lt_2_3']}, closed={r['closed_ge_2_3']}"
                        + (f", G~{r.get('approx_min_G')}" if not r["closed_ge_2_3"] else "")
                    )
                    if int_c and (a0_v == -2 or leaf_v):
                        assert r["closed_ge_2_3"], f"Expected 1-scale L6 UNSAT closure, got {r}"

    scale_pairs = [
        (Fraction(1, 2), Fraction(1, 4)),
        (Fraction(1, 2), Fraction(1, 3)),
        (Fraction(1, 3), Fraction(1, 6)),
        (Fraction(1, 2), Fraction(1, 6)),
        (Fraction(1, 4), Fraction(1, 8)),
        (Fraction(1, 3), Fraction(1, 4)),
        (Fraction(2, 5), Fraction(1, 5)),
        (Fraction(1, 2), Fraction(1, 5)),
    ]
    scale_pairs_neg2_18 = scale_pairs + [
        (Fraction(1, 2), Fraction(3, 8)),
        (Fraction(1, 2), Fraction(2, 5)),
        (Fraction(2, 5), Fraction(1, 3)),
        (Fraction(1, 4), Fraction(1, 6)),
        (Fraction(1, 2), Fraction(1, 8)),
        (Fraction(1, 2), Fraction(1, 10)),
        (Fraction(1, 3), Fraction(1, 8)),
        (Fraction(1, 3), Fraction(1, 9)),
        (Fraction(1, 3), Fraction(1, 12)),
        (Fraction(1, 4), Fraction(1, 10)),
    ]
    two_scale_ablation = []
    for a0_v in (1, -2):
        pairs_to_test = scale_pairs if a0_v == 1 else scale_pairs_neg2_18
        settings = (
            [(lvl_v, leaf_v) for lvl_v in (False, True) for leaf_v in (False, True)]
            if a0_v == 1
            else [(False, False), (True, False), (True, True)]
        )
        for lvl_v, leaf_v in settings:
            pair_rows = [
                solve_l6_sound_2scale_ablation(uh, ul, lvl_v, leaf_v, 9, 5, a0_val=a0_v)
                for uh, ul in pairs_to_test
            ]
            unsat_cnt = sum(1 for pr in pair_rows if pr["status_G_lt_2_3"] == "UNSAT")
            sat_min_g = min(
                (Fraction(pr["min_G_exact"]) for pr in pair_rows if pr["status_G_lt_2_3"] == "SAT"),
                default=None,
            )
            two_scale_ablation.append({
                "a0": a0_v,
                "lvl_s_hi": lvl_v,
                "leaf_s0": leaf_v,
                "integer_counts": True,
                "pairs_tested": len(pair_rows),
                "unsat_closed_count": unsat_cnt,
                "all_closed_ge_2_3": unsat_cnt == len(pair_rows),
                "min_sat_G_exact": str(sat_min_g) if sat_min_g is not None else None,
                "pairs": pair_rows,
            })
            print(
                f"[L6 2-scale beta=9/5 a0={a0_v:2d} int=True lvl_s_hi={lvl_v} leaf_s0={leaf_v}] "
                f"closed={unsat_cnt}/{len(pair_rows)}"
                + (f", min_SAT_G={sat_min_g}" if sat_min_g is not None else "")
            )
            if a0_v == 1 and lvl_v and leaf_v:
                assert unsat_cnt == 0, f"Expected 0/8 closed once v_R_plo_nhi is included, got {unsat_cnt}"
                assert pair_rows[0]["min_G_exact"] == "7/15", f"Expected G=7/15 at (1/2, 1/4), got {pair_rows[0]}"
            if a0_v == -2 and lvl_v and not leaf_v:
                assert unsat_cnt == 9, f"Expected 9/18 closed for a0=-2, got {unsat_cnt}"

    l6_summary = {
        "one_scale_closes_ge_2_3": True,
        "two_scale_a0_pos1_closed": "0/8",
        "two_scale_a0_neg2_closed": "9/18",
        "open_lp_gap_diagnosis": (
            "1-scale L6 (integer_counts + S_tau level-set Hall expansion + Mechanism 1 leaf_s0) "
            "provably closes rem=1 to G >= 2/3 (UNSAT for G < 2/3) at beta=9/5 and beta=501/300 "
            "for both a0=1 and a0=-2. In contrast, the aggregated 2-scale L6 relaxation, once "
            "soundly corrected to include v_R_plo_nhi = |{v in R : P_{hi,v}=0, P_{lo,v}>0, N_{hi,v}>0}| "
            "in |V(S_hi)| and split R^+ = R^+_1 U R^+_2, leaves an open LP gap (0/8 closed for a0=1 "
            "with min G=7/15 at (1/2, 1/4); 9/18 closed for a0=-2) because the aggregated LP allows "
            "hypergraph-unrealizable concentration on R^+_1 (e.g., P_Rp1=3/2 from m3_l=2 clauses "
            "concentrated onto v_R_plo_nhi=2 vertices, which violates clause-degree/Berge-2-cycle "
            "constraints)."
        ),
    }

    return {
        "vertex_agg_lp_beta_9_5": lp_witnesses,
        "algebraic_nonagg_counterexamples": alg_counterexamples,
        "gadget_and_180_audits": m2_audits,
        "sweep_witnesses_m2a_all_hold": witness_m2a_all_hold,
        "sweep_witnesses_m2b_all_hold": witness_m2b_all_hold,
        "sweep_witness_m2_samples": witness_m2_samples,
        "lean_inequality_ladder": ladder_results,
        "l6_sound_3part_ablation": {
            "single_scale_ablation": one_scale_ablation,
            "two_scale_ablation_beta_9_5": two_scale_ablation,
            "summary": l6_summary,
        },
    }


# ---------------------------------------------------------------------------
# Module 5: Mechanism 3 — Girth-Coupled 2-Hop Disjointness
# ---------------------------------------------------------------------------

def audit_2hop_disjointness(
    name: str,
    n: int,
    clauses: list[tuple[int, int, int]],
    u: list[Fraction],
    a: list[int],
) -> dict:
    """For each v with a_v != 0, audit W = union_{c ni v} (c \ {v}) and count external clauses hitting >= 2 of W."""
    u_norm, a_norm = normalize_u_and_shift_a(n, clauses, u, a)
    supp_idx = [ci for ci, x in enumerate(u_norm) if x != 0]
    supp_cls = [clauses[ci] for ci in supp_idx]
    g_act = compute_hypergraph_girth(n, supp_cls) if supp_cls else 999

    centers = [v for v in range(n) if a_norm[v] != 0]
    center_reports = []
    max_ext_hits = 0
    total_violations = 0
    for v in centers:
        c_inc = [ci for ci in supp_idx if v in clauses[ci]]
        w_list = [w for ci in c_inc for w in clauses[ci] if w != v]
        w_set = set(w_list)
        two_cycle_collisions = len(w_list) - len(w_set)
        ext_ge2 = 0
        for ci in supp_idx:
            if ci in c_inc:
                continue
            hits = sum(1 for w in clauses[ci] if w in w_set)
            if hits >= 2:
                ext_ge2 += 1
        max_ext_hits = max(max_ext_hits, ext_ge2)
        total_violations += two_cycle_collisions + ext_ge2
        center_reports.append({
            "v": v,
            "a_v": a_norm[v],
            "deg_S": len(c_inc),
            "W_list_len": len(w_list),
            "W_unique_len": len(w_set),
            "two_cycle_collisions": two_cycle_collisions,
            "ext_clauses_hitting_ge2_of_W": ext_ge2,
        })

    return {
        "name": name,
        "girth_S": g_act,
        "num_nonzero_a": len(centers),
        "total_2hop_violations": total_violations,
        "two_hop_disjoint_holds": total_violations == 0,
        "centers": center_reports,
    }


def test_mechanism3_girth_coupled_flow(gadgets: list[dict], sweep_res: dict) -> dict:
    print("\n" + "=" * 78)
    print("MODULE 5: MECHANISM 3 — GIRTH-COUPLED 2-HOP DISJOINTNESS")
    print("=" * 78)

    gadget_audits = []
    for g_rec in gadgets:
        res = audit_2hop_disjointness(
            g_rec["name"],
            g_rec["n"],
            [tuple(c) for c in g_rec["clauses"]],
            [Fraction(x) for x in g_rec["canonical_u"]],
            list(g_rec["canonical_a"]),
        )
        gadget_audits.append(res)
        print(
            f"[2-hop {res['name']}] g={res['girth_S']}, nonzero_a={res['num_nonzero_a']}, "
            f"violations={res['total_2hop_violations']}, disjoint={res['two_hop_disjoint_holds']}"
        )

    # Audit across sweep witnesses grouped by girth
    by_girth: dict[int, dict[str, int]] = {}
    for idx, w in enumerate(sweep_res["separating_witnesses"]):
        res = audit_2hop_disjointness(
            f"w_{idx}",
            w["n"],
            [tuple(c) for c in w["clauses"]],
            [Fraction(x) for x in w["u_norm"]],
            list(w["a_norm"]),
        )
        g_val = res["girth_S"]
        bucket = by_girth.setdefault(g_val, {"count": 0, "disjoint_count": 0, "total_violations": 0})
        bucket["count"] += 1
        if res["two_hop_disjoint_holds"]:
            bucket["disjoint_count"] += 1
        bucket["total_violations"] += res["total_2hop_violations"]

    # Also audit tightest non-separating beta=1.80 instances (especially g >= 4)
    nonsep_audits = []
    for label, inst in sweep_res["tightest_non_separating_180"].items():
        res = audit_2hop_disjointness(
            label,
            inst["n"],
            [tuple(c) for c in inst["clauses"]],
            [Fraction(x) for x in inst["u_norm"]],
            list(inst["a_norm"]),
        )
        nonsep_audits.append(res)
        if res["girth_S"] >= 4:
            assert res["two_hop_disjoint_holds"], f"g>=4 violated 2-hop disjointness: {res}"

    # Verify g >= 4 universally satisfies two_hop_disjoint_holds across all tested g >= 4 instances
    g4_all_disjoint = all(
        g_rec["two_hop_disjoint_holds"] for g_rec in gadget_audits if g_rec["girth_S"] >= 4
    ) and all(
        r["two_hop_disjoint_holds"] for r in nonsep_audits if r["girth_S"] >= 4
    ) and (by_girth.get(4, {"count": 0, "disjoint_count": 0})["count"] == by_girth.get(4, {"count": 0, "disjoint_count": 0})["disjoint_count"])

    print(f"[2-hop summary] by_girth={by_girth}, g>=4_all_disjoint={g4_all_disjoint}")

    return {
        "gadget_2hop_audits": gadget_audits,
        "sweep_witness_2hop_by_girth": {str(k): v for k, v in sorted(by_girth.items())},
        "nonsep_180_2hop_audits": nonsep_audits,
        "g_ge_4_all_disjoint_verified": g4_all_disjoint,
    }


# ---------------------------------------------------------------------------
# Main Runner
# ---------------------------------------------------------------------------

def main() -> None:
    t_start = time.time()
    m1_gadgets = dissect_tight_gadgets()
    m2_sweep = run_sharp_threshold_sweep()
    m3_peeling = test_mechanism1_leaf_peeling(m1_gadgets, m2_sweep["separating_witnesses"])
    m4_discharging = test_mechanism2_asymmetric_discharging(m1_gadgets, m2_sweep)
    m5_2hop = test_mechanism3_girth_coupled_flow(m1_gadgets, m2_sweep)

    total_sec = round(time.time() - t_start, 2)
    payload = {
        "meta": {
            "python": sys.version.split()[0],
            "z3_version": z3.get_version_string(),
            "total_elapsed_sec": total_sec,
        },
        "module1_tight_gadgets": m1_gadgets,
        "module2_sharp_threshold_sweep": m2_sweep,
        "module3_mechanism1_leaf_peeling": m3_peeling,
        "module4_mechanism2_asymmetric_discharging": m4_discharging,
        "module5_mechanism3_girth_coupled_flow": m5_2hop,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(payload, f, indent=2)
    print("\n" + "=" * 78)
    print(f"DONE in {total_sec}s -> wrote {OUT_JSON}")
    print("=" * 78)


if __name__ == "__main__":
    main()
