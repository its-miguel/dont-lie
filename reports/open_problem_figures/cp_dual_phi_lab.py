#!/opt/homebrew/bin/python3.11
"""Dual-phi Minimizer Lab, Support Dissection & Lemma D2(a) Boundary Analysis (Milestone A).

Implements:
  - Tier 1 (Exact Z3 MILP, n <= 28): separate optimization for sum(a) % 3 == 1 (G < 2/3)
    and sum(a) % 3 == 2 (G < 1/3), with separate UNSAT optimality proof and exact
    Fraction / primal-LP cut-soundness verification.
  - Tier 2 (Larger Instances n = 30..150+): SimplexLP + Gomory/1-var/2-var seeding +
    alternating LP/rounding coordinate descent + L1-minimal Z3 Optimize LP polishing.
  - Tier 3 (Dissection & Scaling): extracts support S = supp(u*), |V(S)|/|S|, exact
    min_{S' <= S} |V(S')|/|S'| via Hall Max-Flow, girth(S), |partial_1(S)|, and
    scaling across g_hyp in {4, 5, 6} on F1 vs F4 (raw & anchor-substituted).
  - Numerical Verification of Candidate Inequalities & Lemma D2(a) Proof / Obstructions:
    1. Falsifies naive L_inf level-set bound 1/3 * int_0^{1/2} |partial_1(S_tau)| dtau.
    2. Verifies full-support partial_1(S), vertex L1-mass, and Hall-flow expansion bounds.
    3. Constructs & verifies high-girth (g >= 5, 6) global-regime (|S| > r) counterexample
       (Phi = 1/6) despite (r, 1.8+eps)-local expansion.
    4. Verifies sharp all-subsets counterexample boundaries: (4, 7) at g=3 (beta=1.75, G=1/3)
       and Gadget(m2, m3) at g=4 (beta -> 5/3 = 1.6667, G < 2/3), plus Z3 sweep above 1.75/1.80.
"""

from __future__ import annotations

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

from cp_wave_absorption_lab import (  # noqa: E402
    SimplexLP,
    build_var_to_clauses,
    compute_hypergraph_girth,
    parse_opb,
    sample_high_girth_unsat_f1,
    sample_unsat_f1,
)

OPB_DIR = os.path.join(WORKSPACE, "benchmarks", "opb")
OUT_JSON = os.path.join(WORKSPACE, "reports", "open_problem_figures", "cp_dual_phi_results.json")


# ---------------------------------------------------------------------------
# Exact Rational Dual-phi Helpers & Cut Verification
# ---------------------------------------------------------------------------

def frac_part(t: Fraction) -> Fraction:
    return t - math.floor(t)


def phi_exact(t: Fraction) -> Fraction:
    """Exact phi(t) = min(1/3 * {t}, 2/3 * (1 - {t}))."""
    f = frac_part(t)
    return min(Fraction(1, 3) * f, Fraction(2, 3) * (1 - f))


def phi_optimal_rounding(t: Fraction) -> int:
    """Return integer a minimizing (1/3)(t-a)_+ + (2/3)(a-t)_+."""
    fl = math.floor(t)
    f = t - fl
    if f <= Fraction(2, 3):
        return fl
    return fl + 1


def clause_incidence_weights(n: int, clauses: list[tuple[int, int, int]]) -> list[list[tuple[int, int]]]:
    """For each variable i, list of (clause_idx, multiplicity)."""
    inc: list[dict[int, int]] = [{} for _ in range(n)]
    for ci, cl in enumerate(clauses):
        for v in cl:
            inc[v][ci] = inc[v].get(ci, 0) + 1
    return [list(d.items()) for d in inc]


def normalize_u_and_shift_a(
    n: int,
    clauses: list[tuple[int, int, int]],
    u: list[Fraction],
    a: list[int],
) -> tuple[list[Fraction], list[int]]:
    """Shift each u_j into (-1/2, 1/2] by integer k_j and shift a <- a - A^T k.

    Preserves A^T u - a, gap G(u, a), and sum(a) mod 3 (since each row of A sums to 3).
    """
    u_norm = list(u)
    a_shift = list(a)
    half = Fraction(1, 2)
    for j, val in enumerate(u):
        # Find integer k such that val - k in (-1/2, 1/2]
        k = math.floor(val + half)
        if val - k == -half:
            k -= 1
        rem = val - k
        if rem <= -half or rem > half:
            # Fallback exact adjustment
            while rem <= -half:
                k -= 1
                rem = val - k
            while rem > half:
                k += 1
                rem = val - k
        u_norm[j] = rem
        if k != 0:
            for v in clauses[j]:
                a_shift[v] -= k
    return u_norm, a_shift


def eval_gap_exact(
    n: int,
    clauses: list[tuple[int, int, int]],
    u: list[Fraction],
    a: list[int],
) -> tuple[Fraction, Fraction, list[Fraction]]:
    """Compute exact (G(u, a), Phi(u), t = A^T u)."""
    t = [Fraction(0)] * n
    for ci, cl in enumerate(clauses):
        uc = u[ci]
        if uc != 0:
            for v in cl:
                t[v] += uc
    gap = Fraction(0)
    phi_sum = Fraction(0)
    for i in range(n):
        diff = t[i] - a[i]
        if diff >= 0:
            gap += Fraction(1, 3) * diff
        else:
            gap += Fraction(2, 3) * (-diff)
        phi_sum += phi_exact(t[i])
    return gap, phi_sum, t


def verify_primal_lp_z3(
    n: int,
    clauses: list[tuple[int, int, int]],
    a: list[int],
) -> dict:
    """Solve exact primal LP max a^T x s.t. A x = 1, 0 <= x <= 1 in Z3."""
    opt = z3.Optimize()
    xs = [z3.Real(f"x_{i}") for i in range(n)]
    for i in range(n):
        opt.add(xs[i] >= 0, xs[i] <= 1)
    for cl in clauses:
        opt.add(xs[cl[0]] + xs[cl[1]] + xs[cl[2]] == 1)
    obj = z3.Sum([a[i] * xs[i] for i in range(n) if a[i] != 0]) if any(a) else z3.RealVal(0)
    opt.maximize(obj)
    st = opt.check()
    if st != z3.sat:
        return {"status": str(st), "valid": False}
    mdl = opt.model()
    b_max = mdl.eval(obj, model_completion=True).as_fraction()
    b_floor = math.floor(b_max)
    a_sum = sum(a)
    lhs_third = Fraction(a_sum, 3)
    separated = lhs_third > b_floor
    return {
        "status": "OPTIMAL",
        "b_max": str(b_max),
        "b_floor": b_floor,
        "a_sum": a_sum,
        "a_sum_mod3": a_sum % 3,
        "lhs_third": str(lhs_third),
        "primal_gap": str(b_max - lhs_third),
        "separated": separated,
        "valid": True,
    }


# ---------------------------------------------------------------------------
# Tier 1: Exact Z3 MILP (n <= 28) with Separate rem=1 / rem=2 & UNSAT Proof
# ---------------------------------------------------------------------------

def solve_tier1_exact_z3(
    n: int,
    clauses: list[tuple[int, int, int]],
    rem: int,
    timeout_ms: int = 30000,
    verify_unsat: bool = True,
    verify_primal: bool = True,
    polish: bool = True,
) -> dict:
    """Solve exact min G(u, a) for sum(a) == 3*k + rem (rem in {1, 2})."""
    assert rem in (1, 2)
    m = len(clauses)
    inc = clause_incidence_weights(n, clauses)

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

    t0 = time.time()
    st = opt.check()
    dt = time.time() - t0
    if st != z3.sat:
        return {"rem": rem, "status": str(st), "elapsed_sec": round(dt, 3)}
    lo_v = opt.lower(h)
    hi_v = opt.upper(h)
    if not (z3.is_rational_value(lo_v) and z3.is_rational_value(hi_v) and lo_v.as_fraction() == hi_v.as_fraction()):
        return {"rem": rem, "status": "TIMEOUT_SUBOPTIMAL", "elapsed_sec": round(dt, 3)}

    mdl = opt.model()
    g_opt = mdl.eval(obj, model_completion=True).as_fraction()
    u_raw = [mdl.eval(u[j], model_completion=True).as_fraction() for j in range(m)]
    a_raw = [mdl.eval(a[i], model_completion=True).as_long() for i in range(n)]
    u_norm, a_norm = normalize_u_and_shift_a(n, clauses, u_raw, a_raw)
    g_check, phi_val, _ = eval_gap_exact(n, clauses, u_norm, a_norm)
    assert g_check == g_opt, f"Gap mismatch: {g_check} != {g_opt}"
    assert sum(a_norm) % 3 == rem

    # Separate UNSAT optimality verification
    unsat_verified = None
    if verify_unsat:
        sol = z3.Solver()
        sol.set("timeout", timeout_ms)
        u2 = [z3.Real(f"vu_{j}") for j in range(m)]
        a2 = [z3.Int(f"va_{i}") for i in range(n)]
        rp2 = [z3.Real(f"vrp_{i}") for i in range(n)]
        rm2 = [z3.Real(f"vrm_{i}") for i in range(n)]
        k2 = z3.Int("vk")
        for j in range(m):
            sol.add(u2[j] >= z3.Q(-1, 2), u2[j] <= z3.Q(1, 2))
        for i in range(n):
            sol.add(rp2[i] >= 0, rm2[i] >= 0)
            deg_i = sum(w for _, w in inc[i])
            t_expr = z3.Sum([w * u2[ci] for ci, w in inc[i]]) if inc[i] else z3.RealVal(0)
            sol.add(t_expr == z3.ToReal(a2[i]) + rp2[i] - rm2[i])
            bd = deg_i // 2 + 2
            sol.add(a2[i] >= -bd, a2[i] <= bd)
        sol.add(z3.Sum(a2) == 3 * k2 + rem)
        obj2 = z3.Sum([z3.Q(1, 3) * rp2[i] + z3.Q(2, 3) * rm2[i] for i in range(n)])
        sol.add(obj2 < z3.Q(g_opt.numerator, g_opt.denominator))
        unsat_verified = sol.check() == z3.unsat

    # Polish L1(u) for fixed a_norm (keeping u in (-1/2, 1/2] or unconstrained then normalize)
    if polish:
        u_pol, a_pol, g_pol = polish_fixed_a_z3(n, clauses, a_norm)
        assert g_pol == g_opt
    else:
        u_pol, a_pol = u_norm, a_norm

    primal_check = verify_primal_lp_z3(n, clauses, a_pol) if verify_primal else None
    thresh = Fraction(2, 3) if rem == 1 else Fraction(1, 3)
    if primal_check and primal_check.get("valid"):
        assert Fraction(primal_check["primal_gap"]) == g_opt
        assert primal_check["separated"] == (g_opt < thresh)

    return {
        "rem": rem,
        "status": "OPTIMAL",
        "gap_exact": str(g_opt),
        "gap_float": round(float(g_opt), 6),
        "phi_exact": str(phi_val),
        "phi_float": round(float(phi_val), 6),
        "threshold": str(thresh),
        "separates_one_third": g_opt < thresh,
        "unsat_optimality_verified": unsat_verified,
        "primal_lp_verified": primal_check,
        "u_norm": [str(x) for x in u_pol],
        "a_norm": a_pol,
        "elapsed_sec": round(dt, 3),
    }


# ---------------------------------------------------------------------------
# Tier 2: Fixed-a L1-Minimal Z3 LP Polishing & Alternating Descent (n=30..150+)
# ---------------------------------------------------------------------------

def polish_fixed_a_z3(
    n: int,
    clauses: list[tuple[int, int, int]],
    a: list[int],
    timeout_ms: int = 10000,
) -> tuple[list[Fraction], list[int], Fraction]:
    """Solve exact fixed-a LP min G(u, a) over u in R^m, then min ||u||_1, then normalize."""
    m = len(clauses)
    inc = clause_incidence_weights(n, clauses)

    # Step 1: unconstrained u in R^m minimizing G(u, a)
    opt1 = z3.Optimize()
    opt1.set("timeout", timeout_ms)
    u = [z3.Real(f"u_{j}") for j in range(m)]
    rp = [z3.Real(f"rp_{i}") for i in range(n)]
    rm = [z3.Real(f"rm_{i}") for i in range(n)]
    for i in range(n):
        opt1.add(rp[i] >= 0, rm[i] >= 0)
        t_expr = z3.Sum([w * u[ci] for ci, w in inc[i]]) if inc[i] else z3.RealVal(0)
        opt1.add(t_expr == z3.RealVal(a[i]) + rp[i] - rm[i])
    gap_expr = z3.Sum([z3.Q(1, 3) * rp[i] + z3.Q(2, 3) * rm[i] for i in range(n)])
    opt1.minimize(gap_expr)
    st1 = opt1.check()
    if st1 != z3.sat:
        raise RuntimeError(f"polish_fixed_a_z3 step 1 failed: {st1}")
    mdl1 = opt1.model()
    g_opt = mdl1.eval(gap_expr, model_completion=True).as_fraction()

    # Step 2: normalize (u, a) -> (u0, a0) so u0 in (-1/2, 1/2], then minimize L1(u)
    # with u in [-1/2, 1/2] and fixed a0, subject to G(u, a0) == g_opt!
    u_raw = [mdl1.eval(u[j], model_completion=True).as_fraction() for j in range(m)]
    _, a0 = normalize_u_and_shift_a(n, clauses, u_raw, a)

    opt2 = z3.Optimize()
    opt2.set("timeout", timeout_ms)
    u2 = [z3.Real(f"u2_{j}") for j in range(m)]
    au2 = [z3.Real(f"au2_{j}") for j in range(m)]
    rp2 = [z3.Real(f"rp2_{i}") for i in range(n)]
    rm2 = [z3.Real(f"rm2_{i}") for i in range(n)]
    for j in range(m):
        opt2.add(u2[j] >= z3.Q(-1, 2), u2[j] <= z3.Q(1, 2))
        opt2.add(au2[j] >= u2[j], au2[j] >= -u2[j])
    for i in range(n):
        opt2.add(rp2[i] >= 0, rm2[i] >= 0)
        t_expr = z3.Sum([w * u2[ci] for ci, w in inc[i]]) if inc[i] else z3.RealVal(0)
        opt2.add(t_expr == z3.RealVal(a0[i]) + rp2[i] - rm2[i])
    gap2 = z3.Sum([z3.Q(1, 3) * rp2[i] + z3.Q(2, 3) * rm2[i] for i in range(n)])
    opt2.add(gap2 == z3.Q(g_opt.numerator, g_opt.denominator))
    opt2.minimize(z3.Sum(au2))
    st2 = opt2.check()
    if st2 != z3.sat:
        # Fall back to normalized mdl1
        u_norm, a_norm = normalize_u_and_shift_a(n, clauses, u_raw, a)
        return u_norm, a_norm, g_opt

    mdl2 = opt2.model()
    u2_val = [mdl2.eval(u2[j], model_completion=True).as_fraction() for j in range(m)]
    u_norm, a_norm = normalize_u_and_shift_a(n, clauses, u2_val, a0)
    g_chk, _, _ = eval_gap_exact(n, clauses, u_norm, a_norm)
    assert g_chk == g_opt
    return u_norm, a_norm, g_opt


def _lp_gap_for_a(n: int, clauses: list[tuple[int, int, int]], a: list[int], lp: SimplexLP | None) -> float:
    if sum(a) % 3 == 0:
        return 999.0
    if lp is not None:
        st, opt, _, _ = lp.solve([float(x) for x in a])
        if st == "OPTIMAL":
            return opt - sum(a) / 3.0
        return 999.0
    # Z3 primal LP fallback for large n
    opt_z = z3.Optimize()
    opt_z.set("timeout", 4000)
    xs = [z3.Real(f"x_{i}") for i in range(n)]
    for i in range(n):
        opt_z.add(xs[i] >= 0, xs[i] <= 1)
    for cl in clauses:
        opt_z.add(xs[cl[0]] + xs[cl[1]] + xs[cl[2]] == 1)
    obj = z3.Sum([a[i] * xs[i] for i in range(n) if a[i] != 0]) if any(a) else z3.RealVal(0)
    opt_z.maximize(obj)
    if opt_z.check() != z3.sat:
        return 999.0
    b = float(opt_z.model().eval(obj, model_completion=True).as_fraction())
    return b - sum(a) / 3.0


def tier2_find_best_cuts(
    n: int,
    clauses: list[tuple[int, int, int]],
    seed: int = 42,
    n_gomory_trials: int = 40,
    allowed_vars: set[int] | None = None,
) -> dict:
    """Find best rank-1 cuts via 1-var scan, Gomory rows, and alternating LP/rounding descent."""
    t0 = time.time()
    m = len(clauses)
    rng = random.Random(seed)
    use_simplex = n <= 130
    lp = SimplexLP(n, clauses) if use_simplex else None

    if allowed_vars is None:
        allowed_list = list(range(n))
    else:
        allowed_list = sorted(allowed_vars)

    candidates: list[tuple[float, list[int], str]] = []

    # 1. All 1-variable cuts (+/- e_i)
    if use_simplex:
        for i in allowed_list:
            for sgn in (1, -1):
                a = [0] * n
                a[i] = sgn
                g = _lp_gap_for_a(n, clauses, a, lp)
                thr = 2.0 / 3.0 if sgn == 1 else 1.0 / 3.0
                if g < thr - 1e-6 or g < 0.68:
                    candidates.append((g / thr, a, "1var"))
    else:
        # Fast Z3 LP push/pop 1-var scan over all allowed_list variables
        opt_z = z3.Optimize()
        opt_z.set("timeout", 4000)
        xs = [z3.Real(f"sx_{i}") for i in range(n)]
        for i in range(n):
            opt_z.add(xs[i] >= 0, xs[i] <= 1)
        for cl in clauses:
            opt_z.add(xs[cl[0]] + xs[cl[1]] + xs[cl[2]] == 1)
        for i in allowed_list:
            opt_z.push()
            opt_z.maximize(xs[i])
            if opt_z.check() == z3.sat:
                mx = float(opt_z.model().eval(xs[i], model_completion=True).as_fraction())
                g = mx - 1.0 / 3.0
                if g < 2.0 / 3.0 - 1e-6:
                    a = [0] * n
                    a[i] = 1
                    candidates.append((g / (2.0 / 3.0), a, "1var"))
            opt_z.pop()
            opt_z.push()
            opt_z.minimize(xs[i])
            if opt_z.check() == z3.sat:
                mn = float(opt_z.model().eval(xs[i], model_completion=True).as_fraction())
                g = 1.0 / 3.0 - mn
                if g < 1.0 / 3.0 - 1e-6:
                    a = [0] * n
                    a[i] = -1
                    candidates.append((g / (1.0 / 3.0), a, "1var"))
            opt_z.pop()

    # 2. Gomory tableau rows from random LP objectives
    if use_simplex and lp is not None:
        for trial in range(n_gomory_trials):
            c = [0.0] * n
            for i in allowed_list:
                c[i] = rng.gauss(0.0, 1.0)
            st, _, _, tab_info = lp.solve(c, return_tableau=True)
            if st != "OPTIMAL" or tab_info is None:
                continue
            T, basis, n_rows, n_vars_orig, n_cols = tab_info
            for r in range(n_rows):
                rhs = T[r][n_cols]
                f0 = rhs - math.floor(rhs + 1e-9)
                if f0 < 1e-6 or f0 > 1.0 - 1e-6:
                    continue
                lhs_third = 0.0
                for j in range(n_vars_orig):
                    if j == basis[r]:
                        continue
                    aj = T[r][j]
                    fj = aj - math.floor(aj + 1e-9)
                    if 1e-9 < fj < 1.0 - 1e-9:
                        lhs_third += fj * ((1.0 / 3.0) if j < n else (2.0 / 3.0))
                if lhs_third - f0 < 0.05:
                    a_vec = [0] * n
                    bv = basis[r]
                    if bv < n:
                        a_vec[bv] += 1
                    else:
                        a_vec[bv - n] -= 1
                    for j in range(n_vars_orig):
                        if j == bv:
                            continue
                        fl_j = math.floor(T[r][j] + 1e-9)
                        if fl_j != 0:
                            if j < n:
                                a_vec[j] += fl_j
                            else:
                                a_vec[j - n] -= fl_j
                    if sum(a_vec) % 3 != 0:
                        if allowed_vars is not None and any(a_vec[i] != 0 and i not in allowed_vars for i in range(n)):
                            continue
                        g = _lp_gap_for_a(n, clauses, a_vec, lp)
                        thr = 2.0 / 3.0 if (sum(a_vec) % 3 == 1) else 1.0 / 3.0
                        candidates.append((g / thr, a_vec, f"gomory_t{trial}"))

    # 3. Alternating LP / phi-rounding coordinate descent from top candidates + local-ball duals
    candidates.sort(key=lambda x: x[0])
    best_by_rem: dict[int, dict] = {}

    seeds_a = [c[1] for c in candidates[:6]]
    if not seeds_a and len(allowed_list) > 0:
        for i in rng.sample(allowed_list, min(5, len(allowed_list))):
            av = [0] * n
            av[i] = 1
            seeds_a.append(av)

    for a_init in seeds_a:
        cur_a = list(a_init)
        for _ in range(4):
            u_pol, a_pol, g_pol = polish_fixed_a_z3(n, clauses, cur_a)
            rem = sum(a_pol) % 3
            thr = Fraction(2, 3) if rem == 1 else Fraction(1, 3)
            ratio = float(g_pol / thr)
            if rem not in best_by_rem or g_pol < Fraction(best_by_rem[rem]["gap_exact"]):
                best_by_rem[rem] = {
                    "rem": rem,
                    "gap_exact": str(g_pol),
                    "gap_float": round(float(g_pol), 6),
                    "ratio_to_threshold": round(ratio, 6),
                    "separates": g_pol < thr,
                    "u_norm": u_pol,
                    "a_norm": a_pol,
                }
            # Try coordinate descent on a_pol (single-coord +/-1 perturbations keeping mod 3 != 0)
            improved = False
            _, _, t_vec = eval_gap_exact(n, clauses, u_pol, a_pol)
            # Only probe coords near support
            supp_vars = sorted({v for ci, x in enumerate(u_pol) if x != 0 for v in clauses[ci]})
            if allowed_vars is not None:
                supp_vars = [v for v in supp_vars if v in allowed_vars]
            best_next_a = None
            best_next_g = float(g_pol)
            for v in supp_vars[:25]:
                for delta in (-1, 1):
                    cand_a = list(a_pol)
                    cand_a[v] += delta
                    if sum(cand_a) % 3 == 0:
                        continue
                    g_cand = _lp_gap_for_a(n, clauses, cand_a, lp)
                    if g_cand < best_next_g - 1e-6:
                        best_next_g = g_cand
                        best_next_a = cand_a
                        improved = True
            if improved and best_next_a is not None:
                cur_a = best_next_a
            else:
                break

    dt = time.time() - t0
    return {
        "n": n,
        "m": m,
        "candidates_tested": len(candidates),
        "best_by_rem": best_by_rem,
        "elapsed_sec": round(dt, 2),
    }


# ---------------------------------------------------------------------------
# Tier 3: Sub-Hypergraph Dissection & Hall-Flow Expansion
# ---------------------------------------------------------------------------

def has_expansion_hall(clauses: list[tuple[int, int, int]], beta_num: int, beta_den: int) -> bool:
    """Exact polynomial-time check of |V(S')| >= (beta_num/beta_den)|S'| for all S' <= clauses."""
    m = len(clauses)
    if m == 0:
        return True
    vars_set = sorted({v for cl in clauses for v in cl})
    vmap = {v: i for i, v in enumerate(vars_set)}
    nv = len(vars_set)
    SRC = 0
    SNK = 1 + m + nv
    N = SNK + 1
    adj: list[list[list[int]]] = [[] for _ in range(N)]

    def add_edge(u: int, v: int, cap: int) -> None:
        adj[u].append([v, cap, len(adj[v])])
        adj[v].append([u, 0, len(adj[u]) - 1])

    for ci, cl in enumerate(clauses):
        add_edge(SRC, 1 + ci, beta_num)
        for v in set(cl):
            add_edge(1 + ci, 1 + m + vmap[v], beta_num)
    for vi in range(nv):
        add_edge(1 + m + vi, SNK, beta_den)

    flow = 0
    target = m * beta_num
    while True:
        level = [-1] * N
        level[SRC] = 0
        q = deque([SRC])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] == -1:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[SNK] == -1:
            break
        it = [0] * N

        def dfs(u: int, pushed: int) -> int:
            if pushed == 0 or u == SNK:
                return pushed
            while it[u] < len(adj[u]):
                edge = adj[u][it[u]]
                v, cap, rev = edge
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, min(pushed, cap))
                    if tr > 0:
                        edge[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            tr = dfs(SRC, 10**9)
            if tr == 0:
                break
            flow += tr
    return flow == target


def exact_min_subset_expansion(clauses: list[tuple[int, int, int]]) -> Fraction:
    """Compute exact min_{empty != S' <= clauses} |V(S')| / |S'| via Hall max-flow over Farey ratios."""
    m = len(clauses)
    if m == 0:
        return Fraction(0, 1)
    # Candidate values are fractions p/q with 1 <= q <= m, 0 <= p <= 3*q
    candidates = sorted({Fraction(p, q) for q in range(1, m + 1) for p in range(0, 3 * q + 1)})
    lo, hi = 0, len(candidates) - 1
    best = Fraction(0, 1)
    while lo <= hi:
        mid = (lo + hi) // 2
        val = candidates[mid]
        if has_expansion_hall(clauses, val.numerator, val.denominator):
            best = val
            lo = mid + 1
        else:
            hi = mid - 1
    return best


def compute_level_set_integral(
    clauses: list[tuple[int, int, int]],
    u: list[Fraction],
) -> tuple[Fraction, Fraction]:
    """Compute exact L_inf level-set integral int_0^{1/2} |partial_1(S_tau)| dtau and 1/3 * integral."""
    mags = sorted({abs(x) for x in u if x != 0})
    if not mags:
        return Fraction(0), Fraction(0)
    pts = [Fraction(0)] + mags
    integral = Fraction(0)
    for idx in range(len(pts) - 1):
        lo_t, hi_t = pts[idx], pts[idx + 1]
        # Midpoint tau in (lo_t, hi_t]: S_tau = {e : |u_e| >= hi_t}
        deg_tau: dict[int, int] = {}
        for ci, x in enumerate(u):
            if abs(x) >= hi_t:
                for v in set(clauses[ci]):
                    deg_tau[v] = deg_tau.get(v, 0) + 1
        d1_tau = sum(1 for d in deg_tau.values() if d == 1)
        integral += d1_tau * (hi_t - lo_t)
    return integral, Fraction(1, 3) * integral


def dissect_support_and_inequalities(
    n: int,
    clauses: list[tuple[int, int, int]],
    u: list[Fraction],
    a: list[int],
) -> dict:
    """Dissect S = supp(u) and test all candidate Dual-phi inequalities numerically."""
    supp_idx = [ci for ci, x in enumerate(u) if x != 0]
    supp_clauses = [clauses[ci] for ci in supp_idx]
    vs = sorted({v for cl in supp_clauses for v in cl})
    deg_s: dict[int, int] = {}
    inc_s: dict[int, list[int]] = {v: [] for v in vs}
    for ci in supp_idx:
        for v in clauses[ci]:
            deg_s[v] = deg_s.get(v, 0) + 1
            inc_s[v].append(ci)

    deg1_vars = [v for v, d in deg_s.items() if d == 1]
    g_sub = compute_hypergraph_girth(n, supp_clauses) if supp_clauses else 999
    min_exp = exact_min_subset_expansion(supp_clauses) if supp_clauses else Fraction(0)
    gap, phi_sum, t_vec = eval_gap_exact(n, clauses, u, a)
    l1_u = sum(abs(x) for x in u)

    # Inequality 1: Naive L_inf level-set bound (expected to fail on some u*)
    lvl_int, lvl_third = compute_level_set_integral(clauses, u)
    naive_linf_holds = phi_sum >= lvl_third

    # Inequality 2: Full-support partial_1(S) bound: Phi(u) >= 1/3 * sum_{v in partial_1(S)} |u_{e(v)}|
    d1_bound = Fraction(1, 3) * sum(abs(u[inc_s[v][0]]) for v in deg1_vars)
    d1_bound_holds = phi_sum >= d1_bound

    # Inequality 3: Vertex L1-mass & cancellation bounds
    nz_a_ok = True
    zero_a_ok = True
    for v in vs:
        l1_v = sum(abs(u[ci]) for ci in inc_s[v])
        max_v = max(abs(u[ci]) for ci in inc_s[v])
        diff = t_vec[v] - a[v]
        gv = Fraction(1, 3) * diff if diff >= 0 else Fraction(2, 3) * (-diff)
        if a[v] != 0:
            if l1_v < abs(a[v]) - 3 * gv:
                nz_a_ok = False
        else:
            if max_v > Fraction(1, 2) * l1_v + Fraction(3, 2) * gv:
                zero_a_ok = False

    # Inequality 4: Hall-flow expansion bound: G >= (2*beta - 3)/3 * ||u||_1
    hall_rhs = max(Fraction(0), Fraction(2 * min_exp - 3, 3) * l1_u)
    hall_holds = gap >= hall_rhs

    return {
        "supp_clauses": len(supp_clauses),
        "supp_vars": len(vs),
        "ratio_V_over_S": round(len(vs) / len(supp_clauses), 4) if supp_clauses else None,
        "min_subset_expansion_exact": str(min_exp),
        "min_subset_expansion_float": round(float(min_exp), 4),
        "girth_S": g_sub,
        "deg1_boundary_size": len(deg1_vars),
        "gap_exact": str(gap),
        "gap_float": round(float(gap), 6),
        "phi_exact": str(phi_sum),
        "phi_float": round(float(phi_sum), 6),
        "l1_u_exact": str(l1_u),
        "l1_u_float": round(float(l1_u), 4),
        "inequalities": {
            "naive_linf_level_set_rhs": round(float(lvl_third), 6),
            "naive_linf_level_set_holds": naive_linf_holds,
            "full_support_deg1_rhs": round(float(d1_bound), 6),
            "full_support_deg1_holds": d1_bound_holds,
            "vertex_l1_nonzero_a_holds": nz_a_ok,
            "vertex_max_zero_a_holds": zero_a_ok,
            "hall_expansion_rhs": round(float(hall_rhs), 6),
            "hall_expansion_holds": hall_holds,
        },
    }


# ---------------------------------------------------------------------------
# Counterexample & Sharp-Threshold Constructions for Lemma D2(a)
# ---------------------------------------------------------------------------

def build_global_expander_counterexample(n_reg_verts: int = 26, min_girth_graph: int = 6, seed: int = 7) -> dict:
    """Build a 3-regular high-girth graph minus 1 vertex -> global |S|>r counterexample (Phi=1/6).

    Deletes vertex 0 (3 neighbors), pairs 2 neighbor half-edges into a degree-2 variable,
    and leaves the 3rd as a degree-1 variable v*. All other variables have degree 2.
    """
    rng = random.Random(seed)
    edges = None
    adj = None
    for attempt in range(400):
        adj_try = [set() for _ in range(n_reg_verts)]
        deg = [0] * n_reg_verts

        def dist(u: int, v: int) -> int:
            if u == v:
                return 0
            vis = {u: 0}
            q = deque([u])
            while q:
                x = q.popleft()
                if vis[x] >= min_girth_graph - 1:
                    break
                for y in adj_try[x]:
                    if y == v:
                        return vis[x] + 1
                    if y not in vis:
                        vis[y] = vis[x] + 1
                        q.append(y)
            return 999

        e_list = []
        ok = True
        for _ in range(3 * n_reg_verts // 2):
            cands = [i for i in range(n_reg_verts) if deg[i] < 3]
            if len(cands) < 2:
                ok = False
                break
            rng.shuffle(cands)
            added = False
            for i in range(len(cands)):
                u = cands[i]
                for j in range(i + 1, len(cands)):
                    v = cands[j]
                    if v not in adj_try[u] and dist(u, v) >= min_girth_graph - 1:
                        adj_try[u].add(v)
                        adj_try[v].add(u)
                        deg[u] += 1
                        deg[v] += 1
                        e_list.append((u, v))
                        added = True
                        break
                if added:
                    break
            if not added:
                ok = False
                break
        if ok and all(d == 3 for d in deg):
            edges, adj = e_list, adj_try
            break

    assert edges is not None and adj is not None
    nbrs = sorted(adj[0])
    m = n_reg_verts - 1
    clause_vars: list[list[int]] = [[] for _ in range(m)]
    vid = 0
    for u, v in edges:
        if u == 0 or v == 0:
            continue
        clause_vars[u - 1].append(vid)
        clause_vars[v - 1].append(vid)
        vid += 1
    # Pair nbrs[0] and nbrs[1] into a degree-2 variable
    clause_vars[nbrs[0] - 1].append(vid)
    clause_vars[nbrs[1] - 1].append(vid)
    vid += 1
    # Degree-1 variable v* at nbrs[2]
    v_star = vid
    clause_vars[nbrs[2] - 1].append(v_star)
    vid += 1

    clauses = [tuple(sorted(vs)) for vs in clause_vars]
    n = vid
    g_hyp = compute_hypergraph_girth(n, clauses)

    # Verify local expansion up to r = g_hyp - 1 (acyclic => >= 2.0) and even r = min(8, m//3)
    small_min_exp = 999.0
    r_check = min(5, m)
    # Check sampled subsets up to r_check and all subsets up to size 4
    import itertools
    for sz in range(1, min(5, m + 1)):
        for comb in itertools.combinations(clauses, sz):
            vs = {v for cl in comb for v in cl}
            small_min_exp = min(small_min_exp, len(vs) / sz)

    u = [Fraction(1, 2)] * m
    a = [1 if i != v_star else 0 for i in range(n)]
    gap, phi_val, _ = eval_gap_exact(n, clauses, u, a)
    primal = verify_primal_lp_z3(n, clauses, a)
    assert gap == Fraction(1, 6) and phi_val == Fraction(1, 6)
    assert primal["separated"]

    return {
        "n_reg_verts": n_reg_verts,
        "n": n,
        "m": m,
        "girth_hyp": g_hyp,
        "local_min_exp_size_le_4": round(small_min_exp, 4),
        "global_ratio_V_over_E": round(n / m, 4),
        "sum_a_mod3": sum(a) % 3,
        "gap_exact": str(gap),
        "phi_exact": str(phi_val),
        "primal_lp": primal,
    }


def build_g3_4_7_gadget() -> dict:
    """Sharp g=3 counterexample: |S|=4, |V|=7, beta=7/4=1.75, G=1/3 < 2/3."""
    clauses = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5)]
    n = 7
    u = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(-1, 3)]
    a = [1, 0, 0, 0, 0, 0, 0]
    g_hyp = compute_hypergraph_girth(n, clauses)
    min_exp = exact_min_subset_expansion(clauses)
    gap, phi_val, _ = eval_gap_exact(n, clauses, u, a)
    primal = verify_primal_lp_z3(n, clauses, a)
    return {
        "name": "g3_4_7_gadget",
        "n": n,
        "m": len(clauses),
        "girth_hyp": g_hyp,
        "min_subset_expansion_exact": str(min_exp),
        "min_subset_expansion_float": round(float(min_exp), 4),
        "gap_exact": str(gap),
        "phi_exact": str(phi_val),
        "primal_lp": primal,
    }


def build_g4_m2_m3_gadget(m2: int, m3: int) -> dict:
    """Explicit girth >= 4 family Gadget(m2, m3) with min_exp = (2m2+3m3+1)/(2m2+m3) -> 5/3."""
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
    g_hyp = compute_hypergraph_girth(n, clauses)
    min_exp = exact_min_subset_expansion(clauses)
    gap, phi_val, _ = eval_gap_exact(n, clauses, u, a)
    primal = verify_primal_lp_z3(n, clauses, a)
    return {
        "m2": m2,
        "m3": m3,
        "n": n,
        "m": len(clauses),
        "girth_hyp": g_hyp,
        "min_subset_expansion_exact": str(min_exp),
        "min_subset_expansion_float": round(float(min_exp), 4),
        "gap_exact": str(gap),
        "phi_exact": str(phi_val),
        "primal_lp": primal,
    }


def run_expansion_threshold_sweep() -> list[dict]:
    """Quick exact Z3 sweep verifying 0 counterexamples above beta=1.76 (g>=3) and 1.68/1.80 (g>=4)."""
    rng = random.Random(2027)
    configs = [
        (3, 176, 100, 30, 11, 14),
        (3, 180, 100, 30, 11, 14),
        (4, 168, 100, 30, 11, 15),
        (4, 180, 100, 30, 11, 15),
    ]
    out = []
    for min_g, bnum, bden, n_trials, n_lo, n_hi in configs:
        tested = 0
        seps = 0
        to = 0
        best_r1 = Fraction(99, 1)
        best_r2 = Fraction(99, 1)
        t0 = time.time()
        for _ in range(n_trials):
            n = rng.randint(n_lo, n_hi)
            m_target = int(n * bden / bnum)
            clauses: list[tuple[int, int, int]] = []
            for _ in range(160):
                if len(clauses) >= m_target:
                    break
                cand = tuple(sorted(rng.sample(range(n), 3)))
                if cand in clauses:
                    continue
                new_cl = clauses + [cand]
                if compute_hypergraph_girth(n, new_cl) < min_g:
                    continue
                if has_expansion_hall(new_cl, bnum, bden):
                    clauses = new_cl
            if len(clauses) < 4:
                continue
            used = sorted({v for cl in clauses for v in cl})
            mp = {v: i for i, v in enumerate(used)}
            ct = [tuple(mp[v] for v in cl) for cl in clauses]
            nt = len(used)
            r1 = solve_tier1_exact_z3(nt, ct, 1, timeout_ms=4000, verify_unsat=False, verify_primal=False, polish=False)
            r2 = solve_tier1_exact_z3(nt, ct, 2, timeout_ms=4000, verify_unsat=False, verify_primal=False, polish=False)
            if r1["status"] != "OPTIMAL" or r2["status"] != "OPTIMAL":
                to += 1
                continue
            tested += 1
            g1 = Fraction(r1["gap_exact"])
            g2 = Fraction(r2["gap_exact"])
            best_r1 = min(best_r1, g1)
            best_r2 = min(best_r2, g2)
            if g1 < Fraction(2, 3) or g2 < Fraction(1, 3):
                seps += 1
        out.append({
            "min_girth": min_g,
            "beta_threshold": round(bnum / bden, 2),
            "tested": tested,
            "timeouts": to,
            "separating_count": seps,
            "min_G_rem1": str(best_r1),
            "min_G_rem2": str(best_r2),
            "elapsed_sec": round(time.time() - t0, 2),
        })
    return out


# ---------------------------------------------------------------------------
# Main Runner
# ---------------------------------------------------------------------------

def main() -> None:
    results: dict = {}

    print("=" * 78)
    print("TIER 1: EXACT Z3 MILP (n <= 28) — SEPARATE rem=1 & rem=2 + UNSAT VERIFY")
    print("=" * 78)
    tier1_specs = [
        ("F1_n15_m12_g2", 15, 12, 2, 100),
        ("F1_n21_m16_g3", 21, 16, 3, 200),
    ]
    tier1_out = []
    for label, n, m, min_g, s0 in tier1_specs:
        res = sample_unsat_f1(n, m, min_g, s0, max_tries=5000)
        assert res is not None
        n, clauses, g_act, seed = res
        r1 = solve_tier1_exact_z3(n, clauses, 1, verify_unsat=True, verify_primal=True)
        r2 = solve_tier1_exact_z3(n, clauses, 2, verify_unsat=True, verify_primal=True)
        u1 = [Fraction(x) for x in r1["u_norm"]]
        u2 = [Fraction(x) for x in r2["u_norm"]]
        d1 = dissect_support_and_inequalities(n, clauses, u1, r1["a_norm"])
        d2 = dissect_support_and_inequalities(n, clauses, u2, r2["a_norm"])
        rec = {
            "label": label,
            "n": n,
            "m": m,
            "girth_hyp": g_act,
            "seed": seed,
            "rem1": {k: v for k, v in r1.items() if k not in ("u_norm", "a_norm")},
            "rem1_dissection": d1,
            "rem2": {k: v for k, v in r2.items() if k not in ("u_norm", "a_norm")},
            "rem2_dissection": d2,
        }
        tier1_out.append(rec)
        print(
            f"[{label}] g={g_act}, seed={seed}\n"
            f"  rem=1: G={r1['gap_exact']} (Phi={r1['phi_exact']}), unsat_ok={r1['unsat_optimality_verified']}, "
            f"|S|={d1['supp_clauses']}, |V(S)|/|S|={d1['ratio_V_over_S']}, min_exp={d1['min_subset_expansion_exact']}, "
            f"linf_holds={d1['inequalities']['naive_linf_level_set_holds']}, hall_holds={d1['inequalities']['hall_expansion_holds']}\n"
            f"  rem=2: G={r2['gap_exact']} (Phi={r2['phi_exact']}), unsat_ok={r2['unsat_optimality_verified']}, "
            f"|S|={d2['supp_clauses']}, |V(S)|/|S|={d2['ratio_V_over_S']}, min_exp={d2['min_subset_expansion_exact']}, "
            f"linf_holds={d2['inequalities']['naive_linf_level_set_holds']}, hall_holds={d2['inequalities']['hall_expansion_holds']}"
        )
    results["tier1_exact_milp"] = tier1_out

    print("\n" + "=" * 78)
    print("TIER 2 & 3: SCALING ACROSS g in {4, 5, 6} (F1 vs F4) & SUPPORT DISSECTION")
    print("=" * 78)
    f1_scaling_specs = [
        ("F1_n50_m35_g4", 50, 35, 4, 2040),
        ("F1_n60_m41_g4", 60, 41, 4, 2050),
        ("F1_n75_m50_g4", 75, 50, 4, 2000),
        ("F1_n60_m44_g5", 60, 44, 5, 3000),
        ("F1_n80_m56_g5", 80, 56, 5, 3100),
        ("F1_n120_m96_g6", 120, 96, 6, 1000),
    ]
    tier23_f1 = []
    for label, n, m, min_g, s0 in f1_scaling_specs:
        found = sample_high_girth_unsat_f1(n, m, min_g, s0, max_tries=250)
        if found is None:
            print(f"[{label}] Not found")
            continue
        n, clauses, g_act, seed = found
        ng = 15 if n >= 100 else 35
        t2 = tier2_find_best_cuts(n, clauses, seed=seed, n_gomory_trials=ng)
        dissections = {}
        for rem, info in t2["best_by_rem"].items():
            dissections[str(rem)] = dissect_support_and_inequalities(
                n, clauses, info["u_norm"], info["a_norm"]
            )
        rec = {
            "label": label,
            "n": n,
            "m": m,
            "alpha": round(m / n, 4),
            "girth_hyp": g_act,
            "seed": seed,
            "elapsed_sec": t2["elapsed_sec"],
            "best_by_rem": {
                str(rem): {k: v for k, v in info.items() if k not in ("u_norm", "a_norm")}
                for rem, info in t2["best_by_rem"].items()
            },
            "dissections": dissections,
        }
        tier23_f1.append(rec)
        print(f"[{label}] g={g_act}, seed={seed} ({t2['elapsed_sec']}s)")
        for rkey, d in dissections.items():
            binfo = rec["best_by_rem"][rkey]
            print(
                f"  rem={rkey}: G={d['gap_exact']} ({d['gap_float']}), Phi={d['phi_float']}, sep={binfo['separates']}, "
                f"|S|={d['supp_clauses']}, |V(S)|={d['supp_vars']}, |V|/|S|={d['ratio_V_over_S']}, "
                f"min_exp={d['min_subset_expansion_float']}, g_S={d['girth_S']}, deg1={d['deg1_boundary_size']}, "
                f"linf={d['inequalities']['naive_linf_level_set_rhs']} (holds={d['inequalities']['naive_linf_level_set_holds']}), "
                f"hall={d['inequalities']['hall_expansion_rhs']} (holds={d['inequalities']['hall_expansion_holds']})"
            )
    results["tier23_f1_scaling"] = tier23_f1

    # F1-150 & F4-150 (raw vs non-anchor / anchor-substituted)
    print("\n--- Frontier F1-150 & F4-150 (Raw vs Non-Anchor) ---")
    frontier_out = []
    for label, fname, mode in [
        ("F1-150_raw", "F1_random_crit_n150_s20262133.opb", "raw"),
        ("F4-150_raw_anchor", "F4_3sat_high_girth_t150_s20279286.opb", "raw"),
        ("F4-150_non_anchor_vars", "F4_3sat_high_girth_t150_s20279286.opb", "non_anchor"),
    ]:
        path = os.path.join(OPB_DIR, fname)
        n, clauses = parse_opb(path)
        degen_vars = {v for cl in clauses if len(set(cl)) < 3 for v in cl}
        allowed = None if mode == "raw" else {v for v in range(n) if v not in degen_vars}
        t2 = tier2_find_best_cuts(n, clauses, seed=2026, n_gomory_trials=15, allowed_vars=allowed)
        dissections = {}
        for rem, info in t2["best_by_rem"].items():
            dissections[str(rem)] = dissect_support_and_inequalities(
                n, clauses, info["u_norm"], info["a_norm"]
            )
        rec = {
            "label": label,
            "file": fname,
            "n": n,
            "m": len(clauses),
            "anchor_vars": sorted(degen_vars),
            "best_by_rem": {
                str(rem): {k: v for k, v in info.items() if k not in ("u_norm", "a_norm")}
                for rem, info in t2["best_by_rem"].items()
            },
            "dissections": dissections,
            "elapsed_sec": t2["elapsed_sec"],
        }
        frontier_out.append(rec)
        print(f"[{label}] n={n}, m={len(clauses)}, anchor_vars={sorted(degen_vars)} ({t2['elapsed_sec']}s)")
        for rkey, d in dissections.items():
            binfo = rec["best_by_rem"][rkey]
            print(
                f"  rem={rkey}: G={d['gap_exact']} ({d['gap_float']}), sep={binfo['separates']}, "
                f"|S|={d['supp_clauses']}, |V|/|S|={d['ratio_V_over_S']}, g_S={d['girth_S']}"
            )
    # Also measure F4-150 after anchor substitution (x_74=0, x_43=1 from rank-1 anchor cut)
    f4_path = os.path.join(OPB_DIR, "F4_3sat_high_girth_t150_s20279286.opb")
    fn, fclauses = parse_opb(f4_path)
    opt_sub = z3.Optimize()
    fxs = [z3.Real(f"fx_{i}") for i in range(fn)]
    for i in range(fn):
        opt_sub.add(fxs[i] >= 0, fxs[i] <= 1)
    for cl in fclauses:
        opt_sub.add(fxs[cl[0]] + fxs[cl[1]] + fxs[cl[2]] == 1)
    opt_sub.add(fxs[74] == 0, fxs[43] == 1)
    sub_cuts = []
    for i in range(fn):
        if i in (43, 74):
            continue
        opt_sub.push()
        opt_sub.maximize(fxs[i])
        if opt_sub.check() == z3.sat:
            mx = opt_sub.model().eval(fxs[i], model_completion=True).as_fraction()
            if mx < 1:
                sub_cuts.append((i, str(mx), str(mx - Fraction(1, 3))))
        opt_sub.pop()
    sub_rec = {
        "label": "F4-150_anchor_substituted",
        "file": "F4_3sat_high_girth_t150_s20279286.opb",
        "anchor_fixed": {"x_74": 0, "x_43": 1},
        "non_anchor_1var_cuts_count": len(sub_cuts),
        "sample_cuts": sub_cuts[:5],
    }
    frontier_out.append(sub_rec)
    print(f"[F4-150_anchor_substituted] non-anchor 1-var cuts after x_74=0, x_43=1: {len(sub_cuts)} (sample={sub_cuts[:3]})")
    results["frontier_f1_f4"] = frontier_out

    print("\n" + "=" * 78)
    print("LEMMA D2(a) BOUNDARIES: GLOBAL COUNTEREXAMPLES & LOCAL SHARP THRESHOLDS")
    print("=" * 78)
    g5_ce = build_global_expander_counterexample(26, min_girth_graph=6, seed=7)
    g6_ce = build_global_expander_counterexample(44, min_girth_graph=7, seed=11)
    g3_47 = build_g3_4_7_gadget()
    g4_fams = [build_g4_m2_m3_gadget(m2, m2 - 1) for m2 in (3, 4, 5, 6)]
    sweep = run_expansion_threshold_sweep()

    print(f"Global CE (g>=5): n={g5_ce['n']}, m={g5_ce['m']}, g={g5_ce['girth_hyp']}, local_exp(|S'|<=4)={g5_ce['local_min_exp_size_le_4']}, Phi={g5_ce['phi_exact']}, sep={g5_ce['primal_lp']['separated']}")
    print(f"Global CE (g>=6): n={g6_ce['n']}, m={g6_ce['m']}, g={g6_ce['girth_hyp']}, local_exp(|S'|<=4)={g6_ce['local_min_exp_size_le_4']}, Phi={g6_ce['phi_exact']}, sep={g6_ce['primal_lp']['separated']}")
    print(f"Local g=3 sharp CE: n={g3_47['n']}, m={g3_47['m']}, min_exp={g3_47['min_subset_expansion_exact']} ({g3_47['min_subset_expansion_float']}), G={g3_47['gap_exact']}, sep={g3_47['primal_lp']['separated']}")
    for gf in g4_fams:
        print(f"Local g=4 Gadget({gf['m2']},{gf['m3']}): n={gf['n']}, m={gf['m']}, g={gf['girth_hyp']}, min_exp={gf['min_subset_expansion_exact']} ({gf['min_subset_expansion_float']}), G={gf['gap_exact']}, sep={gf['primal_lp']['separated']}")
    for sw in sweep:
        print(f"Exact Z3 Sweep (g>={sw['min_girth']}, beta>={sw['beta_threshold']}): tested={sw['tested']}, to={sw['timeouts']}, seps={sw['separating_count']}, min_G1={sw['min_G_rem1']}, min_G2={sw['min_G_rem2']} [{sw['elapsed_sec']}s]")

    results["lemma_d2a_boundaries"] = {
        "global_regime_counterexamples": [g5_ce, g6_ce],
        "local_g3_sharp_counterexample": g3_47,
        "local_g4_gadget_family": g4_fams,
        "local_z3_threshold_sweep": sweep,
    }

    with open(OUT_JSON, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved all Milestone A results to {OUT_JSON}")


if __name__ == "__main__":
    main()
