#!/opt/homebrew/bin/python3.11
"""Cutting Planes Wave Absorption & Rank-1 Chvatal-Gomory Lab (Milestone 2: Lemma D2).

Adversarially investigates Lemma D2(a) (x* = 1/3 in P^(1)(F)) and Lemma D2(b)
(Buresh-Oppenheim et al. 2006 Protection Lemma & iterated rank-R CP) on:
  1. Small/medium UNSAT random Monotone 1-in-3 SAT instances (n = 15..60),
     both unconstrained and high-girth filtered.
  2. Frontier / high-scale benchmark instances from benchmarks/opb/
     (F1-150, F4-300, F1-600, F4-600).

Pure Python 3.11 stdlib (zero external dependencies).
"""

from __future__ import annotations

import json
import math
import os
import random
import re
import sys
import time
from collections import deque

WORKSPACE = "/Users/miguegut/Documents/antigravity/gallant-rutherford/monotone_1in3_sat"
sys.path.insert(0, os.path.join(WORKSPACE, "src"))

from monotone_1in3.generators import exact_dpll_solve  # noqa: E402
from monotone_1in3.instance import Monotone1in3Instance  # noqa: E402

OPB_DIR = os.path.join(WORKSPACE, "benchmarks", "opb")
OUT_JSON = os.path.join(WORKSPACE, "reports", "open_problem_figures", "cp_wave_absorption_results.json")


# ---------------------------------------------------------------------------
# OPB parser & High-Girth UNSAT Random Generator
# ---------------------------------------------------------------------------

def parse_opb(path: str) -> tuple[int, list[tuple[int, int, int]]]:
    n_vars = 0
    m_clauses = 0
    clauses: list[tuple[int, int, int]] = []
    with open(path, "r") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            if line.startswith("*"):
                mv = re.search(r"#variable=\s*(\d+)", line)
                mc = re.search(r"#constraint=\s*(\d+)", line)
                if mv:
                    n_vars = int(mv.group(1))
                if mc:
                    m_clauses = int(mc.group(1))
                continue
            terms = re.findall(r"([+-]?\d+)\s+x(\d+)", line)
            vs: list[int] = []
            for cs, vs_str in terms:
                c = int(cs)
                v = int(vs_str) - 1
                vs.extend([v] * c)
            assert len(vs) == 3
            clauses.append((vs[0], vs[1], vs[2]))
    assert len(clauses) == m_clauses
    return n_vars, clauses


def compute_hypergraph_girth(n: int, clauses: list[tuple[int, int, int]]) -> int:
    """Compute exact hypergraph girth (= bipartite girth // 2). Returns 1 if degenerate clause."""
    for a, b, c in clauses:
        if len({a, b, c}) < 3:
            return 1
    m = len(clauses)
    total = n + m
    adj: list[list[int]] = [[] for _ in range(total)]
    for ci, (a, b, c) in enumerate(clauses):
        cn = n + ci
        for v in (a, b, c):
            adj[v].append(cn)
            adj[cn].append(v)

    girth = 10**9
    for start in range(n):
        dist = [-1] * total
        parent = [-1] * total
        dist[start] = 0
        q = deque([start])
        while q:
            u = q.popleft()
            du = dist[u]
            if 2 * du + 1 >= girth:
                break
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = du + 1
                    parent[w] = u
                    q.append(w)
                elif parent[u] != w:
                    cyc = du + dist[w] + 1
                    if cyc < girth:
                        girth = cyc
    return girth // 2 if girth < 10**9 else 999


def sample_unsat_f1(
    n: int,
    m: int,
    min_girth: int,
    seed_start: int,
    max_tries: int = 4000,
) -> tuple[int, list[tuple[int, int, int]], int, int] | None:
    """Find an UNSAT random 3-uniform Monotone 1-in-3 SAT instance with girth >= min_girth."""
    for attempt in range(max_tries):
        seed = seed_start + attempt
        rng = random.Random(seed)
        clauses: list[tuple[int, int, int]] = []
        seen: set[tuple[int, int, int]] = set()
        # If min_girth >= 3, reject pairs sharing >= 2 vars during sampling to speed up
        used_pairs: set[tuple[int, int]] = set()
        failed_build = False
        tries_clause = 0
        while len(clauses) < m:
            tries_clause += 1
            if tries_clause > 20 * m:
                failed_build = True
                break
            a, b, c = sorted(rng.sample(range(n), 3))
            if (a, b, c) in seen:
                continue
            if min_girth >= 3:
                if (a, b) in used_pairs or (a, c) in used_pairs or (b, c) in used_pairs:
                    continue
                used_pairs.add((a, b))
                used_pairs.add((a, c))
                used_pairs.add((b, c))
            seen.add((a, b, c))
            clauses.append((a, b, c))
        if failed_build:
            continue
        g = compute_hypergraph_girth(n, clauses)
        if g < min_girth:
            continue
        inst = Monotone1in3Instance(n_vars=n, clauses=tuple(clauses), metadata={"seed": seed})
        is_sat, _ = exact_dpll_solve(inst)
        if not is_sat:
            return n, clauses, g, seed
    return None


# ---------------------------------------------------------------------------
# Pillar 1: Modular Rank / Diophantine Feasibility over F_p
# ---------------------------------------------------------------------------

def fp_consistency_check(n: int, clauses: list[tuple[int, int, int]], primes=(2, 3, 5, 7, 11, 13)) -> dict:
    """Check whether A x = 1 is consistent mod p (and full row rank) for small primes."""
    m = len(clauses)
    results = {}
    for p in primes:
        # Build augmented matrix [A | 1] mod p
        rows = []
        for a, b, c in clauses:
            row = [0] * (n + 1)
            row[a] = (row[a] + 1) % p
            row[b] = (row[b] + 1) % p
            row[c] = (row[c] + 1) % p
            row[n] = 1 % p
            rows.append(row)
        r = 0
        inconsistent = False
        for col in range(n):
            piv = -1
            for i in range(r, m):
                if rows[i][col] != 0:
                    piv = i
                    break
            if piv == -1:
                continue
            rows[r], rows[piv] = rows[piv], rows[r]
            inv = pow(rows[r][col], p - 2, p)
            prow = rows[r]
            # Normalize pivot row
            for j in range(col, n + 1):
                if prow[j]:
                    prow[j] = (prow[j] * inv) % p
            for i in range(m):
                if i != r and rows[i][col] != 0:
                    fac = rows[i][col]
                    ri = rows[i]
                    for j in range(col, n + 1):
                        if prow[j]:
                            ri[j] = (ri[j] - fac * prow[j]) % p
            r += 1
        for i in range(r, m):
            if rows[i][n] != 0:
                inconsistent = True
                break
        results[str(p)] = {"rank": r, "full_row_rank": r == m, "consistent": not inconsistent}
    return results


# ---------------------------------------------------------------------------
# Pillar 2: Hypertree Wave + Conjugate Gradient Least-Norm Absorption
# ---------------------------------------------------------------------------

def build_var_to_clauses(n: int, clauses: list[tuple[int, int, int]]) -> list[list[int]]:
    v2c: list[list[int]] = [[] for _ in range(n)]
    for ci, (a, b, c) in enumerate(clauses):
        for v in set((a, b, c)):
            v2c[v].append(ci)
    return v2c


def local_hypertree_ball(
    n: int,
    clauses: list[tuple[int, int, int]],
    v2c: list[list[int]],
    root: int,
) -> tuple[int, dict[int, int], set[int]]:
    """Find maximum radius T >= 0 such that the closed hypergraph ball B(root, T) is acyclic.

    Returns:
        T: max acyclic radius (distance in variable-hops; T=0 if root is in a 1- or 2-cycle immediately)
        var_dist: dict mapping every variable v in the radius-T tree to its distance d(root, v) in {0..T}
        tree_clauses: set of clause indices strictly inside B(root, T) (connecting dist t to t+1 for t < T)
    """
    # Check if root itself is in a degenerate clause
    for ci in v2c[root]:
        if len(set(clauses[ci])) < 3:
            return 0, {root: 0}, set()

    # BFS layer by layer; before committing layer t -> t+1, verify no cycle is created!
    var_dist: dict[int, int] = {root: 0}
    tree_clauses: set[int] = set()
    frontier = [root]
    radius = 0

    while frontier:
        next_clauses: list[int] = []
        seen_nc: set[int] = set()
        cycle_hit = False
        next_vars: dict[int, int] = {}

        for u in frontier:
            for ci in v2c[u]:
                if ci in tree_clauses:
                    continue
                if ci in seen_nc:
                    # Two vertices in frontier share this clause -> cycle!
                    cycle_hit = True
                    break
                seen_nc.add(ci)
                cl = clauses[ci]
                if len(set(cl)) < 3:
                    cycle_hit = True
                    break
                others = [w for w in cl if w != u]
                if len(others) != 2:
                    cycle_hit = True
                    break
                for w in others:
                    if w in var_dist or w in next_vars:
                        # Connects back to already visited var or collides in next layer -> cycle!
                        cycle_hit = True
                        break
                    next_vars[w] = radius + 1
                if cycle_hit:
                    break
                next_clauses.append(ci)
            if cycle_hit:
                break

        if cycle_hit or not next_vars:
            break

        # Commit layer radius + 1
        radius += 1
        var_dist.update(next_vars)
        tree_clauses.update(next_clauses)
        frontier = list(next_vars.keys())

    return radius, var_dist, tree_clauses


def wave_value(t: int, target_val: int) -> float:
    """Exact decay wave f(t) (target=1) or g(t) (target=0) satisfying w(t) + 2 w(t+1) = 1."""
    if target_val == 1:
        return (1.0 / 3.0) + (2.0 / 3.0) * ((-0.5) ** t)
    else:
        return (1.0 / 3.0) - (1.0 / 3.0) * ((-0.5) ** t)


def cg_least_norm_absorption(
    n: int,
    clauses: list[tuple[int, int, int]],
    rhs: list[float],
    pinned_vars: set[int],
    max_iter: int = 800,
    tol: float = 1e-11,
) -> tuple[list[float], float, int]:
    """Solve min ||delta||_2^2 s.t. A delta = rhs and delta[v] = 0 for v in pinned_vars.

    Uses Conjugate Gradient on normal equations (A_F A_F^T) lam = rhs, delta_F = A_F^T lam.
    Returns (delta, residual_inf, iters).
    """
    m = len(clauses)
    # Build sparse rows of A_F (only unpinned variables)
    rows: list[list[tuple[int, float]]] = []
    for a, b, c in clauses:
        counts: dict[int, float] = {}
        for v in (a, b, c):
            if v not in pinned_vars:
                counts[v] = counts.get(v, 0.0) + 1.0
        rows.append(list(counts.items()))

    def matvec_AAT(u: list[float]) -> list[float]:
        # tmp = A_F^T u
        tmp = [0.0] * n
        for ci, row in enumerate(rows):
            uc = u[ci]
            if uc != 0.0:
                for v, coeff in row:
                    tmp[v] += coeff * uc
        # out = A_F tmp
        out = [0.0] * m
        for ci, row in enumerate(rows):
            s = 0.0
            for v, coeff in row:
                s += coeff * tmp[v]
            out[ci] = s
        return out

    lam = [0.0] * m
    r = list(rhs)
    p = list(r)
    rs_old = sum(x * x for x in r)
    if math.sqrt(rs_old) < tol:
        return [0.0] * n, 0.0, 0

    iters = 0
    for it in range(1, max_iter + 1):
        iters = it
        Ap = matvec_AAT(p)
        pAp = sum(p[i] * Ap[i] for i in range(m))
        if pAp <= 1e-30:
            break
        alpha = rs_old / pAp
        for i in range(m):
            lam[i] += alpha * p[i]
            r[i] -= alpha * Ap[i]
        rs_new = sum(x * x for x in r)
        if math.sqrt(rs_new) < tol:
            break
        beta = rs_new / rs_old
        for i in range(m):
            p[i] = r[i] + beta * p[i]
        rs_old = rs_new

    # Reconstruct delta = A_F^T lam
    delta = [0.0] * n
    for ci, row in enumerate(rows):
        lc = lam[ci]
        if lc != 0.0:
            for v, coeff in row:
                delta[v] += coeff * lc

    # Compute exact residual ||A delta - rhs||_inf
    res_inf = 0.0
    for ci, (a, b, c) in enumerate(clauses):
        val = delta[a] + delta[b] + delta[c] - rhs[ci]
        if abs(val) > res_inf:
            res_inf = abs(val)
    return delta, res_inf, iters


def test_wave_absorption(
    n: int,
    clauses: list[tuple[int, int, int]],
    sample_vars: list[int] | None = None,
    pin_mode: str = "tree",  # "tree" (pin all B(i,T)) or "boundary01" (pin only d<=1)
) -> dict:
    """Run tree-wave + least-norm absorption across variables for target=1 and target=0."""
    v2c = build_var_to_clauses(n, clauses)
    if sample_vars is None:
        sample_vars = list(range(n))

    stats = {
        "pin_mode": pin_mode,
        "vars_tested": len(sample_vars),
        "radii": [],
        "target1_success": 0,
        "target0_success": 0,
        "both_success": 0,
        "cg_singular_t1": 0,
        "cg_singular_t0": 0,
        "max_r_inf_t1": 0.0,
        "max_delta_inf_t1_conv": 0.0,
        "max_delta_inf_t0_conv": 0.0,
        "min_y_t1_conv": 1.0,
        "max_y_t1_conv": 0.0,
        "min_y_t0_conv": 1.0,
        "max_y_t0_conv": 0.0,
        "max_eq_residual_conv": 0.0,
        "waves_t1": [],  # stored only if n <= 80 for Pillar 4
        "waves_t0": [],
    }

    for v in sample_vars:
        T, var_dist, _ = local_hypertree_ball(n, clauses, v2c, v)
        stats["radii"].append(T)
        ok_pair = [False, False]

        for b_idx, target_val in enumerate((0, 1)):
            x_wave = [1.0 / 3.0] * n
            for u, d in var_dist.items():
                x_wave[u] = wave_value(d, target_val)

            rhs = [1.0 - (x_wave[a] + x_wave[b] + x_wave[c]) for (a, b, c) in clauses]
            r_inf = max((abs(x) for x in rhs), default=0.0)
            if target_val == 1 and r_inf > stats["max_r_inf_t1"]:
                stats["max_r_inf_t1"] = r_inf

            if pin_mode == "tree":
                pinned = set(var_dist.keys())
            else:
                pinned = {u for u, d in var_dist.items() if d <= 1}

            delta, res_inf, _ = cg_least_norm_absorption(n, clauses, rhs, pinned)
            y = [x_wave[j] + delta[j] for j in range(n)]
            d_inf = max((abs(x) for x in delta), default=0.0)
            y_min = min(y)
            y_max = max(y)
            eq_res = max(abs(y[a] + y[b] + y[c] - 1.0) for (a, b, c) in clauses)

            converged = (eq_res < 1e-6) and (d_inf < 1e6)
            feasible = converged and (y_min >= -1e-6) and (y_max <= 1.0 + 1e-6)
            ok_pair[b_idx] = feasible

            if not converged:
                if target_val == 1:
                    stats["cg_singular_t1"] += 1
                else:
                    stats["cg_singular_t0"] += 1
            else:
                if eq_res > stats["max_eq_residual_conv"]:
                    stats["max_eq_residual_conv"] = eq_res
                if target_val == 1:
                    stats["max_delta_inf_t1_conv"] = max(stats["max_delta_inf_t1_conv"], d_inf)
                    stats["min_y_t1_conv"] = min(stats["min_y_t1_conv"], y_min)
                    stats["max_y_t1_conv"] = max(stats["max_y_t1_conv"], y_max)
                    if feasible:
                        stats["target1_success"] += 1
                        if n <= 80:
                            stats["waves_t1"].append((v, y))
                else:
                    stats["max_delta_inf_t0_conv"] = max(stats["max_delta_inf_t0_conv"], d_inf)
                    stats["min_y_t0_conv"] = min(stats["min_y_t0_conv"], y_min)
                    stats["max_y_t0_conv"] = max(stats["max_y_t0_conv"], y_max)
                    if feasible:
                        stats["target0_success"] += 1
                        if n <= 80:
                            stats["waves_t0"].append((v, y))

        if ok_pair[0] and ok_pair[1]:
            stats["both_success"] += 1

    radii = stats["radii"]
    stats["radius_min"] = min(radii) if radii else 0
    stats["radius_mean"] = round(sum(radii) / len(radii), 2) if radii else 0.0
    stats["radius_max"] = max(radii) if radii else 0
    return stats


# ---------------------------------------------------------------------------
# Pure-Python Two-Phase Simplex LP Solver (for P(F) = {0 <= x <= 1, A x = 1})
# ---------------------------------------------------------------------------

class SimplexLP:
    """Fast pure-Python dense Two-Phase Simplex solver for:
        max c^T x  subject to  A x = 1, 0 <= x <= 1  (with optional fixed vars).

    We encode x <= 1 implicitly via upper-bound substitution or explicitly via
    slack variables s_i: x_i + s_i = 1, x_i >= 0, s_i >= 0.
    Actually, for n <= 60, m <= 45, standard form with bounded variables
    (upper-bounded simplex) has ONLY m rows and n columns — super fast!
    """

    def __init__(self, n: int, clauses: list[tuple[int, int, int]]):
        self.n = n
        self.m = len(clauses)
        self.clauses = clauses
        # Build A (m x n)
        self.A = [[0.0] * n for _ in range(self.m)]
        for ci, (a, b, c) in enumerate(clauses):
            self.A[ci][a] += 1.0
            self.A[ci][b] += 1.0
            self.A[ci][c] += 1.0

    def solve(
        self,
        c: list[float],
        lb: list[float] | None = None,
        ub: list[float] | None = None,
        return_tableau: bool = False,
    ) -> tuple[str, float, list[float] | None, tuple | None]:
        """Solve max c^T x s.t. A x = 1, lb <= x <= ub using explicit slacks.

        To keep implementation 100% rock-solid (and directly expose Gomory cuts
        from the standard-form simplex tableau!), we use standard form:
          Variables: x_0..x_{n-1} >= 0, s_0..s_{n-1} >= 0
          Constraints (m + n rows):
            A x = 1            (m rows)
            x_i + s_i = ub_i - lb_i   (after shifting x' = x - lb)
        For n <= 60, m <= 45, tableau has ~100 rows x ~120 cols, solving in ~5ms!
        """
        n = self.n
        m = self.m
        if lb is None:
            lb = [0.0] * n
        if ub is None:
            ub = [1.0] * n

        # Shift variables: x_i = lb_i + y_i, 0 <= y_i <= u_i = ub_i - lb_i
        u = [ub[i] - lb[i] for i in range(n)]
        for i in range(n):
            if u[i] < -1e-12:
                return "INFEASIBLE", 0.0, None, None
            if u[i] < 0.0:
                u[i] = 0.0

        # RHS for A y = 1 - A lb
        b_eq = [1.0 - sum(self.A[r][j] * lb[j] for j in range(n)) for r in range(m)]
        c_shift = sum(c[j] * lb[j] for j in range(n))

        # Standard form:
        # Columns: 0..n-1 = y_i, n..2n-1 = s_i (slack for y_i + s_i = u_i),
        #          2n..2n+m-1 = artificial vars a_r for A y = b_eq
        n_rows = m + n
        n_vars_orig = 2 * n
        n_cols = 2 * n + m

        # Tableau T has n_rows + 1 rows (last row = objective), n_cols + 1 cols (last col = RHS)
        T = [[0.0] * (n_cols + 1) for _ in range(n_rows + 1)]
        basis = [-1] * n_rows

        # Rows 0..m-1: A y = b_eq (flip sign if b_eq[r] < 0 so artificial has +1)
        for r in range(m):
            sign = -1.0 if b_eq[r] < 0.0 else 1.0
            for j in range(n):
                T[r][j] = sign * self.A[r][j]
            T[r][2 * n + r] = 1.0
            T[r][n_cols] = sign * b_eq[r]
            basis[r] = 2 * n + r

        # Rows m..m+n-1: y_i + s_i = u_i
        for i in range(n):
            r = m + i
            T[r][i] = 1.0
            T[r][n + i] = 1.0
            T[r][n_cols] = u[i]
            basis[r] = n + i

        # Phase 1 objective: minimize sum of artificial vars <-> maximize -sum a_r
        # Reduced cost row (last row): z - sum c_j x_j = 0 -> store -c_j in last row,
        # pivot on most negative entry to maximize.
        # For max (-sum a_r): initial row has +1 on artificial cols, then subtract rows 0..m-1.
        for r in range(m):
            for col in range(n_cols + 1):
                T[n_rows][col] -= T[r][col]
            T[n_rows][2 * n + r] = 0.0  # already cancelled

        eps = 1e-10

        def run_simplex(active_cols: int, max_pivots: int = 5000) -> bool:
            for _ in range(max_pivots):
                # Dantzig's rule (most negative reduced cost), Bland tie-break if close
                obj_row = T[n_rows]
                enter = -1
                best_rc = -eps
                for col in range(active_cols):
                    v = obj_row[col]
                    if v < best_rc:
                        best_rc = v
                        enter = col
                if enter == -1:
                    return True  # optimal

                # Minimum ratio test
                leave = -1
                best_ratio = float("inf")
                for r in range(n_rows):
                    a_re = T[r][enter]
                    if a_re > eps:
                        ratio = T[r][n_cols] / a_re
                        if ratio < best_ratio - 1e-12 or (
                            abs(ratio - best_ratio) <= 1e-12 and basis[r] < basis[leave]
                        ):
                            best_ratio = ratio
                            leave = r
                if leave == -1:
                    return False  # unbounded

                # Pivot on (leave, enter)
                piv_row = T[leave]
                piv_val = piv_row[enter]
                inv_piv = 1.0 / piv_val
                for col in range(active_cols):
                    if piv_row[col] != 0.0:
                        piv_row[col] *= inv_piv
                piv_row[n_cols] *= inv_piv
                piv_row[enter] = 1.0

                for r in range(n_rows + 1):
                    if r == leave:
                        continue
                    row_r = T[r]
                    fac = row_r[enter]
                    if fac != 0.0:
                        for col in range(active_cols):
                            pv = piv_row[col]
                            if pv != 0.0:
                                row_r[col] -= fac * pv
                        row_r[n_cols] -= fac * piv_row[n_cols]
                        row_r[enter] = 0.0

                basis[leave] = enter
            return False

        # Run Phase 1
        ok1 = run_simplex(n_cols)
        if not ok1 or T[n_rows][n_cols] < -1e-6:
            return "INFEASIBLE", 0.0, None, None

        # Drive any remaining artificial variables out of the basis
        for r in range(n_rows):
            if basis[r] >= n_vars_orig:
                # Find any non-artificial column with nonzero entry
                enter = -1
                for col in range(n_vars_orig):
                    if abs(T[r][col]) > 1e-9:
                        enter = col
                        break
                if enter != -1:
                    piv_row = T[r]
                    inv_piv = 1.0 / piv_row[enter]
                    for col in range(n_vars_orig):
                        piv_row[col] *= inv_piv
                    piv_row[n_cols] *= inv_piv
                    piv_row[enter] = 1.0
                    for rr in range(n_rows):
                        if rr == r:
                            continue
                        fac = T[rr][enter]
                        if fac != 0.0:
                            for col in range(n_vars_orig):
                                T[rr][col] -= fac * piv_row[col]
                            T[rr][n_cols] -= fac * piv_row[n_cols]
                            T[rr][enter] = 0.0
                    basis[r] = enter

        # Phase 2: set objective max c^T y  -> row has -c_j for j < n
        T[n_rows] = [0.0] * (n_cols + 1)
        for j in range(n):
            T[n_rows][j] = -c[j]
        # Eliminate basic variables from objective row
        for r in range(n_rows):
            bvar = basis[r]
            if bvar < n and T[n_rows][bvar] != 0.0:
                fac = T[n_rows][bvar]
                row_r = T[r]
                for col in range(n_vars_orig):
                    if row_r[col] != 0.0:
                        T[n_rows][col] -= fac * row_r[col]
                T[n_rows][n_cols] -= fac * row_r[n_cols]
                T[n_rows][bvar] = 0.0

        ok2 = run_simplex(n_vars_orig)
        if not ok2:
            return "ERROR", 0.0, None, None

        # Extract solution
        y = [0.0] * n
        for r in range(n_rows):
            bv = basis[r]
            if bv < n:
                y[bv] = T[r][n_cols]
        x = [lb[i] + y[i] for i in range(n)]
        obj = T[n_rows][n_cols] + c_shift

        tab_info = (T, basis, n_rows, n_vars_orig, n_cols) if return_tableau else None
        return "OPTIMAL", obj, x, tab_info


# ---------------------------------------------------------------------------
# Pillar 3: Adversarial Rank-1 Chvatal-Gomory Cut Search
# ---------------------------------------------------------------------------

def phi_cost(t: float) -> float:
    """Exact rank-1 CG slack cost phi(t) = min(1/3 * {t}, 2/3 * (1 - {t}))."""
    f = t - math.floor(t)
    return min((1.0 / 3.0) * f, (2.0 / 3.0) * (1.0 - f))


def round_dual_to_cut(n: int, clauses: list[tuple[int, int, int]], u: list[float]) -> tuple[list[int], float, float]:
    """Given dual multipliers u in R^m, construct optimal rank-1 CG cut a^T x <= floor(b)
    minimizing b - a^T x* at x* = 1/3.

    Returns (a, b_rhs, violation_at_third) where violation = a^T (1/3) - floor(b_rhs).
    """
    c = [0.0] * n
    for ci, (va, vb, vc) in enumerate(clauses):
        uc = u[ci]
        if uc != 0.0:
            c[va] += uc
            c[vb] += uc
            c[vc] += uc

    a = [0] * n
    v_sum = 0.0
    for i in range(n):
        ci_val = c[i]
        fl = math.floor(ci_val + 1e-12)
        frac = ci_val - fl
        if frac < 1e-10 or frac > 1.0 - 1e-10:
            a[i] = int(round(ci_val))
        elif frac <= 2.0 / 3.0:
            # Round DOWN: w_i = frac, v_i = 0, cost = (1/3) frac
            a[i] = fl
        else:
            # Round UP: v_i = 1 - frac, cost = (2/3)(1 - frac)
            a[i] = fl + 1
            v_sum += 1.0 - frac

    b = sum(u) + v_sum
    b_floor = math.floor(b + 1e-9)
    lhs_third = sum(a) / 3.0
    viol = lhs_third - b_floor
    return a, b, viol


def adversarial_rank1_cg_search(
    n: int,
    clauses: list[tuple[int, int, int]],
    lp: SimplexLP,
    n_gomory_trials: int = 120,
    n_dual_trials: int = 400,
    seed: int = 42,
) -> dict:
    """Deploy multiple rank-1 CG adversaries to try to separate x* = 1/3 from P^(1)(F)."""
    rng = random.Random(seed)
    m = len(clauses)
    v2c = build_var_to_clauses(n, clauses)

    found_cuts: list[dict] = []

    def check_cut_exact(a: list[int], source: str) -> bool:
        s_a = sum(a)
        if s_a % 3 == 0:
            return False  # a^T (1/3) is integer, cannot be cut off
        status, opt, _, _ = lp.solve([float(x) for x in a])
        if status != "OPTIMAL":
            return False
        rhs_floor = math.floor(opt + 1e-7)
        lhs_third = s_a / 3.0
        if lhs_third > rhs_floor + 1e-6:
            found_cuts.append({
                "source": source,
                "a_nnz": sum(1 for x in a if x != 0),
                "a_sum": s_a,
                "lhs_third": round(lhs_third, 5),
                "lp_max": round(opt, 5),
                "rhs_floor": rhs_floor,
                "violation": round(lhs_third - rhs_floor, 5),
                "a_sparse": [(i, x) for i, x in enumerate(a) if x != 0][:15],
            })
            return True
        return False

    # Adversary 1: All 1-variable cuts (+/- e_i)
    adv1_tested = 0
    adv1_cuts = 0
    for i in range(n):
        for sgn in (1, -1):
            a = [0] * n
            a[i] = sgn
            adv1_tested += 1
            if check_cut_exact(a, "1var"):
                adv1_cuts += 1

    # Adversary 2: Sampled 2-var and 4-var cuts (incl. -e_u - e_v, +e_u + e_v)
    adv2_tested = 0
    adv2_cuts = 0
    # Test all pairs if n <= 20, else sample 120 pairs
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    if len(pairs) > 120:
        pairs = rng.sample(pairs, 120)
    for i, j in pairs:
        for sgn in (1, -1):
            a = [0] * n
            a[i] = sgn
            a[j] = sgn
            adv2_tested += 1
            if check_cut_exact(a, "2var"):
                adv2_cuts += 1

    # Adversary 3: Simplex Tableau Gomory Fractional Cuts from random vertices of P(F)
    # Every row of the optimal simplex tableau is: x_B + sum_{j in N} bar_a_j x_j = bar_b
    # Gomory fractional cut: sum_{j in N} {bar_a_j} x_j >= {bar_b}
    # Since x_j = y_j (for j < n) and s_{j-n} = 1 - y_{j-n} (for n <= j < 2n),
    # we can evaluate LHS directly at x* = 1/3 (where y_i = 1/3, s_i = 2/3)!
    adv3_rows_checked = 0
    adv3_cuts = 0
    min_gomory_slack = float("inf")
    for trial in range(n_gomory_trials):
        c = [rng.gauss(0.0, 1.0) for _ in range(n)]
        status, _, _, tab_info = lp.solve(c, return_tableau=True)
        if status != "OPTIMAL" or tab_info is None:
            continue
        T, basis, n_rows, n_vars_orig, n_cols = tab_info
        for r in range(n_rows):
            rhs = T[r][n_cols]
            f0 = rhs - math.floor(rhs + 1e-9)
            if f0 < 1e-6 or f0 > 1.0 - 1e-6:
                continue
            adv3_rows_checked += 1
            # Evaluate Gomory cut LHS at x* = 1/3 (y_i = 1/3, s_i = 2/3)
            lhs_third = 0.0
            for j in range(n_vars_orig):
                if j == basis[r]:
                    continue
                aj = T[r][j]
                fj = aj - math.floor(aj + 1e-9)
                if fj > 1e-9 and fj < 1.0 - 1e-9:
                    val_j = (1.0 / 3.0) if j < n else (2.0 / 3.0)
                    lhs_third += fj * val_j
            slack = lhs_third - f0
            if slack < min_gomory_slack:
                min_gomory_slack = slack
            if slack < -1e-6:
                adv3_cuts += 1
                # Convert Gomory cut to explicit integer a^T x <= floor(b) for verification
                # x_B + sum floor(a_j) x_j <= floor(rhs)
                a_vec = [0] * n
                rhs_shift = math.floor(rhs + 1e-9)
                bv = basis[r]
                if bv < n:
                    a_vec[bv] += 1
                else:
                    # s_{bv-n} = 1 - x_{bv-n}
                    a_vec[bv - n] -= 1
                    rhs_shift -= 1
                for j in range(n_vars_orig):
                    if j == bv:
                        continue
                    fl_j = math.floor(T[r][j] + 1e-9)
                    if fl_j != 0:
                        if j < n:
                            a_vec[j] += fl_j
                        else:
                            a_vec[j - n] -= fl_j
                            rhs_shift -= fl_j
                found_cuts.append({
                    "source": f"gomory_tableau_t{trial}",
                    "a_nnz": sum(1 for x in a_vec if x != 0),
                    "a_sum": sum(a_vec),
                    "lhs_third": round(sum(a_vec) / 3.0, 5),
                    "rhs_floor": rhs_shift,
                    "violation": round(-slack, 5),
                    "a_sparse": [(i, x) for i, x in enumerate(a_vec) if x != 0][:15],
                })

    # Adversary 4: Dual-guided u in {0, 1/2, 1/3, 2/3}^m on local balls & random subsets
    adv4_tested = 0
    adv4_cuts = 0
    min_dual_gap = float("inf")
    for trial in range(n_dual_trials):
        u = [0.0] * m
        mode = trial % 4
        if mode == 0:
            # 1/2 on a BFS cluster of clauses of size 2..min(12, m)
            start_c = rng.randrange(m)
            sz = rng.randint(2, min(12, m))
            comp = {start_c}
            q = deque([start_c])
            while q and len(comp) < sz:
                ci = q.popleft()
                for v in clauses[ci]:
                    for cj in v2c[v]:
                        if cj not in comp and len(comp) < sz:
                            comp.add(cj)
                            q.append(cj)
            for ci in comp:
                u[ci] = 0.5
        elif mode == 1:
            # {1/3, 2/3} on a BFS cluster of clauses
            start_c = rng.randrange(m)
            sz = rng.randint(2, min(12, m))
            comp = {start_c}
            q = deque([start_c])
            while q and len(comp) < sz:
                ci = q.popleft()
                for v in clauses[ci]:
                    for cj in v2c[v]:
                        if cj not in comp and len(comp) < sz:
                            comp.add(cj)
                            q.append(cj)
            for ci in comp:
                u[ci] = rng.choice([1.0 / 3.0, 2.0 / 3.0])
        elif mode == 2:
            # Random sparse u in {1/2}
            k = rng.randint(2, max(2, m // 2))
            for ci in rng.sample(range(m), k):
                u[ci] = 0.5
        else:
            # Random sparse u in {1/3, 2/3, 1/4, 3/4}
            k = rng.randint(2, max(2, m // 2))
            for ci in rng.sample(range(m), k):
                u[ci] = rng.choice([0.25, 1.0 / 3.0, 0.5, 2.0 / 3.0, 0.75])

        adv4_tested += 1
        a, b, viol = round_dual_to_cut(n, clauses, u)
        if sum(a) % 3 != 0:
            gap = b - (sum(a) / 3.0)
            if gap < min_dual_gap:
                min_dual_gap = gap
        if viol > 1e-6:
            adv4_cuts += 1
            found_cuts.append({
                "source": f"dual_u_mode{mode}",
                "a_nnz": sum(1 for x in a if x != 0),
                "a_sum": sum(a),
                "lhs_third": round(sum(a) / 3.0, 5),
                "dual_b": round(b, 5),
                "rhs_floor": math.floor(b + 1e-9),
                "violation": round(viol, 5),
                "a_sparse": [(i, x) for i, x in enumerate(a) if x != 0][:15],
            })

    return {
        "x_third_separated_in_rank1": len(found_cuts) > 0,
        "total_separating_cuts_found": len(found_cuts),
        "adv1_1var": {"tested": adv1_tested, "cuts": adv1_cuts},
        "adv2_2var": {"tested": adv2_tested, "cuts": adv2_cuts},
        "adv3_gomory_tableau": {
            "rows_checked": adv3_rows_checked,
            "cuts": adv3_cuts,
            "min_slack": round(min_gomory_slack, 5) if min_gomory_slack < 1e9 else None,
        },
        "adv4_dual_u": {
            "tested": adv4_tested,
            "cuts": adv4_cuts,
            "min_b_minus_ax_third": round(min_dual_gap, 5) if min_dual_gap < 1e9 else None,
        },
        "example_cuts": found_cuts[:3],
    }


# ---------------------------------------------------------------------------
# Pillar 4: Testing BO06 Single-Wave Protection Obstructions Explicitly
# ---------------------------------------------------------------------------

def test_bo06_obstructions(
    n: int,
    clauses: list[tuple[int, int, int]],
    waves_t0: list[tuple[int, list[float]]],
    waves_t1: list[tuple[int, list[float]]],
    lp: SimplexLP,
    seed: int = 123,
) -> dict:
    """Test whether the single-wave family W = {y^(i,0), y^(i,1)} actually satisfies
    max_{y in W} a^T y >= ceil(a^T x*), vs. the full polytope P(F).
    """
    rng = random.Random(seed)
    all_waves = [y for _, y in waves_t0] + [y for _, y in waves_t1]
    if not all_waves:
        return {"waves_available": 0}

    # Test 1: Negative pair objectives a = -e_u - e_v (1/3 asymmetry test!)
    neg_pair_total = 0
    neg_pair_wave_fails = 0
    neg_pair_polytope_fails = 0
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    if len(pairs) > 80:
        pairs = rng.sample(pairs, 80)
    for u, v in pairs:
        neg_pair_total += 1
        # a^T x* = -2/3, ceil(a^T x*) = 0
        best_wave = max(-y[u] - y[v] for y in all_waves)
        if best_wave < -1e-6:
            neg_pair_wave_fails += 1
            # Check if P(F) itself succeeds!
            a = [0.0] * n
            a[u] = -1.0
            a[v] = -1.0
            st, opt, _, _ = lp.solve(a)
            if st == "OPTIMAL" and opt < -1e-6:
                neg_pair_polytope_fails += 1

    # Test 2: Random dense integer objectives a in {-1, 0, 1}^n with sum(a) != 0 mod 3
    dense_total = 0
    dense_wave_fails = 0
    dense_polytope_fails = 0
    for _ in range(100):
        a_int = [rng.choice([-1, 0, 1]) for _ in range(n)]
        if sum(a_int) % 3 == 0:
            a_int[0] = 1 if a_int[0] != 1 else -1
            if sum(a_int) % 3 == 0:
                a_int[1] = 1 if a_int[1] != 1 else -1
        dense_total += 1
        target_ceil = math.ceil(sum(a_int) / 3.0)
        best_wave = max(sum(a_int[j] * y[j] for j in range(n)) for y in all_waves)
        if best_wave < target_ceil - 1e-6:
            dense_wave_fails += 1
            st, opt, _, _ = lp.solve([float(x) for x in a_int])
            if st == "OPTIMAL" and opt < target_ceil - 1e-6:
                dense_polytope_fails += 1

    # Test 3: Wave-cancellation adversarial objective: a_j = +1 on negative lobe of a wave
    # For a wave y^(i,1), set a_j = +1 on neighbors of i (where y_j = 0) and a_i = +1?
    # Actually set a_j = -1 on EVERY coordinate where y_j > 1/3, and +1 where y_j < 1/3 -> worst for that wave!
    # Check if OTHER waves rescue it, or if sum of all-negative a = (-1, -1, ..., -1) (if n % 3 != 0) fails!
    all_neg_result = None
    if n % 3 != 0:
        a_neg = [-1] * n
        target_ceil = math.ceil(-n / 3.0)
        best_wave = max(-sum(y) for y in all_waves)
        st, opt, _, _ = lp.solve([float(x) for x in a_neg])
        all_neg_result = {
            "a_sum": -n,
            "target_ceil": target_ceil,
            "best_wave": round(best_wave, 5),
            "wave_protects": best_wave >= target_ceil - 1e-6,
            "polytope_max": round(opt, 5) if st == "OPTIMAL" else None,
            "polytope_protects": (st == "OPTIMAL" and opt >= target_ceil - 1e-6),
        }

    return {
        "waves_available": len(all_waves),
        "neg_pair_test": {
            "tested": neg_pair_total,
            "single_wave_family_fails": neg_pair_wave_fails,
            "full_polytope_fails": neg_pair_polytope_fails,
        },
        "dense_random_a_test": {
            "tested": dense_total,
            "single_wave_family_fails": dense_wave_fails,
            "full_polytope_fails": dense_polytope_fails,
        },
        "all_neg_ones_test": all_neg_result,
    }


# ---------------------------------------------------------------------------
# Main Experimental Suite
# ---------------------------------------------------------------------------

def sample_high_girth_unsat_f1(
    n: int,
    m: int,
    min_girth: int,
    seed_start: int,
    max_tries: int = 300,
) -> tuple[int, list[tuple[int, int, int]], int, int] | None:
    """Sample an UNSAT random 3-uniform hypergraph with girth >= min_girth via cycle-avoiding sampling."""
    for attempt in range(max_tries):
        seed = seed_start + attempt
        rng = random.Random(seed)
        clauses: list[tuple[int, int, int]] = []
        v_adj: list[set[int]] = [set() for _ in range(n)]
        c_vars: list[tuple[int, int, int]] = []

        def dist_vars(u: int, target_set: set[int], max_d: int) -> int:
            if u in target_set:
                return 0
            vis_v = {u}
            vis_c: set[int] = set()
            q = deque([(u, 0)])
            while q:
                cur, d = q.popleft()
                if d >= max_d:
                    continue
                for ci in v_adj[cur]:
                    if ci in vis_c:
                        continue
                    vis_c.add(ci)
                    for w in c_vars[ci]:
                        if w in target_set:
                            return d + 1
                        if w not in vis_v:
                            vis_v.add(w)
                            q.append((w, d + 1))
            return max_d + 1

        fails = 0
        req = min_girth - 1
        while len(clauses) < m and fails < 5000:
            a, b, c = sorted(rng.sample(range(n), 3))
            if dist_vars(a, {b, c}, req - 1) < req or dist_vars(b, {c}, req - 1) < req:
                fails += 1
                continue
            ci = len(clauses)
            clauses.append((a, b, c))
            c_vars.append((a, b, c))
            v_adj[a].add(ci)
            v_adj[b].add(ci)
            v_adj[c].add(ci)
        if len(clauses) < m:
            continue
        inst = Monotone1in3Instance(n_vars=n, clauses=tuple(clauses), metadata={"seed": seed})
        is_sat, _ = exact_dpll_solve(inst)
        if not is_sat:
            g = compute_hypergraph_girth(n, clauses)
            return n, clauses, g, seed
    return None


def run_small_medium_suite() -> list[dict]:
    print("=" * 78)
    print("PART A: SMALL / MEDIUM UNSAT RANDOM F1 INSTANCES (Exact LP + Rank-1 CG Lab)")
    print("=" * 78)

    configs = [
        # (label, n, m, min_girth, seed_start, use_cycle_avoid)
        ("F1_n15_m12_g2_lowgirth", 15, 12, 2, 100, False),
        ("F1_n21_m16_g3_highgirth", 21, 16, 3, 200, False),
        ("F1_n30_m22_g3_highgirth", 30, 22, 3, 400, False),
        ("F1_n50_m35_g4_highgirth", 50, 35, 4, 2040, True),
        ("F1_n60_m41_g4_highgirth", 60, 41, 4, 2050, True),
        ("F1_n75_m50_g4_highgirth", 75, 50, 4, 2000, True),
    ]

    results = []
    for label, n, m, min_g, s0, use_ca in configs:
        t0 = time.time()
        if use_ca:
            found = sample_high_girth_unsat_f1(n, m, min_g, s0, max_tries=200)
        else:
            found = sample_unsat_f1(n, m, min_g, s0, max_tries=5000)
        if found is None:
            print(f"[{label}] Could not find UNSAT instance with girth >= {min_g}")
            continue
        n, clauses, g, seed = found
        fp = fp_consistency_check(n, clauses)
        fp_all_ok = all(v["consistent"] for v in fp.values())

        # Wave absorption: both pin modes
        w_tree = test_wave_absorption(n, clauses, pin_mode="tree")
        w_b01 = test_wave_absorption(n, clauses, pin_mode="boundary01")

        # Exact LP check for existence of y^(i,0), y^(i,1) in P(F)
        lp = SimplexLP(n, clauses)
        lp_ok_0 = 0
        lp_ok_1 = 0
        min_max_xi = 1.0
        for i in range(n):
            c = [0.0] * n
            c[i] = 1.0
            st1, mx, _, _ = lp.solve(c)
            if st1 == "OPTIMAL":
                if mx >= 0.9999:
                    lp_ok_1 += 1
                if mx < min_max_xi:
                    min_max_xi = mx
            c[i] = -1.0
            st0, mn_neg, _, _ = lp.solve(c)
            if st0 == "OPTIMAL" and -mn_neg <= 0.0001:
                lp_ok_0 += 1

        # Adversarial Rank-1 CG search
        adv = adversarial_rank1_cg_search(n, clauses, lp, n_gomory_trials=60, n_dual_trials=400, seed=seed)

        # BO06 Obstruction tests using the best available wave set
        use_w = w_b01 if w_b01["both_success"] >= w_tree["both_success"] else w_tree
        obs = test_bo06_obstructions(n, clauses, use_w["waves_t0"], use_w["waves_t1"], lp, seed=seed)

        dt = time.time() - t0
        rec = {
            "label": label,
            "n": n,
            "m": m,
            "alpha": round(m / n, 4),
            "girth_hyp": g,
            "seed": seed,
            "fp_consistent_all_small_primes": fp_all_ok,
            "fp_details": fp,
            "wave_tree_pin": {k: v for k, v in w_tree.items() if k not in ("waves_t1", "waves_t0", "radii")},
            "wave_b01_pin": {k: v for k, v in w_b01.items() if k not in ("waves_t1", "waves_t0", "radii")},
            "lp_exact_coord_extremes": {
                "y_i_eq_1_feasible": lp_ok_1,
                "y_i_eq_0_feasible": lp_ok_0,
                "min_of_max_xi": round(min_max_xi, 5),
                "out_of": n,
            },
            "rank1_cg_adversary": adv,
            "bo06_obstruction_tests": obs,
            "elapsed_sec": round(dt, 2),
        }
        results.append(rec)

        print(
            f"\n[{label}] n={n}, m={m} (a={m/n:.3f}), g_hyp={g}, seed={seed} ({dt:.1f}s)\n"
            f"  F_p consistent (p<=13): {fp_all_ok} | LP exact y_i=1: {lp_ok_1}/{n} (min_max={min_max_xi:.4f}), y_i=0: {lp_ok_0}/{n}\n"
            f"  Tree-pin wave absorption:  both={w_tree['both_success']}/{n} (sing_t1={w_tree['cg_singular_t1']}, "
            f"r_mean={w_tree['radius_mean']}, max||r||_inf={w_tree['max_r_inf_t1']:.4f}, max||d||_conv={w_tree['max_delta_inf_t1_conv']:.4f})\n"
            f"  B01-pin  wave absorption:  both={w_b01['both_success']}/{n} (sing_t1={w_b01['cg_singular_t1']}, "
            f"max||d||_conv={w_b01['max_delta_inf_t1_conv']:.4f}, min_y1={w_b01['min_y_t1_conv']:.4f}, max_y1={w_b01['max_y_t1_conv']:.4f})\n"
            f"  Rank-1 CG Adversary:       separated={adv['x_third_separated_in_rank1']} "
            f"(cuts={adv['total_separating_cuts_found']}, gomory_min_slack={adv['adv3_gomory_tableau']['min_slack']}, "
            f"dual_min_gap={adv['adv4_dual_u']['min_b_minus_ax_third']})"
        )
        if adv["example_cuts"]:
            print(f"    -> Example rank-1 cut: {adv['example_cuts'][0]}")
        if obs.get("waves_available", 0) > 0:
            print(
                f"  BO06 Obstructions (W={obs['waves_available']} waves): "
                f"neg_pair wave_fails={obs['neg_pair_test']['single_wave_family_fails']}/{obs['neg_pair_test']['tested']} "
                f"(P(F) fails={obs['neg_pair_test']['full_polytope_fails']}), "
                f"dense_a wave_fails={obs['dense_random_a_test']['single_wave_family_fails']}/{obs['dense_random_a_test']['tested']} "
                f"(P(F) fails={obs['dense_random_a_test']['full_polytope_fails']})"
            )

    return results


def run_frontier_suite() -> list[dict]:
    print("\n" + "=" * 78)
    print("PART B: FRONTIER & LARGE BENCHMARK INSTANCES (Wave Absorption + F_p Check)")
    print("=" * 78)

    frontier_files = [
        ("F1-150 (s2133)", "F1_random_crit_n150_s20262133.opb", 150),
        ("F4-300 (s4511)", "F4_3sat_high_girth_t300_s20304511.opb", 120),
        ("F1-600 (s0565)", "F1_random_crit_n600_s20310565.opb", 120),
        ("F4-600 (s8727)", "F4_3sat_high_girth_t600_s20328727.opb", 120),
        ("F4-600 (s9736)", "F4_3sat_high_girth_t600_s20329736.opb", 120),
    ]

    results = []
    for short, fname, n_samp in frontier_files:
        path = os.path.join(OPB_DIR, fname)
        if not os.path.exists(path):
            print(f"[{short}] MISSING: {path}")
            continue
        t0 = time.time()
        n, clauses = parse_opb(path)
        m = len(clauses)
        degen_vars = set()
        degen = 0
        for a, b, c in clauses:
            if len({a, b, c}) < 3:
                degen += 1
                degen_vars.update((a, b, c))
        fp = fp_consistency_check(n, clauses, primes=(2, 3, 5, 7))
        fp_all_ok = all(v["consistent"] for v in fp.values())

        # Exclude degenerate anchor vars from wave test (they are forced 0/1 in P(F) already)
        non_degen_vars = [v for v in range(n) if v not in degen_vars]
        rng = random.Random(2026)
        sample_vars = sorted(rng.sample(non_degen_vars, min(n_samp, len(non_degen_vars))))
        w_tree = test_wave_absorption(n, clauses, sample_vars=sample_vars, pin_mode="tree")
        w_b01 = test_wave_absorption(n, clauses, sample_vars=sample_vars, pin_mode="boundary01")

        dt = time.time() - t0
        rec = {
            "short": short,
            "file": fname,
            "n": n,
            "m": m,
            "alpha": round(m / n, 4),
            "degenerate_clauses": degen,
            "fp_consistent_p_le_7": fp_all_ok,
            "fp_details": fp,
            "wave_tree_pin": {k: v for k, v in w_tree.items() if k not in ("waves_t1", "waves_t0", "radii")},
            "wave_b01_pin": {k: v for k, v in w_b01.items() if k not in ("waves_t1", "waves_t0", "radii")},
            "elapsed_sec": round(dt, 2),
        }
        results.append(rec)

        print(
            f"\n[{short}] n={n}, m={m} (a={m/n:.4f}), degen={degen} ({dt:.1f}s)\n"
            f"  F_p consistent (p<=7): {fp_all_ok} | ranks: "
            + ", ".join(f"p={p}:{v['rank']}/{m}" for p, v in fp.items())
            + f"\n  Tree-pin wave ({len(sample_vars)} non-anchor vars): both={w_tree['both_success']}/{len(sample_vars)}, "
            f"t1={w_tree['target1_success']}, t0={w_tree['target0_success']}, sing_t1={w_tree['cg_singular_t1']}, "
            f"r_mean={w_tree['radius_mean']}, r_max={w_tree['radius_max']}, "
            f"max||r||_inf={w_tree['max_r_inf_t1']:.4f}, max||d||_conv={w_tree['max_delta_inf_t1_conv']:.4f}\n"
            f"  B01-pin  wave ({len(sample_vars)} non-anchor vars): both={w_b01['both_success']}/{len(sample_vars)}, "
            f"t1={w_b01['target1_success']}, t0={w_b01['target0_success']}, sing_t1={w_b01['cg_singular_t1']}, "
            f"max||d||_conv={w_b01['max_delta_inf_t1_conv']:.4f}, min_y1={w_b01['min_y_t1_conv']:.4f}, max_y1={w_b01['max_y_t1_conv']:.4f}"
        )

    return results


def main() -> None:
    part_a = run_small_medium_suite()
    part_b = run_frontier_suite()
    out = {"part_a_small_medium": part_a, "part_b_frontier": part_b}
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved full results to {OUT_JSON}")


if __name__ == "__main__":
    main()
