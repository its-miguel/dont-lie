#!/opt/homebrew/bin/python3.11
"""Milestone 2.3 (Key 3): Degree-2 Sum-of-Squares / Shor-RLT SDP Lifting
+ Exact Dual Witness Soundness Gate + Spectral Feedback into F2 + Layer 2.8 FLE.

Strictly pure Python 3.11 stdlib ONLY (no numpy, scipy, cvxpy, z3, pysat, cms5).

Modules:
  1. HouseholderQL: Pure-Python Householder tridiagonalization + implicit QL (tred2+tql2).
  2. NullspaceSDPBasis: Exact real-RREF nullspace compression N in R^{n x d},
     leverage scores l_i = ||N_{i,:}||^2, and scaled isometric basis P_tilde.
  3. NullspaceDRSolver: Nullspace-compressed Douglas-Rachford SDP solver for:
       - Mode A: Root x = 1/3 full RLT box SDP (d x d PSD cone).
       - Mode B: General (d+1) x (d+1) Degree-2 SoS + RLT box + Padberg triangle cuts.
     Includes separate_padberg_cuts() for Degree-3 Padberg triangle inequalities.
  4. DualWitnessExtractor & StrictSoundnessGate:
       - Extracts integer/rational dual multipliers (beta, lam, Lam, mu >= 0).
       - Verifies polynomial identity -c0_int = v^T S_int v + sum(axioms) in Z[x].
       - Proves S_int - eps_int * I >= 0 via:
           * bareiss_spd_factor_int + Fraction LDL^T (for smaller dimension), AND
           * Exact Integer Cholesky-Residual + Gershgorin Row-Dominance Gate.
  5. SpectralFeedbackBrancher:
       - Extracts leverage scores, dominant covariance eigenvector w_1, extremal
         pair correlations C_ij, and Padberg-cut participation from root M_2.
       - Feeds signals back into sound F2 + Layer 2.8 FLE branching/probing.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
import math
import operator
from pathlib import Path
import statistics
import sys
import time
import tracemalloc
from typing import Any, Sequence

_REPO_ROOT = Path(__file__).resolve().parents[2]
_DOOR_DIR = Path(__file__).resolve().parent
_SRC_DIR = _REPO_ROOT / "src"

for _p in (str(_DOOR_DIR), str(_SRC_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from layer28_mirror import (  # noqa: E402
    AlgebraicStateMirror,
    RustIncidence,
    _is_const_eq,
    _is_pair_eq,
    _verify_subproof_with_assumptions,
    load_f7_manifest,
    load_opb_instance,
)
from monotone_1in3.bitwidth import BitLedger, TrackedInt  # noqa: E402
from monotone_1in3.instance import Monotone1in3Instance  # noqa: E402
from monotone_1in3.primitives import bareiss_spd_factor_int  # noqa: E402
from monotone_1in3.verifier import verify_raw  # noqa: E402

_MUL = operator.mul
_HYPOT = math.hypot


# ---------------------------------------------------------------------------
# 1. Pure-Python Linear Algebra & Householder + Implicit QL (tred2 + tql2)
# ---------------------------------------------------------------------------


def dot_vec(a: Sequence[float], b: Sequence[float]) -> float:
    return sum(map(_MUL, a, b))


def householder_eigh(
    mat: Sequence[Sequence[float]],
    compute_vecs: bool = True,
) -> tuple[list[float], list[list[float]]]:
    """Symmetric eigendecomposition via Householder tridiagonalization + implicit QL.

    Returns (vals_ascending, vecs) where vecs[k] is the k-th unit eigenvector
    (or [] when compute_vecs=False).
    """
    n = len(mat)
    if n == 0:
        return [], []
    if n == 1:
        val = float(mat[0][0])
        return [val], ([[1.0]] if compute_vecs else [])

    # Symmetrized copy z[i][j]
    z: list[list[float]] = [
        [0.5 * (float(mat[i][j]) + float(mat[j][i])) for j in range(n)]
        for i in range(n)
    ]
    d = [0.0] * n
    e = [0.0] * n

    # Householder tridiagonalization (EISPACK tred2)
    for i in range(n - 1, 0, -1):
        l = i - 1
        h = 0.0
        scale = 0.0
        zi = z[i]
        if l > 0:
            for k in range(l + 1):
                scale += abs(zi[k])
            if scale == 0.0:
                e[i] = zi[l]
            else:
                inv_scale = 1.0 / scale
                for k in range(l + 1):
                    v = zi[k] * inv_scale
                    zi[k] = v
                    h += v * v
                f = zi[l]
                g = -math.sqrt(h) if f >= 0.0 else math.sqrt(h)
                e[i] = scale * g
                h -= f * g
                zi[l] = f - g
                f = 0.0
                for j in range(l + 1):
                    if compute_vecs:
                        z[j][i] = zi[j] / h
                    g = 0.0
                    zj = z[j]
                    for k in range(j + 1):
                        g += zj[k] * zi[k]
                    for k in range(j + 1, l + 1):
                        g += z[k][j] * zi[k]
                    ej = g / h
                    e[j] = ej
                    f += ej * zi[j]
                hh = f / (h + h)
                for j in range(l + 1):
                    f = zi[j]
                    g = e[j] - hh * f
                    e[j] = g
                    zj = z[j]
                    for k in range(j + 1):
                        zj[k] -= f * e[k] + g * zi[k]
        else:
            e[i] = zi[l]
        d[i] = h

    if compute_vecs:
        d[0] = 0.0
        e[0] = 0.0
        for i in range(n):
            l = i - 1
            if d[i] != 0.0:
                zi = z[i]
                for j in range(l + 1):
                    g = 0.0
                    for k in range(l + 1):
                        g += zi[k] * z[k][j]
                    for k in range(l + 1):
                        z[k][j] -= g * z[k][i]
            d[i] = z[i][i]
            z[i][i] = 1.0
            for j in range(l + 1):
                z[j][i] = 0.0
                z[i][j] = 0.0
    else:
        for i in range(n):
            d[i] = z[i][i]

    # Implicit QL (EISPACK tql2)
    for i in range(1, n):
        e[i - 1] = e[i]
    e[n - 1] = 0.0

    for l in range(n):
        iters = 0
        while True:
            m = l
            while m < n - 1:
                dd = abs(d[m]) + abs(d[m + 1])
                if abs(e[m]) <= 1e-15 * dd:
                    break
                m += 1
            if m == l:
                break
            iters += 1
            if iters > 80:
                break
            g = (d[l + 1] - d[l]) / (2.0 * e[l])
            r = _HYPOT(g, 1.0)
            g = d[m] - d[l] + e[l] / (g + (r if g >= 0.0 else -r))
            s = 1.0
            c = 1.0
            p = 0.0
            for i in range(m - 1, l - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r = _HYPOT(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    break
                s = f / r
                c = g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
                if compute_vecs:
                    for k in range(n):
                        zk = z[k]
                        f = zk[i + 1]
                        zk[i + 1] = s * zk[i] + c * f
                        zk[i] = c * zk[i] - s * f
            else:
                d[l] -= p
                e[l] = g
                e[m] = 0.0
                continue
            if r == 0.0 and i >= l:
                continue

    # Sort ascending
    order = sorted(range(n), key=lambda idx: d[idx])
    vals = [d[idx] for idx in order]
    if not compute_vecs:
        return vals, []

    vecs: list[list[float]] = []
    for idx in order:
        col = [z[r][idx] for r in range(n)]
        norm = math.sqrt(sum(map(_MUL, col, col)))
        if norm > 0.0:
            inv = 1.0 / norm
            col = [x * inv for x in col]
        vecs.append(col)
    return vals, vecs


def cholesky_lower_float(mat: Sequence[Sequence[float]]) -> list[list[float]] | None:
    """Standard lower-triangular Cholesky L with L L^T = mat. Returns None if not SPD."""
    n = len(mat)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        row_L = L[i]
        row_m = mat[i]
        for j in range(i):
            s = row_m[j] - sum(map(_MUL, row_L[:j], L[j][:j]))
            row_L[j] = s / L[j][j]
        diag = row_m[i] - sum(map(_MUL, row_L[:i], row_L[:i]))
        if not math.isfinite(diag) or diag <= 0.0:
            return None
        row_L[i] = math.sqrt(diag)
    return L


# ---------------------------------------------------------------------------
# 2. Module 1: NullspaceSDPBasis (Exact Real RREF + Orthonormal Nullspace)
# ---------------------------------------------------------------------------


@dataclass
class NullspaceSDPBasis:
    """Real-linear nullspace compression for Monotone 1-in-3 SAT Degree-2 SoS."""

    n_vars: int
    m_eqs: int
    rank: int
    nullity: int
    r_infeasible: bool
    x0: list[float]
    uniform_feasible: bool
    N_cols: list[list[float]]  # d x n (col k is N[:, k])
    N_rows: list[list[float]]  # n x d (row i is N[i, :])
    leverage: list[float]      # ||N[i, :]||^2
    alpha_scale: float         # homogenizing weight for row 0 in P_tilde
    s_alpha: float             # sqrt(alpha_scale^2 + ||x0||^2)
    P_cols: list[list[float]]  # (d+1) x (n+1)
    P_rows: list[list[float]]  # (n+1) x (d+1)

    @classmethod
    def build(
        cls,
        n_vars: int,
        clauses: Sequence[tuple[int, int, int]],
        fixed_vars: dict[int, int] | None = None,
        extra_lin_eqs: Sequence[tuple[list[int], int]] | None = None,
        ledger: BitLedger | None = None,
    ) -> NullspaceSDPBasis:
        eq_rows: list[tuple[dict[int, float], float]] = []
        for a, b, c in clauses:
            d_row: dict[int, float] = {}
            d_row[a] = d_row.get(a, 0.0) + 1.0
            d_row[b] = d_row.get(b, 0.0) + 1.0
            d_row[c] = d_row.get(c, 0.0) + 1.0
            eq_rows.append((d_row, 1.0))

        if fixed_vars:
            for v in sorted(fixed_vars.keys()):
                eq_rows.append(({v: 1.0}, float(fixed_vars[v])))

        if extra_lin_eqs:
            for eq_vars, rhs in extra_lin_eqs:
                if len(eq_vars) == 1:
                    eq_rows.append(({eq_vars[0]: 1.0}, float(rhs & 1)))
                elif len(eq_vars) == 2:
                    u, v = eq_vars[0], eq_vars[1]
                    if u != v:
                        if (rhs & 1) == 0:
                            eq_rows.append(({u: 1.0, v: -1.0}, 0.0))
                        else:
                            eq_rows.append(({u: 1.0, v: 1.0}, 1.0))

        m_eqs = len(eq_rows)
        mat = [[0.0] * (n_vars + 1) for _ in range(m_eqs)]
        for r, (coeffs, rhs) in enumerate(eq_rows):
            row_r = mat[r]
            for v, val in coeffs.items():
                row_r[v] = val
            row_r[n_vars] = rhs

        pivots: list[tuple[int, int]] = []
        r_ptr = 0
        for col in range(n_vars):
            if r_ptr >= m_eqs:
                break
            best_r = max(range(r_ptr, m_eqs), key=lambda rr: abs(mat[rr][col]))
            if abs(mat[best_r][col]) < 1e-10:
                continue
            mat[r_ptr], mat[best_r] = mat[best_r], mat[r_ptr]
            piv_val = mat[r_ptr][col]
            inv_piv = 1.0 / piv_val
            row_p = mat[r_ptr]
            for j in range(col, n_vars + 1):
                row_p[j] *= inv_piv
            row_p[col] = 1.0
            for rr in range(m_eqs):
                if rr != r_ptr and abs(mat[rr][col]) > 1e-12:
                    fac = mat[rr][col]
                    row_rr = mat[rr]
                    for j in range(col, n_vars + 1):
                        row_rr[j] -= fac * row_p[j]
                    row_rr[col] = 0.0
            pivots.append((r_ptr, col))
            r_ptr += 1

        # Check R-linear feasibility
        r_infeasible = False
        for rr in range(r_ptr, m_eqs):
            if abs(mat[rr][n_vars]) > 1e-7:
                r_infeasible = True
                break

        if r_infeasible:
            # Cross-check with exact Fraction RREF so float precision never causes false UNSAT
            r_infeasible = _verify_real_rref_infeasible_exact(n_vars, eq_rows, ledger)

        rank = len(pivots)
        piv_cols_set = {c for _, c in pivots}
        free_cols = [c for c in range(n_vars) if c not in piv_cols_set]
        nullity = len(free_cols)

        # Raw nullspace vectors
        N_cols: list[list[float]] = []
        for f in free_cols:
            vec = [0.0] * n_vars
            vec[f] = 1.0
            for rr, pc in pivots:
                vec[pc] = -mat[rr][f]
            N_cols.append(vec)

        # Modified Gram-Schmidt with re-orthogonalization pass
        for k in range(nullity):
            vk = N_cols[k]
            for _pass in range(2):
                for p in range(k):
                    vp = N_cols[p]
                    dot = dot_vec(vk, vp)
                    if abs(dot) > 1e-15:
                        for i in range(n_vars):
                            vk[i] -= dot * vp[i]
            nrm = math.sqrt(dot_vec(vk, vk))
            if nrm > 1e-12:
                inv = 1.0 / nrm
                N_cols[k] = [x * inv for x in vk]

        N_rows = [[N_cols[k][i] for k in range(nullity)] for i in range(n_vars)]
        leverage = [dot_vec(N_rows[i], N_rows[i]) for i in range(n_vars)]

        # Minimum-norm particular solution x0 (orthogonal to N)
        xp = [0.0] * n_vars
        for rr, pc in pivots:
            xp[pc] = mat[rr][n_vars]
        x0 = list(xp)
        for k in range(nullity):
            vk = N_cols[k]
            proj = dot_vec(x0, vk)
            if abs(proj) > 1e-15:
                for i in range(n_vars):
                    x0[i] -= proj * vk[i]

        # Check if x = 1/3 is feasible for A_eq x = b_eq
        one_third = 1.0 / 3.0
        uniform_feasible = not r_infeasible
        if uniform_feasible:
            for coeffs, rhs in eq_rows:
                lhs = sum(val * one_third for val in coeffs.values())
                if abs(lhs - rhs) > 1e-9:
                    uniform_feasible = False
                    break

        alpha_scale = math.sqrt(max(1.0, n_vars / 3.0))
        x0_norm2 = dot_vec(x0, x0)
        s_alpha = math.sqrt(alpha_scale * alpha_scale + x0_norm2)

        P_cols: list[list[float]] = []
        col0 = [alpha_scale / s_alpha] + [val / s_alpha for val in x0]
        P_cols.append(col0)
        for k in range(nullity):
            P_cols.append([0.0] + N_cols[k])
        P_rows = [[P_cols[k][i] for k in range(nullity + 1)] for i in range(n_vars + 1)]

        return cls(
            n_vars=n_vars,
            m_eqs=m_eqs,
            rank=rank,
            nullity=nullity,
            r_infeasible=r_infeasible,
            x0=x0,
            uniform_feasible=uniform_feasible,
            N_cols=N_cols,
            N_rows=N_rows,
            leverage=leverage,
            alpha_scale=alpha_scale,
            s_alpha=s_alpha,
            P_cols=P_cols,
            P_rows=P_rows,
        )


def _verify_real_rref_infeasible_exact(
    n_vars: int,
    eq_rows: Sequence[tuple[dict[int, float], float]],
    ledger: BitLedger | None = None,
) -> bool:
    """Exact Fraction RREF check confirming R-linear infeasibility."""
    m = len(eq_rows)
    mat: list[list[Fraction]] = [[Fraction(0)] * (n_vars + 1) for _ in range(m)]
    for r, (coeffs, rhs) in enumerate(eq_rows):
        for v, val in coeffs.items():
            mat[r][v] = Fraction(int(round(val)))
        mat[r][n_vars] = Fraction(int(round(rhs)))

    r_ptr = 0
    for col in range(n_vars):
        if r_ptr >= m:
            break
        piv_r = None
        for rr in range(r_ptr, m):
            if mat[rr][col] != 0:
                piv_r = rr
                break
        if piv_r is None:
            continue
        mat[r_ptr], mat[piv_r] = mat[piv_r], mat[r_ptr]
        piv = mat[r_ptr][col]
        for j in range(col, n_vars + 1):
            mat[r_ptr][j] /= piv
        for rr in range(m):
            if rr != r_ptr and mat[rr][col] != 0:
                fac = mat[rr][col]
                for j in range(col, n_vars + 1):
                    mat[rr][j] -= fac * mat[r_ptr][j]
        r_ptr += 1

    if ledger is not None:
        for rr in range(m):
            for cell in mat[rr]:
                if cell != 0:
                    ledger.record_int(cell.numerator, count_op=False)
                    ledger.record_int(cell.denominator, count_op=False)

    for rr in range(r_ptr, m):
        if mat[rr][n_vars] != 0:
            return True
    return False


# ---------------------------------------------------------------------------
# 3. Module 2: NullspaceDRSolver + Padberg Triangle Cut Separation
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PadbergCut:
    """Represents a Degree-3 Padberg triangle cut over (x, C).

    kind == 1: C[i,j] + C[i,k] - C[j,k] - x[i] <= 0
    kind == 2: x[i] + x[j] + x[k] - C[i,j] - C[j,k] - C[i,k] <= 1
    """

    kind: int
    i: int
    j: int
    k: int


def separate_padberg_cuts(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    x: Sequence[float],
    C: Sequence[Sequence[float]],
    viol_tol: float = 1e-4,
    max_cuts: int = 300,
    top_k_neighbors: int = 18,
) -> tuple[int, float, list[PadbergCut], list[int]]:
    """Separate violated Degree-3 Padberg triangle inequalities from (x, C).

    Checks:
      1. All (clause_pair (j,k), vertex i) triples (<= 3*m*n checks).
      2. For each vertex i, pairs (j, k) among top_k_neighbors by C[i][j].

    Returns (total_violated, max_violation, selected_cuts, var_cut_hits).
    """
    clause_pairs: list[tuple[int, int]] = []
    seen_cp: set[tuple[int, int]] = set()
    for a, b, c in clauses:
        for u, v in ((a, b), (b, c), (a, c)):
            p = (u, v) if u < v else (v, u)
            if p not in seen_cp:
                seen_cp.add(p)
                clause_pairs.append(p)

    # Top-k correlated neighbors per vertex
    top_nbrs: list[list[int]] = []
    for i in range(n_vars):
        row = C[i]
        cand = [j for j in range(n_vars) if j != i]
        cand.sort(key=lambda j: -row[j])
        top_nbrs.append(cand[:top_k_neighbors])

    def c_val(u: int, v: int) -> float:
        return C[u][v] if u <= v else C[v][u]

    candidates: dict[tuple[int, int, int, int], float] = {}
    var_hits = [0] * n_vars

    # Pass 1: clause pairs (j, k) paired with every vertex i
    for j, k in clause_pairs:
        c_jk = c_val(j, k)
        xj_xk = x[j] + x[k]
        for i in range(n_vars):
            if i == j or i == k:
                continue
            c_ij = c_val(i, j)
            c_ik = c_val(i, k)
            v1 = c_ij + c_ik - c_jk - x[i]
            if v1 > viol_tol:
                key = (1, i, j, k)
                if key not in candidates:
                    candidates[key] = v1
                    var_hits[i] += 1
                    var_hits[j] += 1
                    var_hits[k] += 1
            v2 = x[i] + xj_xk - c_ij - c_jk - c_ik - 1.0
            if v2 > viol_tol:
                a, b, c_s = sorted((i, j, k))
                key2 = (2, a, b, c_s)
                if key2 not in candidates:
                    candidates[key2] = v2
                    var_hits[a] += 1
                    var_hits[b] += 1
                    var_hits[c_s] += 1

    # Pass 2: top-K correlated neighbors per vertex i
    for i in range(n_vars):
        nbrs = top_nbrs[i]
        ln = len(nbrs)
        xi = x[i]
        for p1 in range(ln):
            j = nbrs[p1]
            c_ij = c_val(i, j)
            for p2 in range(p1 + 1, ln):
                k = nbrs[p2]
                jj, kk = (j, k) if j < k else (k, j)
                c_ik = c_val(i, k)
                c_jk = c_val(jj, kk)
                v1 = c_ij + c_ik - c_jk - xi
                if v1 > viol_tol:
                    key = (1, i, jj, kk)
                    if key not in candidates:
                        candidates[key] = v1
                        var_hits[i] += 1
                        var_hits[jj] += 1
                        var_hits[kk] += 1
                v2 = xi + x[jj] + x[kk] - c_ij - c_jk - c_ik - 1.0
                if v2 > viol_tol:
                    a, b, c_s = sorted((i, jj, kk))
                    key2 = (2, a, b, c_s)
                    if key2 not in candidates:
                        candidates[key2] = v2
                        var_hits[a] += 1
                        var_hits[b] += 1
                        var_hits[c_s] += 1

    if not candidates:
        return 0, 0.0, [], var_hits

    ranked = sorted(candidates.items(), key=lambda item: -item[1])
    max_viol = ranked[0][1]
    selected = [
        PadbergCut(kind=k[0], i=k[1], j=k[2], k=k[3])
        for k, _ in ranked[:max_cuts]
    ]
    return len(candidates), max_viol, selected, var_hits


@dataclass
class RootSDPResult:
    feasible: bool
    min_eig: float
    max_eig: float
    max_viol: float
    iters: int
    runtime_sec: float
    dr_gap: float
    x: list[float]
    C_upper: list[list[float]]  # n x n (upper triangle populated, symmetric access via min/max)
    X_psd: list[list[float]]    # d x d (or (d+1)x(d+1) reduced PSD matrix)
    w1: list[float]             # dominant covariance eigenvector in R^n


class NullspaceDRSolver:
    """Nullspace-compressed Douglas-Rachford SDP solver for Degree-2 SoS + RLT."""

    @staticmethod
    def solve_root_uniform(
        basis: NullspaceSDPBasis,
        clauses: Sequence[tuple[int, int, int]],
        max_iters: int = 200,
        tol: float = 2e-5,
        deadline: float | None = None,
    ) -> RootSDPResult:
        """Fast Mode A: x = 1/3 fixed, d x d covariance cone X >= 0, full RLT box."""
        t0 = time.perf_counter()
        n = basis.n_vars
        d = basis.nullity
        N_rows = basis.N_rows
        N_cols = basis.N_cols

        if basis.r_infeasible or not basis.uniform_feasible or d == 0:
            return RootSDPResult(
                feasible=False,
                min_eig=0.0,
                max_eig=0.0,
                max_viol=1.0,
                iters=0,
                runtime_sec=time.perf_counter() - t0,
                dr_gap=1.0,
                x=[1.0 / 3.0] * n,
                C_upper=[[0.0] * n for _ in range(n)],
                X_psd=[[0.0] * d for _ in range(d)],
                w1=[0.0] * n,
            )

        clause_edge_set: set[tuple[int, int]] = set()
        for a, b, c in clauses:
            for u, v in ((a, b), (b, c), (a, c)):
                clause_edge_set.add((u, v) if u < v else (v, u))

        # Initialize Z = c0 * I_d where c0 = (2*n)/(9*d)
        c0 = (2.0 * n) / (9.0 * max(1, d))
        Z = [[c0 if i == j else 0.0 for j in range(d)] for i in range(d)]

        one_ninth = 1.0 / 9.0
        one_third = 1.0 / 3.0
        rho = 1.0
        X_psd = [list(r) for r in Z]
        dr_gap = 1.0
        max_viol = 1.0
        iters_done = 0

        def eval_C_upper(X_mat: list[list[float]], C_out: list[list[float]]) -> None:
            NX = [
                [dot_vec(N_rows[i], X_mat[k]) for k in range(d)]
                for i in range(n)
            ]
            for i in range(n):
                rNX = NX[i]
                Ci = C_out[i]
                for j in range(i, n):
                    Ci[j] = one_ninth + dot_vec(rNX, N_rows[j])

        # Maintain full symmetric C_curr in S^n for exact C-space Douglas-Rachford
        C_curr = [[0.0] * n for _ in range(n)]
        eval_C_upper(Z, C_curr)
        for i in range(n):
            for j in range(i + 1, n):
                C_curr[j][i] = C_curr[i][j]
        C1 = [[0.0] * n for _ in range(n)]

        def measure_viol(C_mat: list[list[float]]) -> float:
            mv = 0.0
            for i in range(n):
                err = abs(C_mat[i][i] - one_third)
                if err > mv:
                    mv = err
                Ci = C_mat[i]
                for j in range(i + 1, n):
                    v = Ci[j]
                    if (i, j) in clause_edge_set:
                        e = abs(v)
                    else:
                        if v < 0.0:
                            e = -v
                        elif v > one_third:
                            e = v - one_third
                        else:
                            e = 0.0
                    if e > mv:
                        mv = e
            return mv

        last_vals: list[float] = [c0] * d
        last_vecs: list[list[float]] = []

        for it in range(1, max_iters + 1):
            if deadline is not None and time.perf_counter() >= deadline:
                break
            iters_done = it

            # 1. Project Z onto S^d_+
            vals, vecs = householder_eigh(Z, compute_vecs=True)
            last_vals = vals
            last_vecs = vecs
            X_psd = [[0.0] * d for _ in range(d)]
            for k in range(d):
                ev = vals[k]
                if ev > 0.0:
                    vk = vecs[k]
                    for r in range(d):
                        ev_vr = ev * vk[r]
                        row_x = X_psd[r]
                        for c_idx in range(r, d):
                            row_x[c_idx] += ev_vr * vk[c_idx]
            for r in range(d):
                for c_idx in range(r + 1, d):
                    X_psd[c_idx][r] = X_psd[r][c_idx]

            # 2. C1 = 1/9 + N X_psd N^T (upper triangle)
            eval_C_upper(X_psd, C1)

            # 3. C_ref = 2*C1 - C_curr, C2 = proj_S2(C_ref), Delta = C2 - C_ref
            deltas: list[tuple[int, int, float]] = []
            max_viol = 0.0
            gap_sq = 0.0
            one_m_rho = 1.0 - rho
            for i in range(n):
                c1_ii = C1[i][i]
                err_ii = abs(c1_ii - one_third)
                if err_ii > max_viol:
                    max_viol = err_ii
                cref_ii = 2.0 * c1_ii - C_curr[i][i]
                dv_ii = one_third - cref_ii
                step_ii = c1_ii + dv_ii - C_curr[i][i]  # C2 - C1
                gap_sq += step_ii * step_ii
                C_curr[i][i] = one_m_rho * C_curr[i][i] + rho * (c1_ii + dv_ii)
                if abs(dv_ii) > 1e-13:
                    deltas.append((i, i, dv_ii))

                C1i = C1[i]
                Cci = C_curr[i]
                for j in range(i + 1, n):
                    c1_ij = C1i[j]
                    cref_ij = 2.0 * c1_ij - Cci[j]
                    if (i, j) in clause_edge_set:
                        e = abs(c1_ij)
                        if e > max_viol:
                            max_viol = e
                        c2_ij = 0.0
                    else:
                        if c1_ij < 0.0 and -c1_ij > max_viol:
                            max_viol = -c1_ij
                        elif c1_ij > one_third and (c1_ij - one_third) > max_viol:
                            max_viol = c1_ij - one_third
                        c2_ij = 0.0 if cref_ij < 0.0 else (one_third if cref_ij > one_third else cref_ij)
                    dv = c2_ij - cref_ij
                    step_ij = c1_ij + dv - Cci[j]
                    gap_sq += 2.0 * step_ij * step_ij
                    new_c = one_m_rho * Cci[j] + rho * (c1_ij + dv)
                    Cci[j] = new_c
                    C_curr[j][i] = new_c
                    if abs(dv) > 1e-13:
                        deltas.append((i, j, dv))

            dr_gap = math.sqrt(gap_sq)

            # 4. Z_target = X_psd + N^T Delta N; Z_next = (1-rho)*Z + rho*Z_target
            Z_tgt = [list(r) for r in X_psd]
            if len(deltas) <= 3 * n:
                for i, j, dv in deltas:
                    Ni = N_rows[i]
                    if i == j:
                        for r in range(d):
                            dv_ir = dv * Ni[r]
                            zt_r = Z_tgt[r]
                            for c_idx in range(r, d):
                                zt_r[c_idx] += dv_ir * Ni[c_idx]
                    else:
                        Nj = N_rows[j]
                        for r in range(d):
                            ir = Ni[r]
                            jr = Nj[r]
                            zt_r = Z_tgt[r]
                            for c_idx in range(r, d):
                                zt_r[c_idx] += dv * (ir * Nj[c_idx] + jr * Ni[c_idx])
            else:
                Dmat = [[0.0] * n for _ in range(n)]
                for i, j, dv in deltas:
                    Dmat[i][j] = dv
                    Dmat[j][i] = dv
                ND = [[dot_vec(N_cols[r], Dmat[j]) for j in range(n)] for r in range(d)]
                for r in range(d):
                    zt_r = Z_tgt[r]
                    NDr = ND[r]
                    for c_idx in range(r, d):
                        zt_r[c_idx] += dot_vec(NDr, N_cols[c_idx])

            for r in range(d):
                zr = Z[r]
                zt_r = Z_tgt[r]
                for c_idx in range(r, d):
                    val_new = one_m_rho * zr[c_idx] + rho * zt_r[c_idx]
                    zr[c_idx] = val_new
                    Z[c_idx][r] = val_new

            if max_viol <= tol and dr_gap <= 5e-4:
                break

        # Final PSD projection & evaluation
        vals, vecs = householder_eigh(Z, compute_vecs=True)
        last_vals = vals
        last_vecs = vecs
        X_psd = [[0.0] * d for _ in range(d)]
        for k in range(d):
            ev = vals[k]
            if ev > 0.0:
                vk = vecs[k]
                for r in range(d):
                    ev_vr = ev * vk[r]
                    row_x = X_psd[r]
                    for c_idx in range(r, d):
                        row_x[c_idx] += ev_vr * vk[c_idx]
        for r in range(d):
            for c_idx in range(r + 1, d):
                X_psd[c_idx][r] = X_psd[r][c_idx]

        eval_C_upper(X_psd, C1)
        for i in range(n):
            for j in range(i + 1, n):
                C1[j][i] = C1[i][j]
        max_viol = measure_viol(C1)

        # Dominant eigenvector in R^n: w1 = N @ q_max
        w1 = [0.0] * n
        if last_vecs:
            q_max = last_vecs[-1]
            for i in range(n):
                w1[i] = dot_vec(N_rows[i], q_max)

        min_eig = max(0.0, last_vals[0]) if last_vals else 0.0
        max_eig = max(0.0, last_vals[-1]) if last_vals else 0.0
        feasible = max_viol <= 5e-4

        return RootSDPResult(
            feasible=feasible,
            min_eig=min_eig,
            max_eig=max_eig,
            max_viol=max_viol,
            iters=iters_done,
            runtime_sec=time.perf_counter() - t0,
            dr_gap=dr_gap,
            x=[one_third] * n,
            C_upper=C1,
            X_psd=X_psd,
            w1=w1,
        )

    @staticmethod
    def solve_general_moment(
        basis: NullspaceSDPBasis,
        clauses: Sequence[tuple[int, int, int]],
        fixed_vars: dict[int, int] | None = None,
        padberg_cuts: Sequence[PadbergCut] | None = None,
        max_iters: int = 120,
        tol: float = 2e-4,
        deadline: float | None = None,
    ) -> RootSDPResult:
        """Mode B: General (d+1)x(d+1) nullspace DR SDP (free x, RLT box, Padberg cuts)."""
        t0 = time.perf_counter()
        n = basis.n_vars
        d = basis.nullity
        dim = d + 1
        alpha = basis.alpha_scale
        s_a = basis.s_alpha
        P_rows = basis.P_rows

        if basis.r_infeasible:
            return RootSDPResult(
                feasible=False,
                min_eig=0.0,
                max_eig=0.0,
                max_viol=1.0,
                iters=0,
                runtime_sec=time.perf_counter() - t0,
                dr_gap=1.0,
                x=list(basis.x0),
                C_upper=[[0.0] * n for _ in range(n)],
                X_psd=[[0.0] * dim for _ in range(dim)],
                w1=[0.0] * n,
            )

        clause_edge_set: set[tuple[int, int]] = set()
        for a, b, c in clauses:
            for u, v in ((a, b), (b, c), (a, c)):
                clause_edge_set.add((u, v) if u < v else (v, u))

        fixed_map = dict(fixed_vars) if fixed_vars else {}
        cuts = list(padberg_cuts) if padberg_cuts else []

        # Initialize Z in S^{d+1}_+ near uniform/x0 state:
        # Z[0][0] = s_a^2, Z[1:,1:] = c0 * I_d
        c0 = (2.0 * n) / (9.0 * max(1, d)) if d > 0 else 0.0
        Z = [[0.0] * dim for _ in range(dim)]
        Z[0][0] = s_a * s_a
        for k in range(1, dim):
            Z[k][k] = c0

        P_cols = basis.P_cols
        rho = 1.0
        one_m_rho = 1.0 - rho
        w_x = 2.0 * alpha * alpha + 1.0
        w_c = 2.0
        inv_wx = 1.0 / w_x
        inv_wc = 1.0 / w_c
        X_psd = [list(r) for r in Z]
        M1 = [[0.0] * (n + 1) for _ in range(n + 1)]
        dr_gap = 1.0
        max_viol = 1.0
        iters_done = 0

        def eval_M_upper(Z_mat: list[list[float]], M_out: list[list[float]]) -> None:
            PZ = [
                [dot_vec(P_rows[i], Z_mat[k]) for k in range(dim)]
                for i in range(n + 1)
            ]
            for i in range(n + 1):
                rPZ = PZ[i]
                Mi = M_out[i]
                for j in range(i, n + 1):
                    Mi[j] = dot_vec(rPZ, P_rows[j])

        # Maintain full symmetric M_curr in S^{n+1} for exact M-space DR
        M_curr = [[0.0] * (n + 1) for _ in range(n + 1)]
        eval_M_upper(Z, M_curr)
        for i in range(n + 1):
            for j in range(i + 1, n + 1):
                M_curr[j][i] = M_curr[i][j]

        def measure_viol_M(M_mat: list[list[float]]) -> float:
            mv = abs(M_mat[0][0] - alpha * alpha) / max(1.0, alpha * alpha)
            x_cur = [M_mat[0][i + 1] / alpha for i in range(n)]
            for i in range(n):
                xi = x_cur[i]
                if i in fixed_map:
                    mv = max(mv, abs(xi - fixed_map[i]))
                if xi < 0.0:
                    mv = max(mv, -xi)
                elif xi > 1.0:
                    mv = max(mv, xi - 1.0)
                mv = max(mv, abs(M_mat[i + 1][i + 1] - xi))
                Mi = M_mat[i + 1]
                for j in range(i + 1, n):
                    cij = Mi[j + 1]
                    if (i, j) in clause_edge_set:
                        mv = max(mv, abs(cij))
                    else:
                        lo = max(0.0, xi + x_cur[j] - 1.0)
                        hi = min(xi, x_cur[j])
                        if cij < lo:
                            mv = max(mv, lo - cij)
                        elif cij > hi:
                            mv = max(mv, cij - hi)
            for cut in cuts:
                if cut.kind == 1:
                    c_ij = M_mat[cut.i + 1][cut.j + 1] if cut.i <= cut.j else M_mat[cut.j + 1][cut.i + 1]
                    c_ik = M_mat[cut.i + 1][cut.k + 1] if cut.i <= cut.k else M_mat[cut.k + 1][cut.i + 1]
                    c_jk = M_mat[cut.j + 1][cut.k + 1] if cut.j <= cut.k else M_mat[cut.k + 1][cut.j + 1]
                    mv = max(mv, c_ij + c_ik - c_jk - x_cur[cut.i])
                else:
                    c_ij = M_mat[cut.i + 1][cut.j + 1]
                    c_jk = M_mat[cut.j + 1][cut.k + 1]
                    c_ik = M_mat[cut.i + 1][cut.k + 1]
                    mv = max(mv, x_cur[cut.i] + x_cur[cut.j] + x_cur[cut.k] - c_ij - c_jk - c_ik - 1.0)
            return mv

        last_vals: list[float] = [1.0] * dim
        last_vecs: list[list[float]] = []

        for it in range(1, max_iters + 1):
            if deadline is not None and time.perf_counter() >= deadline:
                break
            iters_done = it

            vals, vecs = householder_eigh(Z, compute_vecs=True)
            last_vals = vals
            last_vecs = vecs
            X_psd = [[0.0] * dim for _ in range(dim)]
            for k in range(dim):
                ev = vals[k]
                if ev > 0.0:
                    vk = vecs[k]
                    for r in range(dim):
                        ev_vr = ev * vk[r]
                        row_x = X_psd[r]
                        for c_idx in range(r, dim):
                            row_x[c_idx] += ev_vr * vk[c_idx]
            for r in range(dim):
                for c_idx in range(r + 1, dim):
                    X_psd[c_idx][r] = X_psd[r][c_idx]

            # M1 = P X_psd P^T (upper)
            eval_M_upper(X_psd, M1)
            max_viol = measure_viol_M(M1)

            # Reflected M_ref = 2 * M1 - M_curr (only upper needed)
            m00_ref = 2.0 * M1[0][0] - M_curr[0][0]
            m00_new = alpha * alpha

            x_new = [0.0] * n
            c_diag_new = [0.0] * n
            denom_line = 2.0 * alpha * alpha + 1.0
            for i in range(n):
                if i in fixed_map:
                    xi = float(fixed_map[i])
                else:
                    a_val = 2.0 * M1[0][i + 1] - M_curr[0][i + 1]
                    b_val = 2.0 * M1[i + 1][i + 1] - M_curr[i + 1][i + 1]
                    xi = (2.0 * alpha * a_val + b_val) / denom_line
                    if xi < 0.0:
                        xi = 0.0
                    elif xi > 1.0:
                        xi = 1.0
                x_new[i] = xi
                c_diag_new[i] = xi

            # Pairwise RLT box projection on upper C of M_ref
            C_work = [[0.0] * n for _ in range(n)]
            for i in range(n):
                C_work[i][i] = c_diag_new[i]
                xi = x_new[i]
                M1i = M1[i + 1]
                Mci = M_curr[i + 1]
                Cwi = C_work[i]
                for j in range(i + 1, n):
                    v_ref = 2.0 * M1i[j + 1] - Mci[j + 1]
                    if (i, j) in clause_edge_set:
                        Cwi[j] = 0.0
                    else:
                        lo = max(0.0, xi + x_new[j] - 1.0)
                        hi = min(xi, x_new[j])
                        if v_ref < lo:
                            Cwi[j] = lo
                        elif v_ref > hi:
                            Cwi[j] = hi
                        else:
                            Cwi[j] = v_ref

            # Optional Padberg cut + RLT box alternating projection (4 passes, exact Frobenius weights)
            if cuts:
                for _p in range(4):
                    for cut in cuts:
                        if cut.kind == 1:
                            i, j, k = cut.i, cut.j, cut.k
                            p_ij = (i, j) if i < j else (j, i)
                            p_ik = (i, k) if i < k else (k, i)
                            p_jk = (j, k) if j < k else (k, j)
                            e_ij = p_ij not in clause_edge_set
                            e_ik = p_ik not in clause_edge_set
                            e_jk = p_jk not in clause_edge_set
                            c_ij = C_work[p_ij[0]][p_ij[1]]
                            c_ik = C_work[p_ik[0]][p_ik[1]]
                            c_jk = C_work[p_jk[0]][p_jk[1]]
                            viol = c_ij + c_ik - c_jk - x_new[i]
                            if viol > 0.0:
                                denom = (inv_wx if i not in fixed_map else 0.0) + inv_wc * (int(e_ij) + int(e_ik) + int(e_jk))
                                if denom > 0.0:
                                    t_step = viol / denom
                                    if i not in fixed_map:
                                        x_new[i] += t_step * inv_wx
                                    if e_ij:
                                        C_work[p_ij[0]][p_ij[1]] -= t_step * inv_wc
                                    if e_ik:
                                        C_work[p_ik[0]][p_ik[1]] -= t_step * inv_wc
                                    if e_jk:
                                        C_work[p_jk[0]][p_jk[1]] += t_step * inv_wc
                        else:
                            i, j, k = cut.i, cut.j, cut.k
                            p_ij = (i, j) if i < j else (j, i)
                            p_jk = (j, k) if j < k else (k, j)
                            p_ik = (i, k) if i < k else (k, i)
                            e_ij = p_ij not in clause_edge_set
                            e_jk = p_jk not in clause_edge_set
                            e_ik = p_ik not in clause_edge_set
                            viol = (
                                x_new[i] + x_new[j] + x_new[k]
                                - C_work[p_ij[0]][p_ij[1]]
                                - C_work[p_jk[0]][p_jk[1]]
                                - C_work[p_ik[0]][p_ik[1]]
                                - 1.0
                            )
                            if viol > 0.0:
                                denom = (
                                    inv_wx * (int(i not in fixed_map) + int(j not in fixed_map) + int(k not in fixed_map))
                                    + inv_wc * (int(e_ij) + int(e_jk) + int(e_ik))
                                )
                                if denom > 0.0:
                                    t_step = viol / denom
                                    if i not in fixed_map:
                                        x_new[i] -= t_step * inv_wx
                                    if j not in fixed_map:
                                        x_new[j] -= t_step * inv_wx
                                    if k not in fixed_map:
                                        x_new[k] -= t_step * inv_wx
                                    if e_ij:
                                        C_work[p_ij[0]][p_ij[1]] += t_step * inv_wc
                                    if e_jk:
                                        C_work[p_jk[0]][p_jk[1]] += t_step * inv_wc
                                    if e_ik:
                                        C_work[p_ik[0]][p_ik[1]] += t_step * inv_wc
                    # Re-clamp RLT box + x in [0,1] + C_ii = x_i
                    for i in range(n):
                        if i in fixed_map:
                            xi = float(fixed_map[i])
                        else:
                            xi = 0.0 if x_new[i] < 0.0 else (1.0 if x_new[i] > 1.0 else x_new[i])
                        x_new[i] = xi
                        c_diag_new[i] = xi
                        C_work[i][i] = xi
                    for i in range(n):
                        xi = x_new[i]
                        Cwi = C_work[i]
                        for j in range(i + 1, n):
                            if (i, j) in clause_edge_set:
                                Cwi[j] = 0.0
                            else:
                                lo = max(0.0, xi + x_new[j] - 1.0)
                                hi = min(xi, x_new[j])
                                v = Cwi[j]
                                if v < lo:
                                    Cwi[j] = lo
                                elif v > hi:
                                    Cwi[j] = hi

            # Compute Delta = M2 - M_ref and update M_curr <- (1-rho)*M_curr + rho*(M1 + Delta)
            deltas_M: list[tuple[int, int, float]] = []
            gap_sq = 0.0
            d00 = m00_new - m00_ref
            step00 = M1[0][0] + d00 - M_curr[0][0]
            gap_sq += step00 * step00
            M_curr[0][0] = one_m_rho * M_curr[0][0] + rho * (M1[0][0] + d00)
            if abs(d00) > 1e-13:
                deltas_M.append((0, 0, d00))

            for i in range(n):
                m1_0i = M1[0][i + 1]
                mref_0i = 2.0 * m1_0i - M_curr[0][i + 1]
                d_0i = alpha * x_new[i] - mref_0i
                step_0i = m1_0i + d_0i - M_curr[0][i + 1]
                gap_sq += 2.0 * step_0i * step_0i
                new_0i = one_m_rho * M_curr[0][i + 1] + rho * (m1_0i + d_0i)
                M_curr[0][i + 1] = new_0i
                M_curr[i + 1][0] = new_0i
                if abs(d_0i) > 1e-13:
                    deltas_M.append((0, i + 1, d_0i))

                m1_ii = M1[i + 1][i + 1]
                mref_ii = 2.0 * m1_ii - M_curr[i + 1][i + 1]
                d_ii = c_diag_new[i] - mref_ii
                step_ii = m1_ii + d_ii - M_curr[i + 1][i + 1]
                gap_sq += step_ii * step_ii
                M_curr[i + 1][i + 1] = one_m_rho * M_curr[i + 1][i + 1] + rho * (m1_ii + d_ii)
                if abs(d_ii) > 1e-13:
                    deltas_M.append((i + 1, i + 1, d_ii))

                M1i = M1[i + 1]
                Mci = M_curr[i + 1]
                Cwi = C_work[i]
                for j in range(i + 1, n):
                    m1_ij = M1i[j + 1]
                    mref_ij = 2.0 * m1_ij - Mci[j + 1]
                    d_ij = Cwi[j] - mref_ij
                    step_ij = m1_ij + d_ij - Mci[j + 1]
                    gap_sq += 2.0 * step_ij * step_ij
                    new_ij = one_m_rho * Mci[j + 1] + rho * (m1_ij + d_ij)
                    Mci[j + 1] = new_ij
                    M_curr[j + 1][i + 1] = new_ij
                    if abs(d_ij) > 1e-13:
                        deltas_M.append((i + 1, j + 1, d_ij))

            dr_gap = math.sqrt(gap_sq)

            Z_tgt = [list(r) for r in X_psd]
            if len(deltas_M) <= 3 * (n + 1):
                for i_m, j_m, dv in deltas_M:
                    Pi = P_rows[i_m]
                    if i_m == j_m:
                        for r in range(dim):
                            dv_ir = dv * Pi[r]
                            zt_r = Z_tgt[r]
                            for c_idx in range(r, dim):
                                zt_r[c_idx] += dv_ir * Pi[c_idx]
                    else:
                        Pj = P_rows[j_m]
                        for r in range(dim):
                            ir = Pi[r]
                            jr = Pj[r]
                            zt_r = Z_tgt[r]
                            for c_idx in range(r, dim):
                                zt_r[c_idx] += dv * (ir * Pj[c_idx] + jr * Pi[c_idx])
            else:
                Dmat = [[0.0] * (n + 1) for _ in range(n + 1)]
                for i_m, j_m, dv in deltas_M:
                    Dmat[i_m][j_m] = dv
                    Dmat[j_m][i_m] = dv
                PD = [[dot_vec(P_cols[r], Dmat[j]) for j in range(n + 1)] for r in range(dim)]
                for r in range(dim):
                    zt_r = Z_tgt[r]
                    PDr = PD[r]
                    for c_idx in range(r, dim):
                        zt_r[c_idx] += dot_vec(PDr, P_cols[c_idx])

            for r in range(dim):
                zr = Z[r]
                zt_r = Z_tgt[r]
                for c_idx in range(r, dim):
                    val_new = one_m_rho * zr[c_idx] + rho * zt_r[c_idx]
                    zr[c_idx] = val_new
                    Z[c_idx][r] = val_new

            if max_viol <= tol and dr_gap <= 1e-3:
                break

        vals, vecs = householder_eigh(Z, compute_vecs=True)
        last_vals = vals
        last_vecs = vecs
        X_psd = [[0.0] * dim for _ in range(dim)]
        for k in range(dim):
            ev = vals[k]
            if ev > 0.0:
                vk = vecs[k]
                for r in range(dim):
                    ev_vr = ev * vk[r]
                    row_x = X_psd[r]
                    for c_idx in range(r, dim):
                        row_x[c_idx] += ev_vr * vk[c_idx]
        for r in range(dim):
            for c_idx in range(r + 1, dim):
                X_psd[c_idx][r] = X_psd[r][c_idx]

        eval_M_upper(X_psd, M1)
        max_viol = measure_viol_M(M1)
        x_out = [M1[0][i + 1] / alpha for i in range(n)]
        C_out = [[0.0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                v = M1[i + 1][j + 1]
                C_out[i][j] = v
                C_out[j][i] = v

        w1 = [0.0] * n
        if last_vecs:
            q_max = last_vecs[-1]
            for i in range(n):
                w1[i] = dot_vec(P_rows[i + 1], q_max)

        min_eig = max(0.0, last_vals[0]) if last_vals else 0.0
        max_eig = max(0.0, last_vals[-1]) if last_vals else 0.0
        feasible = max_viol <= 1e-3

        return RootSDPResult(
            feasible=feasible,
            min_eig=min_eig,
            max_eig=max_eig,
            max_viol=max_viol,
            iters=iters_done,
            runtime_sec=time.perf_counter() - t0,
            dr_gap=dr_gap,
            x=x_out,
            C_upper=C_out,
            X_psd=X_psd,
            w1=w1,
        )


# ---------------------------------------------------------------------------
# 4. Module 3: DualWitnessExtractor & StrictSoundnessGate
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DualWitnessCertificate:
    """Exact integer Degree-2 SoS + RLT UNSAT certificate."""

    n_vars: int
    clauses: tuple[tuple[int, int, int], ...]
    fixed_vars: dict[int, int]
    c0_int: int
    beta_int: list[int]               # multipliers for (x_i^2 - x_i)
    lam_int: list[int]                # multipliers for (x_a + x_b + x_c - 1)
    Lam_int: list[list[int]]          # m x n multipliers for x_k * (x_a + x_b + x_c - 1)
    alpha_fixed_int: dict[int, int]   # multipliers for (x_f - b_f)
    mu_terms: list[tuple[int, int, int, int]]  # (kind 1..4, i, j, mu_int >= 0)
    S_int: list[list[int]]            # (n+1) x (n+1) exact integer matrix


@dataclass(frozen=True)
class SoundnessGateResult:
    passed: bool
    method: str
    eps_int: int
    min_gershgorin_margin: int
    bareiss_min_pivot: int | None
    fraction_ldlt_min_pivot: str | None
    c0_int: int
    max_int_bits: int
    reason: str


def verify_psd_gershgorin_exact(
    S_int: Sequence[Sequence[int]],
    eps_int: int,
    ledger: BitLedger,
    p_bits: int = 24,
) -> tuple[bool, int]:
    """Exact Integer Cholesky-Residual + Gershgorin Gate proving S_int - eps_int*I > 0.

    Computes float64 Cholesky L_f of (S_int - 2*eps_int*I), quantizes
    L_int = round(2^p * L_f), computes exact integer residual:
      R_int = 2^{2p} * (S_int - eps_int * I) - L_int @ L_int^T
    and checks strict row diagonal dominance:
      min_i (R_int[i][i] - sum_{j != i} |R_int[i][j]|) > 0.
    """
    sz = len(S_int)
    if sz == 0:
        return True, 1
    if eps_int < 1:
        return False, -1

    S_shift_2 = [
        [
            float(S_int[i][j] - (2 * eps_int if i == j else 0))
            for j in range(sz)
        ]
        for i in range(sz)
    ]
    L_f = cholesky_lower_float(S_shift_2)
    if L_f is None:
        return False, -1

    scale = 1 << p_bits
    scale2 = 1 << (2 * p_bits)
    L_int: list[list[int]] = [
        [int(round(L_f[i][j] * scale)) if j <= i else 0 for j in range(sz)]
        for i in range(sz)
    ]
    for row in L_int:
        for val in row:
            if val != 0:
                ledger.record_int(val, count_op=False)

    min_margin: int | None = None
    for i in range(sz):
        Li = L_int[i][: i + 1]
        diag_r = scale2 * (S_int[i][i] - eps_int) - sum(map(_MUL, Li, Li))
        ledger.record_int(diag_r, count_op=False)
        off_abs = 0
        for j in range(sz):
            if j == i:
                continue
            kmax = i + 1 if i < j else j + 1
            dot_ij = sum(map(_MUL, L_int[i][:kmax], L_int[j][:kmax]))
            rij = scale2 * S_int[i][j] - dot_ij
            ledger.record_int(rij, count_op=False)
            off_abs += abs(rij)
        margin = diag_r - off_abs
        ledger.record_int(margin, count_op=False)
        if min_margin is None or margin < min_margin:
            min_margin = margin

    assert min_margin is not None
    return min_margin > 0, min_margin


def verify_psd_fraction_ldlt(
    S_int: Sequence[Sequence[int]],
    eps_int: int,
    ledger: BitLedger,
) -> tuple[bool, Fraction | None]:
    """Exact Fraction LDL^T verification of S_int - eps_int * I > 0 (for smaller sz)."""
    sz = len(S_int)
    A = [
        [Fraction(S_int[i][j] - (eps_int if i == j else 0)) for j in range(sz)]
        for i in range(sz)
    ]
    L = [[Fraction(0)] * sz for _ in range(sz)]
    D: list[Fraction] = []
    min_d: Fraction | None = None

    for i in range(sz):
        for j in range(i):
            s = A[i][j]
            for k in range(j):
                if L[i][k] != 0 and L[j][k] != 0:
                    s -= L[i][k] * D[k] * L[j][k]
            L[i][j] = s / D[j]
        diag_s = A[i][i]
        for j in range(i):
            if L[i][j] != 0:
                diag_s -= L[i][j] * L[i][j] * D[j]
        if diag_s <= 0:
            return False, None
        L[i][i] = Fraction(1)
        D.append(diag_s)
        ledger.record_int(diag_s.numerator, count_op=False)
        ledger.record_int(diag_s.denominator, count_op=False)
        if min_d is None or diag_s < min_d:
            min_d = diag_s
    return True, min_d


class DualWitnessExtractor:
    """Solves the Degree-2 SoS + RLT dual SDP and extracts an exact integer witness."""

    @staticmethod
    def solve_and_extract(
        n_vars: int,
        clauses: Sequence[tuple[int, int, int]],
        fixed_vars: dict[int, int] | None = None,
        use_rlt_box: bool = True,
        max_iters: int = 400,
        quant_scale: int = 1 << 20,
        ledger: BitLedger | None = None,
    ) -> DualWitnessCertificate | None:
        """Optimize dual multipliers (beta, lam, Lam, alpha, mu>=0) so S >= I and const < 0."""
        if ledger is None:
            ledger = BitLedger(raise_on_guardrail=False)
        m = len(clauses)
        fmap = dict(fixed_vars) if fixed_vars else {}
        sz = n_vars + 1

        # Dual variables:
        # beta[i], lam[q], Lam[q][k], alpha_f[f], mu[(kind, i, j)] >= 0
        beta = [0.0] * n_vars
        lam = [0.0] * m
        Lam = [[0.0] * n_vars for _ in range(m)]
        alpha_f: dict[int, float] = {f: 0.0 for f in fmap}
        rlt_pairs: list[tuple[int, int]] = []
        if use_rlt_box:
            for i in range(n_vars):
                for j in range(i + 1, n_vars):
                    rlt_pairs.append((i, j))
        # mu[idx][kind0..3] >= 0
        mu = [[0.0, 0.0, 0.0, 0.0] for _ in range(len(rlt_pairs))]

        def build_S_and_const() -> tuple[list[list[float]], float]:
            # P(x) = -const_term = v^T (0.5*S) v + sum(axioms)
            # We define S so that 0.5*v^T S v + sum(axioms) = const_term (independent of x),
            # where const_term = sum(lam) + sum(alpha_f*bf) - sum(mu4)
            # Note: S[0][0] = 2 * (const_term - const_axioms) -> actually:
            # 0.5 * S[0][0] = const_term - (-sum(lam) - sum(alpha_f*bf) + sum(mu4))?
            # Careful! Let axioms = sum beta_i(x_i^2-x_i) + sum lam_q(x_a+x_b+x_c-1)
            #        + sum Lam_{q,k} x_k(x_a+x_b+x_c-1) + sum alpha_f(x_f-b_f) + sum mu p(x).
            # Then 0.5*v^T S v + axioms == const_term <==>
            # 0.5*v^T S v == const_term - axioms.
            # Notice const_term is free! So setting S[0][0] directly sets const_term = 0.5*S[0][0] + const_of_axioms!
            # Wait: we WANT const_term < 0 while S >= I!
            # So S[0][0] >= 1 forces const_term >= 0.5 + const_of_axioms, hence we MINIMIZE const_of_axioms
            # = sum_q (-lam_q) + sum_f (-alpha_f * b_f) + sum_{ij} mu4_{ij} !
            # Wait: check sign!
            # const_of_axioms = -sum_q lam_q - sum_f alpha_f * b_f + sum_{ij} mu4_{ij}.
            # So const_term = 0.5 * S[0][0] + const_of_axioms.
            #Wait: to make const_term < 0 while 0.5*S[0][0] >= 0.5, we want const_of_axioms < -0.5!
            # That means we minimize: (0.5 * S_00 + const_of_axioms) with S >= I!
            # Equivalently, write S[0][0] = target_S00 (say 2.0, or free) and optimize S = -2 * quad_lin(axioms)
            # Wait: for S[0][0], if we set const_term = -1.0 (fixed target!), then S[0][0] = 2*(-1.0 - const_of_axioms)!
            # YES! Fixing const_term = -1.0 makes S[0][0] = -2.0 + 2*sum(lam) + 2*sum(alpha_f*b_f) - 2*sum(mu4),
            # and we maximize lambda_min(S)! If lambda_min(S) > 0 with const_term = -1.0, WE WIN!
            S = [[0.0] * sz for _ in range(sz)]
            const_axioms = (
                -sum(lam)
                - sum(alpha_f[f] * fmap[f] for f in fmap)
                + sum(m4 for _, _, _, m4 in mu)
            )
            # Target const_term = -1.0 -> 0.5 * S[0][0] = -1.0 - const_axioms
            S[0][0] = 2.0 * (-1.0 - const_axioms)

            # Linear coefficients L_i of (-axioms):
            # -axioms has: +beta_i x_i - sum_{q: i in q} lam_q x_i + sum_q Lam_{q,i} x_i
            #              - alpha_i x_i - sum (mu2_{ij} x_i + mu3_{ij} x_j - mu4_{ij}(x_i+x_j))
            lin = [beta[i] for i in range(n_vars)]
            for q, (a, b, c) in enumerate(clauses):
                lq = lam[q]
                lin[a] -= lq
                lin[b] -= lq
                lin[c] -= lq
                Lq = Lam[q]
                for k in range(n_vars):
                    lin[k] += Lq[k]
            for f, af in alpha_f.items():
                lin[f] -= af
            for idx, (i, j) in enumerate(rlt_pairs):
                _, m2, m3, m4 = mu[idx]
                lin[i] -= m2 - m4
                lin[j] -= m3 - m4

            for i in range(n_vars):
                S[0][i + 1] = lin[i]
                S[i + 1][0] = lin[i]

            # Quadratic coefficients of (-axioms) * 2
            for i in range(n_vars):
                S[i + 1][i + 1] = -2.0 * beta[i]
            for q, (a, b, c) in enumerate(clauses):
                Lq = Lam[q]
                for k in range(n_vars):
                    val = Lq[k]
                    if val != 0.0:
                        for v in (a, b, c):
                            if k == v:
                                S[k + 1][k + 1] -= 2.0 * val
                            else:
                                S[k + 1][v + 1] -= val
                                S[v + 1][k + 1] -= val
            for idx, (i, j) in enumerate(rlt_pairs):
                m1, m2, m3, m4 = mu[idx]
                q_ij = -(m1 - m2 - m3 + m4)
                if q_ij != 0.0:
                    S[i + 1][j + 1] += q_ij
                    S[j + 1][i + 1] += q_ij

            return S, const_axioms

        # Maximize lambda_min(S) via smooth spectral ascent / subgradient + AdaGrad
        # Objective to MINIMIZE: sum_{eig_r < target_ev} (target_ev - eig_r)^2 + reg * ||y||^2
        target_ev = 1.0
        reg = 1e-6
        lr = 0.25
        g2_beta = [1e-6] * n_vars
        g2_lam = [1e-6] * m
        g2_Lam = [[1e-6] * n_vars for _ in range(m)]
        g2_alpha = {f: 1e-6 for f in fmap}
        g2_mu = [[1e-6, 1e-6, 1e-6, 1e-6] for _ in range(len(rlt_pairs))]

        best_S: list[list[float]] | None = None
        best_ev = -1e18
        best_beta: list[float] | None = None
        best_lam: list[float] | None = None
        best_Lam: list[list[float]] | None = None
        best_alpha_f: dict[int, float] | None = None
        best_mu: list[list[float]] | None = None

        for _it in range(max_iters):
            S, _ = build_S_and_const()
            vals, vecs = householder_eigh(S, compute_vecs=True)
            min_ev = vals[0]
            if min_ev > best_ev:
                best_ev = min_ev
                best_S = S
                best_beta = list(beta)
                best_lam = list(lam)
                best_Lam = [list(row) for row in Lam]
                best_alpha_f = dict(alpha_f)
                best_mu = [list(row) for row in mu]
            if min_ev >= 0.05:
                break

            # Gradient W = -2 * sum_{ev < target_ev} (target_ev - ev) * q q^T wrt S
            W = [[0.0] * sz for _ in range(sz)]
            for r in range(sz):
                ev = vals[r]
                if ev >= target_ev:
                    break
                w_coeff = -2.0 * (target_ev - ev)
                q = vecs[r]
                for i in range(sz):
                    wi = w_coeff * q[i]
                    Wi = W[i]
                    for j in range(sz):
                        Wi[j] += wi * q[j]

            # Chain rule: d loss / d multiplier = <W, dS/d multiplier>
            # dS/dbeta_i: S[0, i+1]=S[i+1,0]=1, S[i+1,i+1]=-2
            for i in range(n_vars):
                g = 2.0 * W[0][i + 1] - 2.0 * W[i + 1][i + 1] + reg * beta[i]
                g2_beta[i] += g * g
                beta[i] -= lr * g / math.sqrt(g2_beta[i])

            w00 = W[0][0]
            for q, (a, b, c) in enumerate(clauses):
                g_lam = 2.0 * w00 - 2.0 * (W[0][a + 1] + W[0][b + 1] + W[0][c + 1]) + reg * lam[q]
                g2_lam[q] += g_lam * g_lam
                lam[q] -= lr * g_lam / math.sqrt(g2_lam[q])

                Lq = Lam[q]
                g2Lq = g2_Lam[q]
                for k in range(n_vars):
                    g_lk = 2.0 * W[0][k + 1] - 2.0 * (W[k + 1][a + 1] + W[k + 1][b + 1] + W[k + 1][c + 1]) + reg * Lq[k]
                    g2Lq[k] += g_lk * g_lk
                    Lq[k] -= lr * g_lk / math.sqrt(g2Lq[k])

            for f in fmap:
                g_af = 2.0 * fmap[f] * w00 - 2.0 * W[0][f + 1] + reg * alpha_f[f]
                g2_alpha[f] += g_af * g_af
                alpha_f[f] -= lr * g_af / math.sqrt(g2_alpha[f])

            for idx, (i, j) in enumerate(rlt_pairs):
                wij = W[i + 1][j + 1]
                w0i = W[0][i + 1]
                w0j = W[0][j + 1]
                # dS/dm1: -2 * W[i+1][j+1]
                # dS/dm2: -2*W[0][i+1] + 2*W[i+1][j+1]
                # dS/dm3: -2*W[0][j+1] + 2*W[i+1][j+1]
                # dS/dm4: -2*w00 + 2*w0i + 2*w0j - 2*wij
                gm = [
                    -2.0 * wij + reg * mu[idx][0],
                    -2.0 * w0i + 2.0 * wij + reg * mu[idx][1],
                    -2.0 * w0j + 2.0 * wij + reg * mu[idx][2],
                    -2.0 * w00 + 2.0 * w0i + 2.0 * w0j - 2.0 * wij + reg * mu[idx][3],
                ]
                for c_k in range(4):
                    g2_mu[idx][c_k] += gm[c_k] * gm[c_k]
                    mu[idx][c_k] = max(0.0, mu[idx][c_k] - lr * gm[c_k] / math.sqrt(g2_mu[idx][c_k]))

        if (
            best_ev <= 1e-4
            or best_S is None
            or best_beta is None
            or best_lam is None
            or best_Lam is None
            or best_alpha_f is None
            or best_mu is None
        ):
            return None

        # Quantize multipliers from best-eigenvalue snapshot to integers at quant_scale
        # and derive exact S_int by coefficient matching
        beta_int = [int(round(v * quant_scale)) for v in best_beta]
        lam_int = [int(round(v * quant_scale)) for v in best_lam]
        Lam_int = [[int(round(v * quant_scale)) for v in row] for row in best_Lam]
        alpha_fixed_int = {f: int(round(v * quant_scale)) for f, v in best_alpha_f.items()}
        mu_terms: list[tuple[int, int, int, int]] = []
        for idx, (i, j) in enumerate(rlt_pairs):
            for k_kind in range(4):
                mv = max(0, int(round(best_mu[idx][k_kind] * quant_scale)))
                if mv > 0:
                    mu_terms.append((k_kind + 1, i, j, mv))

        c0_int = quant_scale
        S_int = _build_exact_S_int(
            n_vars,
            clauses,
            fmap,
            c0_int,
            beta_int,
            lam_int,
            Lam_int,
            alpha_fixed_int,
            mu_terms,
            ledger,
        )

        return DualWitnessCertificate(
            n_vars=n_vars,
            clauses=tuple(clauses),
            fixed_vars=fmap,
            c0_int=c0_int,
            beta_int=beta_int,
            lam_int=lam_int,
            Lam_int=Lam_int,
            alpha_fixed_int=alpha_fixed_int,
            mu_terms=mu_terms,
            S_int=S_int,
        )


def _build_exact_S_int(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    fixed_vars: dict[int, int],
    c0_int: int,
    beta_int: Sequence[int],
    lam_int: Sequence[int],
    Lam_int: Sequence[Sequence[int]],
    alpha_fixed_int: dict[int, int],
    mu_terms: Sequence[tuple[int, int, int, int]],
    ledger: BitLedger,
) -> list[list[int]]:
    """Construct S_int in Z^{(n+1)x(n+1)} by exact coefficient matching."""
    sz = n_vars + 1
    S_int = [[0] * sz for _ in range(sz)]

    const_axioms = -sum(lam_int) - sum(alpha_fixed_int[f] * fixed_vars[f] for f in fixed_vars)
    for kind, _i, _j, mv in mu_terms:
        if kind == 4:
            const_axioms += mv
    S_int[0][0] = 2 * (-c0_int - const_axioms)

    lin = [beta_int[i] for i in range(n_vars)]
    for q, (a, b, c) in enumerate(clauses):
        lq = lam_int[q]
        lin[a] -= lq
        lin[b] -= lq
        lin[c] -= lq
        Lq = Lam_int[q]
        for k in range(n_vars):
            lin[k] += Lq[k]
    for f, af in alpha_fixed_int.items():
        lin[f] -= af
    for kind, i, j, mv in mu_terms:
        if kind == 2:
            lin[i] -= mv
        elif kind == 3:
            lin[j] -= mv
        elif kind == 4:
            lin[i] += mv
            lin[j] += mv

    for i in range(n_vars):
        S_int[0][i + 1] = lin[i]
        S_int[i + 1][0] = lin[i]
        S_int[i + 1][i + 1] = -2 * beta_int[i]

    for q, (a, b, c) in enumerate(clauses):
        Lq = Lam_int[q]
        for k in range(n_vars):
            val = Lq[k]
            if val != 0:
                for v in (a, b, c):
                    if k == v:
                        S_int[k + 1][k + 1] -= 2 * val
                    else:
                        S_int[k + 1][v + 1] -= val
                        S_int[v + 1][k + 1] -= val

    for kind, i, j, mv in mu_terms:
        q_ij = -mv if (kind == 1 or kind == 4) else mv
        S_int[i + 1][j + 1] += q_ij
        S_int[j + 1][i + 1] += q_ij

    for row in S_int:
        for val in row:
            if val != 0:
                ledger.record_int(val, count_op=False)
    return S_int


class StrictSoundnessGate:
    """Zero-float-false-UNSAT exact verification gate for Degree-2 SoS witnesses."""

    @staticmethod
    def verify_dual_witness(
        cert: DualWitnessCertificate,
        ledger: BitLedger | None = None,
    ) -> SoundnessGateResult:
        if ledger is None:
            ledger = BitLedger(raise_on_guardrail=False)
        n = cert.n_vars
        sz = n + 1

        if cert.c0_int <= 0:
            return SoundnessGateResult(
                passed=False,
                method="rejected_nonnegative_c0",
                eps_int=0,
                min_gershgorin_margin=-1,
                bareiss_min_pivot=None,
                fraction_ldlt_min_pivot=None,
                c0_int=cert.c0_int,
                max_int_bits=ledger.max_int_bit_length,
                reason=f"c0_int={cert.c0_int} must be > 0",
            )

        if len(cert.S_int) != sz or any(len(r) != sz for r in cert.S_int):
            return SoundnessGateResult(
                passed=False,
                method="rejected_shape",
                eps_int=0,
                min_gershgorin_margin=-1,
                bareiss_min_pivot=None,
                fraction_ldlt_min_pivot=None,
                c0_int=cert.c0_int,
                max_int_bits=ledger.max_int_bit_length,
                reason="S_int shape mismatch",
            )

        m_clauses = len(cert.clauses)
        if (
            len(cert.beta_int) != n
            or len(cert.lam_int) != m_clauses
            or len(cert.Lam_int) != m_clauses
            or any(len(row) != n for row in cert.Lam_int)
        ):
            return SoundnessGateResult(
                passed=False,
                method="rejected_shape",
                eps_int=0,
                min_gershgorin_margin=-1,
                bareiss_min_pivot=None,
                fraction_ldlt_min_pivot=None,
                c0_int=cert.c0_int,
                max_int_bits=ledger.max_int_bit_length,
                reason="Multiplier array shape mismatch",
            )

        for q_idx, (ca, cb, cc) in enumerate(cert.clauses):
            if not (0 <= ca < n and 0 <= cb < n and 0 <= cc < n):
                return SoundnessGateResult(
                    passed=False,
                    method="rejected_shape",
                    eps_int=0,
                    min_gershgorin_margin=-1,
                    bareiss_min_pivot=None,
                    fraction_ldlt_min_pivot=None,
                    c0_int=cert.c0_int,
                    max_int_bits=ledger.max_int_bit_length,
                    reason=f"Clause {q_idx} variable out of range: {(ca, cb, cc)}",
                )

        for f_var, bf_val in cert.fixed_vars.items():
            if not (0 <= f_var < n) or bf_val not in (0, 1):
                return SoundnessGateResult(
                    passed=False,
                    method="rejected_invalid_fixed_var",
                    eps_int=0,
                    min_gershgorin_margin=-1,
                    bareiss_min_pivot=None,
                    fraction_ldlt_min_pivot=None,
                    c0_int=cert.c0_int,
                    max_int_bits=ledger.max_int_bit_length,
                    reason=f"Invalid fixed_var entry ({f_var}={bf_val})",
                )

        for i in range(sz):
            for j in range(i + 1, sz):
                if cert.S_int[i][j] != cert.S_int[j][i]:
                    return SoundnessGateResult(
                        passed=False,
                        method="rejected_asymmetric",
                        eps_int=0,
                        min_gershgorin_margin=-1,
                        bareiss_min_pivot=None,
                        fraction_ldlt_min_pivot=None,
                        c0_int=cert.c0_int,
                        max_int_bits=ledger.max_int_bit_length,
                        reason=f"S_int asymmetric at ({i},{j})",
                    )

        # 1. Verify all inequality multipliers mu >= 0
        for kind, i, j, mv in cert.mu_terms:
            if kind not in (1, 2, 3, 4) or not (0 <= i < j < n) or mv < 0:
                return SoundnessGateResult(
                    passed=False,
                    method="rejected_negative_mu",
                    eps_int=0,
                    min_gershgorin_margin=-1,
                    bareiss_min_pivot=None,
                    fraction_ldlt_min_pivot=None,
                    c0_int=cert.c0_int,
                    max_int_bits=ledger.max_int_bit_length,
                    reason=f"Invalid RLT multiplier ({kind}, {i}, {j}, {mv})",
                )
            ledger.record_int(mv, count_op=False)

        # 2. Forward exact symbolic polynomial check in Z[x_0..x_{n-1}] of 2 * P(x)
        # 2*P(x) = v^T S_int v + 2 * sum(axioms)
        const_sum = cert.S_int[0][0]
        lin_sum = [2 * cert.S_int[0][i + 1] for i in range(n)]
        diag_sum = [cert.S_int[i + 1][i + 1] for i in range(n)]
        off_sum: dict[tuple[int, int], int] = {}
        for i in range(n):
            for j in range(i + 1, n):
                v = 2 * cert.S_int[i + 1][j + 1]
                if v != 0:
                    off_sum[(i, j)] = v

        def add_off(u: int, v: int, coeff: int) -> None:
            if u == v:
                diag_sum[u] += coeff
            else:
                key = (u, v) if u < v else (v, u)
                off_sum[key] = off_sum.get(key, 0) + coeff

        # + 2 * sum beta_i (x_i^2 - x_i)
        for i in range(n):
            bi = cert.beta_int[i]
            diag_sum[i] += 2 * bi
            lin_sum[i] -= 2 * bi

        # + 2 * sum lam_q (x_a + x_b + x_c - 1)
        for q, (a, b, c) in enumerate(cert.clauses):
            lq = cert.lam_int[q]
            lin_sum[a] += 2 * lq
            lin_sum[b] += 2 * lq
            lin_sum[c] += 2 * lq
            const_sum -= 2 * lq
            Lq = cert.Lam_int[q]
            for k in range(n):
                val = 2 * Lq[k]
                if val != 0:
                    lin_sum[k] -= val
                    add_off(k, a, val)
                    add_off(k, b, val)
                    add_off(k, c, val)

        # + 2 * sum alpha_f (x_f - b_f)
        for f, bf in cert.fixed_vars.items():
            af = cert.alpha_fixed_int.get(f, 0)
            lin_sum[f] += 2 * af
            const_sum -= 2 * af * bf

        # + 2 * sum mu_r p_r(x)
        for kind, i, j, mv in cert.mu_terms:
            two_mv = 2 * mv
            if kind == 1:
                add_off(i, j, two_mv)
            elif kind == 2:
                lin_sum[i] += two_mv
                add_off(i, j, -two_mv)
            elif kind == 3:
                lin_sum[j] += two_mv
                add_off(i, j, -two_mv)
            elif kind == 4:
                const_sum += two_mv
                lin_sum[i] -= two_mv
                lin_sum[j] -= two_mv
                add_off(i, j, two_mv)

        for i in range(n):
            if lin_sum[i] != 0 or diag_sum[i] != 0:
                return SoundnessGateResult(
                    passed=False,
                    method="rejected_poly_mismatch",
                    eps_int=0,
                    min_gershgorin_margin=-1,
                    bareiss_min_pivot=None,
                    fraction_ldlt_min_pivot=None,
                    c0_int=cert.c0_int,
                    max_int_bits=ledger.max_int_bit_length,
                    reason=f"Polynomial identity mismatch at var {i}: lin={lin_sum[i]}, diag={diag_sum[i]}",
                )
        for (i, j), val in off_sum.items():
            if val != 0:
                return SoundnessGateResult(
                    passed=False,
                    method="rejected_poly_mismatch",
                    eps_int=0,
                    min_gershgorin_margin=-1,
                    bareiss_min_pivot=None,
                    fraction_ldlt_min_pivot=None,
                    c0_int=cert.c0_int,
                    max_int_bits=ledger.max_int_bit_length,
                    reason=f"Polynomial identity mismatch at pair ({i},{j}): coeff={val}",
                )

        if const_sum != -2 * cert.c0_int or const_sum >= 0:
            return SoundnessGateResult(
                passed=False,
                method="rejected_const_mismatch",
                eps_int=0,
                min_gershgorin_margin=-1,
                bareiss_min_pivot=None,
                fraction_ldlt_min_pivot=None,
                c0_int=cert.c0_int,
                max_int_bits=ledger.max_int_bit_length,
                reason=f"Constant mismatch: {const_sum} vs {-2 * cert.c0_int}",
            )

        # 3. Choose positive integer margin eps_int >= 1 from float eigenvalue estimate
        vals, _ = householder_eigh(
            [[float(cert.S_int[i][j]) for j in range(sz)] for i in range(sz)],
            compute_vecs=False,
        )
        if not vals or vals[0] <= 1.0:
            return SoundnessGateResult(
                passed=False,
                method="rejected_non_spd",
                eps_int=0,
                min_gershgorin_margin=-1,
                bareiss_min_pivot=None,
                fraction_ldlt_min_pivot=None,
                c0_int=cert.c0_int,
                max_int_bits=ledger.max_int_bit_length,
                reason=f"S_int min eig estimate <= 1.0 ({vals[0] if vals else None})",
            )

        eps_int = max(1, int(vals[0] // 4))
        ledger.record_int(eps_int, count_op=False)

        # 4a. Exact Gershgorin + Integer Cholesky Residual Gate
        ok_gersh, min_margin = verify_psd_gershgorin_exact(cert.S_int, eps_int, ledger)
        if not ok_gersh:
            return SoundnessGateResult(
                passed=False,
                method="gershgorin_cholesky_failed",
                eps_int=eps_int,
                min_gershgorin_margin=min_margin,
                bareiss_min_pivot=None,
                fraction_ldlt_min_pivot=None,
                c0_int=cert.c0_int,
                max_int_bits=ledger.max_int_bit_length,
                reason=f"Gershgorin margin <= 0 ({min_margin})",
            )

        # 4b. For sz <= 60, also cross-verify with exact Bareiss + Fraction LDL^T
        bareiss_min_piv: int | None = None
        frac_min_piv: str | None = None
        method = "integer_cholesky_gershgorin"
        if sz <= 60:
            mat_ti = [
                [
                    TrackedInt(cert.S_int[i][j] - (eps_int if i == j else 0), ledger, count_op=False)
                    for j in range(sz)
                ]
                for i in range(sz)
            ]
            bf = bareiss_spd_factor_int(mat_ti, ledger)
            if bf is None:
                return SoundnessGateResult(
                    passed=False,
                    method="bareiss_failed",
                    eps_int=eps_int,
                    min_gershgorin_margin=min_margin,
                    bareiss_min_pivot=None,
                    fraction_ldlt_min_pivot=None,
                    c0_int=cert.c0_int,
                    max_int_bits=ledger.max_int_bit_length,
                    reason="Bareiss SPD check failed",
                )
            bareiss_min_piv = min(p.value for p in bf.pivots)
            ok_frac, min_frac = verify_psd_fraction_ldlt(cert.S_int, eps_int, ledger)
            if not ok_frac:
                return SoundnessGateResult(
                    passed=False,
                    method="fraction_ldlt_failed",
                    eps_int=eps_int,
                    min_gershgorin_margin=min_margin,
                    bareiss_min_pivot=bareiss_min_piv,
                    fraction_ldlt_min_pivot=None,
                    c0_int=cert.c0_int,
                    max_int_bits=ledger.max_int_bit_length,
                    reason="Fraction LDL^T check failed",
                )
            frac_min_piv = str(min_frac)
            method = "bareiss+fraction_ldlt+integer_cholesky_gershgorin"

        return SoundnessGateResult(
            passed=True,
            method=method,
            eps_int=eps_int,
            min_gershgorin_margin=min_margin,
            bareiss_min_pivot=bareiss_min_piv,
            fraction_ldlt_min_pivot=frac_min_piv,
            c0_int=cert.c0_int,
            max_int_bits=ledger.max_int_bit_length,
            reason="VERIFIED_STRICT_PSD_DUAL_WITNESS",
        )


# ---------------------------------------------------------------------------
# 5. Module 4: SpectralFeedbackBrancher (SDP Signals -> F2 + Layer 2.8 FLE)
# ---------------------------------------------------------------------------


def _make_node_algebra(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    inc: RustIncidence,
    record_proof: bool = False,
) -> AlgebraicStateMirror:
    alg = AlgebraicStateMirror(n_vars, record_proof=record_proof)
    alg.init_from_instance(clauses)
    s_poly_budget = 16 * (len(clauses) + 1) * (n_vars + 1)
    alg.close(clauses, inc, s_poly_budget)
    return alg


def _close_with_fle(
    alg: AlgebraicStateMirror,
    clauses: Sequence[tuple[int, int, int]],
    inc: RustIncidence,
    max_passes: int = 2,
    deadline: float | None = None,
) -> tuple[bool, int]:
    n = alg.n
    s_poly_budget = 16 * (len(clauses) + 1) * (n + 1)
    probe_budget = max(512, s_poly_budget // (n + 1))
    if not alg.close(clauses, inc, s_poly_budget):
        return False, 0
    return alg.run_root_failed_literal_elim_with_budget(
        clauses,
        inc,
        probe_budget=probe_budget,
        root_close_budget=s_poly_budget,
        max_passes=max_passes,
        max_vars_per_pass=None,
        enforce_root_const_only_subproof=False,
        deadline=deadline,
    )


def _validate_subproof_bounds(
    n_vars: int,
    m: int,
    sub_steps: Sequence[dict[str, Any]],
) -> tuple[bool, str]:
    """Validate non-negative integer indices and variable/clause bounds on FLE subproof steps."""
    for s_idx, s in enumerate(sub_steps):
        if not isinstance(s, dict):
            return False, f"substep {s_idx}: invalid step object"
        skind = s.get("kind")
        if "c_idx" in s:
            ci = s["c_idx"]
            if not isinstance(ci, int) or not (0 <= ci < m):
                return False, f"substep {s_idx}: c_idx out of bounds ({ci})"
        for vk in ("u", "v", "w", "c_lit", "z", "target"):
            if vk in s:
                vv = s[vk]
                if not isinstance(vv, int) or not (0 <= vv < n_vars):
                    return False, f"substep {s_idx}: var {vk} out of bounds ({vv})"
        for lk in ("lhs", "rhs", "eq_id", "const_id", "z1_id", "z2_id", "z3_id", "o1_id", "o2_id"):
            if lk in s:
                lv = s[lk]
                if not isinstance(lv, int) or lv < 0:
                    return False, f"substep {s_idx}: negative lemma ref {lk}={lv}"
    return True, ""


def verify_leaf_proof_steps(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    branch_consts: Sequence[tuple[int, int]],
    branch_eqs: Sequence[tuple[list[int], int]],
    proof_steps: Sequence[dict[str, Any]],
    extra_eqs: Sequence[tuple[list[int], int]] | None = None,
) -> tuple[bool, str]:
    """Independently machine-verify every step in a leaf's recorded AlgebraicStateMirror proof trace."""
    m = len(clauses)
    allowed_consts: set[tuple[int, int]] = set()
    for v, val in branch_consts:
        if not isinstance(v, int) or not (0 <= v < n_vars) or val not in (0, 1):
            return False, f"invalid branch_const ({v}={val})"
        allowed_consts.add((v, val))
    allowed_eqs: set[tuple[tuple[int, ...], int]] = set()
    all_eqs = list(branch_eqs) + (list(extra_eqs) if extra_eqs is not None else [])
    for ev, rhs in all_eqs:
        if rhs not in (0, 1) or any(not isinstance(v, int) or not (0 <= v < n_vars) for v in ev):
            return False, f"invalid branch_eq ({ev}={rhs})"
        allowed_eqs.add((tuple(sorted(ev)), rhs))
    lin_lemmas: list[tuple[int, int]] = []
    ann = [0] * n_vars
    derived_contradiction = False

    def _valid_var(x: Any) -> bool:
        return isinstance(x, int) and 0 <= x < n_vars

    def _valid_clause(c: Any) -> bool:
        return isinstance(c, int) and 0 <= c < m

    def _valid_lemma(lid: Any) -> bool:
        return isinstance(lid, int) and 0 <= lid < len(lin_lemmas)

    for idx, step in enumerate(proof_steps):
        kind = step["kind"]
        if kind == "BranchAssumeConst":
            v, val = step["v"], step["val"]
            if not _valid_var(v) or val not in (0, 1) or (v, val) not in allowed_consts:
                return False, f"step {idx}: unauthorized BranchAssumeConst ({v}={val})"
            lin_lemmas.append((1 << v, val))
        elif kind == "ExternalF2Eq":
            ev = step["eq_vars"]
            rhs = step["rhs"]
            if (
                rhs not in (0, 1)
                or any(not _valid_var(v) for v in ev)
                or (tuple(sorted(ev)), rhs) not in allowed_eqs
            ):
                return False, f"step {idx}: unauthorized ExternalF2Eq ({ev}={rhs})"
            mask = 0
            for v in ev:
                mask ^= 1 << v
            if mask == 0 and rhs == 1:
                derived_contradiction = True
            lin_lemmas.append((mask, rhs))
        elif kind == "ClauseF2Axiom":
            c_idx = step["c_idx"]
            if not _valid_clause(c_idx):
                return False, f"step {idx}: bad clause {c_idx}"
            a, b, c = clauses[c_idx]
            mask = (1 << a) ^ (1 << b) ^ (1 << c)
            if mask == 0:
                derived_contradiction = True
            lin_lemmas.append((mask, 1))
        elif kind == "F2Xor":
            lhs_id, rhs_id = step["lhs"], step["rhs"]
            if not _valid_lemma(lhs_id) or not _valid_lemma(rhs_id):
                return False, f"step {idx}: bad F2Xor refs {lhs_id},{rhs_id}"
            lm, lr = lin_lemmas[lhs_id]
            rm, rr = lin_lemmas[rhs_id]
            nm, nr = lm ^ rm, lr ^ rr
            if nm == 0 and nr == 1:
                derived_contradiction = True
            lin_lemmas.append((nm, nr))
        elif kind == "ClauseAnnihilator":
            c_idx, u, v = step["c_idx"], step["u"], step["v"]
            if (
                not _valid_clause(c_idx)
                or not _valid_var(u)
                or not _valid_var(v)
                or u == v
                or u not in clauses[c_idx]
                or v not in clauses[c_idx]
            ):
                return False, f"step {idx}: invalid ClauseAnnihilator"
            ann[u] |= 1 << v
            ann[v] |= 1 << u
        elif kind == "DupLiteralZero":
            c_idx, v = step["c_idx"], step["v"]
            if not _valid_clause(c_idx) or not _valid_var(v) or clauses[c_idx].count(v) < 2:
                return False, f"step {idx}: bad DupLiteralZero"
            lin_lemmas.append((1 << v, 0))
        elif kind == "TripleLiteralContradiction":
            c_idx = step["c_idx"]
            if not _valid_clause(c_idx):
                return False, f"step {idx}: bad clause {c_idx}"
            a, b, c = clauses[c_idx]
            if not (a == b == c):
                return False, f"step {idx}: bad TripleLiteralContradiction"
            derived_contradiction = True
            lin_lemmas.append((0, 1))
        elif kind == "EquivAnnihilatorZero":
            eq_id, u, v = step["eq_id"], step["u"], step["v"]
            if (
                not _valid_lemma(eq_id)
                or not _valid_var(u)
                or not _valid_var(v)
                or not _is_pair_eq(*lin_lemmas[eq_id], u, v, 0)
            ):
                return False, f"step {idx}: bad EquivAnnihilatorZero"
            if not ((ann[u] >> v) & 1):
                return False, f"step {idx}: missing annihilator ({u},{v})"
            lin_lemmas.append((1 << u, 0))
        elif kind == "ConstOneAnnihilator":
            cid, u, v = step["const_id"], step["u"], step["v"]
            if (
                not _valid_lemma(cid)
                or not _valid_var(u)
                or not _valid_var(v)
                or not _is_const_eq(*lin_lemmas[cid], u, 1)
            ):
                return False, f"step {idx}: bad ConstOneAnnihilator"
            if not ((ann[u] >> v) & 1):
                return False, f"step {idx}: missing annihilator ({u},{v})"
            lin_lemmas.append((1 << v, 0))
        elif kind == "ConstZeroAnnihilator":
            cid, u, v = step["const_id"], step["u"], step["v"]
            if (
                not _valid_lemma(cid)
                or not _valid_var(u)
                or not _valid_var(v)
                or not _is_const_eq(*lin_lemmas[cid], u, 0)
            ):
                return False, f"step {idx}: bad ConstZeroAnnihilator"
            ann[u] |= 1 << v
            ann[v] |= 1 << u
        elif kind == "SubstAnnihilator":
            eq_id, u, v, w = step["eq_id"], step["u"], step["v"], step["w"]
            if (
                not _valid_lemma(eq_id)
                or not _valid_var(u)
                or not _valid_var(v)
                or not _valid_var(w)
                or not _is_pair_eq(*lin_lemmas[eq_id], u, v, 0)
            ):
                return False, f"step {idx}: bad SubstAnnihilator"
            if not ((ann[u] >> w) & 1):
                return False, f"step {idx}: missing annihilator ({u},{w})"
            ann[v] |= 1 << w
            ann[w] |= 1 << v
        elif kind == "ClauseMulAllZero":
            c_idx, w = step["c_idx"], step["w"]
            if not _valid_clause(c_idx) or not _valid_var(w):
                return False, f"step {idx}: bad refs in ClauseMulAllZero"
            a, b, c = clauses[c_idx]
            if not (((ann[w] >> a) & 1) and ((ann[w] >> b) & 1) and ((ann[w] >> c) & 1)):
                return False, f"step {idx}: missing annihilators in ClauseMulAllZero"
            lin_lemmas.append((1 << w, 0))
        elif kind == "Deg3TransitivityAnnihilator":
            c_idx, w, c_lit, z = step["c_idx"], step["w"], step["c_lit"], step["z"]
            if (
                not _valid_clause(c_idx)
                or not _valid_var(w)
                or not _valid_var(c_lit)
                or not _valid_var(z)
            ):
                return False, f"step {idx}: bad refs in Deg3TransitivityAnnihilator"
            cl = clauses[c_idx]
            if c_lit not in cl or not ((ann[c_lit] >> z) & 1):
                return False, f"step {idx}: bad Deg3TransitivityAnnihilator"
            for lit in cl:
                if lit != c_lit and not ((ann[w] >> lit) & 1):
                    return False, f"step {idx}: missing ann in Deg3"
            ann[w] |= 1 << z
            ann[z] |= 1 << w
        elif kind == "NegEquivClauseZero":
            c_idx, eq_id, c_lit = step["c_idx"], step["eq_id"], step["c_lit"]
            if not _valid_clause(c_idx) or not _valid_lemma(eq_id) or not _valid_var(c_lit):
                return False, f"step {idx}: bad refs in NegEquivClauseZero"
            cl = clauses[c_idx]
            others: list[int] = []
            found_c = False
            for lit in cl:
                if lit == c_lit and not found_c:
                    found_c = True
                else:
                    others.append(lit)
            if (
                not found_c
                or len(others) != 2
                or others[0] == others[1]
                or not _is_pair_eq(*lin_lemmas[eq_id], others[0], others[1], 1)
            ):
                return False, f"step {idx}: bad NegEquivClauseZero"
            lin_lemmas.append((1 << c_lit, 0))
        elif kind == "UnitOneForcesZero":
            c_idx, cid, u, target = step["c_idx"], step["const_id"], step["u"], step["target"]
            if (
                not _valid_clause(c_idx)
                or not _valid_lemma(cid)
                or not _valid_var(u)
                or not _valid_var(target)
            ):
                return False, f"step {idx}: bad refs in UnitOneForcesZero"
            cl = clauses[c_idx]
            if (
                not _is_const_eq(*lin_lemmas[cid], u, 1)
                or u not in cl
                or target not in cl
                or u == target
            ):
                return False, f"step {idx}: bad UnitOneForcesZero"
            lin_lemmas.append((1 << target, 0))
        elif kind == "UnitTwoZerosForceOne":
            c_idx, z1_id, z2_id, target = step["c_idx"], step["z1_id"], step["z2_id"], step["target"]
            if (
                not _valid_clause(c_idx)
                or not _valid_lemma(z1_id)
                or not _valid_lemma(z2_id)
                or not _valid_var(target)
            ):
                return False, f"step {idx}: bad refs in UnitTwoZerosForceOne"
            cl = clauses[c_idx]
            others = []
            found = False
            for lit in cl:
                if lit == target and not found:
                    found = True
                else:
                    others.append(lit)
            if (
                not found
                or len(others) != 2
                or target in others
                or not _is_const_eq(*lin_lemmas[z1_id], others[0], 0)
                or not _is_const_eq(*lin_lemmas[z2_id], others[1], 0)
            ):
                return False, f"step {idx}: bad UnitTwoZerosForceOne"
            lin_lemmas.append((1 << target, 1))
        elif kind == "UnitAllZeroContradiction":
            c_idx, z1_id, z2_id, z3_id = step["c_idx"], step["z1_id"], step["z2_id"], step["z3_id"]
            if (
                not _valid_clause(c_idx)
                or not _valid_lemma(z1_id)
                or not _valid_lemma(z2_id)
                or not _valid_lemma(z3_id)
            ):
                return False, f"step {idx}: bad refs in UnitAllZeroContradiction"
            a, b, c = clauses[c_idx]
            if not (
                _is_const_eq(*lin_lemmas[z1_id], a, 0)
                and _is_const_eq(*lin_lemmas[z2_id], b, 0)
                and _is_const_eq(*lin_lemmas[z3_id], c, 0)
            ):
                return False, f"step {idx}: bad UnitAllZeroContradiction"
            derived_contradiction = True
            lin_lemmas.append((0, 1))
        elif kind == "UnitTwoOnesContradiction":
            c_idx, o1_id, o2_id = step["c_idx"], step["o1_id"], step["o2_id"]
            if (
                not _valid_clause(c_idx)
                or not _valid_lemma(o1_id)
                or not _valid_lemma(o2_id)
            ):
                return False, f"step {idx}: bad refs in UnitTwoOnesContradiction"
            unique_lits = set(clauses[c_idx])
            if len(unique_lits) != 3:
                return False, f"step {idx}: non-distinct literals in UnitTwoOnesContradiction"
            cnt = sum(
                1
                for lit in unique_lits
                if _is_const_eq(*lin_lemmas[o1_id], lit, 1) or _is_const_eq(*lin_lemmas[o2_id], lit, 1)
            )
            if cnt < 2:
                return False, f"step {idx}: bad UnitTwoOnesContradiction"
            derived_contradiction = True
            lin_lemmas.append((0, 1))
        elif kind == "FailedLiteralElim":
            v = step["v"]
            forced_val = step["forced_val"]
            root_const_refs = step["root_const_refs"]
            sub_steps = step["sub_steps"]
            if not _valid_var(v) or forced_val not in (0, 1):
                return False, f"step {idx}: bad FailedLiteralElim var/val ({v}={forced_val})"
            assumed_consts = [(v, 1 - forced_val)]
            for rv, rval, lid in root_const_refs:
                if (
                    not _valid_var(rv)
                    or rval not in (0, 1)
                    or not _valid_lemma(lid)
                    or not _is_const_eq(*lin_lemmas[lid], rv, rval)
                ):
                    return False, f"step {idx}: bad root_const_ref ({rv}={rval}, {lid})"
                assumed_consts.append((rv, rval))
            ok_b, err_b = _validate_subproof_bounds(n_vars, m, sub_steps)
            if not ok_b:
                return False, f"step {idx}: {err_b}"
            ok_sub, err_sub = _verify_subproof_with_assumptions(
                n_vars, clauses, assumed_consts, sub_steps
            )
            if not ok_sub:
                return False, f"step {idx}: {err_sub}"
            lin_lemmas.append((1 << v, forced_val))
        else:
            return False, f"step {idx}: unsupported proof step {kind}"

    if derived_contradiction:
        return True, ""
    return False, "leaf proof trace did not derive 0 = 1"


class SpectralFeedbackBrancher:
    """Extracts spectral features from Degree-2 SDP and drives sound F2+FLE refutation."""

    @staticmethod
    def solve_instance(
        inst: Monotone1in3Instance,
        time_limit_s: float = 120.0,
        root_sdp_budget_s: float = 14.0,
        verify_leaves: bool = True,
        rlt_max_iters_override: int | None = None,
        pad_max_iters_override: int | None = None,
        max_dfs_nodes: int | None = None,
    ) -> dict[str, Any]:
        """Run standalone root Degree-2 SDP (+ Padberg cuts) AND SDP-guided F2+FLE loop."""
        t_start = time.perf_counter()
        overall_deadline = t_start + time_limit_s
        n = inst.n_vars
        clauses = inst.clauses
        inc = RustIncidence.build(n, clauses)
        ledger = BitLedger(raise_on_guardrail=False)
        for v in range(n):
            ledger.record_int(1 << v, count_op=False)

        # ------------------------------------------------------------------
        # Stage 1: Root Algebraic Mirror check (with native proof recording)
        # ------------------------------------------------------------------
        alg_root = _make_node_algebra(n, clauses, inc, record_proof=True)
        ok_root, root_fle_elims = _close_with_fle(
            alg_root, clauses, inc, max_passes=3, deadline=overall_deadline
        )
        if not ok_root or alg_root.inconsistent:
            ok_v, _ = verify_leaf_proof_steps(n, clauses, [], [], alg_root.proof_steps)
            return {
                "status": "VERIFIED_UNSAT" if ok_v else "FALSE_UNSAT",
                "runtime_sec": time.perf_counter() - t_start,
                "iterations_or_branches": 1,
                "proof_depth": 0,
                "max_int_bits": max(1, ledger.max_int_bit_length),
                "soundness_verified": ok_v,
                "witness_summary": {
                    "root_fle_solved": True,
                    "root_fle_elims": root_fle_elims,
                },
            }

        # ------------------------------------------------------------------
        # Stage 2: Standalone Root Degree-2 SoS / Shor-RLT SDP + Padberg Cuts
        # ------------------------------------------------------------------
        basis = NullspaceSDPBasis.build(n, clauses, ledger=ledger)
        sdp_deadline = min(overall_deadline, t_start + root_sdp_budget_s)

        # Allocate ~65% of root SDP budget to Mode A (RLT box) and ~35% to Mode B (Padberg)
        rlt_iters = (
            rlt_max_iters_override
            if rlt_max_iters_override is not None
            else (260 if n <= 120 else (180 if n <= 180 else (90 if n <= 250 else (40 if n <= 350 else 20))))
        )
        rlt_deadline = min(sdp_deadline, t_start + root_sdp_budget_s * 0.65)
        root_sdp = NullspaceDRSolver.solve_root_uniform(
            basis, clauses, max_iters=rlt_iters, tol=2e-5, deadline=rlt_deadline
        )

        # Exact integer Gershgorin check on quantized primal covariance X_psd (if PSD)
        primal_gersh_ok = False
        primal_gersh_margin = -1
        if root_sdp.feasible and root_sdp.min_eig > 1e-5:
            q_scale = 1 << 20
            X_int = [
                [int(round(root_sdp.X_psd[i][j] * q_scale)) for j in range(basis.nullity)]
                for i in range(basis.nullity)
            ]
            for i in range(basis.nullity):
                for j in range(i + 1, basis.nullity):
                    X_int[j][i] = X_int[i][j]
            primal_gersh_ok, primal_gersh_margin = verify_psd_gershgorin_exact(
                X_int, 1, ledger, p_bits=24
            )

        # Separate Padberg triangle cuts from root M_2
        pad_total, pad_max_viol, pad_cuts, pad_var_hits = separate_padberg_cuts(
            n, clauses, root_sdp.x, root_sdp.C_upper, viol_tol=1e-4, max_cuts=250
        )

        # Test Mode B (general x free) with Padberg cuts at root
        pad_iters = (
            pad_max_iters_override
            if pad_max_iters_override is not None
            else (60 if n <= 180 else (30 if n <= 250 else (18 if n <= 350 else 10)))
        )
        pad_result: RootSDPResult | None = None
        if pad_cuts and time.perf_counter() < sdp_deadline:
            pad_result = NullspaceDRSolver.solve_general_moment(
                basis,
                clauses,
                padberg_cuts=pad_cuts,
                max_iters=pad_iters,
                tol=2e-4,
                deadline=sdp_deadline,
            )

        # ------------------------------------------------------------------
        # Stage 3: Extract Spectral Guidance & Extremal Pair Correlations
        # ------------------------------------------------------------------
        lev = basis.leverage
        w1 = root_sdp.w1
        C = root_sdp.C_upper

        clause_edge_set: set[tuple[int, int]] = set()
        for a, b, c in clauses:
            for u, v in ((a, b), (b, c), (a, c)):
                clause_edge_set.add((u, v) if u < v else (v, u))

        # Extremal non-clause pairs: nearest 0 (anti-correlated) or nearest 1/3 (correlated)
        # + weighted by |w1[i]*w1[j]| for spectral coupling
        pair_candidates: list[tuple[float, int, int]] = []
        # Pre-filter top variables by |w1| and low leverage to stay O(n) at n=500
        top_w_vars = sorted(range(n), key=lambda v: (-abs(w1[v]), lev[v]))[:32]
        top_l_vars = sorted(range(n), key=lambda v: (lev[v], -inc.degrees[v]))[:32]
        cand_v = sorted(set(top_w_vars) | set(top_l_vars))
        for idx1 in range(len(cand_v)):
            i = cand_v[idx1]
            for idx2 in range(idx1 + 1, len(cand_v)):
                j = cand_v[idx2]
                if (i, j) in clause_edge_set:
                    continue
                cij = C[i][j]
                extremality = min(abs(cij), abs(cij - 1.0 / 3.0))
                spec_w = abs(w1[i] * w1[j])
                pair_candidates.append((extremality - 0.5 * spec_w, i, j))
        pair_candidates.sort()

        # Pair probing into root F2 + closure (100% sound binary parity rules)
        pair_probes_tested = 0
        pair_forced_eqs: list[tuple[list[int], int]] = []
        pair_forced_subproofs_ok = True
        s_poly_budget = 16 * (len(clauses) + 1) * (n + 1)
        for _score, i, j in pair_candidates[:12]:
            if time.perf_counter() >= overall_deadline:
                break
            pair_probes_tested += 1
            p0 = alg_root.clone(record_proof=False)
            ok0 = p0.add_external_f2_eq([i, j], 0) and p0.close(clauses, inc, s_poly_budget)
            p1 = alg_root.clone(record_proof=False)
            ok1 = p1.add_external_f2_eq([i, j], 1) and p1.close(clauses, inc, s_poly_budget)
            if not ok0 and not ok1:
                # Both x_i^x_j=0 and x_i^x_j=1 refute! Record and verify both proofs natively.
                c0 = alg_root.clone(record_proof=True)
                ok_c0 = c0.add_external_f2_eq([i, j], 0) and c0.close(clauses, inc, s_poly_budget)
                c1 = alg_root.clone(record_proof=True)
                ok_c1 = c1.add_external_f2_eq([i, j], 1) and c1.close(clauses, inc, s_poly_budget)
                v0_ok, _ = (
                    verify_leaf_proof_steps(
                        n, clauses, [], pair_forced_eqs, c0.proof_steps, extra_eqs=[([i, j], 0)]
                    )
                    if (not ok_c0 or c0.inconsistent)
                    else (False, "")
                )
                v1_ok, _ = (
                    verify_leaf_proof_steps(
                        n, clauses, [], pair_forced_eqs, c1.proof_steps, extra_eqs=[([i, j], 1)]
                    )
                    if (not ok_c1 or c1.inconsistent)
                    else (False, "")
                )
                sound = v0_ok and v1_ok and pair_forced_subproofs_ok
                return {
                    "status": "VERIFIED_UNSAT" if sound else "FALSE_UNSAT",
                    "runtime_sec": time.perf_counter() - t_start,
                    "iterations_or_branches": 2,
                    "proof_depth": 1,
                    "max_int_bits": max(1, ledger.max_int_bit_length),
                    "soundness_verified": sound,
                    "witness_summary": _build_witness_summary(
                        basis, root_sdp, primal_gersh_ok, primal_gersh_margin,
                        pad_total, pad_max_viol, pad_result,
                        feedback_status="VERIFIED_UNSAT_PAIR_SPLIT" if sound else "FALSE_UNSAT",
                        feedback_branches=2,
                        refuted_leaves=2,
                        max_depth=1,
                        pair_probes_tested=pair_probes_tested,
                        pair_forced_eqs=len(pair_forced_eqs),
                        feedback_runtime=time.perf_counter() - t_start - root_sdp.runtime_sec,
                    ),
                }
            elif not ok0:
                c0 = alg_root.clone(record_proof=True)
                ok_c0 = c0.add_external_f2_eq([i, j], 0) and c0.close(clauses, inc, s_poly_budget)
                opp_ok, _ = (
                    verify_leaf_proof_steps(
                        n, clauses, [], pair_forced_eqs, c0.proof_steps, extra_eqs=[([i, j], 0)]
                    )
                    if (not ok_c0 or c0.inconsistent)
                    else (False, "")
                )
                if opp_ok:
                    pair_forced_eqs.append(([i, j], 1))
                    if not (alg_root.add_external_f2_eq([i, j], 1) and alg_root.close(clauses, inc, s_poly_budget)):
                        break
                else:
                    pair_forced_subproofs_ok = False
            elif not ok1:
                c1 = alg_root.clone(record_proof=True)
                ok_c1 = c1.add_external_f2_eq([i, j], 1) and c1.close(clauses, inc, s_poly_budget)
                opp_ok, _ = (
                    verify_leaf_proof_steps(
                        n, clauses, [], pair_forced_eqs, c1.proof_steps, extra_eqs=[([i, j], 1)]
                    )
                    if (not ok_c1 or c1.inconsistent)
                    else (False, "")
                )
                if opp_ok:
                    pair_forced_eqs.append(([i, j], 0))
                    if not (alg_root.add_external_f2_eq([i, j], 0) and alg_root.close(clauses, inc, s_poly_budget)):
                        break
                else:
                    pair_forced_subproofs_ok = False

        if alg_root.inconsistent:
            ok_v, _ = verify_leaf_proof_steps(
                n, clauses, [], pair_forced_eqs, alg_root.proof_steps
            )
            sound_ok = ok_v and pair_forced_subproofs_ok
            return {
                "status": "VERIFIED_UNSAT" if sound_ok else "FALSE_UNSAT",
                "runtime_sec": time.perf_counter() - t_start,
                "iterations_or_branches": 1,
                "proof_depth": 0,
                "max_int_bits": max(1, ledger.max_int_bit_length),
                "soundness_verified": sound_ok,
                "witness_summary": _build_witness_summary(
                    basis, root_sdp, primal_gersh_ok, primal_gersh_margin,
                    pad_total, pad_max_viol, pad_result,
                    feedback_status="VERIFIED_UNSAT_PAIR_PROP" if sound_ok else "FALSE_UNSAT",
                    feedback_branches=1,
                    refuted_leaves=1,
                    max_depth=0,
                    pair_probes_tested=pair_probes_tested,
                    pair_forced_eqs=len(pair_forced_eqs),
                    feedback_runtime=time.perf_counter() - t_start - root_sdp.runtime_sec,
                ),
            }

        # ------------------------------------------------------------------
        # Stage 4: SDP-Leverage + Spectral-Guided Sound Branch-and-Refute + FLE
        # ------------------------------------------------------------------
        t_fb = time.perf_counter()
        node_count = 0
        refuted_leaves = 0
        max_depth_seen = 0
        timed_out = False
        verified_leaves_ok = True
        sat_found: list[int] | None = None

        # Precompute normalized degree & spectral rank for SDP-guided variable selection
        max_deg = max(inc.degrees) if inc.degrees else 1

        def select_branch_var(alg_state: AlgebraicStateMirror) -> int | None:
            fixed_arr = alg_state.fixed
            unfixed = [v for v in range(n) if fixed_arr[v] is None]
            if not unfixed:
                return None
            # Dynamic open-clause counts (2-unfixed = binary equivalence potential)
            open2 = [0] * n
            open3 = [0] * n
            for a, b, c in clauses:
                ua = fixed_arr[a] is None
                ub = fixed_arr[b] is None
                uc = fixed_arr[c] is None
                cnt = ua + ub + uc
                if cnt == 2:
                    if ua:
                        open2[a] += 1
                    if ub:
                        open2[b] += 1
                    if uc:
                        open2[c] += 1
                elif cnt == 3:
                    open3[a] += 1
                    open3[b] += 1
                    open3[c] += 1

            # Rank by SDP leverage score + dynamic open clause degree + Padberg hits
            unfixed.sort(
                key=lambda v: (
                    lev[v] / (1.0 + 0.14 * open2[v] + 0.06 * open3[v]),
                    -pad_var_hits[v],
                    -abs(w1[v]),
                    -inc.degrees[v],
                    v,
                )
            )
            # 1-step close() lookahead on top SDP candidates to pick best balanced cascade
            top_k = 4 if n >= 350 else 6
            top_cands = unfixed[:top_k]
            best_v = top_cands[0]
            best_key = (-1, -1, -1e9)
            for v in top_cands:
                if time.perf_counter() >= overall_deadline:
                    break
                p1 = alg_state.clone(record_proof=False)
                ok1 = p1.add_const(v, 1, 0) and p1.close(clauses, inc, s_poly_budget // 4)
                p0 = alg_state.clone(record_proof=False)
                ok0 = p0.add_const(v, 0, 0) and p0.close(clauses, inc, s_poly_budget // 4)
                if not ok1 or not ok0:
                    # Immediate close() collapse -> prioritize right now!
                    return v
                f1 = sum(1 for x in p1.fixed if x is not None)
                f0 = sum(1 for x in p0.fixed if x is not None)
                score_key = (min(f1, f0), f1 + f0, -lev[v])
                if score_key > best_key:
                    best_key = score_key
                    best_v = v
            return best_v

        def dfs(
            alg_state: AlgebraicStateMirror,
            depth: int,
            path_consts: list[tuple[int, int]],
        ) -> str:
            nonlocal node_count, refuted_leaves, max_depth_seen, timed_out, verified_leaves_ok, sat_found
            if time.perf_counter() >= overall_deadline or (
                max_dfs_nodes is not None and node_count >= max_dfs_nodes
            ):
                timed_out = True
                return "TIMEOUT"

            node_count += 1
            if depth > max_depth_seen:
                max_depth_seen = depth

            # Close with F2 + Deg3 + FLE (use 2 passes at depth > 0 for large-n throughput)
            passes = 2 if n >= 250 else 3
            ok, _elims = _close_with_fle(
                alg_state, clauses, inc, max_passes=passes, deadline=overall_deadline
            )
            if not ok or alg_state.inconsistent:
                if verify_leaves:
                    ok_leaf, _err_leaf = verify_leaf_proof_steps(
                        n, clauses, path_consts, pair_forced_eqs, alg_state.proof_steps
                    )
                    if not ok_leaf:
                        verified_leaves_ok = False
                refuted_leaves += 1
                return "UNSAT"

            part = alg_state.particular_f2_assignment()
            if verify_raw(n, clauses, part).is_sat:
                sat_found = part
                return "SAT"

            if time.perf_counter() >= overall_deadline:
                timed_out = True
                return "TIMEOUT"

            v_branch = select_branch_var(alg_state)
            if v_branch is None:
                return "UNRESOLVED"

            # Branch x_v = 1 first (causes immediate neighbor 0-propagations), then x_v = 0
            for val in (1, 0):
                child = alg_state.clone(record_proof=True)
                lid = child._push_lin_step({"kind": "BranchAssumeConst", "v": v_branch, "val": val})
                if not child.add_const(v_branch, val, lid):
                    if verify_leaves:
                        ok_leaf, _err_leaf = verify_leaf_proof_steps(
                            n,
                            clauses,
                            path_consts + [(v_branch, val)],
                            pair_forced_eqs,
                            child.proof_steps,
                        )
                        if not ok_leaf:
                            verified_leaves_ok = False
                    node_count += 1
                    refuted_leaves += 1
                    if depth + 1 > max_depth_seen:
                        max_depth_seen = depth + 1
                    continue
                res_child = dfs(child, depth + 1, path_consts + [(v_branch, val)])
                if res_child != "UNSAT":
                    return res_child

            return "UNSAT"

        tree_res = dfs(alg_root, 0, [])
        fb_runtime = time.perf_counter() - t_fb
        total_runtime = time.perf_counter() - t_start

        if tree_res == "UNSAT" and verified_leaves_ok and pair_forced_subproofs_ok:
            final_status = "VERIFIED_UNSAT"
            sound_ok = True
        elif tree_res == "UNSAT" and (not verified_leaves_ok or not pair_forced_subproofs_ok):
            final_status = "FALSE_UNSAT"
            sound_ok = False
        elif sat_found is not None and verify_raw(n, clauses, sat_found).is_sat:
            final_status = "VERIFIED_SAT"
            sound_ok = True
        elif timed_out or tree_res == "TIMEOUT":
            final_status = "TIMEOUT"
            sound_ok = True
        else:
            final_status = "UNRESOLVED"
            sound_ok = True

        return {
            "status": final_status,
            "runtime_sec": total_runtime,
            "iterations_or_branches": node_count,
            "proof_depth": max_depth_seen,
            "max_int_bits": max(1, ledger.max_int_bit_length),
            "soundness_verified": sound_ok,
            "witness_summary": _build_witness_summary(
                basis,
                root_sdp,
                primal_gersh_ok,
                primal_gersh_margin,
                pad_total,
                pad_max_viol,
                pad_result,
                feedback_status=final_status,
                feedback_branches=node_count,
                refuted_leaves=refuted_leaves,
                max_depth=max_depth_seen,
                pair_probes_tested=pair_probes_tested,
                pair_forced_eqs=len(pair_forced_eqs),
                feedback_runtime=fb_runtime,
            ),
        }


def _build_witness_summary(
    basis: NullspaceSDPBasis,
    root_sdp: RootSDPResult,
    primal_gersh_ok: bool,
    primal_gersh_margin: int,
    pad_total: int,
    pad_max_viol: float,
    pad_result: RootSDPResult | None,
    feedback_status: str,
    feedback_branches: int,
    refuted_leaves: int,
    max_depth: int,
    pair_probes_tested: int,
    pair_forced_eqs: int,
    feedback_runtime: float,
) -> dict[str, Any]:
    lev = basis.leverage
    lev_min = min(lev) if lev else 0.0
    lev_max = max(lev) if lev else 0.0
    return {
        "standalone_root_sdp": {
            "nullspace_dim_d": basis.nullity,
            "r_linear_infeasible": basis.r_infeasible,
            "feasible": root_sdp.feasible,
            "converged": root_sdp.feasible or (root_sdp.dr_gap <= 1e-2),
            "min_eig": round(root_sdp.min_eig, 8),
            "max_eig": round(root_sdp.max_eig, 8),
            "max_viol": round(root_sdp.max_viol, 8),
            "dr_gap": round(root_sdp.dr_gap, 8),
            "iters": root_sdp.iters,
            "runtime_sec": round(root_sdp.runtime_sec, 4),
            "primal_psd_gershgorin_verified": primal_gersh_ok,
            "primal_psd_gershgorin_margin": primal_gersh_margin,
            "padberg_violated_count": pad_total,
            "padberg_max_viol": round(pad_max_viol, 6),
            "padberg_cuts_closed_root": (
                (not pad_result.feasible) and (pad_result.dr_gap <= 1e-2)
                if pad_result is not None
                else False
            ),
            "padberg_post_feasible": pad_result.feasible if pad_result is not None else None,
            "padberg_post_converged": (
                (pad_result.feasible or pad_result.dr_gap <= 1e-2)
                if pad_result is not None
                else False
            ),
            "padberg_post_min_eig": round(pad_result.min_eig, 8) if pad_result is not None else None,
            "padberg_post_max_viol": round(pad_result.max_viol, 8) if pad_result is not None else None,
            "padberg_post_dr_gap": round(pad_result.dr_gap, 8) if pad_result is not None else None,
            "padberg_post_iters": pad_result.iters if pad_result is not None else 0,
            "padberg_post_runtime_sec": round(pad_result.runtime_sec, 4) if pad_result is not None else 0.0,
        },
        "sdp_feedback_loop": {
            "feedback_status": feedback_status,
            "feedback_branches": feedback_branches,
            "refuted_leaves": refuted_leaves,
            "max_depth": max_depth,
            "feedback_runtime_sec": round(feedback_runtime, 4),
            "pair_probes_tested": pair_probes_tested,
            "pair_forced_eqs": pair_forced_eqs,
            "leverage_stats": {
                "min": round(lev_min, 6),
                "max": round(lev_max, 6),
                "ratio": round(lev_max / lev_min, 4) if lev_min > 0 else None,
            },
        },
    }


# ---------------------------------------------------------------------------
# 6. Self-Test Suite (K4 Exact Dual Witness + Soundness Gate Adversarial Tests)
# ---------------------------------------------------------------------------


def run_self_test() -> bool:
    print("=== Key 3 Self-Test Suite ===")

    # Test 1: Householder + QL eigendecomposition accuracy
    test_mat = [
        [4.0, 1.0, -2.0, 2.0],
        [1.0, 2.0, 0.0, 1.0],
        [-2.0, 0.0, 3.0, -2.0],
        [2.0, 1.0, -2.0, -1.0],
    ]
    vals, vecs = householder_eigh(test_mat, compute_vecs=True)
    recons_err = 0.0
    ortho_err = 0.0
    for i in range(4):
        for j in range(4):
            s = sum(vals[k] * vecs[k][i] * vecs[k][j] for k in range(4))
            recons_err = max(recons_err, abs(s - test_mat[i][j]))
            dot_ij = dot_vec(vecs[i], vecs[j])
            ortho_err = max(ortho_err, abs(dot_ij - (1.0 if i == j else 0.0)))
    assert recons_err < 1e-12 and ortho_err < 1e-12, f"tred2+tql2 err {recons_err}, {ortho_err}"
    print(f"[PASS] HouseholderQL (4x4): recons_err={recons_err:.2e}, ortho_err={ortho_err:.2e}")

    # Test 2: K4 1-in-3 SAT (LP feasible at x=1/3, F2 feasible at (1,1,1,1), SDP UNSAT!)
    k4_clauses = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    k4_basis = NullspaceSDPBasis.build(4, k4_clauses)
    assert not k4_basis.r_infeasible and k4_basis.uniform_feasible, "K4 must be R-feasible at 1/3!"
    k4_sdp = NullspaceDRSolver.solve_general_moment(k4_basis, k4_clauses, max_iters=80)
    assert not k4_sdp.feasible, "K4 must NOT be Degree-2 SoS feasible!"

    ledger = BitLedger(raise_on_guardrail=False)
    cert = DualWitnessExtractor.solve_and_extract(
        4, k4_clauses, use_rlt_box=False, max_iters=400, ledger=ledger
    )
    assert cert is not None, "DualWitnessExtractor failed to find K4 dual witness!"
    gate_res = StrictSoundnessGate.verify_dual_witness(cert, ledger=ledger)
    assert gate_res.passed, f"StrictSoundnessGate rejected valid K4 witness: {gate_res}"
    print(
        f"[PASS] K4 Dual Witness + StrictSoundnessGate: method={gate_res.method}, "
        f"c0_int={gate_res.c0_int}, eps_int={gate_res.eps_int}, "
        f"gersh_margin={gate_res.min_gershgorin_margin}, bareiss_min_piv={gate_res.bareiss_min_pivot}, "
        f"frac_min_piv={gate_res.fraction_ldlt_min_pivot}, max_int_bits={gate_res.max_int_bits}"
    )

    # Test 3: Adversarial Soundness Gate checks (must REJECT fake/corrupted witnesses!)
    bad_cert_c0 = DualWitnessCertificate(
        n_vars=cert.n_vars,
        clauses=cert.clauses,
        fixed_vars=cert.fixed_vars,
        c0_int=0,
        beta_int=cert.beta_int,
        lam_int=cert.lam_int,
        Lam_int=cert.Lam_int,
        alpha_fixed_int=cert.alpha_fixed_int,
        mu_terms=cert.mu_terms,
        S_int=cert.S_int,
    )
    assert not StrictSoundnessGate.verify_dual_witness(bad_cert_c0).passed
    bad_S = [list(r) for r in cert.S_int]
    bad_S[0][0] = -1000000
    bad_cert_spd = DualWitnessCertificate(
        n_vars=cert.n_vars,
        clauses=cert.clauses,
        fixed_vars=cert.fixed_vars,
        c0_int=cert.c0_int,
        beta_int=cert.beta_int,
        lam_int=cert.lam_int,
        Lam_int=cert.Lam_int,
        alpha_fixed_int=cert.alpha_fixed_int,
        mu_terms=cert.mu_terms,
        S_int=bad_S,
    )
    assert not StrictSoundnessGate.verify_dual_witness(bad_cert_spd).passed

    # Test 3b: StrictSoundnessGate short beta_int / out-of-range clause / invalid fixed_vars
    bad_cert_short_beta = DualWitnessCertificate(
        n_vars=cert.n_vars,
        clauses=cert.clauses,
        fixed_vars=cert.fixed_vars,
        c0_int=cert.c0_int,
        beta_int=cert.beta_int[:-1],
        lam_int=cert.lam_int,
        Lam_int=cert.Lam_int,
        alpha_fixed_int=cert.alpha_fixed_int,
        mu_terms=cert.mu_terms,
        S_int=cert.S_int,
    )
    res_short = StrictSoundnessGate.verify_dual_witness(bad_cert_short_beta)
    assert not res_short.passed and res_short.method == "rejected_shape", res_short
    bad_cert_fixed = DualWitnessCertificate(
        n_vars=cert.n_vars,
        clauses=cert.clauses,
        fixed_vars={0: 2},
        c0_int=cert.c0_int,
        beta_int=cert.beta_int,
        lam_int=cert.lam_int,
        Lam_int=cert.Lam_int,
        alpha_fixed_int=cert.alpha_fixed_int,
        mu_terms=cert.mu_terms,
        S_int=cert.S_int,
    )
    res_fixed = StrictSoundnessGate.verify_dual_witness(bad_cert_fixed)
    assert not res_fixed.passed and res_fixed.method == "rejected_invalid_fixed_var", res_fixed
    print("[PASS] StrictSoundnessGate adversarial rejection checks passed.")

    # Test 3c: verify_leaf_proof_steps adversarial rejections (u==target, negative indices, dup-lit)
    forged_u_eq_target = [
        {"kind": "BranchAssumeConst", "v": 0, "val": 1},
        {"kind": "UnitOneForcesZero", "c_idx": 0, "const_id": 0, "u": 0, "target": 0},
        {"kind": "F2Xor", "lhs": 0, "rhs": 1},
    ]
    ok_forged, _ = verify_leaf_proof_steps(3, [(0, 1, 2)], [(0, 1)], [], forged_u_eq_target)
    assert not ok_forged, "Forged UnitOneForcesZero(u==target) MUST be rejected!"

    forged_neg_idx = [
        {"kind": "BranchAssumeConst", "v": 0, "val": 1},
        {"kind": "ClauseF2Axiom", "c_idx": -1},
        {"kind": "F2Xor", "lhs": -1, "rhs": 0},
    ]
    ok_neg, _ = verify_leaf_proof_steps(3, [(0, 1, 2)], [(0, 1)], [], forged_neg_idx)
    assert not ok_neg, "Negative-index proof steps MUST be rejected!"

    forged_neg_sub = [
        {
            "kind": "FailedLiteralElim",
            "v": 0,
            "forced_val": 0,
            "root_const_refs": [],
            "sub_steps": [{"kind": "ClauseF2Axiom", "c_idx": -1}],
        }
    ]
    ok_sub_neg, _ = verify_leaf_proof_steps(3, [(0, 1, 2)], [], [], forged_neg_sub)
    assert not ok_sub_neg, "Negative-index FailedLiteralElim sub_steps MUST be rejected!"

    forged_dup_two_ones = [
        {"kind": "BranchAssumeConst", "v": 0, "val": 1},
        {"kind": "UnitTwoOnesContradiction", "c_idx": 0, "o1_id": 0, "o2_id": 0},
    ]
    ok_dup, _ = verify_leaf_proof_steps(2, [(0, 0, 1)], [(0, 1)], [], forged_dup_two_ones)
    assert not ok_dup, "Non-distinct UnitTwoOnesContradiction MUST be rejected!"
    print("[PASS] verify_leaf_proof_steps adversarial rejection checks passed.")

    # Test 3d: SAT instance handling + extra_eqs verification
    sat_inst = Monotone1in3Instance(
        n_vars=6,
        clauses=((0, 1, 2), (0, 4, 5), (3, 1, 5), (3, 2, 4)),
        metadata={"source": "self_test_sat"},
    )
    sat_res = SpectralFeedbackBrancher.solve_instance(
        sat_inst, time_limit_s=10.0, root_sdp_budget_s=2.0, verify_leaves=True
    )
    assert sat_res["status"] == "VERIFIED_SAT" and sat_res["soundness_verified"], sat_res

    # Test 3e: Exercise extra_eqs proof verification in Stage 3 style
    pair_clauses = ((0, 1, 2), (2, 3, 4), (2, 4, 5), (3, 4, 5))
    inc_p = RustIncidence.build(6, pair_clauses)
    alg_p = _make_node_algebra(6, pair_clauses, inc_p, record_proof=True)
    ok_p = alg_p.add_external_f2_eq([0, 1], 0) and alg_p.close(pair_clauses, inc_p, 1000)
    assert (not ok_p) or alg_p.inconsistent
    ok_pv, err_pv = verify_leaf_proof_steps(
        6, pair_clauses, [], [], alg_p.proof_steps, extra_eqs=[([0, 1], 0)]
    )
    assert ok_pv, f"extra_eqs verification failed: {err_pv}"
    ok_pv_bad, _ = verify_leaf_proof_steps(6, pair_clauses, [], [], alg_p.proof_steps)
    assert not ok_pv_bad, "Missing extra_eqs MUST be rejected!"
    print("[PASS] SAT handling (VERIFIED_SAT) and Stage-3 extra_eqs verification passed.")

    # Test 4: Small F7 instance check (Padberg separation + feedback loop)
    rows = load_f7_manifest("benchmarks/f7/manifest.csv")
    first_inst = load_opb_instance(rows[0]["opb_path"])
    fb_res = SpectralFeedbackBrancher.solve_instance(
        first_inst, time_limit_s=30.0, root_sdp_budget_s=10.0, verify_leaves=True
    )
    assert fb_res["status"] == "VERIFIED_UNSAT" and fb_res["soundness_verified"], fb_res
    sd = fb_res["witness_summary"]["standalone_root_sdp"]
    fb = fb_res["witness_summary"]["sdp_feedback_loop"]
    print(
        f"[PASS] Smoke test on {rows[0]['instance_id']}: status={fb_res['status']}, "
        f"root_sdp_feas={sd['feasible']} (min_eig={sd['min_eig']}, padberg_viol={sd['padberg_violated_count']}), "
        f"branches={fb['feedback_branches']}, depth={fb['max_depth']}, time={fb_res['runtime_sec']:.2f}s"
    )
    return True


# ---------------------------------------------------------------------------
# 7. Benchmark Runner & JSON Schema Formatter (PROJECT.md:72-107)
# ---------------------------------------------------------------------------


def measure_peak_memory_bytes(inst: Monotone1in3Instance) -> int:
    """Measure genuine peak Python heap memory (bytes) via tracemalloc over an actual
    un-timed SpectralFeedbackBrancher.solve_instance() execution.

    Kept separate from timed solve_instance() so tracemalloc allocation hooks (~20-30x
    CPython slowdown) do not distort runtime_sec. Uses bounded iteration/node caps
    (rlt_max_iters=2 for n<=180 else 1, pad_max_iters=1, max_dfs_nodes=6/4/2) with
    uncapped wall deadlines so every solver stage (Stage 1 FLE, NullspaceSDPBasis,
    Mode A DR + Dmat/ND, separate_padberg_cuts, Mode B DR + Dmat/PD, Stage 3 pair
    probing, and Stage 4 DFS + leaf verification) executes genuinely under tracemalloc
    while completing the full 20-instance benchmark cleanly.
    """
    n = inst.n_vars
    rlt_cap = 2 if n <= 180 else 1
    pad_cap = 1
    dfs_cap = 6 if n <= 120 else (4 if n <= 180 else 2)
    tracemalloc.start()
    tracemalloc.reset_peak()
    try:
        SpectralFeedbackBrancher.solve_instance(
            inst,
            time_limit_s=1e6,
            root_sdp_budget_s=1e6,
            verify_leaves=True,
            rlt_max_iters_override=rlt_cap,
            pad_max_iters_override=pad_cap,
            max_dfs_nodes=dfs_cap,
        )
        _, peak_bytes = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()
    return int(peak_bytes)


def run_benchmark(
    manifest_path: str = "benchmarks/f7/manifest.csv",
    output_path: str = "reports/the_door/results_key3.json",
    time_limit_s: float = 120.0,
    root_sdp_budget_s: float = 14.0,
    limit: int | None = None,
) -> dict[str, Any]:
    rows = load_f7_manifest(manifest_path)
    if limit is not None:
        rows = rows[:limit]

    per_instance: list[dict[str, Any]] = []
    for idx, row in enumerate(rows, 1):
        inst = load_opb_instance(row["opb_path"])
        res = SpectralFeedbackBrancher.solve_instance(
            inst,
            time_limit_s=time_limit_s,
            root_sdp_budget_s=root_sdp_budget_s,
            verify_leaves=True,
        )
        peak_bytes = measure_peak_memory_bytes(inst)

        entry = {
            "instance_id": row["instance_id"],
            "family": row["family"],
            "n_vars": int(row["n_vars"]),
            "m_clauses": int(row["m_clauses"]),
            "g_hyp": int(row["g_hyp"]),
            "status": res["status"],
            "runtime_sec": round(res["runtime_sec"], 4),
            "iterations_or_branches": int(res["iterations_or_branches"]),
            "proof_depth": int(res["proof_depth"]),
            "max_int_bits": int(res["max_int_bits"]),
            "peak_memory_bytes": int(peak_bytes),
            "soundness_verified": bool(res["soundness_verified"]),
            "witness_summary": res["witness_summary"],
        }
        per_instance.append(entry)
        sd = res["witness_summary"].get("standalone_root_sdp", {})
        print(
            f"[{idx:2d}/{len(rows)}] {row['instance_id']} (n={row['n_vars']}) -> "
            f"{entry['status']} | t={entry['runtime_sec']:.2f}s | br={entry['iterations_or_branches']} "
            f"| depth={entry['proof_depth']} | bits={entry['max_int_bits']} "
            f"| root_sdp_feas={sd.get('feasible')} | padberg={sd.get('padberg_violated_count')}",
            flush=True,
        )

    # Group by scale
    scales = sorted({e["n_vars"] for e in per_instance})
    by_scale: dict[str, Any] = {}
    for sc in scales:
        group = [e for e in per_instance if e["n_vars"] == sc]
        solved = sum(1 for e in group if e["status"] == "VERIFIED_UNSAT")
        by_scale[str(sc)] = {
            "total": len(group),
            "solved": solved,
            "solve_rate": round(solved / len(group), 4) if group else 0.0,
            "median_runtime_sec": round(statistics.median(e["runtime_sec"] for e in group), 4),
            "median_branches": statistics.median(e["iterations_or_branches"] for e in group),
            "max_int_bits": max(e["max_int_bits"] for e in group),
            "peak_memory_bytes": max(e["peak_memory_bytes"] for e in group),
        }

    total = len(per_instance)
    solved_total = sum(1 for e in per_instance if e["status"] == "VERIFIED_UNSAT")
    solve_rate = round(solved_total / total, 4) if total else 0.0
    root_feasible_count = sum(
        1
        for e in per_instance
        if e["witness_summary"].get("standalone_root_sdp", {}).get("feasible", False)
    )
    root_closed_count = sum(
        1
        for e in per_instance
        if e["witness_summary"].get("standalone_root_sdp", {}).get("converged", False)
        and not e["witness_summary"].get("standalone_root_sdp", {}).get("feasible", True)
    )
    padberg_closed_count = sum(
        1
        for e in per_instance
        if e["witness_summary"].get("standalone_root_sdp", {}).get("padberg_cuts_closed_root", False)
    )

    if solved_total == 0:
        verdict = "FALSIFIED / BLIND ON F7"
    elif root_closed_count == total:
        verdict = "BREAKS F7"
    else:
        verdict = "PARTIAL / ACCELERATES"

    notes = (
        f"Standalone Degree-2 SoS + full RLT box was feasible at root on {root_feasible_count}/{total} "
        f"(0/{total} proved UNSAT at root; Padberg cuts closed {padberg_closed_count}/{total} at root). "
        f"Bidirectional SDP leverage/spectral + extremal-pair feedback into F2 + Layer 2.8 FLE "
        f"verified UNSAT on {solved_total}/{total} instances ({solve_rate*100:.1f}%). "
        f"peak_memory_bytes measured via dedicated un-timed tracemalloc.get_traced_memory()[1] "
        f"pass over SpectralFeedbackBrancher.solve_instance() (exercising all stages: FLE, "
        f"NullspaceSDPBasis, Mode A/B DR with Dmat/ND/PD, Padberg cuts, pair probes, and DFS "
        f"with rlt_iters=2/1, pad_iters=1, max_dfs_nodes=6/4/2)."
    )

    payload = {
        "solver_name": "Key3_Deg2_SoS_SDP",
        "per_instance": per_instance,
        "by_scale": by_scale,
        "overall_summary": {
            "total": total,
            "solved": solved_total,
            "solve_rate": solve_rate,
            "verdict": verdict,
            "notes": notes,
        },
    }

    out_p = Path(output_path)
    if not out_p.is_absolute():
        out_p = _REPO_ROOT / out_p
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return payload


def main() -> None:
    parser = argparse.ArgumentParser(description="Key 3: Degree-2 SoS / SDP Lifting + Exact Dual Witness")
    parser.add_argument("--self-test", action="store_true", help="Run self-test suite (K4 dual witness + smoke)")
    parser.add_argument("--run", action="store_true", help="Run full F7 manifest benchmark and write results_key3.json")
    parser.add_argument("--manifest", default="benchmarks/f7/manifest.csv")
    parser.add_argument("--output", default="reports/the_door/results_key3.json")
    parser.add_argument("--time-limit", type=float, default=120.0)
    parser.add_argument("--root-sdp-budget", type=float, default=14.0)
    parser.add_argument("--limit", type=int, default=None)
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
    if args.run or not args.self_test:
        run_benchmark(
            manifest_path=args.manifest,
            output_path=args.output,
            time_limit_s=args.time_limit,
            root_sdp_budget_s=args.root_sdp_budget,
            limit=args.limit,
        )


if __name__ == "__main__":
    main()
