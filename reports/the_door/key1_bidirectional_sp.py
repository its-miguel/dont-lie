#!/opt/homebrew/bin/python3.11
"""Key 1: Bidirectional Z <-> F2 Coupling & Shallow Stabbing Planes for F7.

Pure Python 3.11 stdlib ONLY (plus read-only imports from `layer28_mirror.py`).
NO external LP/SAT/SDP libraries or subprocess calls.

Architecture:
  1. `SparseMarkowitzLU`: singleton-first sparse LU factorization + Eta-file updates
     (`FTRAN`, `BTRAN`, refactorization) plus exact `fractions.Fraction` solver.
  2. `SparseBoundedDualSimplex`: upper-bounded dual simplex (`0 <= z_j <= 1`, slacks >= 0),
     warm-starting on cut/branch additions, lazy `ann` + clique separation, and exact
     `Fraction` Farkas witness extraction (`certify_infeasible`, `certify_linear_bound`).
  3. `DualPhiCutFinder`: LP-basis Gomory/MIR hyperplane extraction + O(m) coordinate-descent
     Dual-phi minimizer for high-tension integer splits `a^T x <= b` vs `a^T x >= b + 1`.
  4. `BidirectionalNodePropagator`: fixed-point loop coupling `AlgebraicStateMirror`
     (F2 RREF + annihilators + Deg3 + bounded FLE with `enforce_root_const_only_subproof=False`)
     with `SparseBoundedDualSimplex` via `F2 -> Z` (`const`, `x_u^x_v=0`, `x_u^x_v=1`, `ann`,
     cliques) and certified `Z -> F2` lifts (1-var constants, narrow-slab parity lifts,
     2-var annihilators/equivalences).
  5. `SpSplitter`: shallow Stabbing Planes search (`1-var`, `2-var ann/diff`, `6-cycle`,
     `Dual-phi / MIR`) with bilateral lookahead and early branch closure.
  6. `verify_key1_certificate`: standalone recursive exact verifier checking every
     `SP_BRANCH`, `F2*ToZ`, `ZImplied*ToF2`, `F2_FLE_UNSAT`, and `Z_FARKAS_UNSAT` node
     in exact `int` / `fractions.Fraction` arithmetic.
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import random
import resource
import sys
import time
import traceback
import tracemalloc
from typing import Any, Sequence

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from layer28_mirror import (  # noqa: E402
    AlgebraicStateMirror,
    Monotone1in3Instance,
    RustIncidence,
    load_f7_manifest,
    load_opb_instance,
    peel_gadgets_and_inject_f2,
)

# ---------------------------------------------------------------------------
# Helpers & Constants
# ---------------------------------------------------------------------------

EPS_PRIMAL = 1e-7
EPS_DUAL = 1e-8
EPS_PIV = 1e-9
EPS_ZERO = 1e-12
EPS_CUT = 1e-5
REFACTOR_FREQ = 35
MAX_INT_COEFF_BITS = 30
DEFAULT_TIMEOUT_SEC = 50.0


def _is_strict_int(x: Any) -> bool:
    return type(x) is int


def _frac_to_triple(idx: int, val: Fraction) -> list[int]:
    return [idx, int(val.numerator), int(val.denominator)]


def _triple_to_frac(item: Sequence[int]) -> tuple[int, Fraction]:
    return int(item[0]), Fraction(int(item[1]), int(item[2]))


def _compute_farkas_delta_exact(
    n: int,
    eq_rows: Sequence[tuple[list[tuple[int, int]], int]],
    ineq_rows: Sequence[tuple[list[tuple[int, int]], int]],
    u_triples: Sequence[Sequence[int]],
    y_triples: Sequence[Sequence[int]],
) -> tuple[bool, Fraction, str]:
    """Compute exact Fraction Delta(u, y) for infeasibility check: Delta < 0 with y >= 0."""
    if not isinstance(u_triples, (list, tuple)) or not isinstance(y_triples, (list, tuple)):
        return False, Fraction(0), "malformed farkas triples"

    s: list[Fraction] = [Fraction(0)] * n
    rhs_acc = Fraction(0)

    seen_eq: set[int] = set()
    for item in u_triples:
        if not isinstance(item, (list, tuple)) or len(item) != 3:
            return False, Fraction(0), "malformed u triple"
        eid, num, den = item[0], item[1], item[2]
        if not _is_strict_int(eid) or not _is_strict_int(num) or not _is_strict_int(den):
            return False, Fraction(0), "non-integer u triple"
        if den <= 0 or eid < 0 or eid >= len(eq_rows):
            return False, Fraction(0), f"invalid eq_id {eid}"
        if eid in seen_eq:
            return False, Fraction(0), f"duplicate eq_id {eid}"
        seen_eq.add(eid)
        mult = Fraction(num, den)
        if mult == 0:
            continue
        lhs, rhs = eq_rows[eid]
        rhs_acc += mult * rhs
        for v, c in lhs:
            s[v] += mult * c

    seen_ineq: set[int] = set()
    for item in y_triples:
        if not isinstance(item, (list, tuple)) or len(item) != 3:
            return False, Fraction(0), "malformed y triple"
        iid, num, den = item[0], item[1], item[2]
        if not _is_strict_int(iid) or not _is_strict_int(num) or not _is_strict_int(den):
            return False, Fraction(0), "non-integer y triple"
        if den <= 0 or iid < 0 or iid >= len(ineq_rows):
            return False, Fraction(0), f"invalid ineq_id {iid}"
        if iid in seen_ineq:
            return False, Fraction(0), f"duplicate ineq_id {iid}"
        seen_ineq.add(iid)
        mult = Fraction(num, den)
        if mult < 0:
            return False, Fraction(0), f"negative inequality multiplier {mult} on ineq {iid}"
        if mult == 0:
            continue
        lhs, rhs = ineq_rows[iid]
        rhs_acc += mult * rhs
        for v, c in lhs:
            s[v] += mult * c

    neg_box = Fraction(0)
    for si in s:
        if si < 0:
            neg_box -= si
    delta = rhs_acc + neg_box
    return True, delta, ""


def _compute_farkas_bound_exact(
    n: int,
    eq_rows: Sequence[tuple[list[tuple[int, int]], int]],
    ineq_rows: Sequence[tuple[list[tuple[int, int]], int]],
    a_terms: Sequence[tuple[int, int]],
    u_triples: Sequence[Sequence[int]],
    y_triples: Sequence[Sequence[int]],
) -> tuple[bool, Fraction, str]:
    """Certify upper bound on a^T x over x in [0,1]^n: returns exact upper bound."""
    if not isinstance(u_triples, (list, tuple)) or not isinstance(y_triples, (list, tuple)):
        return False, Fraction(0), "malformed farkas triples"

    delta_vec: list[Fraction] = [Fraction(0)] * n
    for v, coeff in a_terms:
        if v < 0 or v >= n:
            return False, Fraction(0), f"var {v} out of range"
        delta_vec[v] -= coeff

    rhs_acc = Fraction(0)
    seen_eq: set[int] = set()
    for item in u_triples:
        if not isinstance(item, (list, tuple)) or len(item) != 3:
            return False, Fraction(0), "malformed u triple"
        eid, num, den = item[0], item[1], item[2]
        if not _is_strict_int(eid) or not _is_strict_int(num) or not _is_strict_int(den):
            return False, Fraction(0), "non-integer u triple"
        if den <= 0 or eid < 0 or eid >= len(eq_rows) or eid in seen_eq:
            return False, Fraction(0), f"invalid/dup eq_id {eid}"
        seen_eq.add(eid)
        mult = Fraction(num, den)
        if mult == 0:
            continue
        lhs, rhs = eq_rows[eid]
        rhs_acc += mult * rhs
        for v, c in lhs:
            delta_vec[v] += mult * c

    seen_ineq: set[int] = set()
    for item in y_triples:
        if not isinstance(item, (list, tuple)) or len(item) != 3:
            return False, Fraction(0), "malformed y triple"
        iid, num, den = item[0], item[1], item[2]
        if not _is_strict_int(iid) or not _is_strict_int(num) or not _is_strict_int(den):
            return False, Fraction(0), "non-integer y triple"
        if den <= 0 or iid < 0 or iid >= len(ineq_rows) or iid in seen_ineq:
            return False, Fraction(0), f"invalid/dup ineq_id {iid}"
        seen_ineq.add(iid)
        mult = Fraction(num, den)
        if mult < 0:
            return False, Fraction(0), f"negative y {mult} on ineq {iid}"
        if mult == 0:
            continue
        lhs, rhs = ineq_rows[iid]
        rhs_acc += mult * rhs
        for v, c in lhs:
            delta_vec[v] += mult * c

    neg_box = Fraction(0)
    for di in delta_vec:
        if di < 0:
            neg_box -= di
    return True, rhs_acc + neg_box, ""


# ---------------------------------------------------------------------------
# 1. Sparse Markowitz LU + Eta-File + Exact Fraction Basis Solver
# ---------------------------------------------------------------------------


class SparseMarkowitzLU:
    """Singleton-first sparse Markowitz LU factorization with Eta-file updates."""

    def __init__(self, m: int) -> None:
        self.m = m
        self.l_ops: list[tuple[int, int, float]] = []
        self.u_rows: list[dict[int, float]] = [{} for _ in range(m)]
        self.piv_order: list[tuple[int, int]] = []
        self.etas: list[tuple[int, float, list[tuple[int, float]]]] = []
        self.singular = False

    def factorize(self, basis_cols: Sequence[dict[int, float]]) -> bool:
        """Factorize an m x m matrix given by column dicts `basis_cols[c][r] = val`."""
        m = self.m
        self.l_ops.clear()
        self.piv_order.clear()
        self.etas.clear()
        self.singular = False

        if m == 0:
            self.u_rows = []
            return True

        rows: list[dict[int, float]] = [{} for _ in range(m)]
        col_rows: list[set[int]] = [set() for _ in range(m)]
        for c in range(m):
            for r, v in basis_cols[c].items():
                if abs(v) > EPS_ZERO:
                    rows[r][c] = float(v)
                    col_rows[c].add(r)

        active_rows = set(range(m))
        active_cols = set(range(m))
        row_singletons: deque[int] = deque()
        col_singletons: deque[int] = deque()

        for r in range(m):
            if len(rows[r]) == 1:
                row_singletons.append(r)
        for c in range(m):
            if len(col_rows[c]) == 1:
                col_singletons.append(c)

        for _step in range(m):
            pr = -1
            pc = -1

            # 1. Row singletons (zero fill-in)
            while row_singletons:
                r_cand = row_singletons.popleft()
                if r_cand in active_rows and len(rows[r_cand]) == 1:
                    c_cand = next(iter(rows[r_cand]))
                    if c_cand in active_cols and abs(rows[r_cand][c_cand]) > 1e-10:
                        pr, pc = r_cand, c_cand
                        break

            # 2. Column singletons (zero fill-in)
            if pr == -1:
                while col_singletons:
                    c_cand = col_singletons.popleft()
                    if c_cand in active_cols and len(col_rows[c_cand]) == 1:
                        r_cand = next(iter(col_rows[c_cand]))
                        if r_cand in active_rows and abs(rows[r_cand][c_cand]) > 1e-10:
                            pr, pc = r_cand, c_cand
                            break

            # 3. Minimum Markowitz degree search (bucketed up to len 32 to avoid dense fill-in)
            if pr == -1:
                best_score = 1 << 60
                best_abs = 0.0
                short_rows: list[int] = []
                by_len: dict[int, list[int]] = {}
                for r in active_rows:
                    rl = len(rows[r])
                    if rl == 0:
                        self.singular = True
                        return False
                    if rl <= 32:
                        lst = by_len.get(rl)
                        if lst is None:
                            by_len[rl] = [r]
                        elif len(lst) < 8:
                            lst.append(r)
                        if rl == 2 and len(by_len[2]) >= 8:
                            break
                for rl_k in sorted(by_len):
                    short_rows.extend(by_len[rl_k])
                    if len(short_rows) >= 16:
                        break
                if not short_rows:
                    short_rows = sorted(active_rows, key=lambda r: len(rows[r]))[:16]

                for r in short_rows:
                    rdict = rows[r]
                    row_max = 0.0
                    for val in rdict.values():
                        av = val if val >= 0.0 else -val
                        if av > row_max:
                            row_max = av
                    if row_max <= 1e-11:
                        self.singular = True
                        return False
                    rlen_m1 = len(rdict) - 1
                    thresh = 0.05 * row_max
                    for c, val in rdict.items():
                        aval = val if val >= 0.0 else -val
                        if aval < thresh or aval < 1e-10:
                            continue
                        score = rlen_m1 * (len(col_rows[c]) - 1)
                        if score < best_score or (score == best_score and aval > best_abs):
                            best_score = score
                            best_abs = aval
                            pr, pc = r, c
                            if score == 0:
                                break
                    if best_score == 0:
                        break
                # Fallback without threshold if needed
                if pr == -1:
                    for r in sorted(active_rows, key=lambda idx: len(rows[idx])):
                        rdict = rows[r]
                        for c, val in rdict.items():
                            aval = val if val >= 0.0 else -val
                            if aval > 1e-11:
                                score = (len(rdict) - 1) * (len(col_rows[c]) - 1)
                                if score < best_score or (score == best_score and aval > best_abs):
                                    best_score = score
                                    best_abs = aval
                                    pr, pc = r, c
                        if pr != -1:
                            break

            if pr == -1 or pc == -1:
                self.singular = True
                return False

            piv_val = rows[pr][pc]
            if abs(piv_val) <= 1e-12:
                self.singular = True
                return False

            self.piv_order.append((pr, pc))
            active_rows.remove(pr)
            active_cols.remove(pc)

            # Remove pr from column sets of other columns in pr
            piv_row = rows[pr]
            for c in piv_row:
                if c != pc:
                    col_rows[c].discard(pr)
                    if len(col_rows[c]) == 1 and c in active_cols:
                        col_singletons.append(c)

            # Eliminate pc from remaining active rows in col_rows[pc]
            elim_rows = list(col_rows[pc])
            col_rows[pc].clear()
            for r in elim_rows:
                if r == pr or r not in active_rows:
                    continue
                rdict = rows[r]
                entry = rdict.pop(pc, 0.0)
                if abs(entry) <= EPS_ZERO:
                    continue
                mult = entry / piv_val
                self.l_ops.append((pr, r, mult))
                for c, pv in piv_row.items():
                    if c == pc:
                        continue
                    nv = rdict.get(c, 0.0) - mult * pv
                    if abs(nv) <= EPS_ZERO:
                        if c in rdict:
                            del rdict[c]
                            col_rows[c].discard(r)
                            if len(col_rows[c]) == 1 and c in active_cols:
                                col_singletons.append(c)
                    else:
                        if c not in rdict:
                            col_rows[c].add(r)
                        rdict[c] = nv
                if len(rdict) == 1:
                    row_singletons.append(r)

        self.u_rows = rows
        return True

    def ftran(self, rhs_sparse: dict[int, float] | Sequence[float]) -> list[float]:
        """Solve B x = rhs."""
        m = self.m
        x = [0.0] * m
        if isinstance(rhs_sparse, dict):
            for r, v in rhs_sparse.items():
                x[r] = v
        else:
            for r in range(m):
                x[r] = float(rhs_sparse[r])

        if m == 0:
            return x

        for pr, r, mult in self.l_ops:
            xp = x[pr]
            if xp != 0.0:
                x[r] -= mult * xp

        u_rows = self.u_rows
        sol = [0.0] * m
        for pr, pc in reversed(self.piv_order):
            s = x[pr]
            for c, val in u_rows[pr].items():
                if c != pc:
                    s -= val * sol[c]
            sol[pc] = s / u_rows[pr][pc]

        for r_piv, piv_inv, off_diag in self.etas:
            val = sol[r_piv]
            if val != 0.0:
                sol[r_piv] = val * piv_inv
                for i, coef in off_diag:
                    sol[i] += val * coef
        return sol

    def btran(self, rhs_sparse: dict[int, float] | Sequence[float]) -> list[float]:
        """Solve B^T u = rhs."""
        m = self.m
        w = [0.0] * m
        if isinstance(rhs_sparse, dict):
            for c, v in rhs_sparse.items():
                w[c] = v
        else:
            for c in range(m):
                w[c] = float(rhs_sparse[c])

        if m == 0:
            return w

        for r_piv, piv_inv, off_diag in reversed(self.etas):
            acc = w[r_piv] * piv_inv
            for i, coef in off_diag:
                wi = w[i]
                if wi != 0.0:
                    acc += wi * coef
            w[r_piv] = acc

        u_rows = self.u_rows
        z = [0.0] * m
        for pr, pc in self.piv_order:
            wc = w[pc]
            if wc != 0.0:
                zp = wc / u_rows[pr][pc]
                z[pr] = zp
                for c, val in u_rows[pr].items():
                    if c != pc:
                        w[c] -= val * zp

        for pr, r, mult in reversed(self.l_ops):
            zr = z[r]
            if zr != 0.0:
                z[pr] -= mult * zr
        return z

    def append_eta(self, r_piv: int, v_col: Sequence[float]) -> bool:
        """Update factorization with column r_piv replaced by B * v_col."""
        piv = v_col[r_piv]
        if abs(piv) < 1e-8:
            return False
        piv_inv = 1.0 / piv
        off_diag: list[tuple[int, float]] = []
        for i, vi in enumerate(v_col):
            if i != r_piv and abs(vi) > EPS_ZERO:
                off_diag.append((i, -vi * piv_inv))
        self.etas.append((r_piv, piv_inv, off_diag))
        return True


def solve_exact_fraction_transpose(
    m: int,
    basis_cols: Sequence[dict[int, Fraction]],
    rhs: Sequence[Fraction],
) -> list[Fraction] | None:
    """Exact Fraction sparse Markowitz LU solve for B^T u = rhs."""
    if m == 0:
        return []
    rows: list[dict[int, Fraction]] = [{} for _ in range(m)]
    col_rows: list[set[int]] = [set() for _ in range(m)]
    for c in range(m):
        for r, v in basis_cols[c].items():
            if v != 0:
                rows[r][c] = v
                col_rows[c].add(r)

    active_rows = set(range(m))
    active_cols = set(range(m))
    piv_order: list[tuple[int, int]] = []
    l_ops: list[tuple[int, int, Fraction]] = []

    row_singletons: deque[int] = deque(r for r in range(m) if len(rows[r]) == 1)
    col_singletons: deque[int] = deque(c for c in range(m) if len(col_rows[c]) == 1)

    for _ in range(m):
        pr = -1
        pc = -1
        while row_singletons:
            rc = row_singletons.popleft()
            if rc in active_rows and len(rows[rc]) == 1:
                cc = next(iter(rows[rc]))
                if cc in active_cols and rows[rc][cc] != 0:
                    pr, pc = rc, cc
                    break
        if pr == -1:
            while col_singletons:
                cc = col_singletons.popleft()
                if cc in active_cols and len(col_rows[cc]) == 1:
                    rc = next(iter(col_rows[cc]))
                    if rc in active_rows and rows[rc][cc] != 0:
                        pr, pc = rc, cc
                        break
        if pr == -1:
            best_score = 1 << 60
            for r in sorted(active_rows, key=lambda idx: len(rows[idx])):
                rdict = rows[r]
                if not rdict:
                    return None
                rlen_m1 = len(rdict) - 1
                for c, val in rdict.items():
                    if val == 0:
                        continue
                    score = rlen_m1 * (len(col_rows[c]) - 1)
                    if score < best_score:
                        best_score = score
                        pr, pc = r, c
                        if score == 0:
                            break
                if best_score == 0:
                    break
        if pr == -1 or pc == -1:
            return None

        piv_val = rows[pr][pc]
        piv_order.append((pr, pc))
        active_rows.remove(pr)
        active_cols.remove(pc)

        piv_row = rows[pr]
        for c in piv_row:
            if c != pc:
                col_rows[c].discard(pr)
                if len(col_rows[c]) == 1 and c in active_cols:
                    col_singletons.append(c)

        elim_rows = list(col_rows[pc])
        col_rows[pc].clear()
        for r in elim_rows:
            if r == pr or r not in active_rows:
                continue
            rdict = rows[r]
            entry = rdict.pop(pc, Fraction(0))
            if entry == 0:
                continue
            mult = entry / piv_val
            l_ops.append((pr, r, mult))
            for c, pv in piv_row.items():
                if c == pc:
                    continue
                nv = rdict.get(c, Fraction(0)) - mult * pv
                if nv == 0:
                    if c in rdict:
                        del rdict[c]
                        col_rows[c].discard(r)
                        if len(col_rows[c]) == 1 and c in active_cols:
                            col_singletons.append(c)
                else:
                    if c not in rdict:
                        col_rows[c].add(r)
                    rdict[c] = nv
            if len(rdict) == 1:
                row_singletons.append(r)

    w = list(rhs)
    z = [Fraction(0)] * m
    for pr, pc in piv_order:
        wc = w[pc]
        if wc != 0:
            zp = wc / rows[pr][pc]
            z[pr] = zp
            for c, val in rows[pr].items():
                if c != pc:
                    w[c] -= val * zp
    for pr, r, mult in reversed(l_ops):
        zr = z[r]
        if zr != 0:
            z[pr] -= mult * zr
    return z


# ---------------------------------------------------------------------------
# 2. Sparse Bounded Dual Simplex + Exact Substitution & Farkas Extraction
# ---------------------------------------------------------------------------


@dataclass
class _SubstPlan:
    n_orig: int
    n_red: int
    orig_to_red: list[int]  # -1 if fixed/eliminated, else 0..n_red-1
    red_to_orig: list[int]
    rep_var: list[int]
    rep_sign: list[int]  # +1, -1, or 0 if constant
    rep_shift: list[int]
    tree_edges: list[tuple[int, int, int]]  # (parent, child, eq_id)
    fixed_roots: list[tuple[int, int]]  # (root_var, const_eq_id)
    kept_eq_ids: list[int]
    red_eq_rows: list[tuple[dict[int, int], int]]
    trivial_unsat_farkas: tuple[dict[int, Fraction], dict[int, Fraction]] | None


class SparseBoundedDualSimplex:
    """Sparse upper-bounded dual simplex over substituted F2 equivalences + lazy cuts.

    Canonical node system over x in [0, 1]^n:
      eq_rows[eid]   = (sparse_terms, rhs)   meaning sum c_i x_i = rhs
      ineq_rows[iid] = (sparse_terms, rhs)   meaning sum c_i x_i <= rhs
    """

    def __init__(
        self,
        n_orig: int,
        eq_rows: list[tuple[list[tuple[int, int]], int]],
        ineq_rows: list[tuple[list[tuple[int, int]], int]],
    ) -> None:
        self.n_orig = n_orig
        self.eq_rows = eq_rows
        self.ineq_rows = ineq_rows

        self.plan = self._build_substitution_plan()
        self.n_red = self.plan.n_red
        self.trivial_unsat = self.plan.trivial_unsat_farkas is not None

        # Active reduced inequality rows added to LP: (red_dict, rhs, orig_ineq_id_or_None, extra_clique_pairs)
        # Note: all certificate ineqs have orig_ineq_id >= 0.
        # For lazy ann/clique cuts: ann edges already exist in ineq_rows!
        self.active_ineqs: list[tuple[dict[int, int], int, int]] = []
        self.active_ineq_set: set[int] = set()

        # Always activate non-ann inequality rows (e.g. SP_BRANCH cuts) upfront
        # Lazy separation handles F2AnnToZ rows (`is_ann_ineq`), or any large batch.
        self.lazy_ineq_pool: list[tuple[int, dict[int, int], int]] = []

        # Simplex state (built lazily when needed)
        self._built = False
        self.m_eq = 0
        self.m_total = 0
        self.n_vars_full = 0  # n_red + r_ineq
        self.col_dicts: list[dict[int, float]] = []
        self.col_dicts_exact: list[dict[int, Fraction]] = []
        self.rhs_vec: list[float] = []
        self.rhs_vec_exact: list[Fraction] = []
        self.kept_eq_active_ids: list[int] = []
        self._chosen_red_eqs: list[tuple[dict[int, int], int]] = []
        self.base_eq_basis_cols: list[int] = []
        self.basis: list[int] = []
        self.is_basic: list[bool] = []
        self.nb_state: list[int] = []  # 0 = AT_LOWER (0), 1 = AT_UPPER (1)
        self.lu: SparseMarkowitzLU | None = None
        self.x_B: list[float] = []
        self.pi: list[float] = []
        self.red_cost: list[float] = []
        self.c_full: list[float] = []

        # Last primal solution in original coordinates
        self.last_x_orig: list[float] | None = None
        self.last_lp_feasible = True

    def _build_substitution_plan(self) -> _SubstPlan:
        n = self.n_orig
        const_eq: dict[int, tuple[int, int]] = {}
        equiv_edges: list[tuple[int, int, int, int, int]] = []

        # Identify single-var constants and 2-var +-1 equalities from eq_rows
        for eid, (lhs, rhs) in enumerate(self.eq_rows):
            if len(lhs) == 1:
                v, c = lhs[0]
                if c == 1 and rhs in (0, 1):
                    if v in const_eq:
                        prev_val, prev_eid = const_eq[v]
                        if prev_val != rhs:
                            u_f = {prev_eid: Fraction(1), eid: Fraction(-1)}
                            if prev_val > rhs:
                                u_f = {prev_eid: Fraction(-1), eid: Fraction(1)}
                            return _SubstPlan(
                                n, 0, [-1] * n, [], list(range(n)), [0] * n, [0] * n,
                                [], [], [], [], (u_f, {}),
                            )
                    else:
                        const_eq[v] = (rhs, eid)
            elif len(lhs) == 2:
                (u, cu), (v, cv) = lhs[0], lhs[1]
                if (cu, cv) == (1, -1) and rhs == 0:
                    equiv_edges.append((u, v, 1, 0, eid))
                elif (cu, cv) == (-1, 1) and rhs == 0:
                    equiv_edges.append((v, u, 1, 0, eid))
                elif (cu, cv) == (1, 1) and rhs == 1:
                    equiv_edges.append((u, v, -1, 1, eid))

        # Build acyclic spanning forest via union-find
        parent_uf = list(range(n))

        def find_uf(x: int) -> int:
            while parent_uf[x] != x:
                parent_uf[x] = parent_uf[parent_uf[x]]
                x = parent_uf[x]
            return x

        adj: list[list[tuple[int, int]]] = [[] for _ in range(n)]
        used_equiv_eids: set[int] = set()
        for u, v, _s, _t, eid in equiv_edges:
            ru, rv = find_uf(u), find_uf(v)
            if ru != rv:
                parent_uf[ru] = rv
                adj[u].append((v, eid))
                adj[v].append((u, eid))
                used_equiv_eids.add(eid)

        # Group components and orient BFS from fixed vertex (if any) or min vertex
        comps: dict[int, list[int]] = {}
        for i in range(n):
            r = find_uf(i)
            comps.setdefault(r, []).append(i)

        rep_var = list(range(n))
        rep_sign = [1] * n
        rep_shift = [0] * n
        tree_edges: list[tuple[int, int, int]] = []
        fixed_roots: list[tuple[int, int]] = []
        used_const_eids: set[int] = set()
        kept_reps: list[int] = []

        for _comp_id, nodes in comps.items():
            fixed_in_comp = [v for v in nodes if v in const_eq]
            root = fixed_in_comp[0] if fixed_in_comp else min(nodes)
            if root in const_eq:
                val, ceid = const_eq[root]
                rep_var[root] = root
                rep_sign[root] = 0
                rep_shift[root] = val
                fixed_roots.append((root, ceid))
                used_const_eids.add(ceid)
            else:
                rep_var[root] = root
                rep_sign[root] = 1
                rep_shift[root] = 0
                kept_reps.append(root)

            visited = {root}
            q = deque([root])
            while q:
                p = q.popleft()
                for ch, eid in adj[p]:
                    if ch in visited:
                        continue
                    visited.add(ch)
                    q.append(ch)
                    tree_edges.append((p, ch, eid))
                    lhs, rhs = self.eq_rows[eid]
                    d_eq = dict(lhs)
                    ap = d_eq[p]
                    ac = d_eq[ch]
                    # ap * x_p + ac * x_ch = rhs => x_ch = (rhs - ap * x_p) / ac
                    mult = -ap * ac  # since ac in {+1, -1}
                    const_term = rhs * ac
                    rep_var[ch] = rep_var[p]
                    rep_sign[ch] = mult * rep_sign[p]
                    rep_shift[ch] = mult * rep_shift[p] + const_term

        # Check if any additional constant equations conflict with deduced shifts
        for v, (val, ceid) in const_eq.items():
            if ceid in used_const_eids:
                continue
            if rep_sign[v] == 0 and rep_shift[v] != val:
                # Constant conflict along substitution tree! Construct exact Farkas
                return self._pullback_trivial_unsat(
                    rep_var, rep_sign, rep_shift, tree_edges, fixed_roots,
                    eq_seed={ceid: Fraction(1) if val < rep_shift[v] else Fraction(-1)},
                    ineq_seed={},
                )

        kept_reps.sort()
        orig_to_red = [-1] * n
        for ridx, v in enumerate(kept_reps):
            orig_to_red[v] = ridx
        # Map every non-constant variable to its representative's reduced index
        for i in range(n):
            if rep_sign[i] != 0:
                orig_to_red[i] = orig_to_red[rep_var[i]]

        kept_eq_ids: list[int] = []
        red_eq_rows: list[tuple[dict[int, int], int]] = []
        for eid, (lhs, rhs) in enumerate(self.eq_rows):
            if eid in used_equiv_eids or eid in used_const_eids:
                continue
            rdict: dict[int, int] = {}
            rrhs = rhs
            for v, c in lhs:
                s = rep_sign[v]
                t = rep_shift[v]
                rrhs -= c * t
                if s != 0:
                    ri = orig_to_red[v]
                    nv = rdict.get(ri, 0) + c * s
                    if nv == 0:
                        rdict.pop(ri, None)
                    else:
                        rdict[ri] = nv
            if not rdict:
                if rrhs != 0:
                    sign_u = Fraction(1) if rrhs < 0 else Fraction(-1)
                    return self._pullback_trivial_unsat(
                        rep_var, rep_sign, rep_shift, tree_edges, fixed_roots,
                        eq_seed={eid: sign_u},
                        ineq_seed={},
                    )
                continue
            kept_eq_ids.append(eid)
            red_eq_rows.append((rdict, rrhs))

        return _SubstPlan(
            n_orig=n,
            n_red=len(kept_reps),
            orig_to_red=orig_to_red,
            red_to_orig=kept_reps,
            rep_var=rep_var,
            rep_sign=rep_sign,
            rep_shift=rep_shift,
            tree_edges=tree_edges,
            fixed_roots=fixed_roots,
            kept_eq_ids=kept_eq_ids,
            red_eq_rows=red_eq_rows,
            trivial_unsat_farkas=None,
        )

    def _pullback_trivial_unsat(
        self,
        rep_var: list[int],
        rep_sign: list[int],
        rep_shift: list[int],
        tree_edges: list[tuple[int, int, int]],
        fixed_roots: list[tuple[int, int]],
        eq_seed: dict[int, Fraction],
        ineq_seed: dict[int, Fraction],
    ) -> _SubstPlan:
        n = self.n_orig
        u_map, y_map = self._pullback_duals_raw(
            n, tree_edges, fixed_roots, eq_seed, ineq_seed, grad_offset=None
        )
        return _SubstPlan(
            n, 0, [-1] * n, [], rep_var, rep_sign, rep_shift,
            tree_edges, fixed_roots, [], [], (u_map, y_map),
        )

    def _pullback_duals_raw(
        self,
        n: int,
        tree_edges: Sequence[tuple[int, int, int]],
        fixed_roots: Sequence[tuple[int, int]],
        eq_seed: dict[int, Fraction],
        ineq_seed: dict[int, Fraction],
        grad_offset: dict[int, Fraction] | None,
    ) -> tuple[dict[int, Fraction], dict[int, Fraction]]:
        u_out: dict[int, Fraction] = dict(eq_seed)
        y_out: dict[int, Fraction] = dict(ineq_seed)
        s: list[Fraction] = [Fraction(0)] * n
        if grad_offset:
            for v, val in grad_offset.items():
                s[v] += val
        for eid, mult in u_out.items():
            if mult != 0:
                lhs, _ = self.eq_rows[eid]
                for v, c in lhs:
                    s[v] += mult * c
        for iid, mult in y_out.items():
            if mult != 0:
                lhs, _ = self.ineq_rows[iid]
                for v, c in lhs:
                    s[v] += mult * c

        for p, ch, eid in reversed(tree_edges):
            sc = s[ch]
            if sc != 0:
                lhs, _ = self.eq_rows[eid]
                d_eq = dict(lhs)
                ac = d_eq[ch]
                ap = d_eq[p]
                delta = -sc / ac
                prev = u_out.get(eid, Fraction(0)) + delta
                if prev == 0:
                    u_out.pop(eid, None)
                else:
                    u_out[eid] = prev
                s[ch] = Fraction(0)
                s[p] += delta * ap

        for root, ceid in fixed_roots:
            sr = s[root]
            if sr != 0:
                prev = u_out.get(ceid, Fraction(0)) - sr
                if prev == 0:
                    u_out.pop(ceid, None)
                else:
                    u_out[ceid] = prev
                s[root] = Fraction(0)

        return u_out, y_out

    def _reduce_linear_expr(self, lhs: Sequence[tuple[int, int]], rhs: int) -> tuple[dict[int, int], int]:
        rdict: dict[int, int] = {}
        rrhs = rhs
        rep_sign = self.plan.rep_sign
        rep_shift = self.plan.rep_shift
        orig_to_red = self.plan.orig_to_red
        for v, c in lhs:
            s = rep_sign[v]
            t = rep_shift[v]
            rrhs -= c * t
            if s != 0:
                ri = orig_to_red[v]
                nv = rdict.get(ri, 0) + c * s
                if nv == 0:
                    rdict.pop(ri, None)
                else:
                    rdict[ri] = nv
        return rdict, rrhs

    def add_ineq_from_orig(self, ineq_id: int, eager: bool = False) -> tuple[dict[int, Fraction], dict[int, Fraction]] | None:
        """Register an original inequality `ineq_rows[ineq_id]` into reduced LP or lazy pool.

        Returns trivial Farkas certificate immediately if reduced row is `0 <= negative`.
        """
        if ineq_id in self.active_ineq_set:
            return None
        lhs, rhs = self.ineq_rows[ineq_id]
        rdict, rrhs = self._reduce_linear_expr(lhs, rhs)
        if not rdict:
            if rrhs < 0:
                return self._pullback_duals_raw(
                    self.n_orig, self.plan.tree_edges, self.plan.fixed_roots,
                    {}, {ineq_id: Fraction(1)}, None,
                )
            return None

        # Check if 1-var inequality `c * z_ri <= rrhs` is already trivially infeasible or tight
        if len(rdict) == 1:
            ri, c = next(iter(rdict.items()))
            # Wait: let LP handle 1-var inequalities cleanly, unless both signs contradict?
            # Actually adding 1-var ineqs eagerly is tiny and makes LP stronger immediately.
            eager = True

        if eager:
            self._activate_reduced_ineq(rdict, rrhs, ineq_id)
        else:
            self.lazy_ineq_pool.append((ineq_id, rdict, rrhs))
        return None

    def _activate_reduced_ineq(self, rdict: dict[int, int], rrhs: int, orig_ineq_id: int) -> None:
        if orig_ineq_id in self.active_ineq_set:
            return
        self.active_ineq_set.add(orig_ineq_id)
        self.active_ineqs.append((rdict, rrhs, orig_ineq_id))
        if self._built:
            self._append_slack_row(rdict, rrhs)

    def _append_slack_row(self, rdict: dict[int, int], rrhs: int) -> None:
        """Warm-start append a single inequality row `rdict * z + s = rrhs` with slack basic."""
        r_idx = self.m_total
        s_var = self.n_vars_full
        self.m_total += 1
        self.n_vars_full += 1

        for ri, c in rdict.items():
            fc = float(c)
            self.col_dicts[ri][r_idx] = fc
            self.col_dicts_exact[ri][r_idx] = Fraction(c)

        # New slack column
        self.col_dicts.append({r_idx: 1.0})
        self.col_dicts_exact.append({r_idx: Fraction(1)})
        self.rhs_vec.append(float(rrhs))
        self.rhs_vec_exact.append(Fraction(rrhs))
        self.basis.append(s_var)
        self.is_basic.append(True)
        self.nb_state.append(0)
        self.c_full.append(0.0)
        self.red_cost.append(0.0)
        self.pi.append(0.0)

        # Compute slack basic value s = rrhs - sum_{j} rdict[j] * x_j
        # Note: force refactorization or compute x_B cleanly
        val = float(rrhs)
        if self.lu is not None and len(self.x_B) == r_idx:
            # Compute current primal x_red from x_B and nb_state
            x_cur = self._current_red_primal()
            for ri, c in rdict.items():
                val -= float(c) * x_cur[ri]
        self.x_B.append(val)
        # Need LU updated to size m_total: cheapest is refactorize on next solve or expand LU
        if self.lu is not None:
            # Extend LU directly since new row has unit diagonal on new slack and 0 above!
            # Wait: row r_idx has nonzeros in basic structural columns; easiest & safest is mark LU stale
            self.lu = None

    def _current_red_primal(self) -> list[float]:
        x = [0.0] * self.n_red
        for j in range(self.n_red):
            if not self.is_basic[j] and self.nb_state[j] == 1:
                x[j] = 1.0
        for r, bvar in enumerate(self.basis):
            if bvar < self.n_red:
                x[bvar] = self.x_B[r]
        return x

    def _build_initial_basis(self) -> tuple[bool, tuple[dict[int, Fraction], dict[int, Fraction]] | None]:
        """Select maximal linearly independent basis from red_eq_rows (peeling + Markowitz).

        Returns `(True, None)` on success, or `(False, exact_farkas)` if equalities are infeasible.
        """
        n_red = self.n_red
        raw_eqs = self.plan.red_eq_rows
        raw_eids = self.plan.kept_eq_ids
        m_raw = len(raw_eqs)

        if m_raw == 0:
            self.kept_eq_active_ids = []
            self._chosen_red_eqs = []
            self.m_eq = 0
            self._init_tableau_from_basis([])
            return True, None

        # Greedy peeling + sparse Gaussian elimination on active rows to select independent basis cols
        # and verify any dependent rows in exact Fraction!
        rows_work: list[dict[int, float]] = []
        rhs_work: list[float] = []
        col_rows: list[set[int]] = [set() for _ in range(n_red)]
        for r, (rdict, rrhs) in enumerate(raw_eqs):
            d = {c: float(v) for c, v in rdict.items()}
            rows_work.append(d)
            rhs_work.append(float(rrhs))
            for c in d:
                col_rows[c].add(r)

        active_rows = set(range(m_raw))
        active_cols = set(range(n_red))
        row_singletons = deque(r for r in range(m_raw) if len(rows_work[r]) == 1)
        col_singletons = deque(c for c in range(n_red) if len(col_rows[c]) == 1)

        chosen_rows: list[int] = []
        chosen_cols: list[int] = []
        dependent_rows: list[int] = []

        while active_rows:
            pr = -1
            pc = -1
            # Clean empty rows first
            empty = [r for r in active_rows if not rows_work[r]]
            for r in empty:
                active_rows.remove(r)
                dependent_rows.append(r)

            if not active_rows:
                break

            while row_singletons:
                rc = row_singletons.popleft()
                if rc in active_rows and len(rows_work[rc]) == 1:
                    cc = next(iter(rows_work[rc]))
                    if cc in active_cols and abs(rows_work[rc][cc]) > 1e-10:
                        pr, pc = rc, cc
                        break
            if pr == -1:
                while col_singletons:
                    cc = col_singletons.popleft()
                    if cc in active_cols and len(col_rows[cc]) == 1:
                        rc = next(iter(col_rows[cc]))
                        if rc in active_rows and abs(rows_work[rc][cc]) > 1e-10:
                            pr, pc = rc, cc
                            break
            if pr == -1:
                best_score = 1 << 60
                best_abs = 0.0
                for r in sorted(active_rows, key=lambda idx: len(rows_work[idx]))[:48]:
                    rdict = rows_work[r]
                    if not rdict:
                        continue
                    rlen_m1 = len(rdict) - 1
                    for c, val in rdict.items():
                        aval = abs(val)
                        if aval < 1e-10:
                            continue
                        score = rlen_m1 * (len(col_rows[c]) - 1)
                        if score < best_score or (score == best_score and aval > best_abs):
                            best_score = score
                            best_abs = aval
                            pr, pc = r, c
                            if score == 0:
                                break
                    if best_score == 0:
                        break

            if pr == -1 or pc == -1:
                # All remaining rows are numerically zero/dependent
                dependent_rows.extend(sorted(active_rows))
                active_rows.clear()
                break

            piv_val = rows_work[pr][pc]
            chosen_rows.append(pr)
            chosen_cols.append(pc)
            active_rows.remove(pr)
            active_cols.remove(pc)

            piv_row = rows_work[pr]
            for c in piv_row:
                if c != pc:
                    col_rows[c].discard(pr)
                    if len(col_rows[c]) == 1 and c in active_cols:
                        col_singletons.append(c)

            elim_rows = list(col_rows[pc])
            col_rows[pc].clear()
            for r in elim_rows:
                if r == pr or r not in active_rows:
                    continue
                rdict = rows_work[r]
                entry = rdict.pop(pc, 0.0)
                if abs(entry) <= EPS_ZERO:
                    continue
                mult = entry / piv_val
                rhs_work[r] -= mult * rhs_work[pr]
                for c, pv in piv_row.items():
                    if c == pc:
                        continue
                    nv = rdict.get(c, 0.0) - mult * pv
                    if abs(nv) <= EPS_ZERO:
                        if c in rdict:
                            del rdict[c]
                            col_rows[c].discard(r)
                            if len(col_rows[c]) == 1 and c in active_cols:
                                col_singletons.append(c)
                    else:
                        if c not in rdict:
                            col_rows[c].add(r)
                        rdict[c] = nv
                if len(rdict) == 1:
                    row_singletons.append(r)

        # If there are dependent rows, verify exact Fraction combination!
        if dependent_rows:
            k_eq = len(chosen_rows)
            # solve_exact_fraction_transpose solves B^T u = rhs, so passing cols of B_eq:
            b_eq_cols: list[dict[int, Fraction]] = [{} for _ in range(k_eq)]
            for b_c, col_var in enumerate(chosen_cols):
                for b_r, orig_r in enumerate(chosen_rows):
                    val = raw_eqs[orig_r][0].get(col_var, 0)
                    if val != 0:
                        b_eq_cols[b_c][b_r] = Fraction(val)

            for dep_r in dependent_rows:
                dep_dict, dep_rhs = raw_eqs[dep_r]
                # If dep_row is a linear combination of chosen_rows:
                # Solve B_eq^T u = dep_dict[chosen_cols]
                rhs_vec = [Fraction(dep_dict.get(col_var, 0)) for col_var in chosen_cols]
                u_sol = solve_exact_fraction_transpose(k_eq, b_eq_cols, rhs_vec)
                if u_sol is None:
                    # Fallback: independent! (Should not happen unless numerical near-singularity)
                    continue
                # Check if exact linear combination matches ALL columns and RHS
                comb_col: dict[int, Fraction] = {}
                comb_rhs = Fraction(0)
                for b_r, orig_r in enumerate(chosen_rows):
                    ui = u_sol[b_r]
                    if ui != 0:
                        rd, rr = raw_eqs[orig_r]
                        comb_rhs += ui * rr
                        for v, c in rd.items():
                            comb_col[v] = comb_col.get(v, Fraction(0)) + ui * c
                matches_all = True
                all_keys = set(comb_col.keys()) | set(dep_dict.keys())
                for v in all_keys:
                    if comb_col.get(v, Fraction(0)) != Fraction(dep_dict.get(v, 0)):
                        matches_all = False
                        break
                if matches_all:
                    if comb_rhs != Fraction(dep_rhs):
                        # Exact linear infeasibility! (-u_sol on chosen + 1 on dep_r, or negated)
                        diff = Fraction(dep_rhs) - comb_rhs
                        sign = Fraction(1) if diff < 0 else Fraction(-1)
                        eq_seed: dict[int, Fraction] = {raw_eids[dep_r]: sign}
                        for b_r, orig_r in enumerate(chosen_rows):
                            if u_sol[b_r] != 0:
                                eid = raw_eids[orig_r]
                                eq_seed[eid] = eq_seed.get(eid, Fraction(0)) - sign * u_sol[b_r]
                        farkas = self._pullback_duals_raw(
                            self.n_orig, self.plan.tree_edges, self.plan.fixed_roots,
                            eq_seed, {}, None,
                        )
                        return False, farkas
                else:
                    # Not actually redundant; keep it? If we keep it, we'd need another pivot,
                    # which happens only if numerical precision dropped a true pivot.
                    # Re-scan active column not in chosen_cols:
                    chosen_set = set(chosen_cols)
                    extra_col = -1
                    for v in all_keys:
                        if v not in chosen_set and comb_col.get(v, Fraction(0)) != Fraction(dep_dict.get(v, 0)):
                            extra_col = v
                            break
                    if extra_col != -1:
                        chosen_rows.append(dep_r)
                        chosen_cols.append(extra_col)
                        k_eq += 1
                        b_eq_cols = [{} for _ in range(k_eq)]
                        for bc, cv in enumerate(chosen_cols):
                            for br, orow in enumerate(chosen_rows):
                                val = raw_eqs[orow][0].get(cv, 0)
                                if val != 0:
                                    b_eq_cols[bc][br] = Fraction(val)

        # Store final active equality rows & basis
        self.kept_eq_active_ids = [raw_eids[r] for r in chosen_rows]
        self._chosen_red_eqs = [raw_eqs[r] for r in chosen_rows]
        self.m_eq = len(chosen_rows)
        self._init_tableau_from_basis(chosen_cols)
        return True, None

    def _init_tableau_from_basis(self, eq_basis_cols: list[int]) -> None:
        n_red = self.n_red
        m_eq = self.m_eq
        r_ineq = len(self.active_ineqs)
        self.m_total = m_eq + r_ineq
        self.n_vars_full = n_red + r_ineq
        self.base_eq_basis_cols = list(eq_basis_cols)

        self.col_dicts = [{} for _ in range(self.n_vars_full)]
        self.col_dicts_exact = [{} for _ in range(self.n_vars_full)]
        self.rhs_vec = [0.0] * self.m_total
        self.rhs_vec_exact = [Fraction(0)] * self.m_total

        for r, (rdict, rrhs) in enumerate(self._chosen_red_eqs):
            self.rhs_vec[r] = float(rrhs)
            self.rhs_vec_exact[r] = Fraction(rrhs)
            for ri, c in rdict.items():
                self.col_dicts[ri][r] = float(c)
                self.col_dicts_exact[ri][r] = Fraction(c)

        for k, (rdict, rrhs, _oid) in enumerate(self.active_ineqs):
            r = m_eq + k
            s_var = n_red + k
            self.rhs_vec[r] = float(rrhs)
            self.rhs_vec_exact[r] = Fraction(rrhs)
            for ri, c in rdict.items():
                self.col_dicts[ri][r] = float(c)
                self.col_dicts_exact[ri][r] = Fraction(c)
            self.col_dicts[s_var][r] = 1.0
            self.col_dicts_exact[s_var][r] = Fraction(1)

        self.basis = list(eq_basis_cols) + [n_red + k for k in range(r_ineq)]
        self.is_basic = [False] * self.n_vars_full
        for bvar in self.basis:
            self.is_basic[bvar] = True
        self.nb_state = [0] * self.n_vars_full
        self.c_full = [0.0] * self.n_vars_full
        self.pi = [0.0] * self.m_total
        self.red_cost = [0.0] * self.n_vars_full
        self.x_B = [0.0] * self.m_total
        self.lu = None
        self._built = True

    def _reset_to_all_slacks_basis(self) -> None:
        n_red = self.n_red
        r_ineq = len(self.active_ineqs)
        self.basis = list(self.base_eq_basis_cols) + [n_red + k for k in range(r_ineq)]
        self.is_basic = [False] * self.n_vars_full
        for bvar in self.basis:
            self.is_basic[bvar] = True
        self.nb_state = [0] * self.n_vars_full
        self.lu = None

    def _refactorize(self) -> bool:
        m = self.m_total
        lu = SparseMarkowitzLU(m)
        b_cols = [self.col_dicts[bvar] for bvar in self.basis]
        if not lu.factorize(b_cols):
            return False
        self.lu = lu
        self._recompute_x_B()
        return True

    def _recompute_x_B(self) -> None:
        assert self.lu is not None
        rhs = list(self.rhs_vec)
        for j in range(self.n_red):
            if not self.is_basic[j] and self.nb_state[j] == 1:
                for r, v in self.col_dicts[j].items():
                    rhs[r] -= v
        self.x_B = self.lu.ftran(rhs)

    def _recompute_dual(self, c_full: Sequence[float]) -> bool:
        """Compute pi = B^{-T} c_B and reduced costs d_j = c_j - pi^T A_{.j}.

        Returns True iff all nonbasic slacks satisfy d_j >= -EPS_DUAL (safe warm-start).
        """
        assert self.lu is not None
        c_B = [c_full[bvar] for bvar in self.basis]
        self.pi = self.lu.btran(c_B)
        pi = self.pi
        col_dicts = self.col_dicts
        is_basic = self.is_basic
        nb_state = self.nb_state
        n_red = self.n_red
        red_cost = self.red_cost

        for j in range(self.n_vars_full):
            if is_basic[j]:
                red_cost[j] = 0.0
                continue
            dot = 0.0
            for r, v in col_dicts[j].items():
                dot += pi[r] * v
            dj = c_full[j] - dot
            red_cost[j] = dj
            if j >= n_red:
                # Slack variable: upper bound is +inf, must stay AT_LOWER with dj >= -EPS_DUAL
                if nb_state[j] != 0 or dj < -1e-6:
                    return False
            else:
                if dj >= 0.0:
                    nb_state[j] = 0
                else:
                    nb_state[j] = 1
        return True

    def _solve_dual_simplex(
        self,
        c_orig: dict[int, int] | None,
        max_pivots: int = 2000,
    ) -> tuple[str, float, tuple[dict[int, Fraction], dict[int, Fraction]] | None]:
        """Solve min c_orig^T x over node's LP.

        Returns `(status, obj_orig, farkas_opt)` where:
          - `status == "OPTIMAL"`: `obj_orig` is min value in original x coords, `last_x_orig` updated.
          - `status == "INFEASIBLE"`: `farkas_opt` is exact `(u_map, y_map)` with `Delta < 0`.
          - `status == "LIMIT"`: hit pivot limit without concluding.
        """
        if self.trivial_unsat:
            assert self.plan.trivial_unsat_farkas is not None
            return "INFEASIBLE", 0.0, self.plan.trivial_unsat_farkas

        if not self._built:
            ok_b, farkas_b = self._build_initial_basis()
            if not ok_b:
                self.last_lp_feasible = False
                return "INFEASIBLE", 0.0, farkas_b

        # Convert c_orig into reduced objective c_red * z + const_obj
        n_red = self.n_red
        c_full = [0.0] * self.n_vars_full
        c_true = [0.0] * n_red
        const_obj = 0.0
        if c_orig:
            rep_sign = self.plan.rep_sign
            rep_shift = self.plan.rep_shift
            orig_to_red = self.plan.orig_to_red
            for v, coeff in c_orig.items():
                const_obj += coeff * rep_shift[v]
                s = rep_sign[v]
                if s != 0:
                    ri = orig_to_red[v]
                    c_true[ri] += coeff * s
                    c_full[ri] += coeff * s
            # Tiny deterministic dual perturbation to eliminate 0-step degeneracy
            for j in range(n_red):
                c_full[j] += 1e-7 * (((7 * j + 3) % 31) - 15)
        else:
            # Feasibility objective: positive perturbed weights eliminate dual degeneracy
            for j in range(n_red):
                c_full[j] = 1.0 + 1e-4 * ((7 * j + 3) % 31)
        self.c_full = c_full

        if self.m_total == 0:
            # No constraints beyond 0 <= z_j <= 1! Exact optimal in O(n_red)
            x_red = [0.0 if c_full[j] >= 0.0 else 1.0 for j in range(n_red)]
            for j in range(n_red):
                self.nb_state[j] = 0 if c_full[j] >= 0.0 else 1
            obj = const_obj + sum(c_true[j] * x_red[j] for j in range(n_red))
            self._store_x_orig(x_red)
            self.last_lp_feasible = True
            return "OPTIMAL", obj, None

        if self.lu is None:
            if not self._refactorize():
                self._reset_to_all_slacks_basis()
                if not self._refactorize():
                    return "LIMIT", 0.0, None

        if not self._recompute_dual(c_full):
            self._reset_to_all_slacks_basis()
            if not self._refactorize():
                return "LIMIT", 0.0, None
            self._recompute_dual(c_full)

        self._recompute_x_B()

        # Build fast row->cols incidence for sparse rho^T A_{.j} dot products
        row_nb_cols: list[list[tuple[int, float]]] = [[] for _ in range(self.m_total)]
        col_dicts = self.col_dicts
        for j in range(self.n_vars_full):
            for r, v in col_dicts[j].items():
                row_nb_cols[r].append((j, v))

        piv_count = 0
        degen_streak = 0
        refac_needed = False

        while piv_count < max_pivots:
            if refac_needed or (self.lu is not None and len(self.lu.etas) >= REFACTOR_FREQ):
                if not self._refactorize():
                    self._reset_to_all_slacks_basis()
                    if not self._refactorize():
                        return "LIMIT", 0.0, None
                    self._recompute_dual(c_full)
                    self._recompute_x_B()
                refac_needed = False

            # Pick leaving row
            use_bland = degen_streak >= 16
            leave_r = -1
            leave_dir = 0
            best_viol = EPS_PRIMAL
            x_B = self.x_B
            basis = self.basis
            for r in range(self.m_total):
                bvar = basis[r]
                val = x_B[r]
                if val < -EPS_PRIMAL:
                    viol = -val
                    if use_bland:
                        leave_r, leave_dir, best_viol = r, 1, viol
                        break
                    if viol > best_viol:
                        best_viol = viol
                        leave_r, leave_dir = r, 1
                elif bvar < n_red and val > 1.0 + EPS_PRIMAL:
                    viol = val - 1.0
                    if use_bland:
                        leave_r, leave_dir, best_viol = r, -1, viol
                        break
                    if viol > best_viol:
                        best_viol = viol
                        leave_r, leave_dir = r, -1

            if leave_r == -1:
                # Primal feasible + Dual feasible => OPTIMAL!
                x_red = self._current_red_primal()
                obj = const_obj + sum(c_true[j] * x_red[j] for j in range(n_red))
                self._store_x_orig(x_red)
                self.last_lp_feasible = True
                return "OPTIMAL", obj, None

            assert self.lu is not None
            rho = self.lu.btran({leave_r: 1.0})

            # Sparse accumulation of alpha_j = rho^T A_{.j} over nonzero rho[r]
            is_basic = self.is_basic
            nb_state = self.nb_state
            red_cost = self.red_cost
            alphas: dict[int, float] = {}
            for r in range(self.m_total):
                rr = rho[r]
                if rr > 1e-13 or rr < -1e-13:
                    for j, v in row_nb_cols[r]:
                        if not is_basic[j]:
                            alphas[j] = alphas.get(j, 0.0) + rr * v

            # Collect eligible nonbasic columns for ratio test (+ BFRT)
            cands: list[tuple[float, float, int, float]] = []
            for j, dot in alphas.items():
                if -EPS_PIV <= dot <= EPS_PIV:
                    continue
                atilde = dot if leave_dir == 1 else -dot
                st = nb_state[j]
                if st == 0:  # AT_LOWER
                    if atilde < -EPS_PIV:
                        dj = red_cost[j]
                        ratio = (dj if dj > 0.0 else 0.0) / (-atilde)
                        cands.append((ratio, -atilde, j, atilde))
                else:  # AT_UPPER
                    if atilde > EPS_PIV:
                        dj = red_cost[j]
                        ratio = (-dj if dj < 0.0 else 0.0) / atilde
                        cands.append((ratio, atilde, j, atilde))

            if not cands:
                # Dual unbounded -> attempt exact Farkas verification!
                farkas = self._extract_infeasible_farkas(leave_r, leave_dir, rho)
                if farkas is not None:
                    self.last_lp_feasible = False
                    return "INFEASIBLE", 0.0, farkas
                if self.lu.etas:
                    refac_needed = True
                    continue
                return "LIMIT", 0.0, None

            if use_bland:
                cands.sort(key=lambda t: (t[0], t[2]))
                enter_q = cands[0][2]
                t_step = cands[0][0]
                flipped: list[tuple[int, float]] = []
            else:
                # BFRT: flip bounded structural vars while remaining violation stays positive
                cands.sort(key=lambda t: (t[0], -t[1]))
                rem_viol = best_viol
                flipped = []
                enter_idx = len(cands) - 1
                for idx_c, (ratio_c, abs_at, jc, _at) in enumerate(cands):
                    if idx_c == len(cands) - 1:
                        enter_idx = idx_c
                        break
                    if jc < n_red and abs_at < rem_viol - 1e-5 and len(flipped) < 16:
                        rem_viol -= abs_at
                        flipped.append((jc, 1.0 if nb_state[jc] == 0 else -1.0))
                    else:
                        enter_idx = idx_c
                        break
                enter_q = cands[enter_idx][2]
                t_step = cands[enter_idx][0]

            # Apply batched bound flips if any
            if flipped:
                rhs_delta: dict[int, float] = {}
                for jf, dx in flipped:
                    nb_state[jf] ^= 1
                    for r, v in col_dicts[jf].items():
                        rhs_delta[r] = rhs_delta.get(r, 0.0) - dx * v
                dx_B = self.lu.ftran(rhs_delta)
                for r in range(self.m_total):
                    dr = dx_B[r]
                    if dr != 0.0:
                        x_B[r] += dr

            # FTRAN on entering column
            v_col = self.lu.ftran(col_dicts[enter_q])
            piv_elem = v_col[leave_r]
            if abs(piv_elem) < 1e-7:
                # Tiny pivot in FTRAN: refactorize and retry
                if not self._refactorize():
                    return "LIMIT", 0.0, None
                self._recompute_dual(c_full)
                self._recompute_x_B()
                continue

            # Update reduced costs: d_j += t_step * atilde_j
            if t_step < 1e-12:
                degen_streak += 1
            else:
                degen_streak = 0

            for j, a_j in alphas.items():
                atilde = a_j if leave_dir == 1 else -a_j
                red_cost[j] += t_step * atilde
            leave_var = basis[leave_r]
            red_cost[leave_var] = t_step if leave_dir == 1 else -t_step
            red_cost[enter_q] = 0.0

            # Update primal x_B
            x_enter_old = 1.0 if (enter_q < n_red and nb_state[enter_q] == 1) else 0.0
            x_leave_new = 0.0 if leave_dir == 1 else 1.0
            theta = (x_B[leave_r] - x_leave_new) / piv_elem
            for r in range(self.m_total):
                if r == leave_r:
                    x_B[r] = x_enter_old + theta
                else:
                    vr = v_col[r]
                    if vr != 0.0:
                        x_B[r] -= theta * vr

            # Swap basis
            is_basic[leave_var] = False
            is_basic[enter_q] = True
            nb_state[leave_var] = 0 if leave_dir == 1 else 1
            nb_state[enter_q] = 0
            basis[leave_r] = enter_q

            if not self.lu.append_eta(leave_r, v_col):
                refac_needed = True
            piv_count += 1

        return "LIMIT", 0.0, None

    def _store_x_orig(self, x_red: Sequence[float]) -> None:
        n = self.n_orig
        x_orig = [0.0] * n
        rep_sign = self.plan.rep_sign
        rep_shift = self.plan.rep_shift
        orig_to_red = self.plan.orig_to_red
        for i in range(n):
            s = rep_sign[i]
            if s == 0:
                x_orig[i] = float(rep_shift[i])
            else:
                x_orig[i] = float(rep_shift[i]) + float(s) * x_red[orig_to_red[i]]
        self.last_x_orig = x_orig

    def _extract_infeasible_farkas(
        self,
        leave_r: int,
        leave_dir: int,
        rho_flt: Sequence[float],
    ) -> tuple[dict[int, Fraction], dict[int, Fraction]] | None:
        """Extract exact Fraction Farkas certificate `Delta(u, y) < 0, y >= 0`."""
        m_eq = self.m_eq
        kept_eqs = self.kept_eq_active_ids
        active_ineqs = self.active_ineqs

        # Fast path: rationalize float ray
        u_red: dict[int, Fraction] = {}
        y_red: dict[int, Fraction] = {}
        for r in range(m_eq):
            val = leave_dir * rho_flt[r]
            if abs(val) > 1e-10:
                u_red[kept_eqs[r]] = Fraction(val).limit_denominator(10**7)
        for k, (_rd, _rr, orig_iid) in enumerate(active_ineqs):
            val = leave_dir * rho_flt[m_eq + k]
            if val > 1e-10:
                y_red[orig_iid] = Fraction(val).limit_denominator(10**7)

        u_full, y_full = self._pullback_duals_raw(
            self.n_orig, self.plan.tree_edges, self.plan.fixed_roots, u_red, y_red, None
        )
        u_tr = [_frac_to_triple(eid, v) for eid, v in sorted(u_full.items()) if v != 0]
        y_tr = [_frac_to_triple(iid, v) for iid, v in sorted(y_full.items()) if v > 0]
        ok, delta, _ = _compute_farkas_delta_exact(
            self.n_orig, self.eq_rows, self.ineq_rows, u_tr, y_tr
        )
        if ok and delta < 0:
            return u_full, y_full

        # Exact Fraction solve on terminal basis B^T rho_exact = e_{leave_r}
        m_tot = self.m_total
        b_cols_exact = [self.col_dicts_exact[bvar] for bvar in self.basis]
        rhs_e = [Fraction(1) if r == leave_r else Fraction(0) for r in range(m_tot)]
        rho_exact = solve_exact_fraction_transpose(m_tot, b_cols_exact, rhs_e)
        if rho_exact is None:
            return None

        u_red2: dict[int, Fraction] = {}
        y_red2: dict[int, Fraction] = {}
        for r in range(m_eq):
            val_e = leave_dir * rho_exact[r]
            if val_e != 0:
                u_red2[kept_eqs[r]] = val_e
        for k, (_rd, _rr, orig_iid) in enumerate(active_ineqs):
            val_e = leave_dir * rho_exact[m_eq + k]
            if val_e > 0:
                y_red2[orig_iid] = val_e

        u_full2, y_full2 = self._pullback_duals_raw(
            self.n_orig, self.plan.tree_edges, self.plan.fixed_roots, u_red2, y_red2, None
        )
        u_tr2 = [_frac_to_triple(eid, v) for eid, v in sorted(u_full2.items()) if v != 0]
        y_tr2 = [_frac_to_triple(iid, v) for iid, v in sorted(y_full2.items()) if v > 0]
        ok2, delta2, _ = _compute_farkas_delta_exact(
            self.n_orig, self.eq_rows, self.ineq_rows, u_tr2, y_tr2
        )
        if ok2 and delta2 < 0:
            return u_full2, y_full2
        return None

    def _extract_upper_bound_farkas(
        self,
        a_orig: dict[int, int],
        u_int_target: int,
    ) -> tuple[dict[int, Fraction], dict[int, Fraction]] | None:
        """After solving min (-a_orig)^T x (`max a_orig^T x`), extract exact Farkas proof < u_int_target + 1."""
        m_eq = self.m_eq
        kept_eqs = self.kept_eq_active_ids
        active_ineqs = self.active_ineqs
        a_terms = sorted(a_orig.items())
        grad_off = {v: Fraction(-c) for v, c in a_terms}
        target_frac = Fraction(u_int_target + 1)

        # Fast path from float pi: recall u^+ = -pi_eq, y^+ = -pi_ineq
        u_red: dict[int, Fraction] = {}
        y_red: dict[int, Fraction] = {}
        for r in range(m_eq):
            val = -self.pi[r]
            if abs(val) > 1e-10:
                u_red[kept_eqs[r]] = Fraction(val).limit_denominator(10**7)
        for k, (_rd, _rr, orig_iid) in enumerate(active_ineqs):
            val = -self.pi[m_eq + k]
            if val > 1e-10:
                y_red[orig_iid] = Fraction(val).limit_denominator(10**7)

        u_full, y_full = self._pullback_duals_raw(
            self.n_orig, self.plan.tree_edges, self.plan.fixed_roots, u_red, y_red, grad_off
        )
        u_tr = [_frac_to_triple(eid, v) for eid, v in sorted(u_full.items()) if v != 0]
        y_tr = [_frac_to_triple(iid, v) for iid, v in sorted(y_full.items()) if v > 0]
        ok, bnd, _ = _compute_farkas_bound_exact(
            self.n_orig, self.eq_rows, self.ineq_rows, a_terms, u_tr, y_tr
        )
        if ok and bnd < target_frac:
            return u_full, y_full

        # Exact Fraction solve on terminal basis B^T pi_exact = c_B
        m_tot = self.m_total
        c_red_exact: dict[int, Fraction] = {}
        for v, coeff in a_terms:
            s = self.plan.rep_sign[v]
            if s != 0:
                ri = self.plan.orig_to_red[v]
                c_red_exact[ri] = c_red_exact.get(ri, Fraction(0)) - Fraction(coeff * s)

        b_cols_exact = [self.col_dicts_exact[bvar] for bvar in self.basis]
        c_B_exact = [
            c_red_exact.get(bvar, Fraction(0)) if bvar < self.n_red else Fraction(0)
            for bvar in self.basis
        ]
        pi_exact = solve_exact_fraction_transpose(m_tot, b_cols_exact, c_B_exact)
        if pi_exact is None:
            return None

        u_red2: dict[int, Fraction] = {}
        y_red2: dict[int, Fraction] = {}
        for r in range(m_eq):
            val_e = -pi_exact[r]
            if val_e != 0:
                u_red2[kept_eqs[r]] = val_e
        for k, (_rd, _rr, orig_iid) in enumerate(active_ineqs):
            val_e = -pi_exact[m_eq + k]
            if val_e > 0:
                y_red2[orig_iid] = val_e

        u_full2, y_full2 = self._pullback_duals_raw(
            self.n_orig, self.plan.tree_edges, self.plan.fixed_roots, u_red2, y_red2, grad_off
        )
        u_tr2 = [_frac_to_triple(eid, v) for eid, v in sorted(u_full2.items()) if v != 0]
        y_tr2 = [_frac_to_triple(iid, v) for iid, v in sorted(y_full2.items()) if v > 0]
        ok2, bnd2, _ = _compute_farkas_bound_exact(
            self.n_orig, self.eq_rows, self.ineq_rows, a_terms, u_tr2, y_tr2
        )
        if ok2 and bnd2 < target_frac:
            return u_full2, y_full2
        return None

    def solve_feasibility_with_lazy_cuts(
        self,
        max_lazy_rounds: int = 4,
        max_cuts_per_round: int = 24,
    ) -> tuple[bool, tuple[dict[int, Fraction], dict[int, Fraction]] | None]:
        """Solve feasibility with lazy separation of pooled `ann` cuts."""
        for _round in range(max_lazy_rounds + 1):
            st, _obj, farkas = self._solve_dual_simplex(None)
            if st == "INFEASIBLE":
                return False, farkas
            if st != "OPTIMAL" or self.last_x_orig is None:
                return True, None

            if not self.lazy_ineq_pool:
                return True, None

            # Find most violated pooled inequalities
            x_red = self._current_red_primal()
            violated: list[tuple[float, int, dict[int, int], int]] = []
            still_pool: list[tuple[int, dict[int, int], int]] = []
            for item in self.lazy_ineq_pool:
                orig_iid, rdict, rrhs = item
                lhs_val = 0.0
                for ri, c in rdict.items():
                    lhs_val += float(c) * x_red[ri]
                viol = lhs_val - float(rrhs)
                if viol > EPS_CUT:
                    violated.append((viol, orig_iid, rdict, rrhs))
                else:
                    still_pool.append(item)

            if not violated:
                return True, None

            violated.sort(key=lambda t: -t[0])
            chosen = violated[:max_cuts_per_round]
            for _, orig_iid, rdict, rrhs in violated[max_cuts_per_round:]:
                still_pool.append((orig_iid, rdict, rrhs))
            self.lazy_ineq_pool = still_pool

            for _, orig_iid, rdict, rrhs in chosen:
                self._activate_reduced_ineq(rdict, rrhs, orig_iid)

        return True, None

    def certify_linear_upper(
        self,
        a_orig: dict[int, int],
        u_int_limit: int | None = None,
        max_pivots: int = 350,
    ) -> tuple[str, float, tuple[dict[int, Fraction], dict[int, Fraction]] | None]:
        """Compute max a_orig^T x. If `u_int_limit` given, certify <= u_int_limit if < u_int_limit+1."""
        neg_c = {v: -c for v, c in a_orig.items() if c != 0}
        st, neg_opt, farkas = self._solve_dual_simplex(neg_c, max_pivots=max_pivots)
        if st == "INFEASIBLE":
            return "INFEASIBLE", 0.0, farkas
        if st != "OPTIMAL":
            return st, 0.0, None
        max_val = -neg_opt
        target_u = math.floor(max_val + 1e-6) if u_int_limit is None else u_int_limit
        if max_val < float(target_u + 1) - 1e-5:
            cert = self._extract_upper_bound_farkas(a_orig, target_u)
            if cert is not None:
                return "BOUNDED", max_val, cert
        return "OPTIMAL", max_val, None

    def certify_linear_lower(
        self,
        a_orig: dict[int, int],
        l_int_limit: int | None = None,
        max_pivots: int = 350,
    ) -> tuple[str, float, tuple[dict[int, Fraction], dict[int, Fraction]] | None]:
        """Compute min a_orig^T x. If `l_int_limit` given, certify >= l_int_limit (i.e. (-a)^T x <= -l_int_limit)."""
        neg_a = {v: -c for v, c in a_orig.items() if c != 0}
        st, min_val, farkas = self._solve_dual_simplex(a_orig, max_pivots=max_pivots)
        if st == "INFEASIBLE":
            return "INFEASIBLE", 0.0, farkas
        if st != "OPTIMAL":
            return st, 0.0, None
        target_l = math.ceil(min_val - 1e-6) if l_int_limit is None else l_int_limit
        if min_val > float(target_l - 1) + 1e-5:
            cert = self._extract_upper_bound_farkas(neg_a, -target_l)
            if cert is not None:
                return "BOUNDED", min_val, cert
        return "OPTIMAL", min_val, None


# ---------------------------------------------------------------------------
# 3. Dual-phi & LP-Basis Gomory/MIR Cut Finder
# ---------------------------------------------------------------------------


class DualPhiCutFinder:
    """Extracts high-tension integer hyperplanes (Gomory/MIR basis rows + Dual-phi CD)."""

    def __init__(self, n: int, clauses: Sequence[tuple[int, int, int]], inc: RustIncidence) -> None:
        self.n = n
        self.clauses = clauses
        self.m = len(clauses)
        self.inc = inc

    @staticmethod
    def _phi_val(frac: float) -> float:
        return min(frac / 3.0, 2.0 * (1.0 - frac) / 3.0)

    def _eval_dual_phi(self, u: Sequence[float]) -> tuple[float, list[int], float]:
        """Given u in (-0.5, 0.5]^m, compute r = A^T u, optimal rounding a, and gap G(u, a)."""
        n = self.n
        r = [0.0] * n
        for c_idx, (va, vb, vc) in enumerate(self.clauses):
            uc = u[c_idx]
            if uc != 0.0:
                r[va] += uc
                r[vb] += uc
                r[vc] += uc

        a = [0] * n
        g_sum = 0.0
        sum_a = 0
        # Track margin to flip rounding if sum(a) % 3 == 0
        flip_costs: list[tuple[float, int, int]] = []
        for i in range(n):
            ri = r[i]
            fl = math.floor(ri)
            f = ri - fl
            c_down = f / 3.0
            c_up = 2.0 * (1.0 - f) / 3.0
            if c_down <= c_up:
                a[i] = fl
                g_sum += c_down
                sum_a += fl
                if f > 1e-9:
                    flip_costs.append((c_up - c_down, i, fl + 1))
            else:
                a[i] = fl + 1
                g_sum += c_up
                sum_a += fl + 1
                flip_costs.append((c_down - c_up, i, fl))

        rem = sum_a % 3
        if rem == 0 and flip_costs:
            flip_costs.sort(key=lambda t: t[0])
            delta_g, idx_f, new_ai = flip_costs[0]
            a[idx_f] = new_ai
            g_sum += delta_g
            sum_a = sum(a)
            rem = sum_a % 3

        thresh = (2.0 / 3.0) if rem == 1 else ((1.0 / 3.0) if rem == 2 else 1e-9)
        tension = thresh / max(g_sum, 1e-6) if rem != 0 else 0.0
        return tension, a, g_sum

    def extract_lp_basis_hyperplanes(
        self,
        lp: SparseBoundedDualSimplex,
        max_rows: int = 8,
    ) -> list[tuple[dict[int, int], int, float]]:
        """Extract fractional Gomory/MIR-inspired integer splits `a^T x <= b vs >= b+1` from LP basis."""
        if not lp._built or lp.lu is None or lp.last_x_orig is None:
            return []
        x_orig = lp.last_x_orig
        n_red = lp.n_red
        x_B = lp.x_B
        basis = lp.basis

        frac_rows: list[tuple[float, int]] = []
        for r in range(lp.m_total):
            bvar = basis[r]
            if bvar < n_red:
                xv = x_B[r]
                f = xv - math.floor(xv)
                if 0.08 <= f <= 0.92:
                    frac_rows.append((abs(f - 0.5), r))
        if not frac_rows:
            return []
        frac_rows.sort(key=lambda t: t[0])

        out: list[tuple[dict[int, int], int, float]] = []
        seen_sigs: set[tuple[tuple[int, int], ...]] = set()
        col_dicts = lp.col_dicts
        m_eq = lp.m_eq

        for _, r in frac_rows[:max_rows]:
            rho = lp.lu.btran({r: 1.0})
            # Combine active structural eq + ineq multipliers rounded to small integers
            for scale in (1, 2, 3):
                a_orig: dict[int, int] = {}
                for er in range(m_eq):
                    mult = round(scale * rho[er])
                    if mult != 0:
                        lhs, _ = lp.eq_rows[lp.kept_eq_active_ids[er]]
                        for v, c in lhs:
                            a_orig[v] = a_orig.get(v, 0) + mult * c
                for k, (_rd, _rr, orig_iid) in enumerate(lp.active_ineqs):
                    mult = round(scale * rho[m_eq + k])
                    if mult != 0:
                        lhs, _ = lp.ineq_rows[orig_iid]
                        for v, c in lhs:
                            a_orig[v] = a_orig.get(v, 0) + mult * c

                # Also add fractional variable's own representative perturbation or keep sparse
                a_clean = {v: c for v, c in a_orig.items() if c != 0 and abs(c) <= 8}
                if len(a_clean) < 2 or len(a_clean) > 24:
                    continue
                if any(abs(c) > 8 for c in a_orig.values()):
                    continue

                # Reduce GCD
                g = 0
                for c in a_clean.values():
                    g = math.gcd(g, abs(c))
                if g > 1:
                    a_clean = {v: c // g for v, c in a_clean.items()}

                val_lp = sum(c * x_orig[v] for v, c in a_clean.items())
                frac_part = val_lp - math.floor(val_lp)
                if not (0.12 <= frac_part <= 0.88):
                    continue
                b = math.floor(val_lp)
                sig = tuple(sorted(a_clean.items()))
                if sig in seen_sigs:
                    continue
                seen_sigs.add(sig)
                tension = 1.0 / (0.2 + abs(frac_part - 0.5) + 0.05 * len(a_clean))
                out.append((a_clean, b, tension))
                break

        return out

    def run_dual_phi_cd(
        self,
        x_lp: Sequence[float],
        fixed: Sequence[int | None],
        seed: int = 42,
        n_starts: int = 4,
        max_sweeps: int = 3,
    ) -> tuple[float, list[tuple[dict[int, int], int, float]]]:
        """Coordinate-descent Dual-phi minimizer around fractional LP support.

        Returns `(max_tension, candidate_hyperplanes)` where each candidate is `(a_dict, b, tension)`.
        """
        m = self.m
        n = self.n
        clauses = self.clauses
        var_clauses = self.inc.var_clauses

        # Active clauses touching fractional variables
        active_clauses = [
            c_idx for c_idx, (a, b, c) in enumerate(clauses)
            if fixed[a] is None or fixed[b] is None or fixed[c] is None
        ]
        if not active_clauses:
            return 0.0, []

        rng = random.Random(seed)
        best_tension = 0.0
        candidates: list[tuple[dict[int, int], int, float]] = []

        for st in range(n_starts):
            u = [0.0] * m
            r = [0.0] * n
            # Initialize small sparse cluster of active clauses
            start_c = active_clauses[rng.randrange(len(active_clauses))]
            for step_c in [start_c] + rng.sample(active_clauses, min(12, len(active_clauses))):
                val = 0.5 if rng.random() < 0.5 else -0.25
                u[step_c] = val
                va, vb, vc = clauses[step_c]
                r[va] += val
                r[vb] += val
                r[vc] += val

            for _sweep in range(max_sweeps):
                for c_idx in active_clauses[:80] if len(active_clauses) > 80 else active_clauses:
                    va, vb, vc = clauses[c_idx]
                    old_u = u[c_idx]
                    # Compute current gap on the 3 variables
                    cur_cost = 0.0
                    for v in (va, vb, vc):
                        rv = r[v]
                        fv = rv - math.floor(rv)
                        xv = x_lp[v]
                        cur_cost += min(fv * xv, (1.0 - fv) * (1.0 - xv))

                    best_u = old_u
                    best_c = cur_cost
                    # Breakpoint proposals: make r[v] integer or half-integer
                    props = [0.0, 0.5, -0.5]
                    for v in (va, vb, vc):
                        base = r[v] - old_u
                        cand_u = round(base) - base
                        if -0.5 < cand_u <= 0.5:
                            props.append(cand_u)
                        cand_h = round(base + 0.5) - 0.5 - base
                        if -0.5 < cand_h <= 0.5:
                            props.append(cand_h)

                    for cand in props:
                        if cand <= -0.5 or cand > 0.5:
                            continue
                        du = cand - old_u
                        cost = 0.0
                        for v in (va, vb, vc):
                            rv = r[v] + du
                            fv = rv - math.floor(rv)
                            xv = x_lp[v]
                            cost += min(fv * xv, (1.0 - fv) * (1.0 - xv))
                        if cost < best_c - 1e-9:
                            best_c = cost
                            best_u = cand

                    if best_u != old_u:
                        du = best_u - old_u
                        u[c_idx] = best_u
                        r[va] += du
                        r[vb] += du
                        r[vc] += du

            tension, a_vec, _g_sum = self._eval_dual_phi(u)
            if tension > best_tension:
                best_tension = tension

            # Extract active fractional support hyperplane if compact & fractional at x_lp
            a_dict = {i: int(a_vec[i]) for i in range(n) if a_vec[i] != 0 and fixed[i] is None}
            if 2 <= len(a_dict) <= 20 and all(abs(v) <= 4 for v in a_dict.values()):
                val_lp = sum(c * x_lp[v] for v, c in a_dict.items())
                frac_part = val_lp - math.floor(val_lp)
                if 0.12 <= frac_part <= 0.88:
                    candidates.append((a_dict, math.floor(val_lp), tension))

        return best_tension, candidates


# ---------------------------------------------------------------------------
# 4. Bidirectional Z <-> F2 Node State, Propagation, & Proof Recorder
# ---------------------------------------------------------------------------


@dataclass
class _RecordedNodeData:
    """Deterministic blueprint of a solved/active search node for lazy certificate assembly."""
    phases: list[dict[str, Any]]
    # Each phase has:
    #   "z_to_f2": list of dicts describing Z->F2 steps + exact Farkas
    #   "fle_elims": list of (v, forced_val)
    #   "f2_to_z": list of ("const", v, val) | ("equiv", u, v, rhs) | ("ann", u, v) | ("clique", tuple_vars)
    kind: str  # "F2_FLE_UNSAT" | "Z_FARKAS_UNSAT" | "SP_BRANCH"
    farkas_leaf: tuple[dict[int, Fraction], dict[int, Fraction]] | None = None
    branch_a: list[tuple[int, int]] | None = None
    branch_b: int | None = None
    left_child: _RecordedNodeData | None = None
    right_child: _RecordedNodeData | None = None


class BidirectionalNodeState:
    """Node state holding `AlgebraicStateMirror` + canonical LP `eq_rows` / `ineq_rows`."""

    def __init__(
        self,
        n: int,
        clauses: Sequence[tuple[int, int, int]],
        inc: RustIncidence,
        alg: AlgebraicStateMirror,
        eq_rows: list[tuple[list[tuple[int, int]], int]],
        ineq_rows: list[tuple[list[tuple[int, int]], int]],
        lifted_const_vars: set[int],
        lifted_equiv_pairs: set[tuple[int, int, int]],
        lifted_ann_pairs: set[tuple[int, int]],
        active_sp_hyperplanes: list[tuple[dict[int, int], int]],
        active_sp_sigs: set[tuple[tuple[tuple[int, int], ...], int]] | None = None,
    ) -> None:
        self.n = n
        self.clauses = clauses
        self.inc = inc
        self.alg = alg
        self.eq_rows = eq_rows
        self.ineq_rows = ineq_rows
        self.lifted_const_vars = lifted_const_vars
        self.lifted_equiv_pairs = lifted_equiv_pairs
        self.lifted_ann_pairs = lifted_ann_pairs
        self.active_sp_hyperplanes = active_sp_hyperplanes
        self.active_sp_sigs: set[tuple[tuple[tuple[int, int], ...], int]] = (
            set(active_sp_sigs) if active_sp_sigs is not None else set()
        )
        self.lp: SparseBoundedDualSimplex | None = None
        self.phases: list[dict[str, Any]] = []

    def clone_for_branch(
        self,
        sp_a: list[tuple[int, int]],
        sp_b: int,
        is_left: bool,
    ) -> BidirectionalNodeState:
        if is_left:
            ineq = (sp_a, sp_b)
        else:
            ineq = ([(v, -c) for v, c in sp_a], -(sp_b + 1))

        # Keep track of compact active SP hyperplanes for narrow-slab parity probing
        sp_dict = {v: c for v, c in sp_a if c != 0}
        new_sp_list = list(self.active_sp_hyperplanes)
        if 1 <= len(sp_dict) <= 24:
            new_sp_list.append((sp_dict, sp_b if is_left else sp_b + 1))
            if len(new_sp_list) > 8:
                new_sp_list = new_sp_list[-8:]

        new_sigs = set(self.active_sp_sigs)
        new_sigs.add((tuple(sorted(sp_a)), sp_b))

        return BidirectionalNodeState(
            n=self.n,
            clauses=self.clauses,
            inc=self.inc,
            alg=self.alg.clone(record_proof=False),
            eq_rows=list(self.eq_rows),
            ineq_rows=list(self.ineq_rows) + [ineq],
            lifted_const_vars=set(self.lifted_const_vars),
            lifted_equiv_pairs=set(self.lifted_equiv_pairs),
            lifted_ann_pairs=set(self.lifted_ann_pairs),
            active_sp_hyperplanes=new_sp_list,
            active_sp_sigs=new_sigs,
        )


def _extract_f2_bin_eqs(alg: AlgebraicStateMirror) -> list[tuple[int, int, int]]:
    """Extract all implied binary equivalences (u, v, rhs) from RREF pivots (both rhs=0 and rhs=1)."""
    out: list[tuple[int, int, int]] = []
    seen: set[tuple[int, int]] = set()
    sig_rep: dict[int, tuple[int, int]] = {}

    for pcol in alg.pivot_cols:
        prow = alg.pivots[pcol]
        pmask = prow.mask
        prhs = prow.rhs & 1
        tbits = pmask.bit_count()
        sig = pmask ^ (1 << pcol)
        if tbits == 2:
            other = sig.bit_length() - 1
            u, v = (pcol, other) if pcol < other else (other, pcol)
            if (u, v) not in seen:
                seen.add((u, v))
                out.append((u, v, prhs))
        prev = sig_rep.get(sig)
        if prev is not None:
            prev_col, prev_rhs = prev
            u, v = (prev_col, pcol) if prev_col < pcol else (pcol, prev_col)
            if (u, v) not in seen:
                seen.add((u, v))
                out.append((u, v, prhs ^ prev_rhs))
        else:
            sig_rep[sig] = (pcol, prhs)
    return out


def _rref_knows_parity(alg: AlgebraicStateMirror, odd_mask: int) -> int | None:
    """Return known F2 parity (0 or 1) of `odd_mask` if reduced to 0 by RREF pivots, else None."""
    if odd_mask == 0:
        return 0
    rhs = 0
    pivots = alg.pivots
    overlap = odd_mask & alg.pivot_mask
    while overlap:
        lsb = overlap & -overlap
        pcol = lsb.bit_length() - 1
        overlap ^= lsb
        prow = pivots[pcol]
        odd_mask ^= prow.mask
        rhs ^= prow.rhs
    if odd_mask == 0:
        return rhs & 1
    # Re-check residual overlap created by pivot masks
    while odd_mask:
        # Reduce highest or lowest pivot present
        rem = odd_mask & alg.pivot_mask
        if rem == 0:
            return None
        lsb = rem & -rem
        pcol = lsb.bit_length() - 1
        prow = pivots[pcol]
        odd_mask ^= prow.mask
        rhs ^= prow.rhs
    return rhs & 1


class BidirectionalNodePropagator:
    """Runs fixed-point F2/FLE <-> Z-LP propagation at a search node."""

    def __init__(
        self,
        n: int,
        clauses: Sequence[tuple[int, int, int]],
        inc: RustIncidence,
        six_cycles: Sequence[list[int]],
        cut_finder: DualPhiCutFinder,
    ) -> None:
        self.n = n
        self.clauses = clauses
        self.inc = inc
        self.six_cycles = six_cycles
        self.cut_finder = cut_finder

        # Telemetry counters (accumulated across solve)
        self.z_to_f2_lifts = 0
        self.z_to_f2_feedback_rounds = 0
        self.max_dual_phi_tension = 0.0

    def _run_bounded_fle_record(
        self,
        alg: AlgebraicStateMirror,
        max_vars: int,
        probe_budget: int,
        deadline: float | None,
    ) -> tuple[bool, list[tuple[int, int]]]:
        """Run bounded FLE with `record_proof=False` and return `(consistent, [(v, forced_val), ...])`."""
        if alg.inconsistent:
            return False, []
        elims: list[tuple[int, int]] = []
        var_order = sorted(range(self.n), key=lambda v: (-self.inc.degrees[v], v))
        tested = 0
        base = alg.clone(record_proof=False)

        for v in var_order:
            if alg.fixed[v] is not None:
                continue
            if tested >= max_vars:
                break
            if deadline is not None and time.perf_counter() >= deadline:
                break
            tested += 1
            for test_val in (1, 0):
                probe = base.clone(record_proof=False)
                ok = probe.add_const(v, test_val, 0) and probe.close(
                    self.clauses, self.inc, probe_budget
                )
                if not ok:
                    forced_val = test_val ^ 1
                    elims.append((v, forced_val))
                    root_ok = alg.add_const(v, forced_val, 0) and alg.close(
                        self.clauses, self.inc
                    )
                    if not root_ok:
                        return False, elims
                    base = alg.clone(record_proof=False)
                    break
        return (not alg.inconsistent), elims

    def propagate(
        self,
        state: BidirectionalNodeState,
        depth: int,
        deadline: float | None,
        enable_fle: bool = True,
        enable_z_to_f2: bool = True,
    ) -> tuple[str, _RecordedNodeData | None]:
        """Propagate node to fixed point.

        Returns `("F2_UNSAT" | "Z_UNSAT" | "OPEN", leaf_record_or_None)`.
        """
        n = self.n
        clauses = self.clauses
        inc = self.inc
        alg = state.alg

        # Precompute 2-hop neighbor pairs for Z->F2 annihilator probing when needed
        for rnd in range(6):
            if deadline is not None and time.perf_counter() >= deadline:
                break

            phase_z_to_f2: list[dict[str, Any]] = []
            phase_fle: list[tuple[int, int]] = []
            phase_f2_to_z: list[tuple[Any, ...]] = []

            # If previous round pushed Z->F2 lifts, apply them first; else close initial F2
            if not alg.close(clauses, inc):
                state.phases.append({
                    "z_to_f2": phase_z_to_f2,
                    "fle_elims": phase_fle,
                    "f2_to_z": phase_f2_to_z,
                })
                return "F2_UNSAT", _RecordedNodeData(
                    phases=state.phases, kind="F2_FLE_UNSAT"
                )

            # Bounded FLE on root & shallow depths
            if enable_fle and rnd == 0 and (depth <= 3 or alg.fixed.count(None) <= 60):
                max_v = 18 if depth == 0 else (10 if depth <= 2 else 6)
                p_budget = max(512, 4 * (len(clauses) + 1))
                fle_ok, fle_elims = self._run_bounded_fle_record(
                    alg, max_vars=max_v, probe_budget=p_budget, deadline=deadline
                )
                phase_fle.extend(fle_elims)
                if not fle_ok:
                    state.phases.append({
                        "z_to_f2": phase_z_to_f2,
                        "fle_elims": phase_fle,
                        "f2_to_z": phase_f2_to_z,
                    })
                    return "F2_UNSAT", _RecordedNodeData(
                        phases=state.phases, kind="F2_FLE_UNSAT"
                    )

            # F2 -> Z lifts: constants, BOTH x_u^x_v=0 and x_u^x_v=1, and all ann edges
            new_z_rows = False
            for v in range(n):
                fv = alg.fixed[v]
                if fv is not None and v not in state.lifted_const_vars:
                    state.lifted_const_vars.add(v)
                    state.eq_rows.append(([(v, 1)], fv))
                    phase_f2_to_z.append(("const", v, fv))
                    new_z_rows = True

            for u, v, eq_rhs in _extract_f2_bin_eqs(alg):
                key = (u, v, eq_rhs)
                if key not in state.lifted_equiv_pairs:
                    state.lifted_equiv_pairs.add(key)
                    if eq_rhs == 0:
                        state.eq_rows.append(([(u, 1), (v, -1)], 0))
                    else:
                        state.eq_rows.append(([(u, 1), (v, 1)], 1))
                    phase_f2_to_z.append(("equiv", u, v, eq_rhs))
                    new_z_rows = True

            # Lift newly discovered annihilator edges (skip if both endpoints fixed)
            for u in range(n):
                if alg.fixed[u] is not None:
                    continue
                mask = alg.ann[u] >> (u + 1)
                bit_pos = u + 1
                while mask:
                    lsb = mask & -mask
                    off = lsb.bit_length() - 1
                    v = bit_pos + off
                    mask ^= lsb
                    if alg.fixed[v] is None and (u, v) not in state.lifted_ann_pairs:
                        state.lifted_ann_pairs.add((u, v))
                        state.ineq_rows.append(([(u, 1), (v, 1)], 1))
                        phase_f2_to_z.append(("ann", u, v))
                        new_z_rows = True

            state.phases.append({
                "z_to_f2": phase_z_to_f2,
                "fle_elims": phase_fle,
                "f2_to_z": phase_f2_to_z,
            })

            # Build / rebuild SparseBoundedDualSimplex for this node's eq_rows + ineq_rows
            if state.lp is None or new_z_rows:
                lp = SparseBoundedDualSimplex(n, state.eq_rows, state.ineq_rows)
                if lp.trivial_unsat:
                    return "Z_UNSAT", _RecordedNodeData(
                        phases=state.phases,
                        kind="Z_FARKAS_UNSAT",
                        farkas_leaf=lp.plan.trivial_unsat_farkas,
                    )
                for iid in range(len(state.ineq_rows)):
                    lhs, _ = state.ineq_rows[iid]
                    # Eagerly activate SP branch cuts & short non-ann rows; pool ann rows
                    is_ann_row = (len(lhs) == 2 and lhs[0][1] == 1 and lhs[1][1] == 1 and state.ineq_rows[iid][1] == 1 and (lhs[0][0], lhs[1][0]) in state.lifted_ann_pairs)
                    triv = lp.add_ineq_from_orig(iid, eager=not is_ann_row)
                    if triv is not None:
                        return "Z_UNSAT", _RecordedNodeData(
                            phases=state.phases, kind="Z_FARKAS_UNSAT", farkas_leaf=triv
                        )
                state.lp = lp
            lp = state.lp

            # Solve Z-LP with lazy ann separation
            feas, farkas = lp.solve_feasibility_with_lazy_cuts()
            if not feas:
                return "Z_UNSAT", _RecordedNodeData(
                    phases=state.phases, kind="Z_FARKAS_UNSAT", farkas_leaf=farkas
                )

            if not enable_z_to_f2 or lp.last_x_orig is None:
                break

            x_lp = lp.last_x_orig

            # Check K4 cliques in G_ann violated by x_lp -> inject F2CliqueToZ
            clique_added = self._separate_k4_cliques(state, lp, x_lp, phase_f2_to_z)
            if clique_added:
                feas2, farkas2 = lp.solve_feasibility_with_lazy_cuts()
                if not feas2:
                    return "Z_UNSAT", _RecordedNodeData(
                        phases=state.phases, kind="Z_FARKAS_UNSAT", farkas_leaf=farkas2
                    )
                if lp.last_x_orig is not None:
                    x_lp = lp.last_x_orig

            # Z -> F2 Feedback: 1-var forced constants, narrow-slab parity lifts, 2-var Z-implied ann/equiv
            next_z_to_f2: list[dict[str, Any]] = []
            made_z_to_f2_progress = False

            # (a) 1-var LP probes on unfixed vars near 0 or 1 (skip at root if no SP cuts or fixed vars)
            if depth >= 1 or state.active_sp_hyperplanes or state.lifted_const_vars:
                cand_one_vars = [
                    v for v in range(n)
                    if alg.fixed[v] is None and (x_lp[v] < 0.05 or x_lp[v] > 0.95)
                ]
                cand_one_vars.sort(key=lambda v: (-inc.degrees[v], min(x_lp[v], 1.0 - x_lp[v]), v))
                max_one_probes = 4 if n <= 260 else 2
                for v in cand_one_vars[:max_one_probes]:
                    if deadline is not None and time.perf_counter() >= deadline:
                        break
                    if x_lp[v] < 0.05:
                        st_u, val_u, cert_u = lp.certify_linear_upper({v: 1}, 0)
                        if st_u == "INFEASIBLE":
                            return "Z_UNSAT", _RecordedNodeData(
                                phases=state.phases, kind="Z_FARKAS_UNSAT", farkas_leaf=cert_u
                            )
                        if st_u == "BOUNDED" and cert_u is not None:
                            next_z_to_f2.append({
                                "kind": "ZImpliedConstToF2",
                                "v": v,
                                "val": 0,
                                "farkas": cert_u,
                            })
                            self.z_to_f2_lifts += 1
                            made_z_to_f2_progress = True
                            if not alg.add_const(v, 0, 0):
                                state.phases.append({"z_to_f2": next_z_to_f2, "fle_elims": [], "f2_to_z": []})
                                return "F2_UNSAT", _RecordedNodeData(phases=state.phases, kind="F2_FLE_UNSAT")
                    elif x_lp[v] > 0.95:
                        st_l, val_l, cert_l = lp.certify_linear_lower({v: 1}, 1)
                        if st_l == "INFEASIBLE":
                            return "Z_UNSAT", _RecordedNodeData(
                                phases=state.phases, kind="Z_FARKAS_UNSAT", farkas_leaf=cert_l
                            )
                        if st_l == "BOUNDED" and cert_l is not None:
                            next_z_to_f2.append({
                                "kind": "ZImpliedConstToF2",
                                "v": v,
                                "val": 1,
                                "farkas": cert_l,
                            })
                            self.z_to_f2_lifts += 1
                            made_z_to_f2_progress = True
                            if not alg.add_const(v, 1, 0):
                                state.phases.append({"z_to_f2": next_z_to_f2, "fle_elims": [], "f2_to_z": []})
                                return "F2_UNSAT", _RecordedNodeData(phases=state.phases, kind="F2_FLE_UNSAT")

            # (b) Narrow-slab parity lifts on >=3-var active SP hyperplanes & 6-cycles
            slab_targets: list[dict[int, int]] = []
            for sp_d, _rhs_est in reversed(state.active_sp_hyperplanes):
                if len(sp_d) >= 3:
                    slab_targets.append(sp_d)
                    break
            if (1 <= depth <= 2) and self.six_cycles and len(state.lifted_const_vars) >= 2 and not slab_targets:
                # Pick 1 active 6-cycle whose LP sum is close to an integer
                scored_cyc = []
                for cyc in self.six_cycles[:12]:
                    unfixed_c = [v for v in cyc if alg.fixed[v] is None]
                    if len(unfixed_c) >= 3:
                        s_val = sum(x_lp[v] for v in cyc)
                        dist_int = abs(s_val - round(s_val))
                        scored_cyc.append((dist_int, cyc))
                scored_cyc.sort(key=lambda t: t[0])
                for _, cyc in scored_cyc[:1]:
                    slab_targets.append({v: 1 for v in cyc})

            for a_dict in slab_targets:
                if deadline is not None and time.perf_counter() >= deadline:
                    break
                if len(a_dict) < 2:
                    continue
                st_u, max_v, cert_u = lp.certify_linear_upper(a_dict)
                if st_u == "INFEASIBLE":
                    return "Z_UNSAT", _RecordedNodeData(
                        phases=state.phases, kind="Z_FARKAS_UNSAT", farkas_leaf=cert_u
                    )
                if st_u != "BOUNDED" or cert_u is None:
                    continue
                u_int = math.floor(max_v + 1e-6)

                st_l, min_v, cert_l = lp.certify_linear_lower(a_dict)
                if st_l == "INFEASIBLE":
                    return "Z_UNSAT", _RecordedNodeData(
                        phases=state.phases, kind="Z_FARKAS_UNSAT", farkas_leaf=cert_l
                    )
                if st_l != "BOUNDED" or cert_l is None:
                    continue
                l_int = math.ceil(min_v - 1e-6)

                if l_int > u_int:
                    continue
                if l_int == u_int:
                    # Width-0 narrow slab! Lift exact parity xor_{a_i odd} x_i = l_int % 2 into F2!
                    odd_mask = 0
                    eq_vars: list[int] = []
                    for v, c in a_dict.items():
                        if c & 1:
                            odd_mask ^= 1 << v
                            eq_vars.append(v)
                    known_p = _rref_knows_parity(alg, odd_mask)
                    if known_p is None or known_p != (l_int & 1):
                        next_z_to_f2.append({
                            "kind": "ZImpliedEqualityToF2",
                            "a": sorted((v, c) for v, c in a_dict.items()),
                            "k": l_int,
                            "farkas_up": cert_u,
                            "farkas_lo": cert_l,
                        })
                        self.z_to_f2_lifts += 1
                        made_z_to_f2_progress = True
                        if not alg.add_external_f2_eq(eq_vars, l_int & 1):
                            state.phases.append({"z_to_f2": next_z_to_f2, "fle_elims": [], "f2_to_z": []})
                            return "F2_UNSAT", _RecordedNodeData(phases=state.phases, kind="F2_FLE_UNSAT")
                elif u_int - l_int == 1:
                    # Width-1 slab: if F2 RREF knows parity p of a^T x, hint split a^T x <= l_int vs >= u_int!
                    odd_mask = 0
                    for v, c in a_dict.items():
                        if c & 1:
                            odd_mask ^= 1 << v
                    known_p = _rref_knows_parity(alg, odd_mask)
                    if known_p is not None:
                        state.active_sp_hyperplanes.append((a_dict, l_int))

            # (c) 2-var Z-implied annihilators / equivalences on top unfixed pairs (when constrained)
            if (1 <= depth <= 3) and not made_z_to_f2_progress and (n <= 260 or len(state.lifted_const_vars) >= 2):
                max_2p = 3 if n <= 260 else 2
                probe_pairs = self._candidate_two_hop_pairs(alg, x_lp, max_pairs=max_2p)
                for u, v in probe_pairs:
                    if deadline is not None and time.perf_counter() >= deadline:
                        break
                    if (alg.ann[u] >> v) & 1:
                        continue
                    if x_lp[u] + x_lp[v] < 1.05:
                        st_s, max_s, cert_s = lp.certify_linear_upper({u: 1, v: 1}, 1)
                        if st_s == "INFEASIBLE":
                            return "Z_UNSAT", _RecordedNodeData(
                                phases=state.phases, kind="Z_FARKAS_UNSAT", farkas_leaf=cert_s
                            )
                        if st_s == "BOUNDED" and cert_s is not None:
                            next_z_to_f2.append({
                                "kind": "ZImpliedAnnToF2",
                                "u": u,
                                "v": v,
                                "farkas": cert_s,
                            })
                            self.z_to_f2_lifts += 1
                            made_z_to_f2_progress = True
                            alg.set_ann_raw(u, v)

            if not made_z_to_f2_progress:
                break

            self.z_to_f2_feedback_rounds += 1
            # Start next phase with these Z->F2 lifts and re-close F2!
            # Wait: let's attach next_z_to_f2 to the START of the next phase cleanly
            if not alg.close(clauses, inc):
                state.phases.append({
                    "z_to_f2": next_z_to_f2,
                    "fle_elims": [],
                    "f2_to_z": [],
                })
                return "F2_UNSAT", _RecordedNodeData(phases=state.phases, kind="F2_FLE_UNSAT")
            # Push next_z_to_f2 into next phase cleanly by storing on state temporarily
            # Actually let's merge into next iteration by having a pending_z_to_f2 list!
            # Wait: in rnd+1 above, phase_z_to_f2 was initialized empty! Let's fix that cleanly:
            state.phases.append({
                "z_to_f2": next_z_to_f2,
                "fle_elims": [],
                "f2_to_z": [],
            })

        return "OPEN", None

    def _separate_k4_cliques(
        self,
        state: BidirectionalNodeState,
        lp: SparseBoundedDualSimplex,
        x_lp: Sequence[float],
        phase_f2_to_z: list[tuple[Any, ...]],
    ) -> bool:
        """Find violated K4 cliques in G_ann (`sum_{v in K} x_v > 1 + EPS_CUT`) and add `F2CliqueToZ`."""
        n = self.n
        alg = state.alg
        cand_vars = [v for v in range(n) if alg.fixed[v] is None and x_lp[v] > 0.2]
        if len(cand_vars) < 4:
            return False
        cand_vars.sort(key=lambda v: -x_lp[v])
        added = False
        used_cliques: set[tuple[int, ...]] = set()
        for u in cand_vars[:20]:
            nbrs = [w for w in cand_vars if w != u and ((alg.ann[u] >> w) & 1)]
            if len(nbrs) < 3:
                continue
            clique = [u]
            for w in nbrs:
                if all((alg.ann[w] >> c) & 1 for c in clique):
                    clique.append(w)
                    if len(clique) == 4:
                        break
            if len(clique) >= 4:
                key = tuple(sorted(clique))
                if key in used_cliques:
                    continue
                if sum(x_lp[v] for v in key) > 1.0 + EPS_CUT:
                    used_cliques.add(key)
                    iid = len(state.ineq_rows)
                    state.ineq_rows.append(([(v, 1) for v in key], 1))
                    phase_f2_to_z.append(("clique", key))
                    lp.add_ineq_from_orig(iid, eager=True)
                    added = True
                    if len(used_cliques) >= 6:
                        break
        return added

    def _candidate_two_hop_pairs(
        self,
        alg: AlgebraicStateMirror,
        x_lp: Sequence[float],
        max_pairs: int = 4,
    ) -> list[tuple[int, int]]:
        unfixed = [v for v in range(self.n) if alg.fixed[v] is None]
        unfixed.sort(key=lambda v: (-self.inc.degrees[v], v))
        pairs: list[tuple[float, int, int]] = []
        seen: set[tuple[int, int]] = set()
        for u in unfixed[:16]:
            for c_idx, _ in self.inc.var_clauses[u]:
                for mid in self.clauses[c_idx]:
                    if mid == u or alg.fixed[mid] is not None:
                        continue
                    for c2, _ in self.inc.var_clauses[mid]:
                        for w in self.clauses[c2]:
                            if w == u or w == mid or alg.fixed[w] is not None:
                                continue
                            if (alg.ann[u] >> w) & 1:
                                continue
                            key = (u, w) if u < w else (w, u)
                            if key in seen:
                                continue
                            seen.add(key)
                            score = x_lp[u] + x_lp[w]
                            pairs.append((score, key[0], key[1]))
        pairs.sort(key=lambda t: (t[0], t[1], t[2]))
        return [(u, v) for _, u, v in pairs[:max_pairs]]


# ---------------------------------------------------------------------------
# 5. Shallow Stabbing Planes Splitter (`SpSplitter`) & Solver Driver
# ---------------------------------------------------------------------------


def _find_six_cycles(
    n: int,
    clauses: Sequence[tuple[int, int, int]],
    inc: RustIncidence,
    limit: int = 32,
) -> list[list[int]]:
    """Find distinct hypergraph 6-cycles (3 clauses alternating 3 core vars? Wait: 6-var cycle of 6 clauses).

    In a 1-in-3 hypergraph with g_hyp = 6:
    A 6-cycle consists of 6 distinct clauses (v_0,v_1,w_0), (v_1,v_2,w_1), ..., (v_5,v_0,w_5)
    connecting 6 distinct core vertices v_0..v_5.
    """
    # Build pair-clause adjacency on variables: adj[u] -> list of (v, c_idx)
    adj: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    for c_idx, (a, b, c) in enumerate(clauses):
        adj[a].append((b, c_idx))
        adj[a].append((c, c_idx))
        adj[b].append((a, c_idx))
        adj[b].append((c, c_idx))
        adj[c].append((a, c_idx))
        adj[c].append((b, c_idx))

    cycles: list[list[int]] = []
    seen_sets: set[frozenset[int]] = set()
    var_order = sorted(range(n), key=lambda v: (-inc.degrees[v], v))

    # Look for length-6 vertex cycles with 6 distinct clauses (length-3 paths meeting at midpoint)
    for start in var_order[: min(40, n)]:
        if inc.degrees[start] < 2:
            continue
        # BFS/DFS depth 3 from start
        paths_3: dict[int, list[tuple[list[int], frozenset[int]]]] = {}
        for v1, c1 in adj[start]:
            if v1 <= start:
                continue
            for v2, c2 in adj[v1]:
                if c2 == c1 or v2 == start or v2 == v1:
                    continue
                for v3, c3 in adj[v2]:
                    if c3 == c2 or c3 == c1 or v3 <= start or v3 in (v1, v2):
                        continue
                    paths_3.setdefault(v3, []).append(([start, v1, v2, v3], frozenset((c1, c2, c3))))

        for mid, plist in paths_3.items():
            if len(plist) < 2:
                continue
            for i in range(len(plist)):
                p1, cs1 = plist[i]
                for j in range(i + 1, len(plist)):
                    p2, cs2 = plist[j]
                    if not (cs1 & cs2) and not (set(p1[1:3]) & set(p2[1:3])):
                        cyc_vars = p1 + [p2[2], p2[1]]
                        fset = frozenset(cyc_vars)
                        if len(fset) == 6 and fset not in seen_sets:
                            seen_sets.add(fset)
                            cycles.append(cyc_vars)
                            if len(cycles) >= limit:
                                return cycles
    return cycles


class SpSplitter:
    """Shallow Stabbing Planes branch-and-propagate solver with exact certificate extraction."""

    def __init__(
        self,
        inst: Monotone1in3Instance,
        timeout_sec: float = DEFAULT_TIMEOUT_SEC,
    ) -> None:
        self.inst = inst
        self.n = inst.n_vars
        self.clauses = inst.clauses
        self.inc = RustIncidence.build(inst)
        self.six_cycles = _find_six_cycles(self.n, self.clauses, self.inc, limit=24)
        self.cut_finder = DualPhiCutFinder(self.n, self.clauses, self.inc)
        self.propagator = BidirectionalNodePropagator(
            self.n, self.clauses, self.inc, self.six_cycles, self.cut_finder
        )

        self.timeout_sec = timeout_sec
        self.deadline = 0.0

        # Telemetry
        self.sp_nodes = 0
        self.sp_branches = 0
        self.f2_fle_leaves = 0
        self.z_farkas_leaves = 0
        self.max_depth = 0
        self.timed_out = False

    def solve(self) -> tuple[str, _RecordedNodeData | None]:
        t0 = time.perf_counter()
        self.deadline = t0 + self.timeout_sec

        root_alg = AlgebraicStateMirror(self.n, record_proof=False)
        ok_init = root_alg.init_from_instance(self.clauses)
        if ok_init:
            ok_peel, _ = peel_gadgets_and_inject_f2(self.clauses, self.inc, root_alg)
            ok_init = ok_peel

        eq_rows: list[tuple[list[tuple[int, int]], int]] = [
            ([(a, 1), (b, 1), (c, 1)], 1) for a, b, c in self.clauses
        ]
        root_state = BidirectionalNodeState(
            n=self.n,
            clauses=self.clauses,
            inc=self.inc,
            alg=root_alg,
            eq_rows=eq_rows,
            ineq_rows=[],
            lifted_const_vars=set(),
            lifted_equiv_pairs=set(),
            lifted_ann_pairs=set(),
            active_sp_hyperplanes=[],
        )

        if not ok_init:
            self.sp_nodes = 1
            self.f2_fle_leaves = 1
            return "UNSAT", _RecordedNodeData(phases=[], kind="F2_FLE_UNSAT")

        res = self._dfs(root_state, depth=0)
        if res is None:
            return ("TIMEOUT" if self.timed_out else "UNRESOLVED"), None
        return "UNSAT", res

    def _dfs(self, state: BidirectionalNodeState, depth: int) -> _RecordedNodeData | None:
        if time.perf_counter() >= self.deadline:
            self.timed_out = True
            return None

        self.sp_nodes += 1
        if depth > self.max_depth:
            self.max_depth = depth

        status, leaf = self.propagator.propagate(
            state,
            depth=depth,
            deadline=self.deadline,
            enable_fle=(depth <= 4),
            enable_z_to_f2=True,
        )
        if status == "F2_UNSAT":
            self.f2_fle_leaves += 1
            return leaf
        if status == "Z_UNSAT":
            self.z_farkas_leaves += 1
            return leaf
        if time.perf_counter() >= self.deadline:
            self.timed_out = True
            return None

        # Choose shallow Stabbing Planes split via bilateral lookahead
        sp_a, sp_b = self._select_sp_split(state, depth)
        if not sp_a:
            return None

        self.sp_branches += 1
        left_state = state.clone_for_branch(sp_a, sp_b, is_left=True)
        # Apply direct algebraic hook on left/right if 1-var or 2-var split!
        self._apply_direct_branch_hook(left_state, sp_a, sp_b, is_left=True)
        left_rec = self._dfs(left_state, depth + 1)
        if left_rec is None:
            return None

        right_state = state.clone_for_branch(sp_a, sp_b, is_left=False)
        self._apply_direct_branch_hook(right_state, sp_a, sp_b, is_left=False)
        right_rec = self._dfs(right_state, depth + 1)
        if right_rec is None:
            return None

        return _RecordedNodeData(
            phases=state.phases,
            kind="SP_BRANCH",
            branch_a=sp_a,
            branch_b=sp_b,
            left_child=left_rec,
            right_child=right_rec,
        )

    def _apply_direct_branch_hook(
        self,
        child_state: BidirectionalNodeState,
        sp_a: list[tuple[int, int]],
        sp_b: int,
        is_left: bool,
    ) -> None:
        """Note: only use algebraic steps that are ALREADY certified from raw F2/Farkas!

        In our certificate, `SP_BRANCH` adds `a^T x <= b` (left) or `(-a)^T x <= -(b+1)` (right)
        to `ineq_rows`. Any resulting F2 constant/annihilator MUST be derived via `ZImplied*ToF2`
        (from that single inequality row `ineq_id = len(ineq_rows) - 1`, with y = {ineq_id: 1}!).
        """
        ineq_id = len(child_state.ineq_rows) - 1
        alg = child_state.alg

        if len(sp_a) == 1:
            v, c = sp_a[0]
            if c == 1 and sp_b == 0:
                val = 0 if is_left else 1
                # Certified directly by ineq_id: x_v <= 0 (left) or -x_v <= -1 (right)!
                child_state.phases.append({
                    "z_to_f2": [{
                        "kind": "ZImpliedConstToF2",
                        "v": v,
                        "val": val,
                        "farkas": ({}, {ineq_id: Fraction(1)}),
                    }],
                    "fle_elims": [],
                    "f2_to_z": [],
                })
                alg.add_const(v, val, 0)
        elif len(sp_a) == 2:
            (u, cu), (v, cv) = sp_a[0], sp_a[1]
            if cu == 1 and cv == 1 and sp_b == 1:
                if is_left:
                    # x_u + x_v <= 1 => x_u * x_v = 0
                    child_state.phases.append({
                        "z_to_f2": [{
                            "kind": "ZImpliedAnnToF2",
                            "u": u,
                            "v": v,
                            "farkas": ({}, {ineq_id: Fraction(1)}),
                        }],
                        "fle_elims": [],
                        "f2_to_z": [],
                    })
                    alg.set_ann_raw(u, v)
                else:
                    # -(x_u + x_v) <= -2 => x_u = 1 and x_v = 1!
                    child_state.phases.append({
                        "z_to_f2": [
                            {
                                "kind": "ZImpliedConstToF2",
                                "v": u,
                                "val": 1,
                                "farkas": ({}, {ineq_id: Fraction(1)}),
                            },
                            {
                                "kind": "ZImpliedConstToF2",
                                "v": v,
                                "val": 1,
                                "farkas": ({}, {ineq_id: Fraction(1)}),
                            },
                        ],
                        "fle_elims": [],
                        "f2_to_z": [],
                    })
                    alg.add_const(u, 1, 0)
                    alg.add_const(v, 1, 0)
            elif cu == 1 and cv == -1 and sp_b == 0:
                if not is_left:
                    # -(x_u - x_v) <= -1 => -x_u + x_v <= -1 => x_u = 1, x_v = 0!
                    child_state.phases.append({
                        "z_to_f2": [
                            {
                                "kind": "ZImpliedConstToF2",
                                "v": u,
                                "val": 1,
                                "farkas": ({}, {ineq_id: Fraction(1)}),
                            },
                            {
                                "kind": "ZImpliedConstToF2",
                                "v": v,
                                "val": 0,
                                "farkas": ({}, {ineq_id: Fraction(1)}),
                            },
                        ],
                        "fle_elims": [],
                        "f2_to_z": [],
                    })
                    alg.add_const(u, 1, 0)
                    alg.add_const(v, 0, 0)
        elif not is_left:
            # Right branch sum(sp_a) >= sp_b + 1: if sum of positive coeffs == sp_b + 1 (all vars forced 1), etc.
            pos_sum = sum(c for _, c in sp_a if c > 0)
            if all(c == 1 for _, c in sp_a) and sp_b + 1 == len(sp_a):
                # sum x_v >= len(sp_a) => all x_v = 1
                z_list = [
                    {
                        "kind": "ZImpliedConstToF2",
                        "v": v,
                        "val": 1,
                        "farkas": ({}, {ineq_id: Fraction(1)}),
                    }
                    for v, _ in sp_a
                ]
                child_state.phases.append({"z_to_f2": z_list, "fle_elims": [], "f2_to_z": []})
                for v, _ in sp_a:
                    alg.add_const(v, 1, 0)
            elif pos_sum == sp_b + 1 and all(c > 0 for _, c in sp_a):
                pass

    def _select_sp_split(
        self,
        state: BidirectionalNodeState,
        depth: int,
    ) -> tuple[list[tuple[int, int]], int]:
        """Generate candidate SP splits (1-var, 2-var ann/diff, 6-cycle, Dual-phi/MIR) and score via bilateral lookahead."""
        alg = state.alg
        n = self.n
        clauses = self.clauses
        inc = self.inc
        x_lp = state.lp.last_x_orig if (state.lp is not None and state.lp.last_x_orig is not None) else [1.0 / 3.0] * n

        # Active variable degrees (in clauses not yet satisfied by a 1)
        active_deg = [0] * n
        for a, b, c in clauses:
            fa, fb, fc = alg.fixed[a], alg.fixed[b], alg.fixed[c]
            if fa == 1 or fb == 1 or fc == 1:
                continue
            if fa is None:
                active_deg[a] += 1
            if fb is None:
                active_deg[b] += 1
            if fc is None:
                active_deg[c] += 1

        unfixed = [v for v in range(n) if alg.fixed[v] is None]
        if not unfixed:
            return [], 0
        unfixed.sort(key=lambda v: (-active_deg[v], -inc.degrees[v], abs(x_lp[v] - 0.5), v))

        candidates: list[tuple[str, list[tuple[int, int]], int]] = []
        used_sigs = state.active_sp_sigs

        def _add_cand(kind: str, sp_a: list[tuple[int, int]], sp_b: int, require_lp_cut: bool = False) -> None:
            norm_a = sorted((v, c) for v, c in sp_a if c != 0)
            if not norm_a:
                return
            sig = (tuple(norm_a), sp_b)
            if sig in used_sigs:
                return
            if require_lp_cut:
                val = sum(c * x_lp[v] for v, c in norm_a)
                if not (sp_b + 0.05 < val < sp_b + 0.95):
                    return
            candidates.append((kind, norm_a, sp_b))

        # 1. Top 1-var candidates
        for v in unfixed[:6]:
            _add_cand("1var", [(v, 1)], 0, require_lp_cut=False)

        # 2. Top 2-var annihilator & difference splits (2-hop or co-active high degree pairs)
        pair_seen: set[tuple[int, int]] = set()
        for u in unfixed[:6]:
            for c_idx, _ in inc.var_clauses[u]:
                for mid in clauses[c_idx]:
                    if mid == u or alg.fixed[mid] is not None:
                        continue
                    for c2, _ in inc.var_clauses[mid]:
                        for w in clauses[c2]:
                            if w == u or w == mid or alg.fixed[w] is not None:
                                continue
                            key = (u, w) if u < w else (w, u)
                            if key in pair_seen:
                                continue
                            pair_seen.add(key)
                            if not ((alg.ann[u] >> w) & 1):
                                _add_cand("2var_ann", [(key[0], 1), (key[1], 1)], 1, require_lp_cut=False)
                            _add_cand("2var_diff", [(u, 1), (w, -1)], 0, require_lp_cut=True)
                            if len(pair_seen) >= 5:
                                break
                        if len(pair_seen) >= 5:
                            break
                    if len(pair_seen) >= 5:
                        break
                if len(pair_seen) >= 5:
                    break

        # 3. 6-cycle core split (especially at shallow depths where LP symmetry holds)
        if depth <= 6 and self.six_cycles:
            best_cyc = None
            best_cyc_score = -1
            for cyc in self.six_cycles[:12]:
                unf = sum(1 for v in cyc if alg.fixed[v] is None)
                if unf >= 4:
                    sc = sum(active_deg[v] for v in cyc)
                    if sc > best_cyc_score:
                        best_cyc_score = sc
                        best_cyc = cyc
            if best_cyc is not None:
                s_val = sum(x_lp[v] for v in best_cyc)
                b_cyc = max(1, min(2, math.floor(s_val)))
                if abs(s_val - round(s_val)) < 0.08 and b_cyc == round(s_val):
                    b_cyc = max(1, b_cyc - 1)
                _add_cand("6cycle", [(v, 1) for v in best_cyc], b_cyc, require_lp_cut=True)

        # 4. LP-basis MIR & Dual-phi coordinate descent splits
        if state.lp is not None:
            for a_d, b_val, _tens in self.cut_finder.extract_lp_basis_hyperplanes(state.lp, max_rows=3):
                _add_cand("lp_mir", list(a_d.items()), b_val, require_lp_cut=True)
        if depth <= 4:
            tens, phi_cands = self.cut_finder.run_dual_phi_cd(x_lp, alg.fixed, seed=depth + 17, n_starts=2, max_sweeps=2)
            if tens > self.propagator.max_dual_phi_tension:
                self.propagator.max_dual_phi_tension = tens
            for a_d, b_val, _t in phi_cands[:2]:
                _add_cand("dual_phi", list(a_d.items()), b_val, require_lp_cut=True)

        if not candidates:
            for v in unfixed:
                _add_cand("1var", [(v, 1)], 0, require_lp_cut=False)
                if candidates:
                    break
        if not candidates:
            return [], 0

        # Bilateral lookahead scoring
        base_fixed = sum(1 for v in alg.fixed if v is not None)
        base_pivs = len(alg.pivot_cols)

        best_score = (-1, -1, -1.0)
        best_split = candidates[0]

        for kind, sp_a, sp_b in candidates[:12]:
            if time.perf_counter() >= self.deadline:
                break
            score_l, unsat_l = self._probe_branch_progress(alg, sp_a, sp_b, is_left=True, base_fixed=base_fixed, base_pivs=base_pivs)
            score_r, unsat_r = self._probe_branch_progress(alg, sp_a, sp_b, is_left=False, base_fixed=base_fixed, base_pivs=base_pivs)

            # Immediate early closure wins!
            if unsat_l and unsat_r:
                return sp_a, sp_b
            if unsat_l or unsat_r:
                # Prefer splits that immediately close one side AND make progress on the other
                surv = score_r if unsat_l else score_l
                cand_score = (1_000_000 + surv, surv, 1.0)
                if cand_score > best_score:
                    best_score = cand_score
                    best_split = (kind, sp_a, sp_b)
                continue

            lo = min(score_l, score_r)
            hi = max(score_l, score_r)
            # Slight tie-break bonus for multi-var cuts that shatter symmetry
            kind_bonus = 0.3 if kind in ("2var_ann", "6cycle", "lp_mir", "dual_phi") else 0.0
            cand_score = (lo, hi, kind_bonus)
            if cand_score > best_score:
                best_score = cand_score
                best_split = (kind, sp_a, sp_b)

        return best_split[1], best_split[2]

    def _probe_branch_progress(
        self,
        alg: AlgebraicStateMirror,
        sp_a: list[tuple[int, int]],
        sp_b: int,
        is_left: bool,
        base_fixed: int,
        base_pivs: int,
    ) -> tuple[int, bool]:
        p_alg = alg.clone(record_proof=False)
        if len(sp_a) == 1:
            v, c = sp_a[0]
            if c == 1 and sp_b == 0:
                if not p_alg.add_const(v, 0 if is_left else 1, 0):
                    return 1000, True
        elif len(sp_a) == 2:
            (u, cu), (v, cv) = sp_a[0], sp_a[1]
            if cu == 1 and cv == 1 and sp_b == 1:
                if is_left:
                    p_alg.set_ann_raw(u, v)
                else:
                    if not (p_alg.add_const(u, 1, 0) and p_alg.add_const(v, 1, 0)):
                        return 1000, True
            elif cu == 1 and cv == -1 and sp_b == 0 and not is_left:
                if not (p_alg.add_const(u, 1, 0) and p_alg.add_const(v, 0, 0)):
                    return 1000, True
        elif not is_left and all(c == 1 for _, c in sp_a) and sp_b + 1 == len(sp_a):
            for v, _ in sp_a:
                if not p_alg.add_const(v, 1, 0):
                    return 1000, True

        ok = p_alg.close(self.clauses, self.inc, s_poly_budget=4 * (len(self.clauses) + 1))
        if not ok:
            return 1000, True
        dfix = sum(1 for v in p_alg.fixed if v is not None) - base_fixed
        dpiv = len(p_alg.pivot_cols) - base_pivs
        return dfix * 4 + max(0, dpiv), False


# ---------------------------------------------------------------------------
# 6. Lazy Exact Certificate Materializer (`key1_sp_certificate_v1`)
# ---------------------------------------------------------------------------


def _find_or_build_bin_eq_id(
    alg: AlgebraicStateMirror,
    u: int,
    v: int,
    target_rhs: int,
) -> int:
    """Return lemma_id in `alg` for `x_u ^ x_v = target_rhs`, emitting an `F2Xor` if needed."""
    target_mask = (1 << u) | (1 << v)
    pu = alg.pivots.get(u)
    if pu is not None and pu.mask == target_mask and (pu.rhs & 1) == target_rhs:
        return pu.lemma_id
    pv = alg.pivots.get(v)
    if pv is not None and pv.mask == target_mask and (pv.rhs & 1) == target_rhs:
        return pv.lemma_id
    if pu is not None and pv is not None:
        if (pu.mask ^ pv.mask) == target_mask and ((pu.rhs ^ pv.rhs) & 1) == target_rhs:
            return alg._push_lin_step({"kind": "F2Xor", "lhs": pu.lemma_id, "rhs": pv.lemma_id})

    # Fallback: general RREF reduction of target_mask against pivots
    rem = target_mask
    rhs_acc = 0
    acc_lid: int | None = None
    while rem & alg.pivot_mask:
        lsb = (rem & alg.pivot_mask) & -(rem & alg.pivot_mask)
        pcol = lsb.bit_length() - 1
        prow = alg.pivots[pcol]
        rem ^= prow.mask
        rhs_acc ^= prow.rhs & 1
        if acc_lid is None:
            acc_lid = prow.lemma_id
        else:
            acc_lid = alg._push_lin_step({"kind": "F2Xor", "lhs": acc_lid, "rhs": prow.lemma_id})
    if rem == 0 and rhs_acc == (target_rhs & 1) and acc_lid is not None:
        return acc_lid
    raise RuntimeError(f"Could not locate F2 binary eq ({u}, {v}, {target_rhs}) in RREF")


def build_key1_certificate(
    inst: Monotone1in3Instance,
    rec_root: _RecordedNodeData,
    inc: RustIncidence | None = None,
) -> dict[str, Any]:
    """Materialize a complete, self-contained `key1_sp_certificate_v1` JSON-serializable dict."""
    n = inst.n_vars
    clauses = inst.clauses
    if inc is None:
        inc = RustIncidence.build(inst)

    root_alg = AlgebraicStateMirror(n, record_proof=True)
    ok_init = root_alg.init_from_instance(clauses)
    if ok_init:
        peel_gadgets_and_inject_f2(clauses, inc, root_alg)
    init_steps = list(root_alg.proof_steps)

    max_int_bits = 1
    max_farkas_bits = 1

    def _track_farkas_bits(u_map: dict[int, Fraction], y_map: dict[int, Fraction]) -> dict[str, Any]:
        nonlocal max_farkas_bits
        u_list = []
        for eid, val in sorted(u_map.items()):
            if val != 0:
                max_farkas_bits = max(max_farkas_bits, abs(val.numerator).bit_length(), val.denominator.bit_length())
                u_list.append(_frac_to_triple(eid, val))
        y_list = []
        for iid, val in sorted(y_map.items()):
            if val > 0:
                max_farkas_bits = max(max_farkas_bits, abs(val.numerator).bit_length(), val.denominator.bit_length())
                y_list.append(_frac_to_triple(iid, val))
        return {"u": u_list, "y": y_list}

    def _materialize(rec: _RecordedNodeData, alg_in: AlgebraicStateMirror, is_root: bool) -> dict[str, Any]:
        nonlocal max_int_bits
        alg = alg_in.clone(record_proof=True)
        alg.proof_steps = list(init_steps) if is_root else []
        phases_out: list[dict[str, Any]] = []

        for p_idx, ph in enumerate(rec.phases):
            step_start = 0 if (is_root and p_idx == 0) else len(alg.proof_steps)

            # 1. Inject ZImplied*ToF2 steps
            for zstep in ph["z_to_f2"]:
                zk = zstep["kind"]
                if zk == "ZImpliedConstToF2":
                    v, val = zstep["v"], zstep["val"]
                    f_dict = _track_farkas_bits(*zstep["farkas"])
                    lid = alg._push_lin_step({"kind": "ZImpliedConstToF2", "v": v, "val": val, "farkas": f_dict})
                    alg.add_const(v, val, lid)
                elif zk == "ZImpliedAnnToF2":
                    u, v = zstep["u"], zstep["v"]
                    f_dict = _track_farkas_bits(*zstep["farkas"])
                    alg._push_ann_step({"kind": "ZImpliedAnnToF2", "u": u, "v": v, "farkas": f_dict})
                    alg.set_ann_raw(u, v)
                elif zk == "ZImpliedEqualityToF2":
                    a_pairs = zstep["a"]
                    k_val = zstep["k"]
                    for _av, ac in a_pairs:
                        max_int_bits = max(max_int_bits, abs(ac).bit_length())
                    max_int_bits = max(max_int_bits, abs(k_val).bit_length())
                    f_up = _track_farkas_bits(*zstep["farkas_up"])
                    f_lo = _track_farkas_bits(*zstep["farkas_lo"])
                    eq_vars = [v for v, c in a_pairs if c & 1]
                    step_obj = {
                        "kind": "ZImpliedEqualityToF2",
                        "a": [[v, c] for v, c in a_pairs],
                        "k": k_val,
                        "farkas_up": f_up,
                        "farkas_lo": f_lo,
                    }
                    alg.add_external_f2_eq(eq_vars, k_val & 1, step=step_obj)

            # 2. Run close()
            if not alg.inconsistent:
                alg.close(clauses, inc)

            # 3. Replay FLE eliminations with full parent context
            for fv, fval in ph["fle_elims"]:
                if alg.inconsistent or alg.fixed[fv] is not None:
                    continue
                sub = alg.clone(record_proof=True)
                sub.proof_steps = []
                assumed_id = alg.next_lemma_id
                sub.next_lemma_id = assumed_id + 1
                sub.add_const(fv, 1 - fval, assumed_id)
                sub.close(clauses, inc)
                if not sub.inconsistent:
                    raise RuntimeError(f"FailedLiteralElim replay failed on v={fv}")
                fle_lid = alg._push_lin_step({
                    "kind": "FailedLiteralElim",
                    "v": fv,
                    "forced_val": fval,
                    "sub_steps": list(sub.proof_steps),
                })
                alg.add_const(fv, fval, fle_lid)
                alg.close(clauses, inc)

            # 4. Build f2_to_z_lifts using exact lemma_ids
            f2_to_z_out: list[dict[str, Any]] = []
            for lift in ph["f2_to_z"]:
                lk = lift[0]
                if lk == "const":
                    _, v, val = lift
                    cid = alg.const_lemma_id[v]
                    if cid is None:
                        raise RuntimeError(f"Missing const_lemma_id for v={v}")
                    f2_to_z_out.append({"kind": "F2ConstToZ", "lemma_id": cid, "v": v, "val": val})
                elif lk == "equiv":
                    _, u, v, eq_rhs = lift
                    eq_id = _find_or_build_bin_eq_id(alg, u, v, eq_rhs)
                    f2_to_z_out.append({"kind": "F2EquivToZ", "eq_id": eq_id, "u": u, "v": v, "rhs": eq_rhs})
                elif lk == "ann":
                    _, u, v = lift
                    f2_to_z_out.append({"kind": "F2AnnToZ", "u": u, "v": v})
                elif lk == "clique":
                    _, vars_tup = lift
                    f2_to_z_out.append({"kind": "F2CliqueToZ", "vars": list(vars_tup)})

            f2_steps_out = alg.proof_steps[step_start:]
            phases_out.append({
                "f2_steps": f2_steps_out,
                "f2_to_z_lifts": f2_to_z_out,
            })

        if is_root and not phases_out and init_steps:
            phases_out.append({
                "f2_steps": list(init_steps),
                "f2_to_z_lifts": [],
            })

        node_dict: dict[str, Any] = {
            "kind": rec.kind,
            "phases": phases_out,
        }
        if rec.kind == "Z_FARKAS_UNSAT":
            assert rec.farkas_leaf is not None
            node_dict["farkas"] = _track_farkas_bits(*rec.farkas_leaf)
        elif rec.kind == "SP_BRANCH":
            assert rec.branch_a is not None and rec.branch_b is not None
            assert rec.left_child is not None and rec.right_child is not None
            for _v, c in rec.branch_a:
                max_int_bits = max(max_int_bits, abs(c).bit_length())
            max_int_bits = max(max_int_bits, abs(rec.branch_b).bit_length())
            node_dict["a"] = [[v, c] for v, c in rec.branch_a]
            node_dict["b"] = int(rec.branch_b)
            node_dict["left"] = _materialize(rec.left_child, alg, False)
            node_dict["right"] = _materialize(rec.right_child, alg, False)

        return node_dict

    root_dict = _materialize(rec_root, root_alg, True)
    return {
        "format": "key1_sp_certificate_v1",
        "n_vars": n,
        "m_clauses": len(clauses),
        "max_int_bits": max_int_bits,
        "max_farkas_int_bits": max_farkas_bits,
        "root": root_dict,
    }


# ---------------------------------------------------------------------------
# 7. Independent Exact Certificate Verifier (`verify_key1_certificate`)
# ---------------------------------------------------------------------------


def _verify_f2_step_sequence(
    n: int,
    clauses: Sequence[tuple[int, int, int]],
    steps: Sequence[dict[str, Any]],
    lin_lemmas: list[tuple[int, int]],
    ann: list[int],
    eq_rows: Sequence[tuple[list[tuple[int, int]], int]],
    ineq_rows: Sequence[tuple[list[tuple[int, int]], int]],
    max_int_bits: int,
    allow_bridge_steps: bool = True,
) -> tuple[bool, bool, str]:
    """Replay and verify F2/FLE/Bridge steps in exact integer/Fraction arithmetic.

    Returns `(ok, derived_contradiction, err_msg)`.
    """
    if not isinstance(steps, (list, tuple)):
        return False, False, "steps must be list or tuple"

    m = len(clauses)
    derived = False

    def _get_int(d: dict[str, Any], key: str) -> int | None:
        val = d.get(key)
        return val if type(val) is int else None

    def _is_const(mask: int, rhs: int, v: int, val: int) -> bool:
        return rhs == val and mask == (1 << v)

    def _is_pair(mask: int, rhs: int, u: int, v: int, target_rhs: int) -> bool:
        return u != v and rhs == target_rhs and mask == ((1 << u) | (1 << v))

    for idx, step in enumerate(steps):
        if not isinstance(step, dict) or "kind" not in step:
            return False, False, f"step {idx}: missing kind"
        kind = step["kind"]

        if kind == "ClauseF2Axiom":
            c_idx = _get_int(step, "c_idx")
            if c_idx is None or c_idx < 0 or c_idx >= m:
                return False, False, f"step {idx}: bad clause {c_idx!r}"
            a, b, c = clauses[c_idx]
            mask = (1 << a) ^ (1 << b) ^ (1 << c)
            if mask == 0:
                derived = True
            lin_lemmas.append((mask, 1))
        elif kind == "F2Xor":
            lid = _get_int(step, "lhs")
            rid = _get_int(step, "rhs")
            if lid is None or rid is None or lid < 0 or rid < 0 or lid >= len(lin_lemmas) or rid >= len(lin_lemmas):
                return False, False, f"step {idx}: bad F2Xor refs {lid!r},{rid!r}"
            lm, lr = lin_lemmas[lid]
            rm, rr = lin_lemmas[rid]
            nm, nr = lm ^ rm, lr ^ rr
            if nm == 0 and nr == 1:
                derived = True
            lin_lemmas.append((nm, nr))
        elif kind == "ClauseAnnihilator":
            c_idx = _get_int(step, "c_idx")
            u = _get_int(step, "u")
            v = _get_int(step, "v")
            if (
                c_idx is None or u is None or v is None
                or c_idx < 0 or c_idx >= m or u == v or u < 0 or u >= n or v < 0 or v >= n
            ):
                return False, False, f"step {idx}: invalid ClauseAnnihilator"
            cl = clauses[c_idx]
            if u not in cl or v not in cl:
                return False, False, f"step {idx}: literals {u},{v} not in clause {c_idx}"
            ann[u] |= 1 << v
            ann[v] |= 1 << u
        elif kind == "DupLiteralZero":
            c_idx = _get_int(step, "c_idx")
            v = _get_int(step, "v")
            if (
                c_idx is None or v is None
                or c_idx < 0 or c_idx >= m or v < 0 or v >= n or clauses[c_idx].count(v) < 2
            ):
                return False, False, f"step {idx}: bad DupLiteralZero"
            lin_lemmas.append((1 << v, 0))
        elif kind == "TripleLiteralContradiction":
            c_idx = _get_int(step, "c_idx")
            if c_idx is None or c_idx < 0 or c_idx >= m:
                return False, False, f"step {idx}: bad clause {c_idx!r}"
            a, b, c = clauses[c_idx]
            if not (a == b == c):
                return False, False, f"step {idx}: not triple literal"
            derived = True
            lin_lemmas.append((0, 1))
        elif kind == "EquivAnnihilatorZero":
            eq_id = _get_int(step, "eq_id")
            u = _get_int(step, "u")
            v = _get_int(step, "v")
            if (
                eq_id is None or u is None or v is None
                or u < 0 or u >= n or v < 0 or v >= n
                or eq_id < 0 or eq_id >= len(lin_lemmas)
                or not _is_pair(*lin_lemmas[eq_id], u, v, 0)
            ):
                return False, False, f"step {idx}: bad EquivAnnihilatorZero"
            if not ((ann[u] >> v) & 1):
                return False, False, f"step {idx}: missing ann in EquivAnnihilatorZero"
            lin_lemmas.append((1 << u, 0))
        elif kind == "ConstOneAnnihilator":
            cid = _get_int(step, "const_id")
            u = _get_int(step, "u")
            v = _get_int(step, "v")
            if (
                cid is None or u is None or v is None
                or u < 0 or u >= n or v < 0 or v >= n
                or cid < 0 or cid >= len(lin_lemmas)
                or not _is_const(*lin_lemmas[cid], u, 1)
            ):
                return False, False, f"step {idx}: bad ConstOneAnnihilator"
            if not ((ann[u] >> v) & 1):
                return False, False, f"step {idx}: missing ann in ConstOneAnnihilator"
            lin_lemmas.append((1 << v, 0))
        elif kind == "SubstAnnihilator":
            eq_id = _get_int(step, "eq_id")
            u = _get_int(step, "u")
            v = _get_int(step, "v")
            w = _get_int(step, "w")
            if (
                eq_id is None or u is None or v is None or w is None
                or u < 0 or u >= n or v < 0 or v >= n or w < 0 or w >= n
                or v == w or u == w
                or eq_id < 0 or eq_id >= len(lin_lemmas)
                or not _is_pair(*lin_lemmas[eq_id], u, v, 0)
            ):
                return False, False, f"step {idx}: bad SubstAnnihilator"
            if not ((ann[u] >> w) & 1):
                return False, False, f"step {idx}: missing ann in SubstAnnihilator"
            ann[v] |= 1 << w
            ann[w] |= 1 << v
        elif kind == "ClauseMulAllZero":
            c_idx = _get_int(step, "c_idx")
            w = _get_int(step, "w")
            if c_idx is None or w is None or c_idx < 0 or c_idx >= m or w < 0 or w >= n:
                return False, False, f"step {idx}: bad ClauseMulAllZero"
            a, b, c = clauses[c_idx]
            if not (((ann[w] >> a) & 1) and ((ann[w] >> b) & 1) and ((ann[w] >> c) & 1)):
                return False, False, f"step {idx}: missing annihilators in ClauseMulAllZero"
            lin_lemmas.append((1 << w, 0))
        elif kind == "Deg3TransitivityAnnihilator":
            c_idx = _get_int(step, "c_idx")
            w = _get_int(step, "w")
            c_lit = _get_int(step, "c_lit")
            z = _get_int(step, "z")
            if (
                c_idx is None or w is None or c_lit is None or z is None
                or c_idx < 0 or c_idx >= m
                or w < 0 or w >= n or c_lit < 0 or c_lit >= n or z < 0 or z >= n
                or w == z
            ):
                return False, False, f"step {idx}: bad Deg3TransitivityAnnihilator"
            cl = clauses[c_idx]
            if c_lit not in cl or not ((ann[c_lit] >> z) & 1):
                return False, False, f"step {idx}: bad Deg3TransitivityAnnihilator lit/ann"
            for lit in cl:
                if lit != c_lit and not ((ann[w] >> lit) & 1):
                    return False, False, f"step {idx}: missing ann ({w},{lit}) in Deg3"
            ann[w] |= 1 << z
            ann[z] |= 1 << w
        elif kind == "NegEquivClauseZero":
            c_idx = _get_int(step, "c_idx")
            eq_id = _get_int(step, "eq_id")
            c_lit = _get_int(step, "c_lit")
            if (
                c_idx is None or eq_id is None or c_lit is None
                or c_idx < 0 or c_idx >= m or c_lit < 0 or c_lit >= n
                or eq_id < 0 or eq_id >= len(lin_lemmas)
            ):
                return False, False, f"step {idx}: bad NegEquivClauseZero refs"
            cl = clauses[c_idx]
            others = []
            found = False
            for lit in cl:
                if lit == c_lit and not found:
                    found = True
                else:
                    others.append(lit)
            if not found or len(others) != 2 or not _is_pair(*lin_lemmas[eq_id], others[0], others[1], 1):
                return False, False, f"step {idx}: bad NegEquivClauseZero"
            lin_lemmas.append((1 << c_lit, 0))
        elif kind == "UnitOneForcesZero":
            c_idx = _get_int(step, "c_idx")
            cid = _get_int(step, "const_id")
            u = _get_int(step, "u")
            target = _get_int(step, "target")
            if (
                c_idx is None or cid is None or u is None or target is None
                or c_idx < 0 or c_idx >= m or cid < 0 or cid >= len(lin_lemmas)
                or u < 0 or u >= n or target < 0 or target >= n
            ):
                return False, False, f"step {idx}: bad UnitOneForcesZero refs"
            cl = clauses[c_idx]
            if not _is_const(*lin_lemmas[cid], u, 1) or u not in cl or target not in cl or u == target:
                return False, False, f"step {idx}: invalid UnitOneForcesZero"
            lin_lemmas.append((1 << target, 0))
        elif kind == "UnitTwoZerosForceOne":
            c_idx = _get_int(step, "c_idx")
            z1_id = _get_int(step, "z1_id")
            z2_id = _get_int(step, "z2_id")
            target = _get_int(step, "target")
            if (
                c_idx is None or z1_id is None or z2_id is None or target is None
                or c_idx < 0 or c_idx >= m or target < 0 or target >= n
                or z1_id < 0 or z2_id < 0 or z1_id >= len(lin_lemmas) or z2_id >= len(lin_lemmas)
            ):
                return False, False, f"step {idx}: bad UnitTwoZerosForceOne refs"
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
                or not _is_const(*lin_lemmas[z1_id], others[0], 0)
                or not _is_const(*lin_lemmas[z2_id], others[1], 0)
            ):
                return False, False, f"step {idx}: bad UnitTwoZerosForceOne"
            lin_lemmas.append((1 << target, 1))
        elif kind == "UnitAllZeroContradiction":
            c_idx = _get_int(step, "c_idx")
            z1_id = _get_int(step, "z1_id")
            z2_id = _get_int(step, "z2_id")
            z3_id = _get_int(step, "z3_id")
            if (
                c_idx is None or z1_id is None or z2_id is None or z3_id is None
                or c_idx < 0 or c_idx >= m or max(z1_id, z2_id, z3_id) >= len(lin_lemmas) or min(z1_id, z2_id, z3_id) < 0
            ):
                return False, False, f"step {idx}: bad UnitAllZeroContradiction refs"
            a, b, c = clauses[c_idx]
            if not (_is_const(*lin_lemmas[z1_id], a, 0) and _is_const(*lin_lemmas[z2_id], b, 0) and _is_const(*lin_lemmas[z3_id], c, 0)):
                return False, False, f"step {idx}: UnitAllZeroContradiction not satisfied"
            derived = True
            lin_lemmas.append((0, 1))
        elif kind == "UnitTwoOnesContradiction":
            c_idx = _get_int(step, "c_idx")
            o1_id = _get_int(step, "o1_id")
            o2_id = _get_int(step, "o2_id")
            if (
                c_idx is None or o1_id is None or o2_id is None
                or c_idx < 0 or c_idx >= m or o1_id < 0 or o2_id < 0 or max(o1_id, o2_id) >= len(lin_lemmas)
            ):
                return False, False, f"step {idx}: bad UnitTwoOnesContradiction refs"
            ones = sum(
                1 for lit in clauses[c_idx]
                if _is_const(*lin_lemmas[o1_id], lit, 1) or _is_const(*lin_lemmas[o2_id], lit, 1)
            )
            if ones < 2:
                return False, False, f"step {idx}: fewer than 2 ones in UnitTwoOnesContradiction"
            derived = True
            lin_lemmas.append((0, 1))
        elif kind == "LocalClusterF2Axiom":
            subclusters = step.get("subclusters")
            core_vars = step.get("core_vars")
            const_refs = step.get("const_refs")
            eq_vars = step.get("eq_vars")
            rhs_raw = step.get("rhs")
            if (
                not isinstance(subclusters, (list, tuple))
                or not isinstance(core_vars, (list, tuple))
                or not isinstance(const_refs, (list, tuple))
                or not isinstance(eq_vars, (list, tuple))
                or type(rhs_raw) is not int
                or rhs_raw not in (0, 1)
            ):
                return False, False, f"step {idx}: malformed LocalClusterF2Axiom"
            rhs = rhs_raw

            if len(core_vars) > 4:
                return False, False, f"step {idx}: core_vars len > 4"
            core_set: set[int] = set()
            for cv in core_vars:
                if type(cv) is not int or cv < 0 or cv >= n or cv in core_set:
                    return False, False, f"step {idx}: invalid/dup core_var {cv!r}"
                core_set.add(cv)

            fixed_map: list[tuple[int, int]] = []
            const_set: set[int] = set()
            for cref in const_refs:
                if not isinstance(cref, (list, tuple)) or len(cref) != 3:
                    return False, False, f"step {idx}: malformed const_ref"
                v, val, lid = cref[0], cref[1], cref[2]
                if (
                    type(v) is not int or type(val) is not int or type(lid) is not int
                    or v < 0 or v >= n or val not in (0, 1) or v in const_set or v in core_set
                    or lid < 0 or lid >= len(lin_lemmas)
                    or not _is_const(*lin_lemmas[lid], v, val)
                ):
                    return False, False, f"step {idx}: invalid const_ref in LocalClusterF2Axiom"
                const_set.add(v)
                fixed_map.append((v, val))

            eq_set: set[int] = set()
            for ev in eq_vars:
                if type(ev) is not int or ev < 0 or ev >= n or ev in eq_set or ev not in (core_set | const_set):
                    return False, False, f"step {idx}: invalid/unbounded eq_var {ev!r}"
                eq_set.add(ev)

            if not subclusters:
                return False, False, f"step {idx}: empty subclusters"
            parsed_subs: list[tuple[list[int], list[int]]] = []
            for sc in subclusters:
                if not isinstance(sc, (list, tuple)) or len(sc) != 2:
                    return False, False, f"step {idx}: malformed subcluster"
                cids, aux = sc[0], sc[1]
                if not isinstance(cids, (list, tuple)) or not isinstance(aux, (list, tuple)) or not cids:
                    return False, False, f"step {idx}: malformed/empty subcluster cids/aux"
                if len(aux) > 8:
                    return False, False, f"step {idx}: subcluster aux len > 8"
                aux_set: set[int] = set()
                for av in aux:
                    if (
                        type(av) is not int or av < 0 or av >= n or av in aux_set
                        or av in core_set or av in const_set or av in eq_set
                    ):
                        return False, False, f"step {idx}: invalid/overlapping aux var {av!r}"
                    aux_set.add(av)
                allowed_vars = core_set | const_set | aux_set
                seen_cids: set[int] = set()
                for cid in cids:
                    if type(cid) is not int or cid < 0 or cid >= m or cid in seen_cids:
                        return False, False, f"step {idx}: bad/dup clause {cid!r}"
                    seen_cids.add(cid)
                    ca, cb, cc = clauses[cid]
                    if ca not in allowed_vars or cb not in allowed_vars or cc not in allowed_vars:
                        return False, False, f"step {idx}: clause {cid} var outside core/const/aux"
                parsed_subs.append((list(cids), list(aux)))

            assign = [2] * n
            for v, val in fixed_map:
                assign[v] = val
            n_core = len(core_vars)
            for mask in range(1 << n_core):
                for ci, cv in enumerate(core_vars):
                    assign[cv] = (mask >> ci) & 1
                all_sub_sat = True
                for cids, aux in parsed_subs:
                    na = len(aux)
                    sub_sat = False
                    for amask in range(1 << na):
                        for ai, av in enumerate(aux):
                            assign[av] = (amask >> ai) & 1
                        ok = True
                        for cid in cids:
                            a, b, c = clauses[cid]
                            va, vb, vc = assign[a], assign[b], assign[c]
                            if va > 1 or vb > 1 or vc > 1 or (va + vb + vc) != 1:
                                ok = False
                                break
                        if ok:
                            sub_sat = True
                            break
                    for av in aux:
                        assign[av] = 2
                    if not sub_sat:
                        all_sub_sat = False
                        break
                if all_sub_sat:
                    parity = 0
                    for ev in eq_vars:
                        val = assign[ev]
                        if val > 1:
                            return False, False, f"step {idx}: eq_var unassigned"
                        parity ^= val
                    if parity != rhs:
                        return False, False, f"step {idx}: LocalClusterF2Axiom violated"
            eq_mask = 0
            for ev in eq_vars:
                eq_mask ^= 1 << ev
            if eq_mask == 0 and rhs == 1:
                derived = True
            lin_lemmas.append((eq_mask, rhs))
        elif kind == "FailedLiteralElim":
            if not allow_bridge_steps:
                return False, False, f"step {idx}: nested FailedLiteralElim disallowed"
            v = _get_int(step, "v")
            forced_val = _get_int(step, "forced_val")
            sub_steps = step.get("sub_steps")
            if v is None or forced_val is None or not isinstance(sub_steps, (list, tuple)):
                return False, False, f"step {idx}: malformed FailedLiteralElim"
            if v < 0 or v >= n or forced_val not in (0, 1):
                return False, False, f"step {idx}: bad FailedLiteralElim var/val"
            sub_lin = list(lin_lemmas)
            sub_ann = list(ann)
            sub_lin.append((1 << v, 1 - forced_val))
            ok_sub, sub_derived, err_sub = _verify_f2_step_sequence(
                n, clauses, sub_steps, sub_lin, sub_ann, eq_rows, ineq_rows, max_int_bits, allow_bridge_steps=False
            )
            if not ok_sub or not sub_derived:
                return False, False, f"step {idx}: FailedLiteralElim subproof invalid: {err_sub}"
            lin_lemmas.append((1 << v, forced_val))
        elif allow_bridge_steps and kind == "ZImpliedConstToF2":
            v = _get_int(step, "v")
            val = _get_int(step, "val")
            farkas = step.get("farkas")
            if (
                v is None or val is None
                or not isinstance(farkas, dict) or "u" not in farkas or "y" not in farkas
            ):
                return False, False, f"step {idx}: malformed ZImpliedConstToF2"
            if v < 0 or v >= n or val not in (0, 1):
                return False, False, f"step {idx}: bad ZImpliedConstToF2 var/val"
            if val == 0:
                a_terms, u_lim = [(v, 1)], 0
            else:
                a_terms, u_lim = [(v, -1)], -1
            ok_b, bnd, err_b = _compute_farkas_bound_exact(
                n, eq_rows, ineq_rows, a_terms, farkas["u"], farkas["y"]
            )
            if not ok_b or bnd >= Fraction(u_lim + 1):
                return False, False, f"step {idx}: ZImpliedConstToF2 Farkas failed ({bnd} vs < {u_lim + 1}): {err_b}"
            lin_lemmas.append((1 << v, val))
        elif allow_bridge_steps and kind == "ZImpliedEquivToF2":
            u = _get_int(step, "u")
            v = _get_int(step, "v")
            rhs = _get_int(step, "rhs")
            f_up = step.get("farkas_up")
            f_lo = step.get("farkas_lo")
            if (
                u is None or v is None or rhs is None
                or not isinstance(f_up, dict) or "u" not in f_up or "y" not in f_up
                or not isinstance(f_lo, dict) or "u" not in f_lo or "y" not in f_lo
            ):
                return False, False, f"step {idx}: malformed ZImpliedEquivToF2"
            if u < 0 or u >= n or v < 0 or v >= n or u == v or rhs not in (0, 1):
                return False, False, f"step {idx}: bad ZImpliedEquivToF2"
            if rhs == 0:
                a_up, u_lim = [(u, 1), (v, -1)], 0
                a_lo, l_lim = [(u, -1), (v, 1)], 0
            else:
                a_up, u_lim = [(u, 1), (v, 1)], 1
                a_lo, l_lim = [(u, -1), (v, -1)], -1
            ok1, b1, e1 = _compute_farkas_bound_exact(n, eq_rows, ineq_rows, a_up, f_up["u"], f_up["y"])
            ok2, b2, e2 = _compute_farkas_bound_exact(n, eq_rows, ineq_rows, a_lo, f_lo["u"], f_lo["y"])
            if not ok1 or b1 >= Fraction(u_lim + 1) or not ok2 or b2 >= Fraction(l_lim + 1):
                return False, False, f"step {idx}: ZImpliedEquivToF2 Farkas failed: {e1} {e2}"
            lin_lemmas.append(((1 << u) | (1 << v), rhs))
        elif allow_bridge_steps and kind == "ZImpliedAnnToF2":
            u = _get_int(step, "u")
            v = _get_int(step, "v")
            farkas = step.get("farkas")
            if (
                u is None or v is None
                or not isinstance(farkas, dict) or "u" not in farkas or "y" not in farkas
            ):
                return False, False, f"step {idx}: malformed ZImpliedAnnToF2"
            if u < 0 or u >= n or v < 0 or v >= n or u == v:
                return False, False, f"step {idx}: bad ZImpliedAnnToF2"
            ok_b, bnd, err_b = _compute_farkas_bound_exact(
                n, eq_rows, ineq_rows, [(u, 1), (v, 1)], farkas["u"], farkas["y"]
            )
            if not ok_b or bnd >= Fraction(2):
                return False, False, f"step {idx}: ZImpliedAnnToF2 Farkas failed ({bnd} >= 2): {err_b}"
            ann[u] |= 1 << v
            ann[v] |= 1 << u
        elif allow_bridge_steps and kind == "ZImpliedEqualityToF2":
            a_raw = step.get("a")
            k_val = _get_int(step, "k")
            f_up = step.get("farkas_up")
            f_lo = step.get("farkas_lo")
            if (
                not isinstance(a_raw, (list, tuple))
                or k_val is None
                or not isinstance(f_up, dict) or "u" not in f_up or "y" not in f_up
                or not isinstance(f_lo, dict) or "u" not in f_lo or "y" not in f_lo
            ):
                return False, False, f"step {idx}: malformed ZImpliedEqualityToF2"
            if k_val.bit_length() > max_int_bits:
                return False, False, f"step {idx}: k exceeds max_int_bits"
            a_terms = []
            seen_vars: set[int] = set()
            odd_mask = 0
            for item in a_raw:
                if not isinstance(item, (list, tuple)) or len(item) != 2:
                    return False, False, f"step {idx}: malformed a term in ZImpliedEqualityToF2"
                vr, cc = item[0], item[1]
                if type(vr) is not int or type(cc) is not int:
                    return False, False, f"step {idx}: non-integer a term in ZImpliedEqualityToF2"
                if vr < 0 or vr >= n or vr in seen_vars or cc.bit_length() > max_int_bits:
                    return False, False, f"step {idx}: invalid a term in ZImpliedEqualityToF2"
                seen_vars.add(vr)
                a_terms.append((vr, cc))
                if cc & 1:
                    odd_mask ^= 1 << vr
            neg_terms = [(vr, -cc) for vr, cc in a_terms]
            ok1, b1, e1 = _compute_farkas_bound_exact(n, eq_rows, ineq_rows, a_terms, f_up["u"], f_up["y"])
            ok2, b2, e2 = _compute_farkas_bound_exact(n, eq_rows, ineq_rows, neg_terms, f_lo["u"], f_lo["y"])
            if not ok1 or b1 >= Fraction(k_val + 1) or not ok2 or b2 >= Fraction(-k_val + 1):
                return False, False, f"step {idx}: ZImpliedEqualityToF2 Farkas failed ({b1}, {b2}): {e1} {e2}"
            if odd_mask == 0 and (k_val & 1) == 1:
                derived = True
            lin_lemmas.append((odd_mask, k_val & 1))
        else:
            return False, False, f"step {idx}: unknown/disallowed step kind {kind}"

    return True, derived, ""


def verify_key1_certificate(
    inst_or_clauses: Monotone1in3Instance | Sequence[tuple[int, int, int]],
    cert: dict[str, Any],
    n_vars: int | None = None,
) -> tuple[bool, str]:
    """Standalone exact verifier for `key1_sp_certificate_v1` refutation trees."""
    if not isinstance(cert, dict) or cert.get("format") != "key1_sp_certificate_v1":
        return False, "invalid certificate format"

    if isinstance(inst_or_clauses, Monotone1in3Instance):
        n = inst_or_clauses.n_vars
        clauses = inst_or_clauses.clauses
    else:
        clauses = tuple(inst_or_clauses)
        n = max((max(cl) for cl in clauses), default=-1) + 1 if n_vars is None else n_vars

    if (
        type(cert.get("n_vars")) is not int or cert.get("n_vars") != n
        or type(cert.get("m_clauses")) is not int or cert.get("m_clauses") != len(clauses)
    ):
        return False, "n_vars or m_clauses mismatch"
    max_int_bits = cert.get("max_int_bits")
    if type(max_int_bits) is not int or max_int_bits < 1 or max_int_bits > 4096:
        return False, f"invalid max_int_bits {max_int_bits!r}"

    # Exact aggregation for general duplicate literals too
    init_eq_rows: list[tuple[list[tuple[int, int]], int]] = []
    for a, b, c in clauses:
        acc: dict[int, int] = {}
        acc[a] = acc.get(a, 0) + 1
        acc[b] = acc.get(b, 0) + 1
        acc[c] = acc.get(c, 0) + 1
        init_eq_rows.append((sorted(acc.items()), 1))

    def _verify_node(
        node: dict[str, Any],
        lin_lemmas: list[tuple[int, int]],
        ann: list[int],
        eq_rows: list[tuple[list[tuple[int, int]], int]],
        ineq_rows: list[tuple[list[tuple[int, int]], int]],
        path: str,
    ) -> tuple[bool, str]:
        if not isinstance(node, dict) or "kind" not in node:
            return False, f"{path}: missing node kind"

        # Support both `phases` list and flat `f2_steps` / `f2_to_z_lifts`
        if "phases" in node:
            phases = node["phases"]
        else:
            phases = [{
                "f2_steps": node.get("f2_steps", []),
                "f2_to_z_lifts": node.get("f2_to_z_lifts", []),
            }]
        if not isinstance(phases, (list, tuple)):
            return False, f"{path}: phases must be list or tuple"

        node_derived_f2_unsat = False
        for pidx, ph in enumerate(phases):
            if not isinstance(ph, dict):
                return False, f"{path}.phase[{pidx}]: phase must be dict"
            f2_steps = ph.get("f2_steps", [])
            if not isinstance(f2_steps, (list, tuple)):
                return False, f"{path}.phase[{pidx}]: f2_steps must be list or tuple"
            ok_s, d_unsat, err_s = _verify_f2_step_sequence(
                n, clauses, f2_steps, lin_lemmas, ann, eq_rows, ineq_rows, max_int_bits, allow_bridge_steps=True
            )
            if not ok_s:
                return False, f"{path}.phase[{pidx}]: {err_s}"
            if d_unsat:
                node_derived_f2_unsat = True

            lifts = ph.get("f2_to_z_lifts", [])
            if not isinstance(lifts, (list, tuple)):
                return False, f"{path}.phase[{pidx}]: f2_to_z_lifts must be list or tuple"
            for lidx, lift in enumerate(lifts):
                if not isinstance(lift, dict):
                    return False, f"{path}.phase[{pidx}].lift[{lidx}]: lift must be dict"
                lk = lift.get("kind")
                if lk == "F2ConstToZ":
                    lid = lift.get("lemma_id")
                    v = lift.get("v")
                    val = lift.get("val")
                    if (
                        type(lid) is not int or type(v) is not int or type(val) is not int
                        or v < 0 or v >= n or lid < 0 or lid >= len(lin_lemmas) or val not in (0, 1)
                    ):
                        return False, f"{path}.phase[{pidx}].lift[{lidx}]: bad F2ConstToZ refs"
                    lm, lr = lin_lemmas[lid]
                    if lm != (1 << v) or lr != val:
                        return False, f"{path}.phase[{pidx}].lift[{lidx}]: F2ConstToZ lemma mismatch"
                    eq_rows.append(([(v, 1)], val))
                elif lk == "F2EquivToZ":
                    eq_id = lift.get("eq_id")
                    u = lift.get("u")
                    v = lift.get("v")
                    rhs = lift.get("rhs")
                    if (
                        type(eq_id) is not int or type(u) is not int or type(v) is not int or type(rhs) is not int
                        or u < 0 or u >= n or v < 0 or v >= n or u == v
                        or eq_id < 0 or eq_id >= len(lin_lemmas) or rhs not in (0, 1)
                    ):
                        return False, f"{path}.phase[{pidx}].lift[{lidx}]: bad F2EquivToZ refs"
                    lm, lr = lin_lemmas[eq_id]
                    if lm != ((1 << u) | (1 << v)) or lr != rhs:
                        return False, f"{path}.phase[{pidx}].lift[{lidx}]: F2EquivToZ lemma mismatch"
                    if rhs == 0:
                        eq_rows.append(([(u, 1), (v, -1)], 0))
                    else:
                        eq_rows.append(([(u, 1), (v, 1)], 1))
                elif lk == "F2AnnToZ":
                    u = lift.get("u")
                    v = lift.get("v")
                    if (
                        type(u) is not int or type(v) is not int
                        or u < 0 or u >= n or v < 0 or v >= n or u == v or not ((ann[u] >> v) & 1)
                    ):
                        return False, f"{path}.phase[{pidx}].lift[{lidx}]: missing ann ({u!r},{v!r})"
                    ineq_rows.append(([(u, 1), (v, 1)], 1))
                elif lk == "F2CliqueToZ":
                    raw_vars = lift.get("vars")
                    if not isinstance(raw_vars, (list, tuple)) or not all(type(x) is int for x in raw_vars):
                        return False, f"{path}.phase[{pidx}].lift[{lidx}]: malformed F2CliqueToZ vars"
                    cvars = list(raw_vars)
                    if len(cvars) < 3 or len(set(cvars)) != len(cvars):
                        return False, f"{path}.phase[{pidx}].lift[{lidx}]: bad F2CliqueToZ vars"
                    for i in range(len(cvars)):
                        vi = cvars[i]
                        if vi < 0 or vi >= n:
                            return False, f"{path}.phase[{pidx}].lift[{lidx}]: var out of range"
                        for j in range(i + 1, len(cvars)):
                            if not ((ann[vi] >> cvars[j]) & 1):
                                return False, f"{path}.phase[{pidx}].lift[{lidx}]: missing clique ann ({vi},{cvars[j]})"
                    ineq_rows.append((sorted((v, 1) for v in cvars), 1))
                else:
                    return False, f"{path}.phase[{pidx}].lift[{lidx}]: unknown lift {lk}"

        kind = node["kind"]
        if kind == "F2_FLE_UNSAT":
            if not node_derived_f2_unsat:
                return False, f"{path}: F2_FLE_UNSAT did not derive 1 = 0"
            return True, ""

        if kind == "Z_FARKAS_UNSAT":
            farkas = node.get("farkas")
            if not isinstance(farkas, dict) or "u" not in farkas or "y" not in farkas:
                return False, f"{path}: missing farkas object"
            ok_d, delta, err_d = _compute_farkas_delta_exact(
                n, eq_rows, ineq_rows, farkas["u"], farkas["y"]
            )
            if not ok_d:
                return False, f"{path}: Farkas check error: {err_d}"
            if delta >= 0:
                return False, f"{path}: Farkas Delta = {delta} >= 0 (not UNSAT)"
            return True, ""

        if kind == "SP_BRANCH":
            a_raw = node.get("a")
            b_raw = node.get("b")
            if not isinstance(a_raw, list) or not a_raw or type(b_raw) is not int:
                return False, f"{path}: malformed SP_BRANCH a/b"
            if b_raw.bit_length() > max_int_bits:
                return False, f"{path}: b exceeds max_int_bits"
            a_terms: list[tuple[int, int]] = []
            seen_v: set[int] = set()
            for item in a_raw:
                if not isinstance(item, list) or len(item) != 2:
                    return False, f"{path}: malformed a entry"
                vr_raw, cc_raw = item[0], item[1]
                if type(vr_raw) is not int or type(cc_raw) is not int:
                    return False, f"{path}: non-integer a entry ({vr_raw!r}, {cc_raw!r})"
                vr, cc = vr_raw, cc_raw
                if vr < 0 or vr >= n or vr in seen_v or cc == 0 or cc.bit_length() > max_int_bits:
                    return False, f"{path}: invalid a entry ({vr}, {cc})"
                seen_v.add(vr)
                a_terms.append((vr, cc))

            left_node = node.get("left")
            right_node = node.get("right")
            if not isinstance(left_node, dict) or not isinstance(right_node, dict):
                return False, f"{path}: missing left/right children"

            # Left: a^T x <= b
            ok_l, err_l = _verify_node(
                left_node,
                list(lin_lemmas),
                list(ann),
                list(eq_rows),
                list(ineq_rows) + [(a_terms, b_raw)],
                f"{path}.L",
            )
            if not ok_l:
                return False, err_l

            # Right: (-a)^T x <= -(b + 1)
            neg_terms = [(vr, -cc) for vr, cc in a_terms]
            ok_r, err_r = _verify_node(
                right_node,
                list(lin_lemmas),
                list(ann),
                list(eq_rows),
                list(ineq_rows) + [(neg_terms, -(b_raw + 1))],
                f"{path}.R",
            )
            if not ok_r:
                return False, err_r

            return True, ""

        return False, f"{path}: unknown node kind {kind}"

    return _verify_node(cert["root"], [], [0] * n, list(init_eq_rows), [], "root")


# ---------------------------------------------------------------------------
# 8. Self-Tests (including Negative Tampered-Certificate Tests)
# ---------------------------------------------------------------------------


def run_self_tests() -> int:
    print("Running Key 1 self-tests...")

    # Test 1: SparseMarkowitzLU FTRAN & BTRAN accuracy on sparse matrix & F7 root basis
    lu = SparseMarkowitzLU(4)
    cols = [
        {0: 2.0, 2: 1.0},
        {0: 1.0, 1: 3.0},
        {1: -1.0, 2: 2.0, 3: 1.0},
        {2: 1.0, 3: 4.0},
    ]
    assert lu.factorize(cols)
    rhs = [1.0, -2.0, 3.0, 5.0]
    x = lu.ftran(rhs)
    for r in range(4):
        lhs = sum(cols[c].get(r, 0.0) * x[c] for c in range(4))
        assert abs(lhs - rhs[r]) < 1e-10, f"FTRAN mismatch row {r}: {lhs} vs {rhs[r]}"
    u = lu.btran(rhs)
    for c in range(4):
        lhs = sum(cols[c].get(r, 0.0) * u[r] for r in range(4))
        assert abs(lhs - rhs[c]) < 1e-10, f"BTRAN mismatch col {c}: {lhs} vs {rhs[c]}"

    # Test Eta update
    new_col = {0: 1.0, 1: 2.0, 3: 1.0}
    v_col = lu.ftran(new_col)
    assert lu.append_eta(1, v_col)
    cols[1] = new_col
    x2 = lu.ftran(rhs)
    for r in range(4):
        lhs = sum(cols[c].get(r, 0.0) * x2[c] for c in range(4))
        assert abs(lhs - rhs[r]) < 1e-10
    u2 = lu.btran(rhs)
    for c in range(4):
        lhs = sum(cols[c].get(r, 0.0) * u2[r] for r in range(4))
        assert abs(lhs - rhs[c]) < 1e-10
    print("  [OK] Test 1: SparseMarkowitzLU FTRAN/BTRAN + Eta updates")

    # Test 2: Exact Farkas UNSAT & bound extraction on a tiny contradictory Z system
    # x0 + x1 + x2 = 1, x0 + x1 = 1 (F2 anti-equiv!), x2 >= 1 => Z UNSAT!
    eq_rows_t2 = [
        ([(0, 1), (1, 1), (2, 1)], 1),
        ([(0, 1), (1, 1)], 1),
    ]
    ineq_rows_t2 = [([(2, -1)], -1)]  # -x2 <= -1
    lp_t2 = SparseBoundedDualSimplex(3, eq_rows_t2, ineq_rows_t2)
    lp_t2.add_ineq_from_orig(0, eager=True)
    feas_t2, farkas_t2 = lp_t2.solve_feasibility_with_lazy_cuts()
    assert not feas_t2 and farkas_t2 is not None
    u_t2, y_t2 = farkas_t2
    ok_f, delta_f, err_f = _compute_farkas_delta_exact(
        3, eq_rows_t2, ineq_rows_t2,
        [_frac_to_triple(k, v) for k, v in u_t2.items()],
        [_frac_to_triple(k, v) for k, v in y_t2.items()],
    )
    assert ok_f and delta_f < 0, f"Farkas check failed: {ok_f}, {delta_f}, {err_f}"
    print("  [OK] Test 2: SparseBoundedDualSimplex + F2 anti-equiv + exact Farkas UNSAT")

    # Test 3: End-to-end solve + verify_key1_certificate on small UNSAT instance + F7 n=120 #1
    # Small UNSAT 1-in-3 formula (K4-like 4-var symmetric UNSAT: all 4 triples of 4 vars)
    tiny_inst = Monotone1in3Instance(
        n_vars=4,
        clauses=((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)),
        metadata={"id": "tiny_4var"},
    )
    solver_tiny = SpSplitter(tiny_inst, timeout_sec=10.0)
    st_tiny, rec_tiny = solver_tiny.solve()
    assert st_tiny == "UNSAT" and rec_tiny is not None
    cert_tiny = build_key1_certificate(tiny_inst, rec_tiny, solver_tiny.inc)
    ok_tiny, err_tiny = verify_key1_certificate(tiny_inst, cert_tiny)
    assert ok_tiny, f"tiny_inst cert failed: {err_tiny}"

    # Also test a Z-LP forced parity / SP tree on first F7 n=120 instance
    rows_f7 = load_f7_manifest()
    inst120 = load_opb_instance(rows_f7[0]["opb_path"])
    solver120 = SpSplitter(inst120, timeout_sec=20.0)
    st120, rec120 = solver120.solve()
    assert st120 == "UNSAT" and rec120 is not None
    cert120 = build_key1_certificate(inst120, rec120, solver120.inc)
    ok120, err120 = verify_key1_certificate(inst120, cert120)
    assert ok120, f"F7 n=120 #1 cert failed: {err120}"
    print(
        f"  [OK] Test 3: End-to-end solve + verify_key1_certificate on tiny_4var & {rows_f7[0]['instance_id']} "
        f"(nodes={solver120.sp_nodes}, depth={solver120.max_depth}, "
        f"z_farkas={solver120.z_farkas_leaves}, f2_fle={solver120.f2_fle_leaves})"
    )

    # Test 4: Negative tampered-certificate tests (MUST be rejected by verify_key1_certificate!)
    import copy

    def _find_node(node: dict[str, Any], target_kind: str) -> dict[str, Any] | None:
        if node.get("kind") == target_kind:
            return node
        if node.get("kind") == "SP_BRANCH":
            return _find_node(node["left"], target_kind) or _find_node(node["right"], target_kind)
        return None

    # 4a: Tamper SP_BRANCH RHS b -> b + 1
    bad1 = copy.deepcopy(cert120)
    sp_n = _find_node(bad1["root"], "SP_BRANCH")
    assert sp_n is not None
    sp_n["b"] += 1
    ok_bad1, _ = verify_key1_certificate(inst120, bad1)
    assert not ok_bad1, "Tampered SP_BRANCH b -> b+1 was falsely accepted!"

    # 4b: Tamper Z_FARKAS_UNSAT (if present) or synthetic Z_FARKAS_UNSAT with negative y_k -> -1
    bad2 = {
        "format": "key1_sp_certificate_v1",
        "n_vars": 3,
        "m_clauses": 1,
        "max_int_bits": 8,
        "root": {
            "kind": "Z_FARKAS_UNSAT",
            "phases": [
                {
                    "f2_steps": [],
                    "f2_to_z_lifts": [],
                }
            ],
            "farkas": {"u": [[0, 1, 1]], "y": [[0, -1, 1]]},
        },
    }
    ok_bad2, _ = verify_key1_certificate(
        Monotone1in3Instance(3, ((0, 1, 2),), {}), bad2
    )
    assert not ok_bad2, "Negative inequality multiplier y=-1 was falsely accepted!"

    # 4c: Tamper F2_FLE_UNSAT by deleting last step in a leaf
    bad3 = copy.deepcopy(cert120)
    f2_n = _find_node(bad3["root"], "F2_FLE_UNSAT")
    if f2_n is not None and f2_n["phases"]:
        last_ph = f2_n["phases"][-1]
        if last_ph["f2_steps"]:
            last_ph["f2_steps"].pop()
            ok_bad3, _ = verify_key1_certificate(inst120, bad3)
            assert not ok_bad3, "Truncated F2_FLE_UNSAT leaf was falsely accepted!"

    # 4d: Tamper ZImpliedConstToF2 with insufficient Farkas bound
    bad4 = {
        "format": "key1_sp_certificate_v1",
        "n_vars": 3,
        "m_clauses": 1,
        "max_int_bits": 8,
        "root": {
            "kind": "F2_FLE_UNSAT",
            "phases": [
                {
                    "f2_steps": [
                        {
                            "kind": "ZImpliedConstToF2",
                            "v": 0,
                            "val": 0,
                            "farkas": {"u": [[0, 1, 1]], "y": []},
                        }
                    ],
                    "f2_to_z_lifts": [],
                }
            ],
        },
    }
    ok_bad4, _ = verify_key1_certificate(
        Monotone1in3Instance(3, ((0, 1, 2),), {}), bad4
    )
    assert not ok_bad4, "Invalid ZImpliedConstToF2 Farkas was falsely accepted!"

    # Test 5: Positive Z_FARKAS_UNSAT & ZImpliedEqualityToF2 verification + tampering check
    cert_t5_tiny = {
        "format": "key1_sp_certificate_v1",
        "n_vars": 4,
        "m_clauses": 4,
        "max_int_bits": 4,
        "root": {
            "kind": "SP_BRANCH",
            "phases": [],
            "a": [[0, 1], [1, 1], [2, 1], [3, 1]],
            "b": 1,
            "left": {
                "kind": "Z_FARKAS_UNSAT",
                "phases": [],
                "farkas": {
                    "u": [[0, -1, 1], [1, -1, 1], [2, -1, 1], [3, -1, 1]],
                    "y": [[0, 3, 1]],
                },
            },
            "right": {
                "kind": "Z_FARKAS_UNSAT",
                "phases": [],
                "farkas": {
                    "u": [[0, 1, 1], [1, 1, 1], [2, 1, 1], [3, 1, 1]],
                    "y": [[0, 3, 1]],
                },
            },
        },
    }
    ok_t5, err_t5 = verify_key1_certificate(tiny_inst, cert_t5_tiny)
    assert ok_t5, f"Valid Z_FARKAS_UNSAT tree failed: {err_t5}"
    bad_t5 = copy.deepcopy(cert_t5_tiny)
    bad_t5["root"]["left"]["farkas"]["y"][0][1] = 2  # wrong multiplier -> Delta >= 0
    ok_bt5, _ = verify_key1_certificate(tiny_inst, bad_t5)
    assert not ok_bt5, "Tampered Z_FARKAS_UNSAT multiplier was falsely accepted!"

    # Test 4e: Negative LocalClusterF2Axiom & SP_BRANCH bool tampering tests
    # Probe A: aux/core_vars overlap on SAT instance ((0,1,2), (0,3,4))
    sat_probe_a = Monotone1in3Instance(5, ((0, 1, 2), (0, 3, 4)), {})
    bad_lc_overlap = {
        "format": "key1_sp_certificate_v1",
        "n_vars": 5,
        "m_clauses": 2,
        "max_int_bits": 8,
        "root": {
            "kind": "F2_FLE_UNSAT",
            "phases": [
                {
                    "f2_steps": [
                        {
                            "kind": "LocalClusterF2Axiom",
                            "subclusters": [([0], [0, 1, 2]), ([1], [3, 4])],
                            "core_vars": [0],
                            "const_refs": [],
                            "eq_vars": [],
                            "rhs": 1,
                        }
                    ],
                    "f2_to_z_lifts": [],
                }
            ],
        },
    }
    ok_lc1, _ = verify_key1_certificate(sat_probe_a, bad_lc_overlap)
    assert not ok_lc1, "LocalClusterF2Axiom aux/core overlap was falsely accepted!"

    # Missing clause literal from aux (aux=[]) on SAT ((0,1,2),)
    sat_single = Monotone1in3Instance(3, ((0, 1, 2),), {})
    bad_lc_missing = {
        "format": "key1_sp_certificate_v1",
        "n_vars": 3,
        "m_clauses": 1,
        "max_int_bits": 8,
        "root": {
            "kind": "F2_FLE_UNSAT",
            "phases": [
                {
                    "f2_steps": [
                        {
                            "kind": "LocalClusterF2Axiom",
                            "subclusters": [([0], [])],
                            "core_vars": [0],
                            "const_refs": [],
                            "eq_vars": [],
                            "rhs": 1,
                        }
                    ],
                    "f2_to_z_lifts": [],
                }
            ],
        },
    }
    ok_lc2, _ = verify_key1_certificate(sat_single, bad_lc_missing)
    assert not ok_lc2, "LocalClusterF2Axiom missing clause literal was falsely accepted!"

    # Negative index -1 in aux on SAT ((0,1,2), (0,2,3))
    sat_neg = Monotone1in3Instance(4, ((0, 1, 2), (0, 2, 3)), {})
    bad_lc_neg = {
        "format": "key1_sp_certificate_v1",
        "n_vars": 4,
        "m_clauses": 2,
        "max_int_bits": 8,
        "root": {
            "kind": "F2_FLE_UNSAT",
            "phases": [
                {
                    "f2_steps": [
                        {
                            "kind": "LocalClusterF2Axiom",
                            "subclusters": [([0], [-1, 0, 1, 2]), ([1], [0, 2])],
                            "core_vars": [3],
                            "const_refs": [],
                            "eq_vars": [],
                            "rhs": 1,
                        }
                    ],
                    "f2_to_z_lifts": [],
                }
            ],
        },
    }
    ok_lc3, _ = verify_key1_certificate(sat_neg, bad_lc_neg)
    assert not ok_lc3, "LocalClusterF2Axiom negative var index -1 was falsely accepted!"

    # SP_BRANCH with bool b=True (must be rejected by strict type(b_raw) is not int)
    bad_sp_bool = copy.deepcopy(cert_t5_tiny)
    bad_sp_bool["root"]["b"] = True
    ok_spb, _ = verify_key1_certificate(tiny_inst, bad_sp_bool)
    assert not ok_spb, "SP_BRANCH bool b=True was falsely accepted!"

    print("  [OK] Test 4: Negative tampered-certificate tests & Z_FARKAS_UNSAT checks passed")

    # Test 5: Root-init UNSAT positive tests (triple literal + gadget-peel UNSAT)
    triple_inst = Monotone1in3Instance(3, ((0, 0, 0),), {})
    st_tr, rec_tr = SpSplitter(triple_inst, timeout_sec=10.0).solve()
    assert st_tr == "UNSAT" and rec_tr is not None
    cert_tr = build_key1_certificate(triple_inst, rec_tr)
    ok_tr, err_tr = verify_key1_certificate(triple_inst, cert_tr)
    assert ok_tr, f"Root-init triple_inst cert failed: {err_tr}"

    gp_unsat = Monotone1in3Instance(
        15,
        (
            (0, 1, 2), (0, 3, 4), (0, 5, 6), (3, 5, 6),
            (1, 7, 8), (1, 9, 10), (7, 9, 10),
            (2, 11, 12), (2, 13, 14), (11, 13, 14),
        ),
        {},
    )
    st_gp, rec_gp = SpSplitter(gp_unsat, timeout_sec=10.0).solve()
    assert st_gp == "UNSAT" and rec_gp is not None
    cert_gp = build_key1_certificate(gp_unsat, rec_gp)
    ok_gp, err_gp = verify_key1_certificate(gp_unsat, cert_gp)
    assert ok_gp, f"Root-init gp_unsat cert failed: {err_gp}"
    print("  [OK] Test 5: Root-init UNSAT positive tests (triple literal + gadget-peel) passed")

    # Test 6: SAT m_raw == 0 / n_red == 0 regression tests
    st_sat1, rec_sat1 = SpSplitter(sat_single, timeout_sec=10.0).solve()
    assert (st_sat1, rec_sat1) == ("UNRESOLVED", None), f"Unexpected result on SAT single clause: {(st_sat1, rec_sat1)}"
    lp_m0_n1 = SparseBoundedDualSimplex(3, [([(0, 1)], 0), ([(1, 1), (2, 1)], 1)], [])
    assert lp_m0_n1.solve_feasibility_with_lazy_cuts() == (True, None)
    lp_m0_n0 = SparseBoundedDualSimplex(2, [([(0, 1)], 0), ([(1, 1)], 1)], [])
    assert lp_m0_n0.solve_feasibility_with_lazy_cuts() == (True, None)
    print("  [OK] Test 6: SAT m_raw == 0 / n_red == 0 regression tests passed")

    print("ALL KEY 1 SELF-TESTS PASSED.")
    return 0


# ---------------------------------------------------------------------------
# 9. Benchmark Runner across F7 (20 instances) -> reports/the_door/results_key1.json
# ---------------------------------------------------------------------------


def _count_tree_depth(node: dict[str, Any]) -> int:
    if node.get("kind") != "SP_BRANCH":
        return 0
    return 1 + max(_count_tree_depth(node["left"]), _count_tree_depth(node["right"]))


def _read_pipe_json_and_wait(r_fd: int, pid: int) -> dict[str, Any]:
    chunks: list[bytes] = []
    with os.fdopen(r_fd, "rb") as rf:
        while True:
            chunk = rf.read(65536)
            if not chunk:
                break
            chunks.append(chunk)
    _, status, _ = os.wait4(pid, 0)
    raw = b"".join(chunks).decode("utf-8", errors="replace").strip()
    if not os.WIFEXITED(status) or os.WEXITSTATUS(status) != 0:
        raise RuntimeError(f"Isolated worker exited abnormally (status={status}): {raw}")
    if not raw:
        raise RuntimeError("Isolated worker returned empty payload")
    payload = json.loads(raw)
    if isinstance(payload, dict) and "error" in payload:
        raise RuntimeError(f"Isolated worker error: {payload['error']}")
    return payload


def _calibrate_noop_rss_bytes() -> int:
    r_fd, w_fd = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(r_fd)
        try:
            rss = int(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
            with os.fdopen(w_fd, "w", encoding="utf-8") as wf:
                wf.write(json.dumps({"rss": rss}))
                wf.flush()
            os._exit(0)
        except BaseException:
            try:
                os.write(w_fd, json.dumps({"error": traceback.format_exc()}).encode("utf-8"))
                os.close(w_fd)
            except OSError:
                pass
            os._exit(2)
    os.close(w_fd)
    res = _read_pipe_json_and_wait(r_fd, pid)
    return int(res["rss"])


def _measure_solve_tracemalloc_isolated(inst: Monotone1in3Instance, timeout_sec: float) -> int:
    tm_timeout = max(timeout_sec, 60.0)
    if hasattr(os, "fork"):
        r_fd, w_fd = os.pipe()
        pid = os.fork()
        if pid == 0:
            os.close(r_fd)
            try:
                tracemalloc.start(1)
                try:
                    SpSplitter(inst, timeout_sec=tm_timeout).solve()
                    _cur, peak_tm = tracemalloc.get_traced_memory()
                finally:
                    tracemalloc.stop()
                with os.fdopen(w_fd, "w", encoding="utf-8") as wf:
                    wf.write(json.dumps({"tm_peak": int(peak_tm)}))
                    wf.flush()
                os._exit(0)
            except BaseException:
                try:
                    os.write(w_fd, json.dumps({"error": traceback.format_exc()}).encode("utf-8"))
                    os.close(w_fd)
                except OSError:
                    pass
                os._exit(2)
        os.close(w_fd)
        res = _read_pipe_json_and_wait(r_fd, pid)
        return int(res["tm_peak"])

    tracemalloc.start(1)
    try:
        SpSplitter(inst, timeout_sec=tm_timeout).solve()
        _cur, peak_tm = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()
    return int(peak_tm)


def _solve_and_measure_core(inst: Monotone1in3Instance, iid: str, timeout_sec: float) -> dict[str, Any]:
    t0 = time.perf_counter()
    solver = SpSplitter(inst, timeout_sec=timeout_sec)
    status_raw, rec_root = solver.solve()
    solve_dt = time.perf_counter() - t0
    solve_peak_rss_bytes = int(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

    solved = False
    soundness_verified = False
    proof_depth = solver.max_depth
    max_int_bits = 1
    cert_json_bytes: int | None = None

    if status_raw == "UNSAT" and rec_root is not None:
        cert = build_key1_certificate(inst, rec_root, solver.inc)
        ok_v, err_v = verify_key1_certificate(inst, cert)
        if not ok_v:
            raise AssertionError(f"Soundness verification FAILED on {iid}: {err_v}")
        solved = True
        soundness_verified = True
        final_status = "VERIFIED_UNSAT"
        proof_depth = _count_tree_depth(cert["root"])
        max_int_bits = int(cert["max_int_bits"])
        cert_json_bytes = len(json.dumps(cert))
        solve_build_verify_peak_rss_bytes = int(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
        del cert
    elif status_raw == "TIMEOUT":
        final_status = "TIMEOUT"
        solve_build_verify_peak_rss_bytes = solve_peak_rss_bytes
    else:
        final_status = "UNRESOLVED"
        solve_build_verify_peak_rss_bytes = solve_peak_rss_bytes

    total_dt = time.perf_counter() - t0
    iters = solver.sp_branches + solver.propagator.z_to_f2_feedback_rounds
    return {
        "status": final_status,
        "solved": solved,
        "runtime_sec": round(total_dt, 6),
        "solve_only_sec": round(solve_dt, 6),
        "iterations_or_branches": iters,
        "sp_branches": solver.sp_branches,
        "sp_nodes": solver.sp_nodes,
        "z_to_f2_lifts": solver.propagator.z_to_f2_lifts,
        "z_to_f2_feedback_rounds": solver.propagator.z_to_f2_feedback_rounds,
        "f2_fle_leaves": solver.f2_fle_leaves,
        "z_farkas_leaves": solver.z_farkas_leaves,
        "max_dual_phi_tension": round(solver.propagator.max_dual_phi_tension, 6),
        "proof_depth": proof_depth,
        "max_int_bits": max_int_bits,
        "solve_peak_rss_bytes": solve_peak_rss_bytes,
        "solve_build_verify_peak_rss_bytes": solve_build_verify_peak_rss_bytes,
        "cert_json_bytes": cert_json_bytes,
        "soundness_verified": soundness_verified,
    }


def _run_instance_isolated(inst: Monotone1in3Instance, iid: str, timeout_sec: float) -> dict[str, Any]:
    if hasattr(os, "fork"):
        noop_rss = _calibrate_noop_rss_bytes()
        r_fd, w_fd = os.pipe()
        pid = os.fork()
        if pid == 0:
            os.close(r_fd)
            try:
                res = _solve_and_measure_core(inst, iid, timeout_sec)
                with os.fdopen(w_fd, "w", encoding="utf-8") as wf:
                    wf.write(json.dumps(res))
                    wf.flush()
                os._exit(0)
            except BaseException:
                try:
                    os.write(w_fd, json.dumps({"error": traceback.format_exc()}).encode("utf-8"))
                    os.close(w_fd)
                except OSError:
                    pass
                os._exit(2)
        os.close(w_fd)
        res = _read_pipe_json_and_wait(r_fd, pid)
        res["noop_baseline_rss_bytes"] = noop_rss
        res["peak_memory_bytes"] = max(0, int(res["solve_peak_rss_bytes"]) - noop_rss)
        res["memory_measurement_scope"] = "isolated_fork_rusage_solve_rss_delta_bytes"
    else:
        noop_rss = int(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
        res = _solve_and_measure_core(inst, iid, timeout_sec)
        res["noop_baseline_rss_bytes"] = noop_rss
        res["peak_memory_bytes"] = max(0, int(res["solve_peak_rss_bytes"]) - noop_rss)
        res["memory_measurement_scope"] = "in_process_rusage_fallback"

    if float(res["solve_only_sec"]) <= 1.0:
        res["solve_tracemalloc_peak_bytes"] = _measure_solve_tracemalloc_isolated(inst, timeout_sec)
    else:
        res["solve_tracemalloc_peak_bytes"] = None
    return res


def run_benchmark(
    timeout_sec: float = DEFAULT_TIMEOUT_SEC,
    output_path: str | Path = "reports/the_door/results_key1.json",
    manifest_path: str | Path = "benchmarks/f7/manifest.csv",
    max_instances: int | None = None,
) -> dict[str, Any]:
    rows = load_f7_manifest(manifest_path)
    if max_instances is not None:
        rows = rows[:max_instances]

    per_instance: list[dict[str, Any]] = []

    for idx, row in enumerate(rows):
        inst = load_opb_instance(row["opb_path"])
        iid = row["instance_id"]
        target_n = int(row["target_n"])

        res = _run_instance_isolated(inst, iid, timeout_sec)
        entry = {
            "instance_id": iid,
            "family": row["family"],
            "target_n": target_n,
            "n_vars": int(row["n_vars"]),
            "m_clauses": int(row["m_clauses"]),
            "ground_truth": row["ground_truth"],
            "status": res["status"],
            "solved": res["solved"],
            "runtime_sec": res["runtime_sec"],
            "solve_only_sec": res["solve_only_sec"],
            "iterations_or_branches": res["iterations_or_branches"],
            "sp_branches": res["sp_branches"],
            "sp_nodes": res["sp_nodes"],
            "z_to_f2_lifts": res["z_to_f2_lifts"],
            "z_to_f2_feedback_rounds": res["z_to_f2_feedback_rounds"],
            "f2_fle_leaves": res["f2_fle_leaves"],
            "z_farkas_leaves": res["z_farkas_leaves"],
            "max_dual_phi_tension": res["max_dual_phi_tension"],
            "proof_depth": res["proof_depth"],
            "max_int_bits": res["max_int_bits"],
            "peak_memory_bytes": int(res["peak_memory_bytes"]),
            "memory_measurement_scope": res["memory_measurement_scope"],
            "solve_peak_rss_bytes": int(res["solve_peak_rss_bytes"]),
            "noop_baseline_rss_bytes": int(res["noop_baseline_rss_bytes"]),
            "solve_build_verify_peak_rss_bytes": int(res["solve_build_verify_peak_rss_bytes"]),
            "cert_json_bytes": res["cert_json_bytes"],
            "solve_tracemalloc_peak_bytes": res["solve_tracemalloc_peak_bytes"],
            "soundness_verified": res["soundness_verified"],
        }
        per_instance.append(entry)
        print(
            f"[{idx+1:2d}/{len(rows)}] {iid} (n={target_n}): {entry['status']} "
            f"t={entry['runtime_sec']:.3f}s branches={entry['sp_branches']} nodes={entry['sp_nodes']} "
            f"depth={entry['proof_depth']} z2f2={entry['z_to_f2_lifts']} "
            f"leaves=(F2:{entry['f2_fle_leaves']},Z:{entry['z_farkas_leaves']}) "
            f"rss_delta={entry['peak_memory_bytes']}B verified={entry['soundness_verified']}",
            flush=True,
        )

    # Aggregate by_scale
    by_scale: dict[str, dict[str, Any]] = {}
    scale_keys = sorted({str(r["target_n"]) for r in per_instance}, key=int)
    for sk in scale_keys:
        items = [r for r in per_instance if str(r["target_n"]) == sk]
        cnt = len(items)
        solved_items = [r for r in items if r["solved"]]
        s_cnt = len(solved_items)
        by_scale[sk] = {
            "count": cnt,
            "solved_count": s_cnt,
            "solve_rate": round(s_cnt / cnt, 6) if cnt else 0.0,
            "avg_runtime_sec": round(sum(r["runtime_sec"] for r in items) / cnt, 6) if cnt else 0.0,
            "max_runtime_sec": round(max(r["runtime_sec"] for r in items), 6) if cnt else 0.0,
            "avg_iterations_or_branches": round(sum(r["iterations_or_branches"] for r in items) / cnt, 4) if cnt else 0.0,
            "avg_proof_depth": round(sum(r["proof_depth"] for r in items) / cnt, 4) if cnt else 0.0,
            "max_proof_depth": max((r["proof_depth"] for r in items), default=0),
            "max_int_bits": max((r["max_int_bits"] for r in items), default=1),
            "max_peak_memory_bytes": max((r["peak_memory_bytes"] for r in items), default=0),
            "max_solve_peak_rss_bytes": max((r["solve_peak_rss_bytes"] for r in items), default=0),
            "max_solve_build_verify_peak_rss_bytes": max((r["solve_build_verify_peak_rss_bytes"] for r in items), default=0),
            "all_soundness_verified": (s_cnt > 0 and all(r["soundness_verified"] for r in solved_items))
            if s_cnt < cnt
            else all(r["soundness_verified"] for r in items),
        }

    total_cnt = len(per_instance)
    solved_all = [r for r in per_instance if r["solved"]]
    overall_summary = {
        "total_instances": total_cnt,
        "solved_count": len(solved_all),
        "solve_rate": round(len(solved_all) / total_cnt, 6) if total_cnt else 0.0,
        "total_runtime_sec": round(sum(r["runtime_sec"] for r in per_instance), 6),
        "avg_runtime_sec": round(sum(r["runtime_sec"] for r in per_instance) / total_cnt, 6) if total_cnt else 0.0,
        "total_iterations_or_branches": sum(r["iterations_or_branches"] for r in per_instance),
        "max_proof_depth": max((r["proof_depth"] for r in per_instance), default=0),
        "max_int_bits": max((r["max_int_bits"] for r in per_instance), default=1),
        "max_peak_memory_bytes": max((r["peak_memory_bytes"] for r in per_instance), default=0),
        "max_solve_peak_rss_bytes": max((r["solve_peak_rss_bytes"] for r in per_instance), default=0),
        "max_solve_build_verify_peak_rss_bytes": max((r["solve_build_verify_peak_rss_bytes"] for r in per_instance), default=0),
        "all_soundness_verified": (len(solved_all) > 0 and all(r["soundness_verified"] for r in solved_all))
        if len(solved_all) < total_cnt
        else all(r["soundness_verified"] for r in per_instance),
    }

    payload = {
        "solver_name": "Key1_Bidirectional_Z_F2_SP",
        "suite": "F7",
        "manifest_path": str(manifest_path),
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "timeout_sec": timeout_sec,
        "memory_measurement_scope": (
            "peak_memory_bytes reports SpSplitter.solve() marginal peak RSS "
            "(solve_peak_rss_bytes - noop_baseline_rss_bytes via isolated os.fork + "
            "resource.getrusage(RUSAGE_SELF).ru_maxrss on macOS) uniformly across all 20 instances "
            "including TIMEOUT; solve_build_verify_peak_rss_bytes, cert_json_bytes, and untimed "
            "solve_tracemalloc_peak_bytes (when solve_only_sec <= 1.0s) are reported separately."
        ),
        "per_instance": per_instance,
        "by_scale": by_scale,
        "overall_summary": overall_summary,
    }

    out_p = Path(output_path)
    if not out_p.is_absolute():
        out_p = _THIS_DIR.parents[1] / out_p
    out_p.parent.mkdir(parents=True, exist_ok=True)
    with out_p.open("w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2)
    print(f"Wrote {out_p} | summary={overall_summary}", flush=True)
    return payload


def main() -> int:
    parser = argparse.ArgumentParser(description="Key 1: Bidirectional Z <-> F2 & Shallow Stabbing Planes")
    parser.add_argument("--self-test", action="store_true", help="Run unit and negative soundness self-tests")
    parser.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT_SEC, help="Per-instance timeout in seconds")
    parser.add_argument("--output", type=str, default="reports/the_door/results_key1.json", help="Output JSON path")
    parser.add_argument("--max-instances", type=int, default=None, help="Optional cap on manifest rows")
    args = parser.parse_args()

    if args.self_test:
        return run_self_tests()

    run_benchmark(timeout_sec=args.timeout, output_path=args.output, max_instances=args.max_instances)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
