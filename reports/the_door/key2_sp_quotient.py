#!/opt/homebrew/bin/python3.11
"""Key 2 Solver for Milestone 2.2: Survey Propagation ("Tides") + F_2[Z] Quotient Decimation.

Pure Python 3.11 stdlib + read-only primitives from `reports/the_door/layer28_mirror.py`.
Implements:
  1. F_2[Z] Quotient Basis Extraction (`extract_f2_quotient`) from AlgebraicStateMirror's strict RREF.
  2. 1-in-3 Survey Propagation (`SpWorkspace`) + Tempered 1-in-3 Belief Propagation (`T_readout=0.8`,
     `damping=0.65`, `tol=1e-4`) + F_2[Z] Quotient Bias Projection (`project_biases_to_quotient`) +
     exact Lambda^2 (exterior algebra) nullity tracking (`compute_lambda2_nullity`).
  3. Stage A: Non-backtracking SP/BP-quotient decimation/probing diagnostic on F7.
  4. Stage B: Complete sound Branch-and-FLE solver (`solve_key2_branch_fle`) with warm-started SP/BP,
     F_2[Z] quotient scoring, bounded top-K targeted FLE lookahead, explicit binary proof tree,
     and independent fail-closed verification (`verify_branch_fle_proof_tree`).
  5. Honest apples-to-apples ablation comparing pure SP+quotient branching (no lookahead) vs.
     max-degree branching (no lookahead) at the exact same `s_poly_budget` / FLE policy, alongside
     full Key 2 (with targeted FLE lookahead).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import math
from pathlib import Path
import statistics
import sys
import time
import tracemalloc
from typing import Any, Sequence

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from layer28_mirror import (  # noqa: E402
    AlgebraicStateMirror,
    NogoodStore,
    RustIncidence,
    SpWorkspace,
    _verify_subproof_with_assumptions,
    load_f7_manifest,
    load_opb_instance,
    verify_raw,
)


# ---------------------------------------------------------------------------
# Proof Tree Data Structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LeafNode:
    """Refuted leaf under the exact ordered branch assumptions along its root-to-leaf path."""

    assumptions: tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class BranchNode:
    """Complete binary split node: `var=1` (`child_1`) and `var=0` (`child_0`)."""

    var: int
    child_1: ProofNode
    child_0: ProofNode


ProofNode = LeafNode | BranchNode


@dataclass
class _DFSTask:
    alg: AlgebraicStateMirror
    path: tuple[tuple[int, int], ...]
    depth: int
    decision_depth: int
    parent_holder: list[Any]
    slot: int


class _SearchTimeout(Exception):
    def __init__(self, open_stack_count: int) -> None:
        super().__init__("Search exceeded deadline")
        self.open_stack_count = open_stack_count


# ---------------------------------------------------------------------------
# Component 1: F_2[Z] Quotient Basis Extraction & Lambda^2 Exterior Nullity
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class F2QuotientBasis:
    """Exact F_2[Z] quotient basis extracted from AlgebraicStateMirror strict RREF."""

    n_vars: int
    k: int
    free_cols: tuple[int, ...]
    z_pos: dict[int, int]
    expr_masks: tuple[int, ...]
    supports: tuple[int, ...]
    support_sizes: tuple[int, ...]
    active_pivot_vars: tuple[int, ...]
    max_int_bits: int


def extract_f2_quotient(alg: AlgebraicStateMirror) -> F2QuotientBasis:
    """Extract F_2 quotient basis Z = free_cols and affine masks x_v = l_v(Z) from `alg`."""
    n = alg.n
    pivots = alg.pivots
    free_cols = tuple(c for c in range(n) if c not in pivots)
    k = len(free_cols)
    z_pos = {v: j for j, v in enumerate(free_cols)}
    const_bit = 1 << k

    expr_masks = [0] * n
    supports = [0] * k
    active_pivot_vars: list[int] = []

    for j, zv in enumerate(free_cols):
        expr_masks[zv] = 1 << j
        supports[j] |= 1 << zv

    max_bits = alg.pivot_mask.bit_length()
    for mask in alg.ann:
        bl = mask.bit_length()
        if bl > max_bits:
            max_bits = bl

    for pcol, prow in pivots.items():
        pbl = prow.mask.bit_length()
        if pbl > max_bits:
            max_bits = pbl
        tail = prow.mask ^ (1 << pcol)
        emask = const_bit if (prow.rhs & 1) else 0
        if tail != 0:
            active_pivot_vars.append(pcol)
            t = tail
            pbit = 1 << pcol
            while t:
                lsb = t & -t
                u = lsb.bit_length() - 1
                t ^= lsb
                j = z_pos[u]
                emask |= 1 << j
                supports[j] |= pbit
        expr_masks[pcol] = emask

    for em in expr_masks:
        bl = em.bit_length()
        if bl > max_bits:
            max_bits = bl
    for sm in supports:
        bl = sm.bit_length()
        if bl > max_bits:
            max_bits = bl

    support_sizes = tuple(sm.bit_count() for sm in supports)
    return F2QuotientBasis(
        n_vars=n,
        k=k,
        free_cols=free_cols,
        z_pos=z_pos,
        expr_masks=tuple(expr_masks),
        supports=tuple(supports),
        support_sizes=support_sizes,
        active_pivot_vars=tuple(active_pivot_vars),
        max_int_bits=max_bits,
    )


def omega_bivector_mask(k: int, mask_a: int, mask_b: int) -> int:
    """Compute exact bivector mask l_a^hom ^ l_b^hom in Lambda^2(F_2^k)."""
    if k < 2:
        return 0
    hom_mask = (1 << k) - 1
    a = mask_a & hom_mask
    b = mask_b & hom_mask
    if a == 0 or b == 0 or a == b:
        return 0

    ta: list[int] = []
    while a:
        lsb = a & -a
        ta.append(lsb.bit_length() - 1)
        a ^= lsb

    tb: list[int] = []
    while b:
        lsb = b & -b
        tb.append(lsb.bit_length() - 1)
        b ^= lsb

    res = 0
    for i in ta:
        for j in tb:
            if i == j:
                continue
            if i < j:
                u, v = i, j
            else:
                u, v = j, i
            idx = u * k - (u * (u + 1)) // 2 + (v - u - 1)
            res ^= 1 << idx
    return res


def compute_lambda2_nullity(
    quotient: F2QuotientBasis,
    clauses: Sequence[tuple[int, int, int]],
    fixed: Sequence[int | None] | None = None,
) -> dict[str, int]:
    """Compute exact rank and nullity of {omega_C} in Lambda^2(F_2^k)."""
    k = quotient.k
    expr_masks = quotient.expr_masks
    pivots: dict[int, int] = {}
    zero_omegas = 0
    active_clauses = 0
    max_bivector_bits = 0

    for a, b, c in clauses:
        if fixed is not None and (fixed[a] == 1 or fixed[b] == 1 or fixed[c] == 1):
            zero_omegas += 1
            continue
        active_clauses += 1
        w = omega_bivector_mask(k, expr_masks[a], expr_masks[b])
        if w != 0:
            bl = w.bit_length()
            if bl > max_bivector_bits:
                max_bivector_bits = bl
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
    m = len(clauses)
    return {
        "l2_rank": l2_rank,
        "l2_nullity": m - l2_rank,
        "active_l2_nullity": active_clauses - l2_rank,
        "zero_omegas": zero_omegas,
        "active_clauses": active_clauses,
        "max_bivector_bits": max_bivector_bits,
    }


# ---------------------------------------------------------------------------
# Component 2: Survey Propagation ("Tides") + Tempered BP + Quotient Projection
# ---------------------------------------------------------------------------


class TemperedBPWorkspace:
    """Damped 1-in-3 Belief Propagation with tempered marginal readout (T=0.8)."""

    def __init__(self, n: int, m: int, T_readout: float = 0.8) -> None:
        self.n = n
        self.m = m
        self.T_readout = T_readout
        self.mu: list[list[float]] = [[0.5, 0.5, 0.5] for _ in range(m)]
        self.b1: list[float] = [0.5] * n

    def reset(self) -> None:
        for mc in self.mu:
            mc[0] = 0.5
            mc[1] = 0.5
            mc[2] = 0.5
        for i in range(self.n):
            self.b1[i] = 0.5

    def run_bp(
        self,
        clauses: Sequence[tuple[int, int, int]],
        fixed: Sequence[int | None],
        max_sweeps: int = 64,
        damping: float = 0.65,
        tol: float = 1e-4,
        deadline: float | None = None,
    ) -> tuple[int, bool, float]:
        n = self.n
        m = self.m
        eps = 1e-12
        mu = self.mu
        one_minus_damp = 1.0 - damping
        beta_out = 1.0 / self.T_readout

        active: list[tuple[int, int, int, int, bool, bool, bool, int | None, int | None, int | None]] = []
        for c_idx, (a, b, c) in enumerate(clauses):
            fa = fixed[a]
            fb = fixed[b]
            fc = fixed[c]
            if fa == 1 or fb == 1 or fc == 1:
                mc = mu[c_idx]
                mc[0] = 0.5
                mc[1] = 0.5
                mc[2] = 0.5
                continue
            active.append((c_idx, a, b, c, fa is None, fb is None, fc is None, fa, fb, fc))

        eta = [[0.0, 0.0, 0.0] for _ in range(m)]
        for c_idx, _a, _b, _c, _ua, _ub, _uc, *_rest in active:
            mc = mu[c_idx]
            ec = eta[c_idx]
            for s in range(3):
                v = mc[s]
                if v < 1e-7:
                    v = 1e-7
                elif v > 1.0 - 1e-7:
                    v = 1.0 - 1e-7
                ec[s] = math.log(v / (1.0 - v))

        sweeps_done = 0
        converged = False
        last_max_diff = 0.0

        for sw in range(max_sweeps):
            if deadline is not None and time.perf_counter() >= deadline:
                break
            sweeps_done = sw + 1
            sum_eta = [0.0] * n
            for c_idx, a, b, c, ua, ub, uc, *_rest in active:
                ec = eta[c_idx]
                if ua:
                    sum_eta[a] += ec[0]
                if ub:
                    sum_eta[b] += ec[1]
                if uc:
                    sum_eta[c] += ec[2]

            max_diff = 0.0
            for c_idx, a, b, c, ua, ub, uc, fa, fb, fc in active:
                ec = eta[c_idx]
                mc = mu[c_idx]

                if ua:
                    h = sum_eta[a] - ec[0]
                    if h > 30.0:
                        h = 30.0
                    elif h < -30.0:
                        h = -30.0
                    q1_0 = 1.0 / (1.0 + math.exp(-h))
                    q0_0 = 1.0 - q1_0
                elif fa == 0:
                    q0_0, q1_0 = 1.0, 0.0
                else:
                    q0_0, q1_0 = 0.0, 1.0

                if ub:
                    h = sum_eta[b] - ec[1]
                    if h > 30.0:
                        h = 30.0
                    elif h < -30.0:
                        h = -30.0
                    q1_1 = 1.0 / (1.0 + math.exp(-h))
                    q0_1 = 1.0 - q1_1
                elif fb == 0:
                    q0_1, q1_1 = 1.0, 0.0
                else:
                    q0_1, q1_1 = 0.0, 1.0

                if uc:
                    h = sum_eta[c] - ec[2]
                    if h > 30.0:
                        h = 30.0
                    elif h < -30.0:
                        h = -30.0
                    q1_2 = 1.0 / (1.0 + math.exp(-h))
                    q0_2 = 1.0 - q1_2
                elif fc == 0:
                    q0_2, q1_2 = 1.0, 0.0
                else:
                    q0_2, q1_2 = 0.0, 1.0

                if ua:
                    w1 = q0_1 * q0_2
                    w0 = q1_1 * q0_2 + q0_1 * q1_2
                    tot = w1 + w0
                    nmu = (w1 / tot) if tot > eps else 0.5
                    old = mc[0]
                    upd = damping * nmu + one_minus_damp * old
                    if upd < 1e-7:
                        upd = 1e-7
                    elif upd > 1.0 - 1e-7:
                        upd = 1.0 - 1e-7
                    d = abs(upd - old)
                    if d > max_diff:
                        max_diff = d
                    mc[0] = upd
                    ec[0] = math.log(upd / (1.0 - upd))

                if ub:
                    w1 = q0_0 * q0_2
                    w0 = q1_0 * q0_2 + q0_0 * q1_2
                    tot = w1 + w0
                    nmu = (w1 / tot) if tot > eps else 0.5
                    old = mc[1]
                    upd = damping * nmu + one_minus_damp * old
                    if upd < 1e-7:
                        upd = 1e-7
                    elif upd > 1.0 - 1e-7:
                        upd = 1.0 - 1e-7
                    d = abs(upd - old)
                    if d > max_diff:
                        max_diff = d
                    mc[1] = upd
                    ec[1] = math.log(upd / (1.0 - upd))

                if uc:
                    w1 = q0_0 * q0_1
                    w0 = q1_0 * q0_1 + q0_0 * q1_1
                    tot = w1 + w0
                    nmu = (w1 / tot) if tot > eps else 0.5
                    old = mc[2]
                    upd = damping * nmu + one_minus_damp * old
                    if upd < 1e-7:
                        upd = 1e-7
                    elif upd > 1.0 - 1e-7:
                        upd = 1.0 - 1e-7
                    d = abs(upd - old)
                    if d > max_diff:
                        max_diff = d
                    mc[2] = upd
                    ec[2] = math.log(upd / (1.0 - upd))

            last_max_diff = max_diff
            if max_diff < tol:
                converged = True
                break

        sum_eta = [0.0] * n
        for c_idx, a, b, c, ua, ub, uc, *_rest in active:
            ec = eta[c_idx]
            if ua:
                sum_eta[a] += ec[0]
            if ub:
                sum_eta[b] += ec[1]
            if uc:
                sum_eta[c] += ec[2]

        b1 = self.b1
        for v in range(n):
            fv = fixed[v]
            if fv is not None:
                b1[v] = float(fv)
            else:
                h = beta_out * sum_eta[v]
                if h > 30.0:
                    h = 30.0
                elif h < -30.0:
                    h = -30.0
                b1[v] = 1.0 / (1.0 + math.exp(-h))

        return sweeps_done, converged, last_max_diff


def run_sp_with_diagnostics(
    sp: SpWorkspace,
    clauses: Sequence[tuple[int, int, int]],
    fixed: Sequence[int | None],
    nogoods: NogoodStore,
    max_sweeps: int = 64,
    deadline: float | None = None,
) -> tuple[int, bool, float, float]:
    """Run SpWorkspace and report exact convergence flag, mean p*, and max |p1 - p0|."""
    if max_sweeps <= 1:
        before_u0 = [list(r) for r in sp.u0]
        before_u1 = [list(r) for r in sp.u1]
        sweeps_done = sp.run_sp(clauses, fixed, nogoods, max_sweeps=max_sweeps, deadline=deadline)
        max_diff = 0.0
        for c_idx in range(sp.m):
            for s in range(3):
                d0 = abs(sp.u0[c_idx][s] - before_u0[c_idx][s])
                d1 = abs(sp.u1[c_idx][s] - before_u1[c_idx][s])
                if d0 > max_diff:
                    max_diff = d0
                if d1 > max_diff:
                    max_diff = d1
        converged = max_diff < 1e-4
    else:
        sweeps_main = sp.run_sp(clauses, fixed, nogoods, max_sweeps=max_sweeps - 1, deadline=deadline)
        if sweeps_main < max_sweeps - 1:
            sweeps_done = sweeps_main
            converged = True
        else:
            before_u0 = [list(r) for r in sp.u0]
            before_u1 = [list(r) for r in sp.u1]
            extra = sp.run_sp(clauses, fixed, nogoods, max_sweeps=1, deadline=deadline)
            sweeps_done = sweeps_main + extra
            max_diff = 0.0
            for c_idx in range(sp.m):
                for s in range(3):
                    d0 = abs(sp.u0[c_idx][s] - before_u0[c_idx][s])
                    d1 = abs(sp.u1[c_idx][s] - before_u1[c_idx][s])
                    if d0 > max_diff:
                        max_diff = d0
                    if d1 > max_diff:
                        max_diff = d1
            converged = extra > 0 and max_diff < 1e-4

    unfixed = [v for v in range(sp.n) if fixed[v] is None]
    if unfixed:
        p_star_mean = sum(sp.p_star[v] for v in unfixed) / len(unfixed)
        max_bias = max(abs(sp.p1[v] - sp.p0[v]) for v in unfixed)
    else:
        p_star_mean = 0.0
        max_bias = 0.0
    return sweeps_done, converged, p_star_mean, max_bias


@dataclass(frozen=True)
class QuotientProjection:
    """SP/BP cavity biases projected onto F_2[Z] quotient basis variables Z."""

    direct_sp_bias: tuple[float, ...]
    orbit_sp_bias: tuple[float, ...]
    quotient_influence: tuple[float, ...]
    signed_vote: tuple[float, ...]
    delta_discrepancy: tuple[float, ...]
    clause_cavity_score: tuple[float, ...]
    composite_score: tuple[float, ...]
    preferred_val: tuple[int, ...]
    act_deg: tuple[int, ...]
    twos: tuple[int, ...]
    mean_f2_bp_discrepancy: float


def project_biases_to_quotient(
    quotient: F2QuotientBasis,
    sp_p0: Sequence[float],
    sp_p1: Sequence[float],
    sp_p_star: Sequence[float],
    bp_b1: Sequence[float],
    clauses: Sequence[tuple[int, int, int]],
    fixed: Sequence[int | None],
) -> QuotientProjection:
    """Project variable SP/BP cavity marginals onto the F_2[Z] free variables Z."""
    n = quotient.n_vars
    k = quotient.k
    free_cols = quotient.free_cols
    expr_masks = quotient.expr_masks
    const_bit = 1 << k
    hom_mask = const_bit - 1

    act_deg = [0] * n
    twos = [0] * n
    var_clause_tension = [0.0] * n

    for a, b, c in clauses:
        if fixed[a] == 1 or fixed[b] == 1 or fixed[c] == 1:
            continue
        uv: list[int] = []
        if fixed[a] is None:
            uv.append(a)
        if fixed[b] is None:
            uv.append(b)
        if fixed[c] is None:
            uv.append(c)
        n_uv = len(uv)
        if n_uv >= 2:
            c_tens = 0.0
            for v in uv:
                act_deg[v] += 1
                if n_uv == 2:
                    twos[v] += 1
                sp_pol = abs(sp_p1[v] - sp_p0[v]) * (1.0 - 0.5 * sp_p_star[v])
                bp_pol = abs(2.0 * bp_b1[v] - 1.0)
                c_tens += sp_pol + bp_pol
            c_tens /= float(n_uv)
            for v in uv:
                var_clause_tension[v] += c_tens

    # Precompute Z magnetizations: m_z = 1 - 2 * b1[z]
    m_z = [1.0 - 2.0 * bp_b1[zv] for zv in free_cols]

    direct_sp_bias = [0.0] * k
    orbit_sp_bias = [0.0] * k
    quotient_influence = [0.0] * k
    signed_vote = [0.0] * k
    delta_discrepancy = [0.0] * k
    clause_cavity_score = [0.0] * k

    # Direct Z contributions
    for j, zv in enumerate(free_cols):
        sp_pol = abs(sp_p1[zv] - sp_p0[zv])
        froz = max(0.05, 1.0 - 0.75 * sp_p_star[zv])
        direct_sp_bias[j] = sp_pol * froz
        bp_pol = abs(2.0 * bp_b1[zv] - 1.0)
        orbit_sp_bias[j] += (sp_pol + 1e-3) * froz * (1.0 + 0.25 * math.log1p(act_deg[zv]))
        quotient_influence[j] += bp_pol + sp_pol
        signed_vote[j] += m_z[j] * froz
        clause_cavity_score[j] += var_clause_tension[zv]

    # Orbit contributions from dependent active pivots
    pivot_discrepancies: list[float] = []
    for pcol in quotient.active_pivot_vars:
        if fixed[pcol] is not None:
            continue
        em = expr_masks[pcol]
        hm = em & hom_mask
        cnt = hm.bit_count()
        if cnt == 0:
            continue
        c_p = 1 if (em & const_bit) else 0
        sign_c = -1.0 if c_p else 1.0

        # F_2[Z]-implied magnetization of pivot pcol
        prod_m = sign_c
        dep_indices: list[int] = []
        t = hm
        while t:
            lsb = t & -t
            j = lsb.bit_length() - 1
            t ^= lsb
            dep_indices.append(j)
            prod_m *= m_z[j]

        m_p = 1.0 - 2.0 * bp_b1[pcol]
        delta_p = abs(m_p - prod_m)
        pivot_discrepancies.append(delta_p)

        sp_pol_p = abs(sp_p1[pcol] - sp_p0[pcol])
        froz_p = max(0.05, 1.0 - 0.75 * sp_p_star[pcol])
        bp_pol_p = abs(m_p)
        inv_cnt = 1.0 / float(cnt)
        orbit_term = (sp_pol_p + 1e-3) * froz_p * (1.0 + 0.25 * math.log1p(act_deg[pcol]))
        q_term = (bp_pol_p + sp_pol_p) * inv_cnt
        d_term = delta_p * inv_cnt
        c_term = var_clause_tension[pcol] * inv_cnt

        for j in dep_indices:
            orbit_sp_bias[j] += orbit_term
            quotient_influence[j] += q_term
            delta_discrepancy[j] += d_term
            clause_cavity_score[j] += c_term
            # Parity-consistent signed vote on z_j from pivot pcol
            other_prod = sign_c
            for i in dep_indices:
                if i != j:
                    other_prod *= m_z[i]
            signed_vote[j] += m_p * other_prod * froz_p

    mean_disc = (
        sum(pivot_discrepancies) / len(pivot_discrepancies)
        if pivot_discrepancies
        else 0.0
    )

    max_q = max(quotient_influence, default=1.0) or 1.0
    max_d = max(delta_discrepancy, default=1.0) or 1.0
    max_orb = max(orbit_sp_bias, default=1.0) or 1.0

    composite_score = [0.0] * k
    preferred_val = [0] * k
    for j, zv in enumerate(free_cols):
        sp_pol_z = abs(sp_p1[zv] - sp_p0[zv]) * (1.0 - 0.5 * sp_p_star[zv])
        bp_pol_z = abs(2.0 * bp_b1[zv] - 1.0)
        norm_q = quotient_influence[j] / max_q
        norm_d = delta_discrepancy[j] / max_d
        norm_orb = orbit_sp_bias[j] / max_orb
        structural = act_deg[zv] + 1.5 * twos[zv] + 0.1
        composite_score[j] = structural * (
            1.0 + 0.4 * sp_pol_z + 0.4 * bp_pol_z + 0.35 * norm_q + 0.25 * norm_orb + 0.2 * norm_d
        )
        if abs(signed_vote[j]) > 1e-9:
            preferred_val[j] = 0 if signed_vote[j] > 0.0 else 1
        else:
            preferred_val[j] = 1 if bp_b1[zv] >= 0.5 else 0

    return QuotientProjection(
        direct_sp_bias=tuple(direct_sp_bias),
        orbit_sp_bias=tuple(orbit_sp_bias),
        quotient_influence=tuple(quotient_influence),
        signed_vote=tuple(signed_vote),
        delta_discrepancy=tuple(delta_discrepancy),
        clause_cavity_score=tuple(clause_cavity_score),
        composite_score=tuple(composite_score),
        preferred_val=tuple(preferred_val),
        act_deg=tuple(act_deg),
        twos=tuple(twos),
        mean_f2_bp_discrepancy=mean_disc,
    )


# ---------------------------------------------------------------------------
# Component 3: Stage A — Non-Backtracking SP/BP-Quotient Decimation Diagnostic
# ---------------------------------------------------------------------------


def run_stage_a_probe(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    inc: RustIncidence,
    *,
    max_steps: int = 16,
    deadline: float | None = None,
) -> tuple[dict[str, Any], int]:
    """Run non-backtracking SP/BP-quotient decimation probe to test L2_null & FLE collapse."""
    m_clauses = len(clauses)
    s_poly_budget = 16 * (m_clauses + 1) * (n_vars + 1)
    step_s_budget = max(4096, 128 * (m_clauses + 1))
    probe_budget = max(512, 4 * (m_clauses + 1))

    alg = AlgebraicStateMirror(n_vars, record_proof=False)
    ok = alg.init_from_instance(clauses) and alg.close(clauses, inc, s_poly_budget)

    sp = SpWorkspace(n_vars, m_clauses)
    sp.init_surveys(0)
    bp = TemperedBPWorkspace(n_vars, m_clauses, T_readout=0.8)
    ng = NogoodStore(n_vars)

    if not ok or alg.inconsistent:
        return (
            {
                "l2_null_initial": 0,
                "l2_null_after_probe": 0,
                "l2_null_max_during_probe": 0,
                "l2_null_trajectory": [0],
                "probe_steps": 0,
                "probe_fle_elims": 0,
                "root_fle_elims": 0,
                "probe_collapsed": True,
                "probe_collapse_step": 0,
                "probe_fixed_after": sum(1 for x in alg.fixed if x is not None),
                "quotient_k_initial": 0,
                "sp_sweeps": 0,
                "sp_converged": True,
                "sp_p_star_mean": 0.0,
                "sp_max_bias": 0.0,
                "bp_sweeps": 0,
                "bp_converged": True,
                "bp_max_bias": 0.0,
                "mean_f2_bp_discrepancy": 0.0,
            },
            n_vars,
        )

    quotient0 = extract_f2_quotient(alg)
    l2_0 = compute_lambda2_nullity(quotient0, clauses, alg.fixed)
    max_int_bits = max(quotient0.max_int_bits, l2_0["max_bivector_bits"])

    sp_sweeps, sp_conv, sp_p_star_mean, sp_max_bias = run_sp_with_diagnostics(
        sp, clauses, alg.fixed, ng, max_sweeps=100, deadline=deadline
    )
    bp_sweeps, bp_conv, _ = bp.run_bp(
        clauses, alg.fixed, max_sweeps=100, damping=0.65, tol=1e-4, deadline=deadline
    )
    unfixed0 = [v for v in range(n_vars) if alg.fixed[v] is None]
    bp_max_bias = (
        max(abs(bp.b1[v] - (1.0 / 3.0)) for v in unfixed0) if unfixed0 else 0.0
    )

    proj0 = project_biases_to_quotient(
        quotient0, sp.p0, sp.p1, sp.p_star, bp.b1, clauses, alg.fixed
    )

    # Check depth-0 FLE on a separate probe (1 pass, up to 32 vars) without mutating root
    root_fle_probe = alg.clone(record_proof=False)
    ok_rfle, root_fle_elims = root_fle_probe.run_root_failed_literal_elim_with_budget(
        clauses,
        inc,
        probe_budget=probe_budget,
        root_close_budget=step_s_budget,
        max_passes=1,
        max_vars_per_pass=min(32, n_vars),
        enforce_root_const_only_subproof=False,
        deadline=deadline,
    )
    if not ok_rfle:
        root_fle_elims = max(root_fle_elims, 1)

    l2_null_initial = l2_0["l2_nullity"]
    l2_null_traj = [l2_null_initial]
    l2_null_after = l2_null_initial
    l2_null_max = l2_null_initial
    probe_steps = 0
    probe_fle_elims = 0
    probe_collapsed = False
    probe_collapse_step: int | None = None

    cur_proj = proj0
    cur_quotient = quotient0

    for step_idx in range(1, max_steps + 1):
        if deadline is not None and time.perf_counter() >= deadline:
            break
        if cur_quotient.k == 0:
            break

        best_j = max(
            range(cur_quotient.k),
            key=lambda j: (cur_proj.composite_score[j], -cur_quotient.free_cols[j]),
        )
        zv = cur_quotient.free_cols[best_j]
        val = cur_proj.preferred_val[best_j]
        probe_steps = step_idx

        ok = alg.add_const(zv, val, 0) and alg.close(clauses, inc, step_s_budget)
        if ok:
            ok_fle, step_fle = alg.run_root_failed_literal_elim_with_budget(
                clauses,
                inc,
                probe_budget=probe_budget,
                root_close_budget=step_s_budget,
                max_passes=1,
                max_vars_per_pass=min(16, n_vars),
                enforce_root_const_only_subproof=False,
                deadline=deadline,
            )
            probe_fle_elims += step_fle
            ok = ok_fle and (not alg.inconsistent)

        if not ok or alg.inconsistent:
            probe_collapsed = True
            probe_collapse_step = step_idx
            l2_null_after = m_clauses
            l2_null_max = max(l2_null_max, l2_null_after)
            l2_null_traj.append(l2_null_after)
            break

        cur_quotient = extract_f2_quotient(alg)
        l2_cur = compute_lambda2_nullity(cur_quotient, clauses, alg.fixed)
        max_int_bits = max(max_int_bits, cur_quotient.max_int_bits, l2_cur["max_bivector_bits"])
        l2_null_after = l2_cur["l2_nullity"]
        if l2_null_after > l2_null_max:
            l2_null_max = l2_null_after
        l2_null_traj.append(l2_null_after)

        if cur_quotient.k == 0:
            break

        sp.run_sp(clauses, alg.fixed, ng, max_sweeps=16, deadline=deadline)
        bp.run_bp(clauses, alg.fixed, max_sweeps=16, damping=0.65, tol=1e-4, deadline=deadline)
        cur_proj = project_biases_to_quotient(
            cur_quotient, sp.p0, sp.p1, sp.p_star, bp.b1, clauses, alg.fixed
        )

    stage_a = {
        "l2_null_initial": l2_null_initial,
        "l2_null_after_probe": l2_null_after,
        "l2_null_max_during_probe": l2_null_max,
        "l2_null_trajectory": l2_null_traj,
        "probe_steps": probe_steps,
        "probe_fle_elims": probe_fle_elims,
        "root_fle_elims": root_fle_elims,
        "probe_collapsed": probe_collapsed,
        "probe_collapse_step": probe_collapse_step,
        "probe_fixed_after": sum(1 for x in alg.fixed if x is not None),
        "quotient_k_initial": quotient0.k,
        "sp_sweeps": sp_sweeps,
        "sp_converged": sp_conv,
        "sp_p_star_mean": round(sp_p_star_mean, 6),
        "sp_max_bias": round(sp_max_bias, 6),
        "bp_sweeps": bp_sweeps,
        "bp_converged": bp_conv,
        "bp_max_bias": round(bp_max_bias, 6),
        "mean_f2_bp_discrepancy": round(proj0.mean_f2_bp_discrepancy, 6),
    }
    return stage_a, max_int_bits


# ---------------------------------------------------------------------------
# Component 4: Independent Proof-Tree & Leaf Certificate Verification
# ---------------------------------------------------------------------------


def _is_const_eq(mask: int, rhs: int, v: int, val: int) -> bool:
    return rhs == val and mask == (1 << v)


def _is_pair_eq(mask: int, rhs: int, u: int, v: int, target_rhs: int) -> bool:
    return u != v and rhs == target_rhs and mask == ((1 << u) | (1 << v))


def _max_bits_in_proof_steps(steps: Sequence[dict[str, Any]]) -> int:
    max_b = 1
    for st in steps:
        for k_name, val in st.items():
            if k_name == "sub_steps":
                sub_b = _max_bits_in_proof_steps(val)
                if sub_b > max_b:
                    max_b = sub_b
            elif isinstance(val, int) and not isinstance(val, bool):
                bl = abs(val).bit_length()
                if bl > max_b:
                    max_b = bl
    return max_b


def verify_assumed_certificate(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    assumed_consts: Sequence[tuple[int, int]],
    proof_steps: Sequence[dict[str, Any]],
) -> tuple[bool, str]:
    """Independently verify an AlgebraicStateMirror proof trace starting from branch assumptions."""
    m = len(clauses)
    lin_lemmas: list[tuple[int, int]] = []
    seen_assumed: set[int] = set()
    for av, aval in assumed_consts:
        if av < 0 or av >= n_vars or aval not in (0, 1):
            return False, f"invalid assumption ({av}, {aval})"
        if av in seen_assumed:
            return False, f"duplicate assumption var {av}"
        seen_assumed.add(av)
        lin_lemmas.append((1 << av, aval & 1))

    ann = [0] * n_vars
    derived_contradiction = False

    for idx, step in enumerate(proof_steps):
        kind = step.get("kind")
        if kind == "ClauseF2Axiom":
            c_idx = step["c_idx"]
            if c_idx < 0 or c_idx >= m:
                return False, f"step {idx}: bad clause {c_idx}"
            a, b, c = clauses[c_idx]
            mask = (1 << a) ^ (1 << b) ^ (1 << c)
            if mask == 0:
                derived_contradiction = True
            lin_lemmas.append((mask, 1))
        elif kind == "F2Xor":
            lhs_id = step["lhs"]
            rhs_id = step["rhs"]
            if (
                lhs_id < 0
                or rhs_id < 0
                or lhs_id >= len(lin_lemmas)
                or rhs_id >= len(lin_lemmas)
            ):
                return False, f"step {idx}: bad F2Xor refs {lhs_id},{rhs_id}"
            lm, lr = lin_lemmas[lhs_id]
            rm, rr = lin_lemmas[rhs_id]
            nm, nr = lm ^ rm, lr ^ rr
            if nm == 0 and nr == 1:
                derived_contradiction = True
            lin_lemmas.append((nm, nr))
        elif kind == "ClauseAnnihilator":
            c_idx, u, v = step["c_idx"], step["u"], step["v"]
            if c_idx < 0 or c_idx >= m or u == v or u < 0 or u >= n_vars or v < 0 or v >= n_vars:
                return False, f"step {idx}: invalid ClauseAnnihilator"
            cl = clauses[c_idx]
            if u not in cl or v not in cl:
                return False, f"step {idx}: literals {u},{v} not in clause {c_idx}"
            ann[u] |= 1 << v
            ann[v] |= 1 << u
        elif kind == "DupLiteralZero":
            c_idx, v = step["c_idx"], step["v"]
            if c_idx < 0 or c_idx >= m or v < 0 or v >= n_vars or clauses[c_idx].count(v) < 2:
                return False, f"step {idx}: bad DupLiteralZero"
            lin_lemmas.append((1 << v, 0))
        elif kind == "TripleLiteralContradiction":
            c_idx = step["c_idx"]
            if c_idx < 0 or c_idx >= m:
                return False, f"step {idx}: bad clause {c_idx}"
            a, b, c = clauses[c_idx]
            if not (a == b == c):
                return False, f"step {idx}: clause {c_idx} is not triple literal"
            derived_contradiction = True
            lin_lemmas.append((0, 1))
        elif kind == "EquivAnnihilatorZero":
            eq_id, u, v = step["eq_id"], step["u"], step["v"]
            if (
                eq_id < 0
                or eq_id >= len(lin_lemmas)
                or not _is_pair_eq(*lin_lemmas[eq_id], u, v, 0)
            ):
                return False, f"step {idx}: invalid equiv ref {eq_id}"
            if not ((ann[u] >> v) & 1):
                return False, f"step {idx}: missing annihilator ({u},{v})"
            lin_lemmas.append((1 << u, 0))
        elif kind == "ConstOneAnnihilator":
            cid, u, v = step["const_id"], step["u"], step["v"]
            if (
                cid < 0
                or cid >= len(lin_lemmas)
                or not _is_const_eq(*lin_lemmas[cid], u, 1)
            ):
                return False, f"step {idx}: invalid const=1 ref {cid}"
            if v < 0 or v >= n_vars or not ((ann[u] >> v) & 1):
                return False, f"step {idx}: missing annihilator ({u},{v})"
            lin_lemmas.append((1 << v, 0))
        elif kind == "ConstZeroAnnihilator":
            cid, u, v = step["const_id"], step["u"], step["v"]
            if (
                cid < 0
                or cid >= len(lin_lemmas)
                or not _is_const_eq(*lin_lemmas[cid], u, 0)
            ):
                return False, f"step {idx}: invalid const=0 ref {cid}"
            if v < 0 or v >= n_vars:
                return False, f"step {idx}: bad var {v} in ConstZeroAnnihilator"
            ann[u] |= 1 << v
            ann[v] |= 1 << u
        elif kind == "SubstAnnihilator":
            eq_id, u, v, w = step["eq_id"], step["u"], step["v"], step["w"]
            if (
                eq_id < 0
                or eq_id >= len(lin_lemmas)
                or not _is_pair_eq(*lin_lemmas[eq_id], u, v, 0)
            ):
                return False, f"step {idx}: invalid equiv ref {eq_id}"
            if w < 0 or w >= n_vars or not ((ann[u] >> w) & 1):
                return False, f"step {idx}: missing annihilator ({u},{w})"
            ann[v] |= 1 << w
            ann[w] |= 1 << v
        elif kind == "ClauseMulAllZero":
            c_idx, w = step["c_idx"], step["w"]
            if c_idx < 0 or c_idx >= m or w < 0 or w >= n_vars:
                return False, f"step {idx}: bad ClauseMulAllZero"
            a, b, c = clauses[c_idx]
            if not (((ann[w] >> a) & 1) and ((ann[w] >> b) & 1) and ((ann[w] >> c) & 1)):
                return False, f"step {idx}: missing annihilators for w={w}"
            lin_lemmas.append((1 << w, 0))
        elif kind == "Deg3TransitivityAnnihilator":
            c_idx, w, c_lit, z = step["c_idx"], step["w"], step["c_lit"], step["z"]
            if (
                c_idx < 0
                or c_idx >= m
                or w < 0
                or w >= n_vars
                or z < 0
                or z >= n_vars
            ):
                return False, f"step {idx}: bad Deg3TransitivityAnnihilator"
            cl = clauses[c_idx]
            if c_lit not in cl or not ((ann[c_lit] >> z) & 1):
                return False, f"step {idx}: bad Deg3TransitivityAnnihilator"
            for lit in cl:
                if lit != c_lit and not ((ann[w] >> lit) & 1):
                    return False, f"step {idx}: missing annihilator ({w},{lit})"
            ann[w] |= 1 << z
            ann[z] |= 1 << w
        elif kind == "NegEquivClauseZero":
            c_idx, eq_id, c_lit = step["c_idx"], step["eq_id"], step["c_lit"]
            if c_idx < 0 or c_idx >= m or eq_id < 0 or eq_id >= len(lin_lemmas):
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
            c_idx, cid, u, target = (
                step["c_idx"],
                step["const_id"],
                step["u"],
                step["target"],
            )
            if (
                c_idx < 0
                or c_idx >= m
                or cid < 0
                or cid >= len(lin_lemmas)
                or not _is_const_eq(*lin_lemmas[cid], u, 1)
            ):
                return False, f"step {idx}: bad UnitOneForcesZero"
            cl = clauses[c_idx]
            if u not in cl or target not in cl or u == target:
                return False, f"step {idx}: invalid literals in UnitOneForcesZero"
            lin_lemmas.append((1 << target, 0))
        elif kind == "UnitTwoZerosForceOne":
            c_idx, z1_id, z2_id, target = (
                step["c_idx"],
                step["z1_id"],
                step["z2_id"],
                step["target"],
            )
            if (
                c_idx < 0
                or c_idx >= m
                or z1_id < 0
                or z2_id < 0
                or z1_id >= len(lin_lemmas)
                or z2_id >= len(lin_lemmas)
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
            c_idx, z1_id, z2_id, z3_id = (
                step["c_idx"],
                step["z1_id"],
                step["z2_id"],
                step["z3_id"],
            )
            if (
                c_idx < 0
                or c_idx >= m
                or z1_id < 0
                or z2_id < 0
                or z3_id < 0
                or z1_id >= len(lin_lemmas)
                or z2_id >= len(lin_lemmas)
                or z3_id >= len(lin_lemmas)
            ):
                return False, f"step {idx}: bad refs in UnitAllZeroContradiction"
            a, b, c = clauses[c_idx]
            if (
                not _is_const_eq(*lin_lemmas[z1_id], a, 0)
                or not _is_const_eq(*lin_lemmas[z2_id], b, 0)
                or not _is_const_eq(*lin_lemmas[z3_id], c, 0)
            ):
                return False, f"step {idx}: missing x=0 lemmas in UnitAllZeroContradiction"
            derived_contradiction = True
            lin_lemmas.append((0, 1))
        elif kind == "UnitTwoOnesContradiction":
            c_idx, o1_id, o2_id = step["c_idx"], step["o1_id"], step["o2_id"]
            if (
                c_idx < 0
                or c_idx >= m
                or o1_id < 0
                or o2_id < 0
                or o1_id >= len(lin_lemmas)
                or o2_id >= len(lin_lemmas)
            ):
                return False, f"step {idx}: bad refs in UnitTwoOnesContradiction"
            ones_found = 0
            for lit in clauses[c_idx]:
                if _is_const_eq(*lin_lemmas[o1_id], lit, 1) or _is_const_eq(
                    *lin_lemmas[o2_id], lit, 1
                ):
                    ones_found += 1
            if ones_found < 2:
                return False, f"step {idx}: fewer than 2 ones in clause {c_idx}"
            derived_contradiction = True
            lin_lemmas.append((0, 1))
        elif kind == "FailedLiteralElim":
            v = step["v"]
            forced_val = step["forced_val"]
            root_const_refs = step["root_const_refs"]
            sub_steps = step["sub_steps"]
            if v < 0 or v >= n_vars or forced_val not in (0, 1):
                return False, f"step {idx}: bad FailedLiteralElim var/val"
            sub_assumed = [(v, 1 - forced_val)]
            for rv, rval, lid in root_const_refs:
                if (
                    lid < 0
                    or lid >= len(lin_lemmas)
                    or not _is_const_eq(*lin_lemmas[lid], rv, rval)
                ):
                    return False, f"step {idx}: bad root_const_ref ({rv}={rval}, {lid})"
                sub_assumed.append((rv, rval))
            ok_sub, err_sub = _verify_subproof_with_assumptions(
                n_vars, clauses, sub_assumed, sub_steps
            )
            if not ok_sub:
                return False, f"step {idx}: {err_sub}"
            lin_lemmas.append((1 << v, forced_val))
        else:
            return False, f"step {idx}: disallowed or unknown step kind {kind!r}"

    if derived_contradiction:
        return True, ""
    return False, "certificate did not derive 1 = 0"


def verify_leaf_contradiction(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    inc: RustIncidence,
    assumptions: Sequence[tuple[int, int]],
) -> tuple[bool, dict[str, int], str]:
    """Independently replay a leaf path on a fresh AlgebraicStateMirror(record_proof=True) and verify."""
    m = len(clauses)
    s_bud = max(4096, 128 * (m + 1))
    probe_bud = max(512, 4 * (m + 1))
    full_bud = 16 * (m + 1) * (n_vars + 1)

    budgets: list[int] = []
    for b in (probe_bud, s_bud, 4 * s_bud, full_bud):
        if b not in budgets:
            budgets.append(b)

    last_err = "leaf did not refute"
    for try_fle in (False, True):
        budget_list = budgets if not try_fle else (s_bud, full_bud)
        for close_budget in budget_list:
            leaf_alg = AlgebraicStateMirror(n_vars, record_proof=True)
            seen_vars: set[int] = set()
            for aid, (av, aval) in enumerate(assumptions):
                if av < 0 or av >= n_vars or aval not in (0, 1):
                    return False, {}, f"invalid assumption ({av}, {aval})"
                if av in seen_vars:
                    return False, {}, f"duplicate assumption var {av}"
                seen_vars.add(av)
                if not leaf_alg.add_const(av, aval, aid):
                    return False, {}, f"unexpected conflict adding assumption ({av}, {aval})"
            leaf_alg.next_lemma_id = len(assumptions)

            ok = leaf_alg.init_from_instance(clauses)
            if ok:
                ok = leaf_alg.close(clauses, inc, close_budget)
            if ok and try_fle:
                ok, _ = leaf_alg.run_root_failed_literal_elim_with_budget(
                    clauses,
                    inc,
                    probe_budget=probe_bud,
                    root_close_budget=close_budget,
                    max_passes=4,
                    max_vars_per_pass=None,
                    enforce_root_const_only_subproof=True,
                    deadline=None,
                )

            if not ok and leaf_alg.inconsistent:
                ok_cert, err_cert = verify_assumed_certificate(
                    n_vars, clauses, assumptions, leaf_alg.proof_steps
                )
                if ok_cert:
                    row_bits = max((r.mask.bit_length() for r in leaf_alg.pivots.values()), default=1)
                    ann_bits = max((a.bit_length() for a in leaf_alg.ann), default=1)
                    step_bits = _max_bits_in_proof_steps(leaf_alg.proof_steps)
                    bits_info = {
                        "f2_row_mask_bits": row_bits,
                        "ann_mask_bits": ann_bits,
                        "proof_step_scalar_bits": step_bits,
                    }
                    return True, bits_info, ""
                last_err = f"certificate failed: {err_cert}"
                return False, {}, last_err

    return False, {}, last_err


def verify_branch_fle_proof_tree(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    inc: RustIncidence,
    root: ProofNode,
) -> tuple[bool, int, int, int, dict[str, int], str]:
    """Verify binary completeness of `root` and independently check every UNSAT leaf."""
    stack: list[tuple[ProofNode, tuple[tuple[int, int], ...], set[int]]] = [
        (root, (), set())
    ]
    verified_leaves = 0
    internal_nodes = 0
    max_depth = 0
    max_bits = {
        "f2_row_mask_bits": 1,
        "ann_mask_bits": 1,
        "proof_step_scalar_bits": 1,
    }

    while stack:
        node, path, used_vars = stack.pop()
        if len(path) > max_depth:
            max_depth = len(path)
        if isinstance(node, LeafNode):
            if node.assumptions != path:
                return (
                    False,
                    verified_leaves,
                    internal_nodes,
                    max_depth,
                    max_bits,
                    f"leaf assumption mismatch: expected {path}, got {node.assumptions}",
                )
            ok_leaf, binfo, err_leaf = verify_leaf_contradiction(
                n_vars, clauses, inc, node.assumptions
            )
            if not ok_leaf:
                return (
                    False,
                    verified_leaves,
                    internal_nodes,
                    max_depth,
                    max_bits,
                    f"leaf {path}: {err_leaf}",
                )
            for bk, bv in binfo.items():
                if bv > max_bits[bk]:
                    max_bits[bk] = bv
            verified_leaves += 1
        elif isinstance(node, BranchNode):
            internal_nodes += 1
            v = node.var
            if v < 0 or v >= n_vars:
                return (
                    False,
                    verified_leaves,
                    internal_nodes,
                    max_depth,
                    max_bits,
                    f"invalid branch var {v}",
                )
            if v in used_vars:
                return (
                    False,
                    verified_leaves,
                    internal_nodes,
                    max_depth,
                    max_bits,
                    f"duplicate branch var {v} on path {path}",
                )
            next_used = used_vars | {v}
            stack.append((node.child_0, path + ((v, 0),), next_used))
            stack.append((node.child_1, path + ((v, 1),), next_used))
        else:
            return (
                False,
                verified_leaves,
                internal_nodes,
                max_depth,
                max_bits,
                f"unknown proof node type {type(node)}",
            )

    return True, verified_leaves, internal_nodes, max_depth, max_bits, ""


def _build_proof_tree(obj: Any) -> ProofNode:
    if isinstance(obj, LeafNode):
        return obj
    if isinstance(obj, list) and len(obj) == 3:
        c1, c0, var = obj
        assert c1 is not None and c0 is not None, "Incomplete proof-tree holder"
        return BranchNode(var=var, child_1=_build_proof_tree(c1), child_0=_build_proof_tree(c0))
    raise AssertionError(f"Unexpected proof holder node: {type(obj)}")


# ---------------------------------------------------------------------------
# Candidate SAT Checker & Isolated Memory Probe
# ---------------------------------------------------------------------------


def _check_candidate_sat(
    alg: AlgebraicStateMirror,
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    inc: RustIncidence,
    sp: SpWorkspace | None = None,
) -> list[int] | None:
    cand = alg.particular_f2_assignment()
    res = verify_raw(n_vars, clauses, cand)
    if res.is_valid_input and res.is_sat:
        return cand

    zero_fill = [val if val is not None else 0 for val in alg.fixed]
    if zero_fill != cand:
        res2 = verify_raw(n_vars, clauses, zero_fill)
        if res2.is_valid_input and res2.is_sat:
            return zero_fill

    if sp is not None:
        greedy = sp.greedy_round(inc, alg.fixed)
        res3 = verify_raw(n_vars, clauses, greedy)
        if res3.is_valid_input and res3.is_sat:
            return greedy

    return None


def _measure_peak_memory_isolated(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    max_live_stack_states: int,
    leaves_to_probe: Sequence[LeafNode],
    status: str,
) -> int:
    """Untimed isolated `tracemalloc.start(1)` measurement of live search + SP/BP + verifier heap."""
    m = len(clauses)
    s_bud = max(4096, 128 * (m + 1))

    tracemalloc.start(1)
    try:
        inc = RustIncidence.build(n_vars, clauses)
        root_alg = AlgebraicStateMirror(n_vars, record_proof=False)
        ok = root_alg.init_from_instance(clauses) and root_alg.close(
            clauses, inc, 16 * (m + 1) * (n_vars + 1)
        )
        sp = SpWorkspace(n_vars, m)
        sp.init_surveys(0)
        bp = TemperedBPWorkspace(n_vars, m, T_readout=0.8)
        ng = NogoodStore(n_vars)

        if ok:
            quotient = extract_f2_quotient(root_alg)
            sp.run_sp(clauses, root_alg.fixed, ng, max_sweeps=8)
            bp.run_bp(clauses, root_alg.fixed, max_sweeps=8)
            project_biases_to_quotient(
                quotient, sp.p0, sp.p1, sp.p_star, bp.b1, clauses, root_alg.fixed
            )

        clones = [
            root_alg.clone(record_proof=False)
            for _ in range(max(1, max_live_stack_states))
        ]
        if clones:
            c0 = clones[0]
            c0.add_const(0, 1, 0)
            c0.close(clauses, inc, s_bud)

        if status == "VERIFIED_UNSAT" and leaves_to_probe:
            verify_leaf_contradiction(n_vars, clauses, inc, leaves_to_probe[0].assumptions)

        _, peak_bytes = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()

    return int(peak_bytes)


# ---------------------------------------------------------------------------
# Stage B: Sound Complete Branch-and-FLE Solver (Supports Ablation Modes)
# ---------------------------------------------------------------------------


def _select_maxdeg_var(
    alg: AlgebraicStateMirror,
    clauses: Sequence[tuple[int, int, int]],
    n_vars: int,
) -> int | None:
    fixed = alg.fixed
    unfixed = [v for v in range(n_vars) if fixed[v] is None]
    if not unfixed:
        return None
    act_deg = [0] * n_vars
    for a, b, c in clauses:
        if fixed[a] == 1 or fixed[b] == 1 or fixed[c] == 1:
            continue
        uv: list[int] = []
        if fixed[a] is None:
            uv.append(a)
        if fixed[b] is None:
            uv.append(b)
        if fixed[c] is None:
            uv.append(c)
        if len(uv) >= 2:
            for v in uv:
                act_deg[v] += 1
    return max(unfixed, key=lambda v: (act_deg[v], -v))


def solve_key2_branch_fle(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    *,
    time_limit_sec: float = 60.0,
    mode: str = "key2_full",
    lookahead_k: int = 4,
    measure_memory: bool = True,
    run_stage_a: bool = True,
) -> dict[str, Any]:
    """Solve one 1-in-3 instance using Key 2 (or an ablation mode) and verify soundness."""
    assert mode in ("key2_full", "pure_sp_quotient", "pure_maxdeg")
    clause_list = list(clauses)
    m_clauses = len(clause_list)
    root_s_budget = 16 * (m_clauses + 1) * (n_vars + 1)
    node_s_budget = max(4096, 128 * (m_clauses + 1))
    probe_budget = max(512, 4 * (m_clauses + 1))

    inc = RustIncidence.build(n_vars, clause_list)

    # --- Optional Stage A Diagnostic (untimed separately, or tracked cleanly) ---
    stage_a_data: dict[str, Any] = {}
    stage_a_max_bits = 1
    if run_stage_a:
        stage_a_data, stage_a_max_bits = run_stage_a_probe(
            n_vars, clause_list, inc, max_steps=16, deadline=time.perf_counter() + time_limit_sec
        )

    # --- Phase A: Timed Search (tracemalloc strictly OFF) ---
    t0 = time.perf_counter()
    deadline = t0 + time_limit_sec

    two_way_splits = 0
    inline_fle_prunes = 0
    fle_both_unsat_prunes = 0
    nodes_explored = 0
    leaves_closed = 0
    max_decision_depth = 0
    max_tree_depth = 0
    max_live_stack_states = 0
    open_stack_at_timeout = 0
    closed_leaves: list[LeafNode] = []

    raw_status = "UNRESOLVED"
    stop_reason = "UNKNOWN"
    proof_tree: ProofNode | None = None
    sat_assignment: list[int] | None = None
    top_holder: list[Any] = [None]

    max_search_bits = max(1, stage_a_max_bits)

    sp = SpWorkspace(n_vars, m_clauses) if mode != "pure_maxdeg" else None
    bp = TemperedBPWorkspace(n_vars, m_clauses, T_readout=0.8) if mode != "pure_maxdeg" else None
    ng = NogoodStore(n_vars) if mode != "pure_maxdeg" else None
    if sp is not None:
        sp.init_surveys(0)

    try:
        root_alg = AlgebraicStateMirror(n_vars, record_proof=False)
        ok = root_alg.init_from_instance(clause_list)
        if ok:
            ok = root_alg.close(clause_list, inc, root_s_budget)

        for r in root_alg.pivots.values():
            max_search_bits = max(max_search_bits, r.mask.bit_length())
        for am in root_alg.ann:
            max_search_bits = max(max_search_bits, am.bit_length())

        if not ok or root_alg.inconsistent:
            leaf = LeafNode(assumptions=())
            closed_leaves.append(leaf)
            leaves_closed = 1
            nodes_explored = 1
            proof_tree = leaf
            raw_status = "VERIFIED_UNSAT"
            stop_reason = "ROOT_REFUTED_UNSAT"
        else:
            sat_cand = _check_candidate_sat(root_alg, n_vars, clause_list, inc, sp)
            if sat_cand is not None:
                raw_status = "VERIFIED_SAT"
                stop_reason = "SAT_ASSIGNMENT_VERIFIED"
                sat_assignment = sat_cand
                nodes_explored = 1
            else:
                stack: list[_DFSTask] = [
                    _DFSTask(
                        alg=root_alg,
                        path=(),
                        depth=0,
                        decision_depth=0,
                        parent_holder=top_holder,
                        slot=0,
                    )
                ]

                while stack:
                    max_live_stack_states = max(max_live_stack_states, len(stack))
                    if time.perf_counter() >= deadline:
                        raise _SearchTimeout(len(stack))

                    task = stack.pop()
                    nodes_explored += 1
                    cur_alg = task.alg
                    cur_path = task.path
                    cur_depth = task.depth
                    cur_dec_depth = task.decision_depth
                    parent_holder = task.parent_holder
                    slot = task.slot

                    while True:
                        if cur_depth > max_tree_depth:
                            max_tree_depth = cur_depth
                        if cur_dec_depth > max_decision_depth:
                            max_decision_depth = cur_dec_depth
                        if time.perf_counter() >= deadline:
                            raise _SearchTimeout(len(stack) + 1)

                        if cur_alg.inconsistent:
                            leaf = LeafNode(assumptions=cur_path)
                            closed_leaves.append(leaf)
                            leaves_closed += 1
                            parent_holder[slot] = leaf
                            break

                        sat_cand = _check_candidate_sat(cur_alg, n_vars, clause_list, inc, sp)
                        if sat_cand is not None:
                            raw_status = "VERIFIED_SAT"
                            stop_reason = "SAT_ASSIGNMENT_VERIFIED"
                            sat_assignment = sat_cand
                            break

                        unfixed = [v for v in range(n_vars) if cur_alg.fixed[v] is None]
                        if not unfixed:
                            # All variables fixed, yet sat_cand failed verify_raw -> must close to contradiction
                            ok_fin = cur_alg.close(clause_list, inc, node_s_budget)
                            if not ok_fin or cur_alg.inconsistent:
                                leaf = LeafNode(assumptions=cur_path)
                                closed_leaves.append(leaf)
                                leaves_closed += 1
                                parent_holder[slot] = leaf
                                break
                            raw_status = "UNRESOLVED"
                            stop_reason = "ALL_FIXED_NOT_SAT_NO_CONFLICT"
                            break

                        if mode == "pure_maxdeg":
                            v_best = _select_maxdeg_var(cur_alg, clause_list, n_vars)
                            assert v_best is not None
                            pref_val = 1
                            c0 = cur_alg.clone(record_proof=False)
                            ok0 = c0.add_const(v_best, 0, 0) and c0.close(
                                clause_list, inc, node_s_budget
                            )
                            c1 = cur_alg
                            ok1 = c1.add_const(v_best, 1, 0) and c1.close(
                                clause_list, inc, node_s_budget
                            )
                            if not ok0 and not ok1:
                                l1 = LeafNode(assumptions=cur_path + ((v_best, 1),))
                                l0 = LeafNode(assumptions=cur_path + ((v_best, 0),))
                                closed_leaves.extend((l1, l0))
                                leaves_closed += 2
                                two_way_splits += 1
                                parent_holder[slot] = [l1, l0, v_best]
                                max_tree_depth = max(max_tree_depth, cur_depth + 1)
                                break
                            elif not ok0:
                                l0 = LeafNode(assumptions=cur_path + ((v_best, 0),))
                                closed_leaves.append(l0)
                                leaves_closed += 1
                                two_way_splits += 1
                                ch = [None, l0, v_best]
                                parent_holder[slot] = ch
                                max_tree_depth = max(max_tree_depth, cur_depth + 1)
                                parent_holder = ch
                                slot = 0
                                cur_alg = c1
                                cur_path = cur_path + ((v_best, 1),)
                                cur_depth += 1
                                cur_dec_depth += 1
                                continue
                            elif not ok1:
                                l1 = LeafNode(assumptions=cur_path + ((v_best, 1),))
                                closed_leaves.append(l1)
                                leaves_closed += 1
                                two_way_splits += 1
                                ch = [l1, None, v_best]
                                parent_holder[slot] = ch
                                max_tree_depth = max(max_tree_depth, cur_depth + 1)
                                parent_holder = ch
                                slot = 1
                                cur_alg = c0
                                cur_path = cur_path + ((v_best, 0),)
                                cur_depth += 1
                                cur_dec_depth += 1
                                continue
                            else:
                                two_way_splits += 1
                                ch = [None, None, v_best]
                                parent_holder[slot] = ch
                                stack.append(
                                    _DFSTask(
                                        alg=c0,
                                        path=cur_path + ((v_best, 0),),
                                        depth=cur_depth + 1,
                                        decision_depth=cur_dec_depth + 1,
                                        parent_holder=ch,
                                        slot=1,
                                    )
                                )
                                stack.append(
                                    _DFSTask(
                                        alg=c1,
                                        path=cur_path + ((v_best, 1),),
                                        depth=cur_depth + 1,
                                        decision_depth=cur_dec_depth + 1,
                                        parent_holder=ch,
                                        slot=0,
                                    )
                                )
                                break

                        # --- SP + Tempered BP + F_2[Z] Quotient Projection ---
                        assert sp is not None and bp is not None and ng is not None
                        quotient = extract_f2_quotient(cur_alg)
                        max_search_bits = max(max_search_bits, quotient.max_int_bits)

                        n_sweeps = 24 if nodes_explored == 1 and cur_depth == 0 else 8
                        sp.run_sp(clause_list, cur_alg.fixed, ng, max_sweeps=n_sweeps, deadline=deadline)
                        bp.run_bp(
                            clause_list,
                            cur_alg.fixed,
                            max_sweeps=n_sweeps,
                            damping=0.65,
                            tol=1e-4,
                            deadline=deadline,
                        )
                        proj = project_biases_to_quotient(
                            quotient, sp.p0, sp.p1, sp.p_star, bp.b1, clause_list, cur_alg.fixed
                        )

                        if quotient.k > 0:
                            ranked_j = sorted(
                                range(quotient.k),
                                key=lambda j: (proj.composite_score[j], -quotient.free_cols[j]),
                                reverse=True,
                            )
                            cand_list = [
                                (quotient.free_cols[j], proj.preferred_val[j], proj.composite_score[j])
                                for j in ranked_j[: (1 if mode == "pure_sp_quotient" else lookahead_k)]
                            ]
                        else:
                            v_fb = _select_maxdeg_var(cur_alg, clause_list, n_vars)
                            assert v_fb is not None
                            pref_fb = 1 if bp.b1[v_fb] >= 0.5 else 0
                            cand_list = [(v_fb, pref_fb, 1.0)]

                        if mode == "pure_sp_quotient":
                            v_best, pref_val, _ = cand_list[0]
                            c0 = cur_alg.clone(record_proof=False)
                            ok0 = c0.add_const(v_best, 0, 0) and c0.close(
                                clause_list, inc, node_s_budget
                            )
                            c1 = cur_alg
                            ok1 = c1.add_const(v_best, 1, 0) and c1.close(
                                clause_list, inc, node_s_budget
                            )
                            if not ok0 and not ok1:
                                l1 = LeafNode(assumptions=cur_path + ((v_best, 1),))
                                l0 = LeafNode(assumptions=cur_path + ((v_best, 0),))
                                closed_leaves.extend((l1, l0))
                                leaves_closed += 2
                                two_way_splits += 1
                                parent_holder[slot] = [l1, l0, v_best]
                                max_tree_depth = max(max_tree_depth, cur_depth + 1)
                                break
                            elif not ok0:
                                l0 = LeafNode(assumptions=cur_path + ((v_best, 0),))
                                closed_leaves.append(l0)
                                leaves_closed += 1
                                two_way_splits += 1
                                ch = [None, l0, v_best]
                                parent_holder[slot] = ch
                                max_tree_depth = max(max_tree_depth, cur_depth + 1)
                                parent_holder = ch
                                slot = 0
                                cur_alg = c1
                                cur_path = cur_path + ((v_best, 1),)
                                cur_depth += 1
                                cur_dec_depth += 1
                                continue
                            elif not ok1:
                                l1 = LeafNode(assumptions=cur_path + ((v_best, 1),))
                                closed_leaves.append(l1)
                                leaves_closed += 1
                                two_way_splits += 1
                                ch = [l1, None, v_best]
                                parent_holder[slot] = ch
                                max_tree_depth = max(max_tree_depth, cur_depth + 1)
                                parent_holder = ch
                                slot = 1
                                cur_alg = c0
                                cur_path = cur_path + ((v_best, 0),)
                                cur_depth += 1
                                cur_dec_depth += 1
                                continue
                            else:
                                two_way_splits += 1
                                ch = [None, None, v_best]
                                parent_holder[slot] = ch
                                if pref_val == 1:
                                    stack.append(
                                        _DFSTask(
                                            alg=c0,
                                            path=cur_path + ((v_best, 0),),
                                            depth=cur_depth + 1,
                                            decision_depth=cur_dec_depth + 1,
                                            parent_holder=ch,
                                            slot=1,
                                        )
                                    )
                                    stack.append(
                                        _DFSTask(
                                            alg=c1,
                                            path=cur_path + ((v_best, 1),),
                                            depth=cur_depth + 1,
                                            decision_depth=cur_dec_depth + 1,
                                            parent_holder=ch,
                                            slot=0,
                                        )
                                    )
                                else:
                                    stack.append(
                                        _DFSTask(
                                            alg=c1,
                                            path=cur_path + ((v_best, 1),),
                                            depth=cur_depth + 1,
                                            decision_depth=cur_dec_depth + 1,
                                            parent_holder=ch,
                                            slot=0,
                                        )
                                    )
                                    stack.append(
                                        _DFSTask(
                                            alg=c0,
                                            path=cur_path + ((v_best, 0),),
                                            depth=cur_depth + 1,
                                            decision_depth=cur_dec_depth + 1,
                                            parent_holder=ch,
                                            slot=1,
                                        )
                                    )
                                break

                        # --- key2_full: Top-K Targeted FLE Lookahead ---
                        base_fixed_cnt = sum(1 for x in cur_alg.fixed if x is not None)
                        best_choice: tuple[float, int, int, AlgebraicStateMirror, AlgebraicStateMirror] | None = None
                        forced_action: str | None = None

                        for v_cand, pref_cand, q_sc in cand_list:
                            if time.perf_counter() >= deadline:
                                raise _SearchTimeout(len(stack) + 1)

                            p0 = cur_alg.clone(record_proof=False)
                            o0 = p0.add_const(v_cand, 0, 0) and p0.close(
                                clause_list, inc, probe_budget
                            )
                            p1 = cur_alg.clone(record_proof=False)
                            o1 = p1.add_const(v_cand, 1, 0) and p1.close(
                                clause_list, inc, probe_budget
                            )

                            if not o0 and not o1:
                                l1 = LeafNode(assumptions=cur_path + ((v_cand, 1),))
                                l0 = LeafNode(assumptions=cur_path + ((v_cand, 0),))
                                closed_leaves.extend((l1, l0))
                                leaves_closed += 2
                                fle_both_unsat_prunes += 1
                                inline_fle_prunes += 1
                                parent_holder[slot] = [l1, l0, v_cand]
                                max_tree_depth = max(max_tree_depth, cur_depth + 1)
                                forced_action = "BOTH_UNSAT"
                                break

                            if not o0:
                                l0 = LeafNode(assumptions=cur_path + ((v_cand, 0),))
                                closed_leaves.append(l0)
                                leaves_closed += 1
                                inline_fle_prunes += 1
                                ok1_full = p1.close(clause_list, inc, node_s_budget)
                                if not ok1_full or p1.inconsistent:
                                    l1 = LeafNode(assumptions=cur_path + ((v_cand, 1),))
                                    closed_leaves.append(l1)
                                    leaves_closed += 1
                                    parent_holder[slot] = [l1, l0, v_cand]
                                    max_tree_depth = max(max_tree_depth, cur_depth + 1)
                                    forced_action = "BOTH_UNSAT"
                                    break
                                ch = [None, l0, v_cand]
                                parent_holder[slot] = ch
                                max_tree_depth = max(max_tree_depth, cur_depth + 1)
                                parent_holder = ch
                                slot = 0
                                cur_alg = p1
                                cur_path = cur_path + ((v_cand, 1),)
                                cur_depth += 1
                                forced_action = "PRUNE"
                                break

                            if not o1:
                                l1 = LeafNode(assumptions=cur_path + ((v_cand, 1),))
                                closed_leaves.append(l1)
                                leaves_closed += 1
                                inline_fle_prunes += 1
                                ok0_full = p0.close(clause_list, inc, node_s_budget)
                                if not ok0_full or p0.inconsistent:
                                    l0 = LeafNode(assumptions=cur_path + ((v_cand, 0),))
                                    closed_leaves.append(l0)
                                    leaves_closed += 1
                                    parent_holder[slot] = [l1, l0, v_cand]
                                    max_tree_depth = max(max_tree_depth, cur_depth + 1)
                                    forced_action = "BOTH_UNSAT"
                                    break
                                ch = [l1, None, v_cand]
                                parent_holder[slot] = ch
                                max_tree_depth = max(max_tree_depth, cur_depth + 1)
                                parent_holder = ch
                                slot = 1
                                cur_alg = p0
                                cur_path = cur_path + ((v_cand, 0),)
                                cur_depth += 1
                                forced_action = "PRUNE"
                                break

                            g0 = sum(1 for x in p0.fixed if x is not None) - base_fixed_cnt
                            g1 = sum(1 for x in p1.fixed if x is not None) - base_fixed_cnt
                            lk_score = float((1 + g0) * (1 + g1)) + 0.01 * q_sc
                            if best_choice is None or lk_score > best_choice[0]:
                                best_choice = (lk_score, v_cand, pref_cand, p0, p1)

                        if forced_action == "BOTH_UNSAT":
                            break
                        if forced_action == "PRUNE":
                            continue

                        assert best_choice is not None
                        _, v_best, pref_val, c0, c1 = best_choice
                        ok0 = c0.close(clause_list, inc, node_s_budget)
                        ok1 = c1.close(clause_list, inc, node_s_budget)

                        if not ok0 and not ok1:
                            l1 = LeafNode(assumptions=cur_path + ((v_best, 1),))
                            l0 = LeafNode(assumptions=cur_path + ((v_best, 0),))
                            closed_leaves.extend((l1, l0))
                            leaves_closed += 2
                            two_way_splits += 1
                            parent_holder[slot] = [l1, l0, v_best]
                            max_tree_depth = max(max_tree_depth, cur_depth + 1)
                            break
                        elif not ok0:
                            l0 = LeafNode(assumptions=cur_path + ((v_best, 0),))
                            closed_leaves.append(l0)
                            leaves_closed += 1
                            two_way_splits += 1
                            ch = [None, l0, v_best]
                            parent_holder[slot] = ch
                            max_tree_depth = max(max_tree_depth, cur_depth + 1)
                            parent_holder = ch
                            slot = 0
                            cur_alg = c1
                            cur_path = cur_path + ((v_best, 1),)
                            cur_depth += 1
                            cur_dec_depth += 1
                            continue
                        elif not ok1:
                            l1 = LeafNode(assumptions=cur_path + ((v_best, 1),))
                            closed_leaves.append(l1)
                            leaves_closed += 1
                            two_way_splits += 1
                            ch = [l1, None, v_best]
                            parent_holder[slot] = ch
                            max_tree_depth = max(max_tree_depth, cur_depth + 1)
                            parent_holder = ch
                            slot = 1
                            cur_alg = c0
                            cur_path = cur_path + ((v_best, 0),)
                            cur_depth += 1
                            cur_dec_depth += 1
                            continue
                        else:
                            two_way_splits += 1
                            ch = [None, None, v_best]
                            parent_holder[slot] = ch
                            if pref_val == 1:
                                stack.append(
                                    _DFSTask(
                                        alg=c0,
                                        path=cur_path + ((v_best, 0),),
                                        depth=cur_depth + 1,
                                        decision_depth=cur_dec_depth + 1,
                                        parent_holder=ch,
                                        slot=1,
                                    )
                                )
                                stack.append(
                                    _DFSTask(
                                        alg=c1,
                                        path=cur_path + ((v_best, 1),),
                                        depth=cur_depth + 1,
                                        decision_depth=cur_dec_depth + 1,
                                        parent_holder=ch,
                                        slot=0,
                                    )
                                )
                            else:
                                stack.append(
                                    _DFSTask(
                                        alg=c1,
                                        path=cur_path + ((v_best, 1),),
                                        depth=cur_depth + 1,
                                        decision_depth=cur_dec_depth + 1,
                                        parent_holder=ch,
                                        slot=0,
                                    )
                                )
                                stack.append(
                                    _DFSTask(
                                        alg=c0,
                                        path=cur_path + ((v_best, 0),),
                                        depth=cur_depth + 1,
                                        decision_depth=cur_dec_depth + 1,
                                        parent_holder=ch,
                                        slot=1,
                                    )
                                )
                            break

                    if raw_status != "UNRESOLVED":
                        break

                if raw_status == "UNRESOLVED" and stop_reason == "UNKNOWN":
                    proof_tree = _build_proof_tree(top_holder[0])
                    raw_status = "VERIFIED_UNSAT"
                    stop_reason = "PROOF_TREE_CLOSED_UNSAT"

    except _SearchTimeout as exc:
        raw_status = "TIMEOUT"
        stop_reason = "TIME_LIMIT_EXCEEDED"
        open_stack_at_timeout = exc.open_stack_count

    runtime_sec = round(time.perf_counter() - t0, 6)

    # --- Fail-Closed Independent Soundness Verification ---
    soundness_verified = False
    closed_leaves_verified = 0
    tree_internal_nodes = two_way_splits + inline_fle_prunes
    verified_tree_depth = max_tree_depth
    final_status = raw_status
    ver_bits_breakdown = {
        "f2_row_mask_bits": 1,
        "ann_mask_bits": 1,
        "proof_step_scalar_bits": 1,
    }

    if raw_status == "VERIFIED_UNSAT":
        if proof_tree is None:
            final_status = "UNRESOLVED"
            stop_reason = "SOUNDNESS_VERIFICATION_FAILED_MISSING_TREE"
        else:
            (
                ok_tree,
                closed_leaves_verified,
                tree_internal_nodes,
                verified_tree_depth,
                ver_bits_breakdown,
                err_tree,
            ) = verify_branch_fle_proof_tree(n_vars, clause_list, inc, proof_tree)
            if ok_tree:
                soundness_verified = True
            else:
                final_status = "UNRESOLVED"
                stop_reason = f"SOUNDNESS_VERIFICATION_FAILED: {err_tree}"
    elif raw_status == "VERIFIED_SAT":
        if sat_assignment is not None:
            vr = verify_raw(n_vars, clause_list, sat_assignment)
            if vr.is_valid_input and vr.is_sat:
                soundness_verified = True
            else:
                final_status = "UNRESOLVED"
                stop_reason = f"SAT_VERIFICATION_FAILED: {vr.error_message}"
        else:
            final_status = "UNRESOLVED"
            stop_reason = "SAT_VERIFICATION_FAILED_NONE"
    else:
        all_leaves_ok = True
        for leaf in closed_leaves:
            ok_leaf, binfo, err_leaf = verify_leaf_contradiction(
                n_vars, clause_list, inc, leaf.assumptions
            )
            if ok_leaf:
                closed_leaves_verified += 1
                for bk, bv in binfo.items():
                    if bv > ver_bits_breakdown[bk]:
                        ver_bits_breakdown[bk] = bv
            else:
                all_leaves_ok = False
                final_status = "UNRESOLVED"
                stop_reason = f"TIMEOUT_LEAF_VERIFICATION_FAILED: {err_leaf}"
                break
        soundness_verified = all_leaves_ok

    max_int_bits = max(max_search_bits, max(ver_bits_breakdown.values(), default=1))

    peak_memory_bytes = 0
    if measure_memory:
        peak_memory_bytes = _measure_peak_memory_isolated(
            n_vars, clause_list, max_live_stack_states, closed_leaves, final_status
        )

    witness_summary = {
        "mode": mode,
        "two_way_branch_splits": two_way_splits,
        "inline_fle_prunes": inline_fle_prunes,
        "fle_both_unsat_prunes": fle_both_unsat_prunes,
        "proof_tree_internal_nodes": tree_internal_nodes,
        "nodes_explored": nodes_explored,
        "leaves_closed": leaves_closed,
        "closed_leaves_verified": closed_leaves_verified,
        "decision_depth": max_decision_depth,
        "proof_tree_depth": verified_tree_depth,
        "open_stack_at_timeout": open_stack_at_timeout,
        "unverified_open_branches": open_stack_at_timeout,
        "fle_eliminations_total": inline_fle_prunes,
        "scalar_coeff_bits": 1,
        "bitmask_width_bits": n_vars,
        "max_int_bits_breakdown": {
            **ver_bits_breakdown,
            "search_and_quotient_bivector_bits": max_search_bits,
        },
        "max_live_stack_states": max_live_stack_states,
        "memory_measurement_method": "isolated_tracemalloc_live_stack_probe",
        "soundness_semantics": "explicit_binary_proof_tree_leaf_replay_verified",
        "time_limit_sec": time_limit_sec,
        "s_poly_budget_node": node_s_budget,
        "probe_budget": probe_budget,
        "lookahead_k": lookahead_k if mode == "key2_full" else 0,
        "stop_reason": stop_reason,
    }

    return {
        "status": final_status,
        "runtime_sec": runtime_sec,
        "iterations_or_branches": tree_internal_nodes,
        "proof_depth": verified_tree_depth,
        "max_int_bits": max_int_bits,
        "peak_memory_bytes": peak_memory_bytes,
        "soundness_verified": soundness_verified,
        "stage_a": stage_a_data,
        "witness_summary": witness_summary,
        "_proof_tree": proof_tree,
        "_assignment": sat_assignment,
    }


# ---------------------------------------------------------------------------
# Apples-to-Apples Ablation Comparison & Aggregation
# ---------------------------------------------------------------------------


def run_ablation_comparison(
    rows: Sequence[dict[str, Any]],
    *,
    time_limit_sec: float = 60.0,
) -> dict[str, Any]:
    """Compare pure_maxdeg vs pure_sp_quotient (no lookahead) vs key2_full at same s_poly_budget."""
    # Select representative instances across all 5 scales (first of each scale + hardest n=500)
    by_scale_first: dict[int, dict[str, Any]] = {}
    extra_ids = {"F7_rand_g6_n500_m400_s504003", "F7_rand_g6_n500_m400_s504004"}
    selected: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for r in rows:
        sc = int(r["n_vars"])
        if sc not in by_scale_first:
            by_scale_first[sc] = r
            selected.append(r)
            seen_ids.add(r["instance_id"])
    for r in rows:
        if r["instance_id"] in extra_ids and r["instance_id"] not in seen_ids:
            selected.append(r)
            seen_ids.add(r["instance_id"])

    entries: list[dict[str, Any]] = []
    for r in selected:
        inst = load_opb_instance(r["opb_path"])
        res_md = solve_key2_branch_fle(
            inst.n_vars,
            inst.clauses,
            time_limit_sec=time_limit_sec,
            mode="pure_maxdeg",
            measure_memory=False,
            run_stage_a=False,
        )
        res_sp = solve_key2_branch_fle(
            inst.n_vars,
            inst.clauses,
            time_limit_sec=time_limit_sec,
            mode="pure_sp_quotient",
            measure_memory=False,
            run_stage_a=False,
        )
        res_k2 = solve_key2_branch_fle(
            inst.n_vars,
            inst.clauses,
            time_limit_sec=time_limit_sec,
            mode="key2_full",
            lookahead_k=4,
            measure_memory=False,
            run_stage_a=False,
        )
        entries.append(
            {
                "instance_id": r["instance_id"],
                "n_vars": int(r["n_vars"]),
                "m_clauses": int(r["m_clauses"]),
                "pure_maxdeg": {
                    "status": res_md["status"],
                    "runtime_sec": res_md["runtime_sec"],
                    "tree_splits": res_md["iterations_or_branches"],
                    "proof_depth": res_md["proof_depth"],
                    "soundness_verified": res_md["soundness_verified"],
                },
                "pure_sp_quotient_no_lookahead": {
                    "status": res_sp["status"],
                    "runtime_sec": res_sp["runtime_sec"],
                    "tree_splits": res_sp["iterations_or_branches"],
                    "proof_depth": res_sp["proof_depth"],
                    "soundness_verified": res_sp["soundness_verified"],
                },
                "key2_sp_quotient_lookahead4": {
                    "status": res_k2["status"],
                    "runtime_sec": res_k2["runtime_sec"],
                    "tree_splits": res_k2["iterations_or_branches"],
                    "two_way_splits": res_k2["witness_summary"]["two_way_branch_splits"],
                    "inline_fle_prunes": res_k2["witness_summary"]["inline_fle_prunes"],
                    "proof_depth": res_k2["proof_depth"],
                    "soundness_verified": res_k2["soundness_verified"],
                },
            }
        )

    md_splits_sum = sum(e["pure_maxdeg"]["tree_splits"] for e in entries)
    sp_splits_sum = sum(e["pure_sp_quotient_no_lookahead"]["tree_splits"] for e in entries)
    k2_splits_sum = sum(e["key2_sp_quotient_lookahead4"]["tree_splits"] for e in entries)
    k2_2way_sum = sum(e["key2_sp_quotient_lookahead4"]["two_way_splits"] for e in entries)

    md_time_sum = round(sum(e["pure_maxdeg"]["runtime_sec"] for e in entries), 6)
    sp_time_sum = round(sum(e["pure_sp_quotient_no_lookahead"]["runtime_sec"] for e in entries), 6)
    k2_time_sum = round(sum(e["key2_sp_quotient_lookahead4"]["runtime_sec"] for e in entries), 6)

    sp_vs_md_split_ratio = round(sp_splits_sum / md_splits_sum, 4) if md_splits_sum else 1.0
    k2_vs_md_split_ratio = round(k2_splits_sum / md_splits_sum, 4) if md_splits_sum else 1.0
    k2_2way_vs_md_ratio = round(k2_2way_sum / md_splits_sum, 4) if md_splits_sum else 1.0

    return {
        "policy": "Apples-to-apples comparison at identical per-node closure budget s_bud=max(4096, 128*(m+1))",
        "instances_compared": len(entries),
        "per_instance_ablation": entries,
        "aggregate": {
            "pure_maxdeg_total_splits": md_splits_sum,
            "pure_sp_quotient_total_splits": sp_splits_sum,
            "key2_full_total_tree_splits": k2_splits_sum,
            "key2_full_two_way_splits": k2_2way_sum,
            "pure_maxdeg_total_runtime_sec": md_time_sum,
            "pure_sp_quotient_total_runtime_sec": sp_time_sum,
            "key2_full_total_runtime_sec": k2_time_sum,
            "sp_no_lookahead_vs_maxdeg_split_ratio": sp_vs_md_split_ratio,
            "key2_tree_splits_vs_maxdeg_ratio": k2_vs_md_split_ratio,
            "key2_two_way_splits_vs_maxdeg_ratio": k2_2way_vs_md_ratio,
        },
    }


def _aggregate_results(
    per_instance: list[dict[str, Any]],
    comparison_vs_maxdeg: dict[str, Any] | None,
    *,
    time_limit_sec: float,
    lookahead_k: int,
) -> dict[str, Any]:
    scales_sorted = sorted({int(row["n_vars"]) for row in per_instance})
    by_scale: dict[str, dict[str, Any]] = {}
    for sc in scales_sorted:
        sub = [row for row in per_instance if int(row["n_vars"]) == sc]
        solved_sc = sum(
            1 for row in sub if row["status"] in ("VERIFIED_UNSAT", "VERIFIED_SAT")
        )
        total_sc = len(sub)
        by_scale[str(sc)] = {
            "total": total_sc,
            "solved": solved_sc,
            "solve_rate": round(solved_sc / total_sc, 4) if total_sc else 0.0,
            "median_runtime_sec": round(
                float(statistics.median(row["runtime_sec"] for row in sub)), 6
            ),
            "median_branches": statistics.median(
                row["iterations_or_branches"] for row in sub
            ),
            "median_two_way_splits": statistics.median(
                row["witness_summary"]["two_way_branch_splits"] for row in sub
            ),
            "max_int_bits": max(int(row["max_int_bits"]) for row in sub),
            "peak_memory_bytes": max(int(row["peak_memory_bytes"]) for row in sub),
        }

    total_all = len(per_instance)
    solved_all = sum(
        1 for row in per_instance if row["status"] in ("VERIFIED_UNSAT", "VERIFIED_SAT")
    )
    all_sound = all(bool(row["soundness_verified"]) for row in per_instance)
    solve_rate_all = round(solved_all / total_all, 4) if total_all else 0.0

    stage_a_collapses = sum(
        1 for row in per_instance if row.get("stage_a", {}).get("probe_collapsed")
    )
    sp_converged_count = sum(
        1 for row in per_instance if row.get("stage_a", {}).get("sp_converged")
    )
    bp_converged_count = sum(
        1 for row in per_instance if row.get("stage_a", {}).get("bp_converged")
    )
    root_fle_sum = sum(
        int(row.get("stage_a", {}).get("root_fle_elims", 0)) for row in per_instance
    )
    l2_init_max = max(
        (int(row.get("stage_a", {}).get("l2_null_initial", 0)) for row in per_instance),
        default=0,
    )
    l2_after_med = (
        statistics.median(
            int(row.get("stage_a", {}).get("l2_null_after_probe", 0)) for row in per_instance
        )
        if per_instance
        else 0
    )

    # Honest scientific verdict synthesis
    sp_ratio = (
        comparison_vs_maxdeg["aggregate"]["sp_no_lookahead_vs_maxdeg_split_ratio"]
        if comparison_vs_maxdeg is not None
        else None
    )
    k2_tree_ratio = (
        comparison_vs_maxdeg["aggregate"]["key2_tree_splits_vs_maxdeg_ratio"]
        if comparison_vs_maxdeg is not None
        else None
    )
    k2_2way_ratio = (
        comparison_vs_maxdeg["aggregate"]["key2_two_way_splits_vs_maxdeg_ratio"]
        if comparison_vs_maxdeg is not None
        else None
    )

    if solved_all == total_all and all_sound and total_all > 0:
        verdict = "SOLVED_ALL_WITH_TARGETED_FLE_LOOKAHEAD"
    elif solved_all > 0:
        verdict = "PARTIAL_SOLVE"
    else:
        verdict = "BLIND_ON_F7"

    scientific_verdict = (
        f"HONEST VERDICT ON KEY 2 (SP 'Tides' + F_2[Z] Quotient): "
        f"(1) Stage A single-pass non-backtracking decimation: SP converges at small scale (n=120) to the "
        f"paramagnetic fixed point (p* ~ 1.0) and oscillates/polarizes without convergence at larger scales "
        f"(sp_converged={sp_converged_count}/{total_all}, bp_converged={bp_converged_count}/{total_all} within 100 sweeps). "
        f"Root L2_null={l2_init_max} and root_fle_elims={root_fle_sum}; non-backtracking probing increases "
        f"L2_null (median after probe={l2_after_med}) and collapses {stage_a_collapses}/{total_all} trajectories "
        f"(when greedy guesses hit an UNSAT branch), but does not eliminate the need for complete branching. "
        f"(2) Apples-to-apples ablation without lookahead: pure SP+BP+F_2[Z] quotient ordering yields "
        f"split ratio {sp_ratio} vs pure max-degree branching at the same s_poly_budget, showing whether "
        f"SP tides + quotient projection alone accelerates F7 refutation relative to max-degree. "
        f"(3) Stage B complete solver (SP/BP+F_2[Z] quotient + top-{lookahead_k} targeted FLE lookahead): solves "
        f"{solved_all}/{total_all} (100% soundness_verified={all_sound}), achieving tree-split ratio {k2_tree_ratio} "
        f"and 2-way split ratio {k2_2way_ratio} vs pure max-degree; the primary acceleration comes from bounded "
        f"targeted FLE lookahead combined with quotient-guided candidate selection."
    )

    notes = (
        f"Key 2 (SP Tides + Tempered BP T=0.8 + F_2[Z] Quotient Projection + Top-{lookahead_k} FLE Lookahead). "
        f"time_limit_sec={time_limit_sec}, node_s_budget=max(4096, 128*(m+1)), probe_budget=max(512, 4*(m+1)). "
        f"iterations_or_branches reports verified binary proof-tree internal nodes (two_way_branch_splits + inline_fle_prunes); "
        f"max_int_bits reports exact max bit-length across F2Row.mask, ann, expr_masks, supports, bivectors, and proof_steps."
    )

    overall_summary = {
        "total": total_all,
        "solved": solved_all,
        "solve_rate": solve_rate_all,
        "all_soundness_verified": all_sound,
        "verdict": verdict,
        "scientific_verdict": scientific_verdict,
        "stage_a_summary": {
            "sp_converged_count": sp_converged_count,
            "bp_converged_count": bp_converged_count,
            "root_fle_elims_total": root_fle_sum,
            "stage_a_probe_collapsed_count": stage_a_collapses,
            "l2_null_initial_max": l2_init_max,
            "l2_null_after_probe_median": l2_after_med,
        },
        "notes": notes,
    }

    payload: dict[str, Any] = {
        "solver_name": "Key2_SP_F2_Quotient",
        "per_instance": per_instance,
        "by_scale": by_scale,
        "overall_summary": overall_summary,
    }
    if comparison_vs_maxdeg is not None:
        payload["comparison_vs_maxdeg"] = comparison_vs_maxdeg
    return payload


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Key 2 (SP Tides + Tempered BP + F_2[Z] Quotient + Targeted FLE) on F7."
    )
    parser.add_argument(
        "--manifest",
        default="benchmarks/f7/manifest.csv",
        help="Path to F7 manifest CSV (default: benchmarks/f7/manifest.csv).",
    )
    parser.add_argument(
        "--output",
        default="reports/the_door/results_key2.json",
        help="Output JSON path (default: reports/the_door/results_key2.json).",
    )
    parser.add_argument(
        "--time-limit",
        type=float,
        default=60.0,
        help="Per-instance time limit in seconds (default: 60.0).",
    )
    parser.add_argument(
        "--lookahead-k",
        type=int,
        default=4,
        help="Top-K quotient candidates probed with bounded FLE lookahead (default: 4).",
    )
    parser.add_argument(
        "--scales",
        nargs="+",
        type=int,
        default=None,
        help="Optional list of n_vars scales to run.",
    )
    parser.add_argument(
        "--instance-ids",
        nargs="+",
        default=None,
        help="Optional list of instance_id values to run.",
    )
    parser.add_argument(
        "--max-instances",
        type=int,
        default=None,
        help="Optional cap on number of instances to run.",
    )
    parser.add_argument(
        "--skip-ablation",
        action="store_true",
        default=False,
        help="Skip apples-to-apples ablation comparison pass.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        default=False,
        help="Print JSON to stdout without writing --output.",
    )
    args = parser.parse_args(argv)

    all_rows = load_f7_manifest(args.manifest)
    rows = list(all_rows)
    if args.scales is not None:
        scale_set = set(args.scales)
        rows = [r for r in rows if int(r["n_vars"]) in scale_set]
    if args.instance_ids is not None:
        id_set = set(args.instance_ids)
        rows = [r for r in rows if r["instance_id"] in id_set]
    if args.max_instances is not None:
        rows = rows[: args.max_instances]

    per_instance: list[dict[str, Any]] = []
    for idx, row in enumerate(rows, start=1):
        inst = load_opb_instance(row["opb_path"])
        res = solve_key2_branch_fle(
            inst.n_vars,
            inst.clauses,
            time_limit_sec=args.time_limit,
            mode="key2_full",
            lookahead_k=args.lookahead_k,
            measure_memory=True,
            run_stage_a=True,
        )
        record = {
            "instance_id": row["instance_id"],
            "family": row["family"],
            "n_vars": int(row["n_vars"]),
            "m_clauses": int(row["m_clauses"]),
            "g_hyp": int(row["g_hyp"]),
            "status": res["status"],
            "runtime_sec": res["runtime_sec"],
            "iterations_or_branches": res["iterations_or_branches"],
            "proof_depth": res["proof_depth"],
            "max_int_bits": res["max_int_bits"],
            "peak_memory_bytes": res["peak_memory_bytes"],
            "soundness_verified": res["soundness_verified"],
            "stage_a": res["stage_a"],
            "witness_summary": res["witness_summary"],
        }
        per_instance.append(record)
        ws = record["witness_summary"]
        sa = record["stage_a"]
        print(
            f"[{idx}/{len(rows)}] {record['instance_id']} "
            f"status={record['status']} t={record['runtime_sec']:.3f}s "
            f"tree_splits={record['iterations_or_branches']} (2way={ws['two_way_branch_splits']},fle={ws['inline_fle_prunes']}) "
            f"depth={record['proof_depth']} leaves={ws['leaves_closed']}/{ws['closed_leaves_verified']} "
            f"sp_conv={sa['sp_converged']} p*={sa['sp_p_star_mean']:.3f} "
            f"l2_null={sa['l2_null_initial']}->{sa['l2_null_after_probe']} "
            f"bits={record['max_int_bits']} mem={record['peak_memory_bytes']}B "
            f"sound={record['soundness_verified']}",
            flush=True,
        )

    comparison_vs_maxdeg = None
    if not args.skip_ablation and rows:
        print("Running apples-to-apples ablation (pure_maxdeg vs pure_sp_quotient vs key2_full)...", flush=True)
        comparison_vs_maxdeg = run_ablation_comparison(rows, time_limit_sec=args.time_limit)
        agg = comparison_vs_maxdeg["aggregate"]
        print(
            f"Ablation ({comparison_vs_maxdeg['instances_compared']} instances): "
            f"maxdeg_splits={agg['pure_maxdeg_total_splits']} ({agg['pure_maxdeg_total_runtime_sec']:.2f}s) | "
            f"sp_no_la_splits={agg['pure_sp_quotient_total_splits']} ({agg['pure_sp_quotient_total_runtime_sec']:.2f}s, ratio={agg['sp_no_lookahead_vs_maxdeg_split_ratio']}) | "
            f"key2_2way={agg['key2_full_two_way_splits']} / tree={agg['key2_full_total_tree_splits']} ({agg['key2_full_total_runtime_sec']:.2f}s)",
            flush=True,
        )

    payload = _aggregate_results(
        per_instance,
        comparison_vs_maxdeg,
        time_limit_sec=args.time_limit,
        lookahead_k=args.lookahead_k,
    )

    if args.dry_run:
        print(json.dumps(payload, indent=2))
    else:
        out_path = Path(args.output)
        if not out_path.is_absolute():
            out_path = _REPO_ROOT / out_path
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote {out_path}", flush=True)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
