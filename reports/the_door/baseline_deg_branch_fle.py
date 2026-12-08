#!/opt/homebrew/bin/python3.11
"""Control Baseline Solver for Milestone 2.0: Max-Degree Variable Branching + Layer 2.8 FLE.

Pure Python 3.11 stdlib + read-only primitives from `reports/the_door/layer28_mirror.py`.
Uses NO Z cutting planes, NO Survey Propagation, NO SDP, NO gadget peeling, and NO external SAT solvers.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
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
    RustIncidence,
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
    """Binary variable split node: var=1 first (`child_1`), then var=0 (`child_0`)."""

    var: int
    child_1: ProofNode
    child_0: ProofNode


ProofNode = LeafNode | BranchNode


@dataclass
class _DFSTask:
    alg: AlgebraicStateMirror
    path: tuple[tuple[int, int], ...]
    depth: int
    parent_holder: list[Any] | None
    slot: int


class _SearchTimeout(Exception):
    def __init__(self, open_stack_count: int) -> None:
        super().__init__("Search exceeded deadline")
        self.open_stack_count = open_stack_count


# ---------------------------------------------------------------------------
# Max-Degree Variable Selection & Candidate Assignment Check
# ---------------------------------------------------------------------------


def select_max_degree_var(
    alg: AlgebraicStateMirror,
    clauses: Sequence[tuple[int, int, int]],
    n_vars: int,
) -> int | None:
    """Select unfixed variable maximizing active clause degree; ties broken by lowest index.

    An active clause is one where:
      - no literal is fixed to 1 (`alg.fixed[x] != 1` for all literals in the clause), and
      - `len({x for x in (a, b, c) if alg.fixed[x] is None}) >= 2`.

    Returns `None` if all variables are fixed or every unfixed variable has active degree 0.
    """
    fixed = alg.fixed
    unfixed = [v for v in range(n_vars) if fixed[v] is None]
    if not unfixed:
        return None

    active_deg = [0] * n_vars
    any_active = False
    for a, b, c in clauses:
        if fixed[a] == 1 or fixed[b] == 1 or fixed[c] == 1:
            continue
        u_vars: set[int] = set()
        if fixed[a] is None:
            u_vars.add(a)
        if fixed[b] is None:
            u_vars.add(b)
        if fixed[c] is None:
            u_vars.add(c)
        if len(u_vars) >= 2:
            any_active = True
            for v in u_vars:
                active_deg[v] += 1

    if not any_active:
        return None

    return min(unfixed, key=lambda v: (-active_deg[v], v))


def _check_candidate_sat(
    alg: AlgebraicStateMirror,
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
) -> list[int] | None:
    """Check if the F2 particular solution (or zero-completion of fixed vars) satisfies all clauses."""
    cand = alg.particular_f2_assignment()
    res = verify_raw(n_vars, clauses, cand)
    if res.is_valid_input and res.is_sat:
        return cand

    zero_fill = [val if val is not None else 0 for val in alg.fixed]
    if zero_fill != cand:
        res2 = verify_raw(n_vars, clauses, zero_fill)
        if res2.is_valid_input and res2.is_sat:
            return zero_fill
    return None


# ---------------------------------------------------------------------------
# Assumption-Aware Algebraic + FLE Certificate & Proof-Tree Verifiers
# ---------------------------------------------------------------------------


def _is_const_eq(mask: int, rhs: int, v: int, val: int) -> bool:
    return rhs == val and mask == (1 << v)


def _is_pair_eq(mask: int, rhs: int, u: int, v: int, target_rhs: int) -> bool:
    return u != v and rhs == target_rhs and mask == ((1 << u) | (1 << v))


def verify_assumed_certificate(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    assumed_consts: Sequence[tuple[int, int]],
    proof_steps: Sequence[dict[str, Any]],
) -> tuple[bool, str]:
    """Verify an AlgebraicStateMirror proof trace starting from branch-assumed constants.

    Only pure F2, annihilator, unit propagation, and FailedLiteralElim steps are permitted
    (no integer cutting planes, no cluster axioms).
    """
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
    fle_passes: int = 4,
    use_fle: bool = True,
) -> tuple[bool, str]:
    """Independently replay and certificate-check a leaf refutation from scratch."""
    m = len(clauses)
    s_poly_budget = 16 * (m + 1) * (n_vars + 1)
    step_s_budget = max(512, s_poly_budget // (n_vars + 1))

    # Try fast step_s_budget first; if ancestor accumulated more Deg3 steps, allow s_poly_budget.
    budgets = (step_s_budget, s_poly_budget) if step_s_budget < s_poly_budget else (s_poly_budget,)

    last_err = "leaf did not refute"
    for close_budget in budgets:
        leaf_alg = AlgebraicStateMirror(n_vars, record_proof=True)
        seen_vars: set[int] = set()
        for aid, (av, aval) in enumerate(assumptions):
            if av < 0 or av >= n_vars or aval not in (0, 1):
                return False, f"invalid assumption ({av}, {aval})"
            if av in seen_vars:
                return False, f"duplicate assumption var {av}"
            seen_vars.add(av)
            if not leaf_alg.add_const(av, aval, aid):
                return False, f"unexpected conflict adding assumption ({av}, {aval})"
        leaf_alg.next_lemma_id = len(assumptions)

        ok = leaf_alg.init_from_instance(clauses)
        if ok:
            ok = leaf_alg.close(clauses, inc, close_budget)
        if ok and use_fle:
            ok, _ = leaf_alg.run_root_failed_literal_elim_with_budget(
                clauses,
                inc,
                probe_budget=step_s_budget,
                root_close_budget=step_s_budget,
                max_passes=max(8, fle_passes * (len(assumptions) + 1)),
                max_vars_per_pass=None,
                enforce_root_const_only_subproof=True,
                deadline=None,
            )

        if not ok and leaf_alg.inconsistent:
            ok_cert, err_cert = verify_assumed_certificate(
                n_vars, clauses, assumptions, leaf_alg.proof_steps
            )
            if ok_cert:
                return True, ""
            last_err = f"certificate failed: {err_cert}"
            return False, last_err

    return False, last_err


def verify_proof_tree(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    inc: RustIncidence,
    root: ProofNode,
    fle_passes: int = 4,
    use_fle: bool = True,
) -> tuple[bool, int, str]:
    """Verify full binary splitting structure and replay-check every leaf certificate."""
    stack: list[tuple[ProofNode, tuple[tuple[int, int], ...], set[int]]] = [
        (root, (), set())
    ]
    verified_leaves = 0

    while stack:
        node, path, used_vars = stack.pop()
        if isinstance(node, LeafNode):
            if node.assumptions != path:
                return (
                    False,
                    verified_leaves,
                    f"leaf assumption mismatch: expected {path}, got {node.assumptions}",
                )
            ok_leaf, err_leaf = verify_leaf_contradiction(
                n_vars,
                clauses,
                inc,
                node.assumptions,
                fle_passes=fle_passes,
                use_fle=use_fle,
            )
            if not ok_leaf:
                return False, verified_leaves, f"leaf {path}: {err_leaf}"
            verified_leaves += 1
        elif isinstance(node, BranchNode):
            v = node.var
            if v < 0 or v >= n_vars:
                return False, verified_leaves, f"invalid branch var {v}"
            if v in used_vars:
                return False, verified_leaves, f"duplicate branch var {v} on path {path}"
            next_used = used_vars | {v}
            stack.append((node.child_0, path + ((v, 0),), next_used))
            stack.append((node.child_1, path + ((v, 1),), next_used))
        else:
            return False, verified_leaves, f"unknown proof node type {type(node)}"

    return True, verified_leaves, ""


def _build_proof_tree(holder: list[Any]) -> ProofNode:
    """Convert internal mutable `[child_1_or_holder, child_0_or_holder, var]` into `BranchNode`."""
    c1, c0, var = holder
    assert c1 is not None and c0 is not None, "Incomplete proof-tree holder"
    node_1 = c1 if isinstance(c1, LeafNode) else _build_proof_tree(c1)
    node_0 = c0 if isinstance(c0, LeafNode) else _build_proof_tree(c0)
    return BranchNode(var=var, child_1=node_1, child_0=node_0)


# ---------------------------------------------------------------------------
# Phase B: Isolated tracemalloc Live-Stack Memory Probe
# ---------------------------------------------------------------------------


def _measure_peak_memory_isolated(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    max_live_stack_states: int,
    leaves_to_probe: Sequence[LeafNode],
    status: str,
    fle_passes: int,
    use_node_fle: bool,
) -> int:
    """Untimed isolated `tracemalloc.start(1)` measurement of live search + verifier heap."""
    m = len(clauses)
    s_poly_budget = 16 * (m + 1) * (n_vars + 1)
    step_s_budget = max(512, s_poly_budget // (n_vars + 1))

    tracemalloc.start(1)
    try:
        inc = RustIncidence.build(n_vars, clauses)
        root_alg = AlgebraicStateMirror(n_vars, record_proof=False)
        ok = root_alg.init_from_instance(clauses) and root_alg.close(
            clauses, inc, s_poly_budget
        )
        if ok:
            # Single-variable FLE probe captures live probe + subproof footprint without 50x multi-pass slowdown.
            root_alg.run_root_failed_literal_elim_with_budget(
                clauses,
                inc,
                probe_budget=step_s_budget,
                root_close_budget=step_s_budget,
                max_passes=1,
                max_vars_per_pass=1,
                enforce_root_const_only_subproof=True,
                deadline=None,
            )

        clones = [
            root_alg.clone(record_proof=False)
            for _ in range(max(1, max_live_stack_states))
        ]
        if clones:
            c0 = clones[0]
            c0.add_const(0, 1, 0)
            c0.close(clauses, inc, step_s_budget)

        if status == "VERIFIED_UNSAT" and leaves_to_probe:
            # Probe a representative leaf replay with record_proof=True.
            verify_leaf_contradiction(
                n_vars,
                clauses,
                inc,
                leaves_to_probe[0].assumptions,
                fle_passes=fle_passes,
                use_fle=use_node_fle,
            )

        _, peak_bytes = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()

    return int(peak_bytes)


# ---------------------------------------------------------------------------
# Core Control Baseline Solver
# ---------------------------------------------------------------------------


def solve_instance(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    *,
    time_limit_sec: float = 45.0,
    fle_passes: int = 4,
    node_fle: bool = True,
    enforce_root_const_only_subproof: bool = True,
    measure_memory: bool = True,
) -> dict[str, Any]:
    """Run Max-Degree Variable Branching + Layer 2.8 FLE (Control Baseline) on one instance."""
    clause_list = list(clauses)
    m_clauses = len(clause_list)
    s_poly_budget = 16 * (m_clauses + 1) * (n_vars + 1)
    step_s_budget = max(512, s_poly_budget // (n_vars + 1))

    # --- Phase A: Timed Search (tracemalloc strictly OFF) ---
    t0 = time.perf_counter()
    deadline = t0 + time_limit_sec

    inc = RustIncidence.build(n_vars, clause_list)
    branch_splits = 0
    nodes_explored = 1
    leaves_closed = 0
    max_depth = 0
    max_live_stack_states = 0
    fle_eliminations_total = 0
    root_fle_eliminations = 0
    open_stack_at_timeout = 0
    closed_leaves: list[LeafNode] = []

    raw_status = "UNRESOLVED"
    stop_reason = "UNKNOWN"
    proof_tree: ProofNode | None = None
    sat_assignment: list[int] | None = None
    root_holder: list[Any] | None = None

    try:
        root_alg = AlgebraicStateMirror(n_vars, record_proof=False)
        ok = root_alg.init_from_instance(clause_list)
        if ok:
            ok = root_alg.close(clause_list, inc, s_poly_budget)

        if ok:
            sat_cand = _check_candidate_sat(root_alg, n_vars, clause_list)
            if sat_cand is not None:
                raw_status = "VERIFIED_SAT"
                stop_reason = "SAT_ASSIGNMENT_VERIFIED"
                sat_assignment = sat_cand

        if raw_status == "UNRESOLVED" and ok and fle_passes > 0:
            if time.perf_counter() >= deadline:
                raise _SearchTimeout(1)
            ok, r_fle = root_alg.run_root_failed_literal_elim_with_budget(
                clause_list,
                inc,
                probe_budget=step_s_budget,
                root_close_budget=step_s_budget,
                max_passes=fle_passes,
                max_vars_per_pass=None,
                enforce_root_const_only_subproof=enforce_root_const_only_subproof,
                deadline=deadline,
            )
            root_fle_eliminations = r_fle
            fle_eliminations_total += r_fle
            if ok and time.perf_counter() >= deadline:
                raise _SearchTimeout(1)

        if raw_status == "UNRESOLVED":
            if not ok or root_alg.inconsistent:
                leaf = LeafNode(assumptions=())
                closed_leaves.append(leaf)
                leaves_closed = 1
                proof_tree = leaf
                raw_status = "VERIFIED_UNSAT"
                stop_reason = "ROOT_REFUTED_UNSAT"
            else:
                sat_cand = _check_candidate_sat(root_alg, n_vars, clause_list)
                if sat_cand is not None:
                    raw_status = "VERIFIED_SAT"
                    stop_reason = "SAT_ASSIGNMENT_VERIFIED"
                    sat_assignment = sat_cand
                else:
                    split_var = select_max_degree_var(root_alg, clause_list, n_vars)
                    if split_var is None:
                        raw_status = "UNRESOLVED"
                        stop_reason = "NO_ACTIVE_BRANCH_VAR_UNSAT_CHECK_FAILED"
                    else:
                        if time.perf_counter() >= deadline:
                            raise _SearchTimeout(1)
                        root_holder = [None, None, split_var]
                        branch_splits += 1
                        stack: list[_DFSTask] = [
                            _DFSTask(
                                alg=root_alg,
                                path=((split_var, 0),),
                                depth=1,
                                parent_holder=root_holder,
                                slot=1,
                            ),
                            _DFSTask(
                                alg=root_alg.clone(record_proof=False),
                                path=((split_var, 1),),
                                depth=1,
                                parent_holder=root_holder,
                                slot=0,
                            ),
                        ]

                        while stack:
                            max_live_stack_states = max(max_live_stack_states, len(stack))
                            if time.perf_counter() >= deadline:
                                raise _SearchTimeout(len(stack))

                            task = stack.pop()
                            nodes_explored += 1
                            if task.depth > max_depth:
                                max_depth = task.depth

                            node_alg = task.alg
                            b_var, b_val = task.path[-1]
                            ok_node = node_alg.add_const(b_var, b_val, 0) and node_alg.close(
                                clause_list, inc, step_s_budget
                            )

                            if ok_node:
                                sat_cand = _check_candidate_sat(
                                    node_alg, n_vars, clause_list
                                )
                                if sat_cand is not None:
                                    raw_status = "VERIFIED_SAT"
                                    stop_reason = "SAT_ASSIGNMENT_VERIFIED"
                                    sat_assignment = sat_cand
                                    break

                            if ok_node and node_fle and fle_passes > 0:
                                ok_node, n_fle = (
                                    node_alg.run_root_failed_literal_elim_with_budget(
                                        clause_list,
                                        inc,
                                        probe_budget=step_s_budget,
                                        root_close_budget=step_s_budget,
                                        max_passes=fle_passes,
                                        max_vars_per_pass=None,
                                        enforce_root_const_only_subproof=enforce_root_const_only_subproof,
                                        deadline=deadline,
                                    )
                                )
                                fle_eliminations_total += n_fle
                                if ok_node and time.perf_counter() >= deadline:
                                    raise _SearchTimeout(len(stack) + 1)

                            if not ok_node or node_alg.inconsistent:
                                leaf = LeafNode(assumptions=task.path)
                                closed_leaves.append(leaf)
                                leaves_closed += 1
                                assert task.parent_holder is not None
                                task.parent_holder[task.slot] = leaf
                                continue

                            sat_cand = _check_candidate_sat(node_alg, n_vars, clause_list)
                            if sat_cand is not None:
                                raw_status = "VERIFIED_SAT"
                                stop_reason = "SAT_ASSIGNMENT_VERIFIED"
                                sat_assignment = sat_cand
                                break

                            next_var = select_max_degree_var(
                                node_alg, clause_list, n_vars
                            )
                            if next_var is None:
                                raw_status = "UNRESOLVED"
                                stop_reason = "NO_ACTIVE_BRANCH_VAR_UNSAT_CHECK_FAILED"
                                break

                            if time.perf_counter() >= deadline:
                                raise _SearchTimeout(len(stack) + 1)

                            child_holder: list[Any] = [None, None, next_var]
                            assert task.parent_holder is not None
                            task.parent_holder[task.slot] = child_holder
                            branch_splits += 1
                            stack.append(
                                _DFSTask(
                                    alg=node_alg,
                                    path=task.path + ((next_var, 0),),
                                    depth=task.depth + 1,
                                    parent_holder=child_holder,
                                    slot=1,
                                )
                            )
                            stack.append(
                                _DFSTask(
                                    alg=node_alg.clone(record_proof=False),
                                    path=task.path + ((next_var, 1),),
                                    depth=task.depth + 1,
                                    parent_holder=child_holder,
                                    slot=0,
                                )
                            )

                        if raw_status == "UNRESOLVED" and stop_reason == "UNKNOWN":
                            proof_tree = _build_proof_tree(root_holder)
                            raw_status = "VERIFIED_UNSAT"
                            stop_reason = "PROOF_TREE_CLOSED_UNSAT"

    except _SearchTimeout as exc:
        raw_status = "TIMEOUT"
        stop_reason = "TIME_LIMIT_EXCEEDED"
        open_stack_at_timeout = exc.open_stack_count

    runtime_sec = round(time.perf_counter() - t0, 6)

    # --- Soundness Verification (Fail-Closed) ---
    soundness_verified = False
    closed_leaves_verified = 0
    final_status = raw_status

    if raw_status == "VERIFIED_UNSAT":
        if proof_tree is None:
            final_status = "UNRESOLVED"
            stop_reason = "SOUNDNESS_VERIFICATION_FAILED_MISSING_TREE"
            soundness_verified = False
        else:
            ok_tree, closed_leaves_verified, err_tree = verify_proof_tree(
                n_vars,
                clause_list,
                inc,
                proof_tree,
                fle_passes=fle_passes,
                use_fle=(node_fle and fle_passes > 0),
            )
            if ok_tree:
                soundness_verified = True
            else:
                final_status = "UNRESOLVED"
                stop_reason = f"SOUNDNESS_VERIFICATION_FAILED: {err_tree}"
                soundness_verified = False
    elif raw_status == "VERIFIED_SAT":
        if sat_assignment is not None:
            vr = verify_raw(n_vars, clause_list, sat_assignment)
            if vr.is_valid_input and vr.is_sat:
                soundness_verified = True
            else:
                final_status = "UNRESOLVED"
                stop_reason = f"SAT_VERIFICATION_FAILED: {vr.error_message}"
                soundness_verified = False
        else:
            final_status = "UNRESOLVED"
            stop_reason = "SAT_VERIFICATION_FAILED_NONE"
            soundness_verified = False
    else:
        # TIMEOUT or UNRESOLVED: verify every closed leaf collected prior to timeout.
        all_leaves_ok = True
        for leaf in closed_leaves:
            ok_leaf, err_leaf = verify_leaf_contradiction(
                n_vars,
                clause_list,
                inc,
                leaf.assumptions,
                fle_passes=fle_passes,
                use_fle=(node_fle and fle_passes > 0),
            )
            if ok_leaf:
                closed_leaves_verified += 1
            else:
                all_leaves_ok = False
                final_status = "UNRESOLVED"
                stop_reason = f"TIMEOUT_LEAF_VERIFICATION_FAILED: {err_leaf}"
                break
        soundness_verified = all_leaves_ok

    # --- Phase B: Isolated Untimed tracemalloc Probe ---
    peak_memory_bytes = 0
    if measure_memory:
        peak_memory_bytes = _measure_peak_memory_isolated(
            n_vars,
            clause_list,
            max_live_stack_states,
            closed_leaves,
            final_status,
            fle_passes,
            node_fle and fle_passes > 0,
        )

    witness_summary = {
        "branch_splits": branch_splits,
        "nodes_explored": nodes_explored,
        "leaves_closed": leaves_closed,
        "closed_leaves_verified": closed_leaves_verified,
        "open_stack_at_timeout": open_stack_at_timeout,
        "unverified_open_branches": open_stack_at_timeout,
        "fle_eliminations_total": fle_eliminations_total,
        "root_fle_eliminations": root_fle_eliminations,
        "bitmask_width_bits": n_vars,
        "bitmask_words": (n_vars + 63) // 64,
        "max_live_stack_states": max_live_stack_states,
        "memory_measurement_method": "isolated_tracemalloc_live_stack_probe",
        "soundness_semantics": "no_invalid_claim_all_closed_leaves_sound",
        "time_limit_sec": time_limit_sec,
        "fle_passes": fle_passes,
        "node_fle_enabled": node_fle,
        "enforce_root_const_only_subproof": enforce_root_const_only_subproof,
        "stop_reason": stop_reason,
    }

    return {
        "status": final_status,
        "runtime_sec": runtime_sec,
        "iterations_or_branches": branch_splits,
        "proof_depth": max_depth,
        "max_int_bits": 1,
        "peak_memory_bytes": peak_memory_bytes,
        "soundness_verified": soundness_verified,
        "witness_summary": witness_summary,
        "_proof_tree": proof_tree,
        "_assignment": sat_assignment,
    }


# ---------------------------------------------------------------------------
# Benchmark Runner & Aggregation
# ---------------------------------------------------------------------------


def _aggregate_results(
    per_instance: list[dict[str, Any]],
    *,
    time_limit_sec: float,
    fle_passes: int,
    node_fle: bool,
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
            "max_int_bits": max(int(row["max_int_bits"]) for row in sub),
            "peak_memory_bytes": max(int(row["peak_memory_bytes"]) for row in sub),
        }

    total_all = len(per_instance)
    solved_all = sum(
        1
        for row in per_instance
        if row["status"] in ("VERIFIED_UNSAT", "VERIFIED_SAT")
    )
    solve_rate_all = round(solved_all / total_all, 4) if total_all else 0.0

    if solved_all == total_all and total_all > 0:
        verdict = "SOLVED_ALL"
    elif solved_all > 0:
        verdict = "PARTIAL_SOLVE_HITS_EXPONENTIAL_WALL"
    else:
        verdict = "BLIND_TIMEOUT_WALL"

    notes = (
        f"Control Baseline (Max-Degree Variable Branching x=1->x=0 + Layer 2.8 F2/Annihilator/Deg3/FLE). "
        f"time_limit_sec={time_limit_sec}, fle_passes={fle_passes}, node_fle={node_fle}, "
        f"enforce_root_const_only_subproof=True. "
        f"max_int_bits=1 reports scalar F2 coefficient bit-width; bitmask_width_bits=n_vars is logged in witness_summary. "
        f"Medians include timeout-censored runs. Peak memory measured via untimed isolated tracemalloc.start(1) live-stack probe."
    )

    return {
        "solver_name": "Control_MaxDeg_FLE",
        "per_instance": per_instance,
        "by_scale": by_scale,
        "overall_summary": {
            "total": total_all,
            "solved": solved_all,
            "solve_rate": solve_rate_all,
            "verdict": verdict,
            "notes": notes,
        },
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Control Baseline (Max-Degree Variable Branching + Layer 2.8 FLE) on F7."
    )
    parser.add_argument(
        "--manifest",
        default="benchmarks/f7/manifest.csv",
        help="Path to F7 manifest CSV (default: benchmarks/f7/manifest.csv).",
    )
    parser.add_argument(
        "--output",
        default="reports/the_door/results_baseline.json",
        help="Output JSON path (default: reports/the_door/results_baseline.json).",
    )
    parser.add_argument(
        "--time-limit",
        type=float,
        default=45.0,
        help="Per-instance time limit in seconds (default: 45.0).",
    )
    parser.add_argument(
        "--scales",
        nargs="+",
        type=int,
        default=None,
        help="Optional list of n_vars scales to run (e.g. --scales 120 180).",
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
        "--fle-passes",
        type=int,
        default=4,
        help="Max FLE passes per node (default: 4).",
    )
    parser.add_argument(
        "--no-node-fle",
        action="store_true",
        default=False,
        help="Disable FLE at internal branch nodes (keep root FLE only).",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        default=False,
        help="Run and print JSON to stdout without writing --output.",
    )
    args = parser.parse_args(argv)

    rows = load_f7_manifest(args.manifest)
    if args.scales is not None:
        scale_set = set(args.scales)
        rows = [r for r in rows if int(r["n_vars"]) in scale_set]
    if args.instance_ids is not None:
        id_set = set(args.instance_ids)
        rows = [r for r in rows if r["instance_id"] in id_set]
    if args.max_instances is not None:
        rows = rows[: args.max_instances]

    node_fle = not args.no_node_fle
    per_instance: list[dict[str, Any]] = []

    for idx, row in enumerate(rows, start=1):
        inst = load_opb_instance(row["opb_path"])
        res = solve_instance(
            inst.n_vars,
            inst.clauses,
            time_limit_sec=args.time_limit,
            fle_passes=args.fle_passes,
            node_fle=node_fle,
            enforce_root_const_only_subproof=True,
            measure_memory=True,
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
            "witness_summary": res["witness_summary"],
        }
        per_instance.append(record)
        ws = record["witness_summary"]
        print(
            f"[{idx}/{len(rows)}] {record['instance_id']} "
            f"status={record['status']} t={record['runtime_sec']:.3f}s "
            f"splits={record['iterations_or_branches']} depth={record['proof_depth']} "
            f"leaves={ws['leaves_closed']}/{ws['closed_leaves_verified']} "
            f"fle={ws['fle_eliminations_total']} mem={record['peak_memory_bytes']}B "
            f"sound={record['soundness_verified']}",
            flush=True,
        )

    payload = _aggregate_results(
        per_instance,
        time_limit_sec=args.time_limit,
        fle_passes=args.fle_passes,
        node_fle=node_fle,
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
