#!/opt/homebrew/bin/python3.11
"""
Milestone B.3 Lab: Exact Characterization of `rust_layer2/src/verifier.rs`
Module 1 and Depth-1 `FailedLiteralElim` (`algebra.rs::close`,
`algebra.rs::run_root_failed_literal_elim`, and adversarial `verifier.rs` subproofs).

Strictly read-only on `rust_layer2/`, `benchmarks/`, `src/`, `tests/`, and `paper/`.
Writes structured results to:
  reports/open_problem_figures/module1_fle_cascade_results.json
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from dataclasses import dataclass, field
import json
import math
import os
import random
import re
import statistics
import sys
import time
from typing import Any, Iterable, Sequence

WORKSPACE = "/Users/miguegut/Documents/antigravity/gallant-rutherford/monotone_1in3_sat"
OPB_DIR = os.path.join(WORKSPACE, "benchmarks", "opb")
OUT_JSON = os.path.join(WORKSPACE, "reports", "open_problem_figures", "module1_fle_cascade_results.json")

sys.path.insert(0, os.path.join(WORKSPACE, "src"))
from monotone_1in3.generators import exact_dpll_solve
from monotone_1in3.instance import Monotone1in3Instance


# ---------------------------------------------------------------------------
# 1. Benchmark Parsing & Hypergraph Girth / Expansion Utilities
# ---------------------------------------------------------------------------

FRONTIER_INSTANCES = [
    ("F4-300 (s4511)", "F4_3sat_high_girth_t300_s20304511.opb"),
    ("F4-300 (s5520)", "F4_3sat_high_girth_t300_s20305520.opb"),
    ("F1-600 (s0565)", "F1_random_crit_n600_s20310565.opb"),
    ("F4-600 (s8727)", "F4_3sat_high_girth_t600_s20328727.opb"),
    ("F4-600 (s9736)", "F4_3sat_high_girth_t600_s20329736.opb"),
]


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
                m_v = re.search(r"#variable=\s*(\d+)", line)
                m_c = re.search(r"#constraint=\s*(\d+)", line)
                if m_v:
                    n_vars = int(m_v.group(1))
                if m_c:
                    m_clauses = int(m_c.group(1))
                continue
            terms = re.findall(r"([+-]?\d+)\s+x(\d+)", line)
            vars_in_clause: list[int] = []
            for coeff_s, v_s in terms:
                coeff = int(coeff_s)
                v = int(v_s) - 1
                assert coeff >= 1
                vars_in_clause.extend([v] * coeff)
            assert len(vars_in_clause) == 3
            clauses.append((vars_in_clause[0], vars_in_clause[1], vars_in_clause[2]))
    assert len(clauses) == m_clauses
    return n_vars, clauses


def compute_hypergraph_girth(n_vars: int, clauses: Sequence[tuple[int, int, int]]) -> int:
    for a, b, c in clauses:
        if a == b or b == c or a == c:
            return 1
    m = len(clauses)
    total = n_vars + m
    adj: list[list[int]] = [[] for _ in range(total)]
    for ci, (a, b, c) in enumerate(clauses):
        cn = n_vars + ci
        adj[cn].extend((a, b, c))
        adj[a].append(cn)
        adj[b].append(cn)
        adj[c].append(cn)

    best_bip = 10**9
    for start in range(n_vars, total):
        dist = [-1] * total
        parent = [-1] * total
        dist[start] = 0
        q = deque([start])
        while q:
            u = q.popleft()
            du = dist[u]
            if 2 * du + 1 >= best_bip:
                break
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = du + 1
                    parent[w] = u
                    q.append(w)
                elif parent[u] != w:
                    cyc = du + dist[w] + 1
                    if cyc < best_bip:
                        best_bip = cyc
    return 999 if best_bip >= 10**9 else best_bip // 2


def build_excl_edges(clauses: Sequence[tuple[int, int, int]]) -> set[tuple[int, int]]:
    edges: set[tuple[int, int]] = set()
    for a, b, c in clauses:
        uniq = sorted({a, b, c})
        for i in range(len(uniq)):
            for j in range(i + 1, len(uniq)):
                edges.add((uniq[i], uniq[j]))
    return edges


# ---------------------------------------------------------------------------
# 2. Exact Python Replica of `rust_layer2/src/instance.rs` (Incidence)
# ---------------------------------------------------------------------------

class RustIncidence:
    """Exact replica of `rust_layer2/src/instance.rs::Incidence`."""

    def __init__(self, n_vars: int, clauses: Sequence[tuple[int, int, int]]) -> None:
        self.n_vars = n_vars
        self.m_clauses = len(clauses)
        self.degrees = [0] * n_vars
        self.var_clauses: list[list[tuple[int, int]]] = [[] for _ in range(n_vars)]
        for c_idx, (a, b, c) in enumerate(clauses):
            self.degrees[a] += 1
            self.degrees[b] += 1
            self.degrees[c] += 1
            if a == b and b == c:
                self.var_clauses[a].append((c_idx, 3))
            elif a == b:
                self.var_clauses[a].append((c_idx, 2))
                self.var_clauses[c].append((c_idx, 1))
            elif a == c:
                self.var_clauses[a].append((c_idx, 2))
                self.var_clauses[b].append((c_idx, 1))
            elif b == c:
                self.var_clauses[a].append((c_idx, 1))
                self.var_clauses[b].append((c_idx, 2))
            else:
                self.var_clauses[a].append((c_idx, 1))
                self.var_clauses[b].append((c_idx, 1))
                self.var_clauses[c].append((c_idx, 1))

    def clauses_of(self, v: int) -> list[tuple[int, int]]:
        return self.var_clauses[v]


# ---------------------------------------------------------------------------
# 3. Exact Python Replica of `rust_layer2/src/verifier.rs` Module 1 & FLE
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class LinEq:
    """Replica of `verifier.rs::LinEq` using Python arbitrary-precision bitmask."""
    mask: int
    rhs: int

    def is_zero_lhs(self) -> bool:
        return self.mask == 0

    def is_contradiction(self) -> bool:
        return (self.rhs & 1) == 1 and self.mask == 0

    def is_const(self, v: int, val: int) -> bool:
        return (self.rhs & 1) == (val & 1) and self.mask == (1 << v)

    def is_pair_eq(self, u: int, v: int, rhs: int) -> bool:
        if u == v or (self.rhs & 1) != (rhs & 1):
            return False
        return self.mask == ((1 << u) | (1 << v))


def _lin_span_basis(n_vars: int, clauses: Sequence[tuple[int, int, int]], extra_consts: Sequence[tuple[int, int]] = ()) -> tuple[bool, dict[int, int]]:
    """Compute exact F_2 RREF basis of L(F) (+ optional constants) for span membership checks."""
    pivots: dict[int, int] = {}
    rhs_bit = 1 << n_vars

    def add_row(row: int) -> bool:
        cur = row
        for pc, prow in pivots.items():
            if (cur >> pc) & 1:
                cur ^= prow
        var_part = cur & (rhs_bit - 1)
        if var_part == 0:
            return not bool(cur & rhs_bit)
        lsb = var_part & -var_part
        pcol = lsb.bit_length() - 1
        for pc in list(pivots.keys()):
            if (pivots[pc] >> pcol) & 1:
                pivots[pc] ^= cur
        pivots[pcol] = cur
        return True

    ok = True
    for a, b, c in clauses:
        if not add_row((1 << a) ^ (1 << b) ^ (1 << c) ^ rhs_bit):
            ok = False
    for v, val in extra_consts:
        if not add_row((1 << v) ^ ((val & 1) << n_vars)):
            ok = False
    return ok, pivots


def _in_lin_span(n_vars: int, pivots: dict[int, int], eq: LinEq) -> bool:
    cur = eq.mask | ((eq.rhs & 1) << n_vars)
    for pc, prow in pivots.items():
        if (cur >> pc) & 1:
            cur ^= prow
    return cur == 0


def _ann_edges_set(ann: list[int], n_vars: int) -> set[tuple[int, int]]:
    edges: set[tuple[int, int]] = set()
    for u in range(n_vars):
        bits = ann[u]
        while bits:
            lsb = bits & -bits
            v = lsb.bit_length() - 1
            bits ^= lsb
            if u <= v:
                edges.add((u, v))
    return edges


def verify_module1_and_fle_steps(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    steps: Sequence[dict[str, Any]],
    assumed_consts: Sequence[tuple[int, int]] | None = None,
) -> dict[str, Any]:
    """Exact replica of `verifier.rs` Module 1 (`244-507, 740-764`) and
    `verify_subproof_with_assumptions` (`776-983`).

    When `assumed_consts is None`: replays root Module 1 + `FailedLiteralElim` steps.
    When `assumed_consts is not None`: replays depth-1 subproof (`verify_subproof_with_assumptions`).
    """
    is_subproof = assumed_consts is not None
    lin_lemmas: list[LinEq] = []
    if is_subproof:
        for v, val in assumed_consts:
            lin_lemmas.append(LinEq(mask=(1 << v), rhs=(val & 1)))

    ann = [0] * n_vars

    def has_ann(u: int, v: int) -> bool:
        return ((ann[u] >> v) & 1) == 1

    def set_ann(u: int, v: int) -> None:
        ann[u] |= 1 << v
        ann[v] |= 1 << u

    derived_contradiction = False
    step_counts: Counter[str] = Counter()

    for idx, step in enumerate(steps):
        kind = step["kind"]
        step_counts[kind] += 1

        if kind == "ClauseF2Axiom":
            c_idx = step["c_idx"]
            if c_idx >= len(clauses):
                raise ValueError(f"step {idx}: bad clause {c_idx}")
            a, b, c = clauses[c_idx]
            eq = LinEq(mask=(1 << a) ^ (1 << b) ^ (1 << c), rhs=1)
            if eq.is_contradiction():
                derived_contradiction = True
            lin_lemmas.append(eq)

        elif kind == "F2Xor":
            lhs = step["lhs"]
            rhs = step["rhs"]
            if lhs >= len(lin_lemmas) or rhs >= len(lin_lemmas):
                raise ValueError(f"step {idx}: bad F2Xor refs {lhs},{rhs}")
            eq = LinEq(
                mask=lin_lemmas[lhs].mask ^ lin_lemmas[rhs].mask,
                rhs=lin_lemmas[lhs].rhs ^ lin_lemmas[rhs].rhs,
            )
            if eq.is_contradiction():
                derived_contradiction = True
            lin_lemmas.append(eq)

        elif kind == "ClauseAnnihilator":
            c_idx, u, v = step["c_idx"], step["u"], step["v"]
            if c_idx >= len(clauses) or u == v:
                raise ValueError(f"step {idx}: invalid ClauseAnnihilator")
            cl = clauses[c_idx]
            if u not in cl or v not in cl:
                raise ValueError(f"step {idx}: literals {u},{v} not in clause {c_idx}")
            set_ann(u, v)

        elif kind == "DupLiteralZero":
            c_idx, v = step["c_idx"], step["v"]
            if c_idx >= len(clauses):
                raise ValueError(f"step {idx}: bad clause {c_idx}")
            cl = clauses[c_idx]
            if sum(1 for x in cl if x == v) < 2:
                raise ValueError(f"step {idx}: {v} not duplicated in clause {c_idx}")
            lin_lemmas.append(LinEq(mask=(1 << v), rhs=0))

        elif kind == "TripleLiteralContradiction":
            c_idx = step["c_idx"]
            if c_idx >= len(clauses):
                raise ValueError(f"step {idx}: bad clause {c_idx}")
            a, b, c = clauses[c_idx]
            if not (a == b == c):
                raise ValueError(f"step {idx}: clause {c_idx} is not triple literal")
            derived_contradiction = True
            lin_lemmas.append(LinEq(mask=0, rhs=1))

        elif kind == "EquivAnnihilatorZero":
            eq_id, u, v = step["eq_id"], step["u"], step["v"]
            if eq_id >= len(lin_lemmas) or not lin_lemmas[eq_id].is_pair_eq(u, v, 0):
                raise ValueError(f"step {idx}: invalid equiv ref {eq_id} for ({u},{v})")
            if not has_ann(u, v):
                raise ValueError(f"step {idx}: missing annihilator ({u},{v})")
            lin_lemmas.append(LinEq(mask=(1 << u), rhs=0))

        elif kind == "ConstOneAnnihilator":
            const_id, u, v = step["const_id"], step["u"], step["v"]
            if const_id >= len(lin_lemmas) or not lin_lemmas[const_id].is_const(u, 1):
                raise ValueError(f"step {idx}: invalid const=1 ref {const_id} for {u}")
            if not has_ann(u, v):
                raise ValueError(f"step {idx}: missing annihilator ({u},{v})")
            lin_lemmas.append(LinEq(mask=(1 << v), rhs=0))

        elif kind == "ConstZeroAnnihilator":
            if is_subproof:
                raise ValueError(f"substep {idx}: ConstZeroAnnihilator not allowed in depth-1 subproof")
            const_id, u, v = step["const_id"], step["u"], step["v"]
            if const_id >= len(lin_lemmas) or not lin_lemmas[const_id].is_const(u, 0):
                raise ValueError(f"step {idx}: invalid const=0 ref {const_id} for {u}")
            set_ann(u, v)

        elif kind == "SubstAnnihilator":
            eq_id, u, v, w = step["eq_id"], step["u"], step["v"], step["w"]
            if eq_id >= len(lin_lemmas) or not lin_lemmas[eq_id].is_pair_eq(u, v, 0):
                raise ValueError(f"step {idx}: invalid equiv ref {eq_id}")
            if not has_ann(u, w):
                raise ValueError(f"step {idx}: missing annihilator ({u},{w})")
            set_ann(v, w)

        elif kind == "ClauseMulAllZero":
            c_idx, w = step["c_idx"], step["w"]
            if c_idx >= len(clauses):
                raise ValueError(f"step {idx}: bad clause {c_idx}")
            a, b, c = clauses[c_idx]
            if not (has_ann(w, a) and has_ann(w, b) and has_ann(w, c)):
                raise ValueError(f"step {idx}: missing annihilators for w={w} against clause {c_idx}")
            lin_lemmas.append(LinEq(mask=(1 << w), rhs=0))

        elif kind == "Deg3TransitivityAnnihilator":
            c_idx, w, c_lit, z = step["c_idx"], step["w"], step["c_lit"], step["z"]
            if c_idx >= len(clauses):
                raise ValueError(f"step {idx}: bad clause {c_idx}")
            cl = clauses[c_idx]
            if c_lit not in cl:
                raise ValueError(f"step {idx}: c_lit {c_lit} not in clause {c_idx}")
            for lit in cl:
                if lit != c_lit and not has_ann(w, lit):
                    raise ValueError(f"step {idx}: missing annihilator ({w},{lit})")
            if not has_ann(c_lit, z):
                raise ValueError(f"step {idx}: missing annihilator ({c_lit},{z})")
            set_ann(w, z)

        elif kind == "NegEquivClauseZero":
            c_idx, eq_id, c_lit = step["c_idx"], step["eq_id"], step["c_lit"]
            if c_idx >= len(clauses) or eq_id >= len(lin_lemmas):
                raise ValueError(f"step {idx}: bad refs in NegEquivClauseZero")
            cl = clauses[c_idx]
            others: list[int] = []
            found_c = False
            for lit in cl:
                if lit == c_lit and not found_c:
                    found_c = True
                else:
                    others.append(lit)
            if not found_c or len(others) != 2 or others[0] == others[1]:
                raise ValueError(f"step {idx}: bad clause split for c_lit={c_lit}")
            if not lin_lemmas[eq_id].is_pair_eq(others[0], others[1], 1):
                raise ValueError(f"step {idx}: eq_id {eq_id} is not x_a ^ x_b = 1")
            lin_lemmas.append(LinEq(mask=(1 << c_lit), rhs=0))

        elif kind == "UnitOneForcesZero":
            c_idx, const_id, u, target = step["c_idx"], step["const_id"], step["u"], step["target"]
            if c_idx >= len(clauses) or const_id >= len(lin_lemmas):
                raise ValueError(f"step {idx}: bad refs in UnitOneForcesZero")
            if not lin_lemmas[const_id].is_const(u, 1):
                raise ValueError(f"step {idx}: const_id not x_{u}=1")
            cl = clauses[c_idx]
            if u not in cl or target not in cl or u == target:
                raise ValueError(f"step {idx}: invalid literals in UnitOneForcesZero")
            lin_lemmas.append(LinEq(mask=(1 << target), rhs=0))

        elif kind == "UnitTwoZerosForceOne":
            c_idx, z1_id, z2_id, target = step["c_idx"], step["z1_id"], step["z2_id"], step["target"]
            if c_idx >= len(clauses) or z1_id >= len(lin_lemmas) or z2_id >= len(lin_lemmas):
                raise ValueError(f"step {idx}: bad refs in UnitTwoZerosForceOne")
            cl = clauses[c_idx]
            others = []
            found = False
            for lit in cl:
                if lit == target and not found:
                    found = True
                else:
                    others.append(lit)
            if not found or len(others) != 2 or target in others:
                raise ValueError(f"step {idx}: target {target} not unique in clause {c_idx}")
            if not lin_lemmas[z1_id].is_const(others[0], 0) or not lin_lemmas[z2_id].is_const(others[1], 0):
                raise ValueError(f"step {idx}: missing x=0 lemmas for UnitTwoZerosForceOne")
            lin_lemmas.append(LinEq(mask=(1 << target), rhs=1))

        elif kind == "UnitAllZeroContradiction":
            c_idx, z1_id, z2_id, z3_id = step["c_idx"], step["z1_id"], step["z2_id"], step["z3_id"]
            if c_idx >= len(clauses) or max(z1_id, z2_id, z3_id) >= len(lin_lemmas):
                raise ValueError(f"step {idx}: bad refs in UnitAllZeroContradiction")
            a, b, c = clauses[c_idx]
            if not (lin_lemmas[z1_id].is_const(a, 0) and lin_lemmas[z2_id].is_const(b, 0) and lin_lemmas[z3_id].is_const(c, 0)):
                raise ValueError(f"step {idx}: missing x=0 lemmas for clause {c_idx}")
            derived_contradiction = True
            lin_lemmas.append(LinEq(mask=0, rhs=1))

        elif kind == "UnitTwoOnesContradiction":
            c_idx, o1_id, o2_id = step["c_idx"], step["o1_id"], step["o2_id"]
            if c_idx >= len(clauses) or o1_id >= len(lin_lemmas) or o2_id >= len(lin_lemmas):
                raise ValueError(f"step {idx}: bad refs in UnitTwoOnesContradiction")
            cl = clauses[c_idx]
            ones_found = sum(
                1 for lit in cl if lin_lemmas[o1_id].is_const(lit, 1) or lin_lemmas[o2_id].is_const(lit, 1)
            )
            if ones_found < 2:
                raise ValueError(f"step {idx}: fewer than 2 ones in clause {c_idx}")
            derived_contradiction = True
            lin_lemmas.append(LinEq(mask=0, rhs=1))

        elif kind == "FailedLiteralElim":
            if is_subproof:
                raise ValueError(f"substep {idx}: nested FailedLiteralElim not allowed in depth-1 subproof")
            v = step["v"]
            forced_val = step["forced_val"]
            root_const_refs = step["root_const_refs"]
            sub_steps = step["sub_steps"]
            if v >= n_vars or forced_val > 1:
                raise ValueError(f"step {idx}: bad FailedLiteralElim var/val")
            sub_assumed = [(v, 1 - forced_val)]
            for rv, rval, lid in root_const_refs:
                if lid >= len(lin_lemmas) or not lin_lemmas[lid].is_const(rv, rval):
                    raise ValueError(f"step {idx}: bad root_const_ref ({rv}={rval}, {lid})")
                sub_assumed.append((rv, rval))
            sub_res = verify_module1_and_fle_steps(n_vars, clauses, sub_steps, assumed_consts=sub_assumed)
            if not sub_res["derived_contradiction"]:
                raise ValueError(f"step {idx}: failed-literal subproof did not derive 1 = 0")
            lin_lemmas.append(LinEq(mask=(1 << v), rhs=forced_val))

        else:
            raise ValueError(f"step {idx}: unknown/unsupported step kind {kind}")

    return {
        "derived_contradiction": derived_contradiction,
        "lin_lemmas": lin_lemmas,
        "ann": ann,
        "step_counts": dict(step_counts),
    }


# ---------------------------------------------------------------------------
# 4. Exact Python Replica of `rust_layer2/src/algebra.rs` (`AlgebraicState`)
# ---------------------------------------------------------------------------

@dataclass
class F2Row:
    mask: int
    rhs: int
    lemma_id: int


class AlgebraicStateReplica:
    """Exact line-by-line Python replica of `rust_layer2/src/algebra.rs::AlgebraicState`
    with optional ablation flags for causal dissection of depth-1 FLE subproofs.
    """

    def __init__(
        self,
        n_vars: int,
        record_proof: bool = True,
        enable_sig_map: bool = True,
        enable_subst_ann: bool = True,
        enable_deg3_trans: bool = True,
        enable_clause_mul_zero: bool = True,
        enable_equiv_coupling: bool = True,
        enable_const_one_ann: bool = True,
    ) -> None:
        self.n = n_vars
        self.n_words = (n_vars + 63) // 64
        self.record_proof = record_proof
        self.inconsistent = False
        self.proof_steps: list[dict[str, Any]] = []
        self.next_lemma_id = 0

        self.pivots: dict[int, F2Row] = {}
        self.pivot_cols: list[int] = []
        self.fixed: list[int | None] = [None] * n_vars
        self.const_lemma_id: list[int | None] = [None] * n_vars
        self.ann: list[int] = [0] * n_vars

        # Ablation switches (all True = exact rust_layer2/src/algebra.rs)
        self.enable_sig_map = enable_sig_map
        self.enable_subst_ann = enable_subst_ann
        self.enable_deg3_trans = enable_deg3_trans
        self.enable_clause_mul_zero = enable_clause_mul_zero
        self.enable_equiv_coupling = enable_equiv_coupling
        self.enable_const_one_ann = enable_const_one_ann

        # Detailed telemetry
        self.telemetry: Counter[str] = Counter()

    def clone(self, record_proof: bool | None = None) -> "AlgebraicStateReplica":
        c = AlgebraicStateReplica(
            self.n,
            record_proof=self.record_proof if record_proof is None else record_proof,
            enable_sig_map=self.enable_sig_map,
            enable_subst_ann=self.enable_subst_ann,
            enable_deg3_trans=self.enable_deg3_trans,
            enable_clause_mul_zero=self.enable_clause_mul_zero,
            enable_equiv_coupling=self.enable_equiv_coupling,
            enable_const_one_ann=self.enable_const_one_ann,
        )
        c.inconsistent = self.inconsistent
        c.next_lemma_id = self.next_lemma_id if c.record_proof else 0
        c.proof_steps = list(self.proof_steps) if c.record_proof else []
        c.pivots = {k: F2Row(r.mask, r.rhs, r.lemma_id) for k, r in self.pivots.items()}
        c.pivot_cols = list(self.pivot_cols)
        c.fixed = list(self.fixed)
        c.const_lemma_id = list(self.const_lemma_id)
        c.ann = list(self.ann)
        return c

    def _push_lin_step(self, step: dict[str, Any]) -> int:
        self.telemetry[f"emit_{step['kind']}"] += 1
        if self.record_proof:
            self.proof_steps.append(step)
            lid = self.next_lemma_id
            self.next_lemma_id += 1
            return lid
        return 0

    def _push_ann_step(self, step: dict[str, Any]) -> None:
        self.telemetry[f"emit_{step['kind']}"] += 1
        if self.record_proof:
            self.proof_steps.append(step)

    def has_ann(self, u: int, v: int) -> bool:
        return ((self.ann[u] >> v) & 1) == 1

    def set_ann_raw(self, u: int, v: int) -> bool:
        if (self.ann[u] >> v) & 1:
            return False
        self.ann[u] |= 1 << v
        self.ann[v] |= 1 << u
        return True

    def add_f2_scratch(self, mask: int, rhs: int, lemma_id: int) -> bool:
        if self.inconsistent:
            return False
        rhs &= 1
        for pcol in self.pivot_cols:
            if (mask >> pcol) & 1:
                prow = self.pivots[pcol]
                mask ^= prow.mask
                rhs ^= prow.rhs
                lemma_id = self._push_lin_step({"kind": "F2Xor", "lhs": lemma_id, "rhs": prow.lemma_id})

        if mask == 0:
            if rhs == 1:
                self.inconsistent = True
                return False
            return True

        lsb = mask & -mask
        p = lsb.bit_length() - 1
        p_mask = 1 << p
        for pcol in self.pivot_cols:
            prow = self.pivots[pcol]
            if prow.mask & p_mask:
                next_id = self._push_lin_step({"kind": "F2Xor", "lhs": prow.lemma_id, "rhs": lemma_id})
                prow.mask ^= mask
                prow.rhs ^= rhs
                prow.lemma_id = next_id

        self.pivots[p] = F2Row(mask=mask, rhs=rhs, lemma_id=lemma_id)
        self.pivot_cols.append(p)
        return True

    def add_const(self, v: int, val: int, lemma_id: int) -> bool:
        val &= 1
        cur = self.fixed[v]
        if cur is not None:
            if cur != val:
                if self.record_proof and self.const_lemma_id[v] is not None:
                    self._push_lin_step({"kind": "F2Xor", "lhs": self.const_lemma_id[v], "rhs": lemma_id})
                self.inconsistent = True
                return False
            return True
        self.fixed[v] = val
        self.const_lemma_id[v] = lemma_id
        return self.add_f2_scratch(1 << v, val, lemma_id)

    def init_from_instance(self, clauses: Sequence[tuple[int, int, int]]) -> bool:
        for c_idx, (a, b, c) in enumerate(clauses):
            if a == b and b == c:
                self._push_lin_step({"kind": "TripleLiteralContradiction", "c_idx": c_idx})
                self.inconsistent = True
                return False
            if a == b or a == c or b == c:
                dup = a if (a == b or a == c) else b
                lid = self._push_lin_step({"kind": "DupLiteralZero", "c_idx": c_idx, "v": dup})
                if not self.add_const(dup, 0, lid):
                    return False
            else:
                if self.set_ann_raw(a, b):
                    self._push_ann_step({"kind": "ClauseAnnihilator", "c_idx": c_idx, "u": a, "v": b})
                if self.set_ann_raw(b, c):
                    self._push_ann_step({"kind": "ClauseAnnihilator", "c_idx": c_idx, "u": b, "v": c})
                if self.set_ann_raw(a, c):
                    self._push_ann_step({"kind": "ClauseAnnihilator", "c_idx": c_idx, "u": a, "v": c})

            lid = self._push_lin_step({"kind": "ClauseF2Axiom", "c_idx": c_idx})
            if not self.add_f2_scratch((1 << a) ^ (1 << b) ^ (1 << c), 1, lid):
                return False
        return True

    def unit_propagate(self, clauses: Sequence[tuple[int, int, int]]) -> tuple[bool, bool]:
        changed_any = False
        changed = True
        while changed:
            changed = False
            for c_idx, (a, b, c) in enumerate(clauses):
                fa, fb, fc = self.fixed[a], self.fixed[b], self.fixed[c]
                sum_ones = 0
                ones_ids: list[int] = []
                zero_cnt = 0
                zero_ids: list[int] = []
                unfixed_var = None
                unfixed_cnt = 0

                for v, fv in ((a, fa), (b, fb), (c, fc)):
                    if fv == 1:
                        ones_ids.append(self.const_lemma_id[v] or 0)
                        sum_ones += 1
                    elif fv == 0:
                        zero_ids.append(self.const_lemma_id[v] or 0)
                        zero_cnt += 1
                    else:
                        unfixed_var = v
                        unfixed_cnt += 1

                if sum_ones > 1:
                    self._push_lin_step({
                        "kind": "UnitTwoOnesContradiction",
                        "c_idx": c_idx,
                        "o1_id": ones_ids[0],
                        "o2_id": ones_ids[1],
                    })
                    self.inconsistent = True
                    return False, changed_any

                if zero_cnt == 3:
                    self._push_lin_step({
                        "kind": "UnitAllZeroContradiction",
                        "c_idx": c_idx,
                        "z1_id": zero_ids[0],
                        "z2_id": zero_ids[1],
                        "z3_id": zero_ids[2],
                    })
                    self.inconsistent = True
                    return False, changed_any

                if sum_ones == 1 and unfixed_cnt > 0:
                    u = a if fa == 1 else (b if fb == 1 else c)
                    u_id = self.const_lemma_id[u] or 0
                    for v in (a, b, c):
                        if self.fixed[v] is None:
                            lid = self._push_lin_step({
                                "kind": "UnitOneForcesZero",
                                "c_idx": c_idx,
                                "const_id": u_id,
                                "u": u,
                                "target": v,
                            })
                            if not self.add_const(v, 0, lid):
                                return False, True
                            changed = True
                            changed_any = True
                elif sum_ones == 0 and zero_cnt == 2 and unfixed_cnt == 1:
                    target = unfixed_var
                    assert target is not None
                    lid = self._push_lin_step({
                        "kind": "UnitTwoZerosForceOne",
                        "c_idx": c_idx,
                        "z1_id": zero_ids[0],
                        "z2_id": zero_ids[1],
                        "target": target,
                    })
                    if not self.add_const(target, 1, lid):
                        return False, True
                    changed = True
                    changed_any = True
        return True, changed_any

    def close(
        self,
        clauses: Sequence[tuple[int, int, int]],
        inc: RustIncidence,
        s_poly_budget: int,
    ) -> bool:
        if self.inconsistent:
            return False
        n = self.n
        n_words = self.n_words
        max_rounds = min(16, n + 2)
        s_used = 0

        for _round in range(max_rounds):
            progress = False

            # 1. Extract constants and binary equivalences from RREF
            new_consts: list[tuple[int, int, int]] = []
            bin_eqs: list[tuple[int, int, int, int]] = []
            sig_map: dict[int, tuple[int, int, int]] = {}

            for pcol in self.pivot_cols:
                prow = self.pivots[pcol]
                total_bits = prow.mask.bit_count()
                if total_bits == 1:
                    if self.fixed[pcol] is None:
                        new_consts.append((pcol, prow.rhs, prow.lemma_id))
                    elif self.fixed[pcol] != prow.rhs:
                        if self.record_proof and self.const_lemma_id[pcol] is not None:
                            self._push_lin_step({
                                "kind": "F2Xor",
                                "lhs": self.const_lemma_id[pcol],
                                "rhs": prow.lemma_id,
                            })
                        self.inconsistent = True
                        return False
                elif total_bits == 2:
                    other_col = (prow.mask ^ (1 << pcol)).bit_length() - 1
                    bin_eqs.append((pcol, other_col, prow.rhs, prow.lemma_id))
                else:
                    if self.enable_sig_map:
                        sig = prow.mask ^ (1 << pcol)
                        if sig in sig_map:
                            prev_pcol, prev_rhs, prev_id = sig_map[sig]
                            eq_rhs = prow.rhs ^ prev_rhs
                            eq_id = self._push_lin_step({
                                "kind": "F2Xor",
                                "lhs": prev_id,
                                "rhs": prow.lemma_id,
                            })
                            self.telemetry["sig_map_xor"] += 1
                            if eq_rhs == 0:
                                self.telemetry["sig_map_xor_rhs0"] += 1
                            else:
                                self.telemetry["sig_map_xor_rhs1"] += 1
                            bin_eqs.append((prev_pcol, pcol, eq_rhs, eq_id))
                        else:
                            sig_map[sig] = (pcol, prow.rhs, prow.lemma_id)

            for v, val, lid in new_consts:
                progress = True
                self.telemetry["rref_new_const"] += 1
                if not self.add_const(v, val, lid):
                    return False

            # 2. Unit propagation
            ok, up_prog = self.unit_propagate(clauses)
            if not ok:
                return False
            if up_prog:
                progress = True

            # 3. ConstOneAnnihilator
            if self.enable_const_one_ann:
                for u in range(n):
                    if self.fixed[u] == 1:
                        u_cid = self.const_lemma_id[u] or 0
                        bits = self.ann[u] & ~(1 << u)
                        while bits:
                            lsb = bits & -bits
                            v = lsb.bit_length() - 1
                            bits ^= lsb
                            if self.fixed[v] != 0:
                                lid = self._push_lin_step({
                                    "kind": "ConstOneAnnihilator",
                                    "const_id": u_cid,
                                    "u": u,
                                    "v": v,
                                })
                                progress = True
                                if not self.add_const(v, 0, lid):
                                    return False

            # 4. Couple binary equivalences with quadratic annihilators & clauses
            if self.enable_equiv_coupling:
                for u, v, eq_rhs, eq_id in bin_eqs:
                    if eq_rhs == 0:
                        if self.has_ann(u, v):
                            if self.fixed[u] != 0:
                                lid = self._push_lin_step({
                                    "kind": "EquivAnnihilatorZero",
                                    "eq_id": eq_id,
                                    "u": u,
                                    "v": v,
                                })
                                s_used += 1
                                progress = True
                                if not self.add_const(u, 0, lid):
                                    return False
                        elif self.enable_subst_ann and s_used < s_poly_budget:
                            diff_u_to_v = self.ann[u] & ~self.ann[v] & ~(1 << v)
                            bits = diff_u_to_v
                            while bits:
                                lsb = bits & -bits
                                z = lsb.bit_length() - 1
                                bits ^= lsb
                                if self.set_ann_raw(v, z):
                                    self._push_ann_step({
                                        "kind": "SubstAnnihilator",
                                        "eq_id": eq_id,
                                        "u": u,
                                        "v": v,
                                        "w": z,
                                    })
                                    s_used += 1
                                    progress = True
                            diff_v_to_u = self.ann[v] & ~self.ann[u] & ~(1 << u)
                            bits2 = diff_v_to_u
                            while bits2:
                                lsb = bits2 & -bits2
                                z = lsb.bit_length() - 1
                                bits2 ^= lsb
                                if self.set_ann_raw(u, z):
                                    self._push_ann_step({
                                        "kind": "SubstAnnihilator",
                                        "eq_id": eq_id,
                                        "u": v,
                                        "v": u,
                                        "w": z,
                                    })
                                    s_used += 1
                                    progress = True
                    else:
                        for c_idx, mult in inc.clauses_of(u):
                            if mult != 1:
                                continue
                            cl = clauses[c_idx]
                            if v in cl:
                                clit = None
                                for lit in cl:
                                    if lit != u and lit != v:
                                        clit = lit
                                        break
                                if clit is not None and self.fixed[clit] != 0:
                                    lid = self._push_lin_step({
                                        "kind": "NegEquivClauseZero",
                                        "c_idx": c_idx,
                                        "eq_id": eq_id,
                                        "c_lit": clit,
                                    })
                                    s_used += 1
                                    progress = True
                                    if not self.add_const(clit, 0, lid):
                                        return False

            # 5. Clause-literal multiplication
            if self.enable_clause_mul_zero:
                for c_idx, (a, b, c) in enumerate(clauses):
                    if s_used >= s_poly_budget:
                        break
                    s_used += n_words
                    common = self.ann[a] & self.ann[b] & self.ann[c]
                    while common:
                        lsb = common & -common
                        w = lsb.bit_length() - 1
                        common ^= lsb
                        if self.fixed[w] != 0:
                            lid = self._push_lin_step({"kind": "ClauseMulAllZero", "c_idx": c_idx, "w": w})
                            progress = True
                            if not self.add_const(w, 0, lid):
                                return False

            # 6. Bounded Degree-3 S-polynomial Transitivity
            if self.enable_deg3_trans and (not progress) and s_used < s_poly_budget:
                break_deg3 = False
                for c_idx, (a, b, c) in enumerate(clauses):
                    if a == b or a == c or b == c:
                        continue
                    for o1, o2, c_lit in ((a, b, c), (a, c, b), (b, c, a)):
                        if s_used >= s_poly_budget:
                            break_deg3 = True
                            break
                        w_bits = self.ann[o1] & self.ann[o2]
                        while w_bits:
                            lsb = w_bits & -w_bits
                            w = lsb.bit_length() - 1
                            w_bits ^= lsb
                            if w == c_lit or self.fixed[w] is not None:
                                continue
                            new_z = self.ann[c_lit] & ~self.ann[w] & ~(1 << w)
                            while new_z:
                                z_lsb = new_z & -new_z
                                z = z_lsb.bit_length() - 1
                                new_z ^= z_lsb
                                if self.set_ann_raw(w, z):
                                    self._push_ann_step({
                                        "kind": "Deg3TransitivityAnnihilator",
                                        "c_idx": c_idx,
                                        "w": w,
                                        "c_lit": c_lit,
                                        "z": z,
                                    })
                                    s_used += 1
                                    progress = True
                                    if s_used >= s_poly_budget:
                                        break_deg3 = True
                                        break
                            if break_deg3:
                                break
                        if break_deg3:
                            break
                    if break_deg3:
                        break

            if not progress:
                break

        return not self.inconsistent

    def run_root_failed_literal_elim(
        self,
        clauses: Sequence[tuple[int, int, int]],
        inc: RustIncidence,
        s_poly_budget: int,
        max_passes: int = 4,
    ) -> tuple[bool, int, list[dict[str, Any]]]:
        """Exact replica of `algebra.rs:738-840`, returning detailed probe & subproof logs."""
        if self.inconsistent:
            return False, 0, []
        n = self.n
        probe_budget = max(512, s_poly_budget // (n + 1))
        total_elims = 0
        var_order = sorted(range(n), key=lambda v: (-inc.degrees[v], v))
        elim_records: list[dict[str, Any]] = []

        for pass_idx in range(max_passes):
            pass_progress = False
            base_probe = self.clone(record_proof=False)

            for v in var_order:
                if self.fixed[v] is not None:
                    continue
                for test_val in (1, 0):
                    if self.fixed[v] is not None:
                        break
                    probe = base_probe.clone(record_proof=False)
                    ok = probe.add_const(v, test_val, 0) and probe.close(clauses, inc, probe_budget)
                    if ok:
                        continue

                    forced_val = test_val ^ 1
                    root_const_refs: list[tuple[int, int, int]] = []
                    sub_steps: list[dict[str, Any]] = []
                    sub_assumed: list[tuple[int, int]] = [(v, test_val)]

                    if self.record_proof:
                        sub_alg = AlgebraicStateReplica(
                            n,
                            record_proof=True,
                            enable_sig_map=self.enable_sig_map,
                            enable_subst_ann=self.enable_subst_ann,
                            enable_deg3_trans=self.enable_deg3_trans,
                            enable_clause_mul_zero=self.enable_clause_mul_zero,
                            enable_equiv_coupling=self.enable_equiv_coupling,
                            enable_const_one_ann=self.enable_const_one_ann,
                        )
                        assumed_id = 0
                        sub_alg.add_const(v, test_val, assumed_id)
                        assumed_id += 1
                        for rv in range(n):
                            if rv != v and self.fixed[rv] is not None and self.const_lemma_id[rv] is not None:
                                rval = self.fixed[rv]
                                rlid = self.const_lemma_id[rv]
                                root_const_refs.append((rv, rval, rlid))
                                sub_assumed.append((rv, rval))
                                sub_alg.add_const(rv, rval, assumed_id)
                                assumed_id += 1
                        sub_alg.next_lemma_id = assumed_id
                        sub_ok = sub_alg.init_from_instance(clauses) and sub_alg.close(
                            clauses, inc, probe_budget * 2
                        )
                        if sub_ok or not sub_alg.inconsistent:
                            continue
                        sub_steps = sub_alg.proof_steps

                        # Independently verify subproof via verifier.rs replica!
                        v_res = verify_module1_and_fle_steps(n, clauses, sub_steps, assumed_consts=sub_assumed)
                        assert v_res["derived_contradiction"], "Verified subproof must derive 1 = 0"

                    lid = self._push_lin_step({
                        "kind": "FailedLiteralElim",
                        "v": v,
                        "forced_val": forced_val,
                        "root_const_refs": root_const_refs,
                        "sub_steps": sub_steps,
                    })
                    total_elims += 1
                    pass_progress = True

                    # Record detailed telemetry of this failed-literal elimination
                    sub_counts = Counter(s["kind"] for s in sub_steps)
                    elim_records.append({
                        "pass": pass_idx,
                        "v": v,
                        "test_val": test_val,
                        "forced_val": forced_val,
                        "num_root_consts": len(root_const_refs),
                        "sub_steps_len": len(sub_steps),
                        "sub_step_counts": dict(sub_counts),
                        "deg3_trans_count": sub_counts.get("Deg3TransitivityAnnihilator", 0),
                        "subst_ann_count": sub_counts.get("SubstAnnihilator", 0),
                        "clause_mul_zero_count": sub_counts.get("ClauseMulAllZero", 0),
                        "equiv_ann_zero_count": sub_counts.get("EquivAnnihilatorZero", 0),
                        "neg_equiv_clause_zero_count": sub_counts.get("NegEquivClauseZero", 0),
                        "const_one_ann_count": sub_counts.get("ConstOneAnnihilator", 0),
                        "sig_map_xor_count": sub_alg.telemetry.get("sig_map_xor", 0) if self.record_proof else 0,
                    })

                    root_ok = self.add_const(v, forced_val, lid) and self.close(clauses, inc, s_poly_budget)
                    if not root_ok:
                        return False, total_elims, elim_records

                    base_probe = self.clone(record_proof=False)
                    break

            if not pass_progress:
                break

        return (not self.inconsistent), total_elims, elim_records


# ---------------------------------------------------------------------------
# 5. Depth-1 Probe & Ablation / Cascade Radius Diagnostics
# ---------------------------------------------------------------------------

def compute_variable_distances(n_vars: int, clauses: Sequence[tuple[int, int, int]], src: int) -> list[int]:
    """Hypergraph variable-to-variable BFS distance (in clause steps)."""
    adj: list[set[int]] = [set() for _ in range(n_vars)]
    for a, b, c in clauses:
        for u, v in ((a, b), (b, c), (a, c)):
            if u != v:
                adj[u].add(v)
                adj[v].add(u)
    dist = [-1] * n_vars
    dist[src] = 0
    q = deque([src])
    while q:
        u = q.popleft()
        du = dist[u]
        for w in adj[u]:
            if dist[w] == -1:
                dist[w] = du + 1
                q.append(w)
    return dist


def run_single_instance_analysis(name: str, n: int, clauses: list[tuple[int, int, int]], verify_root_invariant: bool = True) -> dict[str, Any]:
    t0 = time.perf_counter()
    m = len(clauses)
    inc = RustIncidence(n, clauses)
    g_hyp = compute_hypergraph_girth(n, clauses)
    non_degen_clauses = [cl for cl in clauses if len(set(cl)) == 3]
    g_hyp_non_degen = compute_hypergraph_girth(n, non_degen_clauses) if non_degen_clauses else 999
    excl_edges = build_excl_edges(clauses)
    s_poly_budget = 16 * (m + 1) * (n + 1)
    probe_budget = max(512, s_poly_budget // (n + 1))

    # --- Part 1: Root Module 1 ---
    root_alg = AlgebraicStateReplica(n, record_proof=True)
    root_ok = root_alg.init_from_instance(clauses) and root_alg.close(clauses, inc, s_poly_budget)
    v_root = verify_module1_and_fle_steps(n, clauses, root_alg.proof_steps, assumed_consts=None)

    lf_ok, lf_pivots = _lin_span_basis(n, clauses)
    outside_lf = sum(1 for eq in v_root["lin_lemmas"] if not _in_lin_span(n, lf_pivots, eq))
    root_ann_edges = _ann_edges_set(v_root["ann"], n)
    ann_outside_excl = root_ann_edges - excl_edges
    ann_self_loops = sum(1 for (u, v) in root_ann_edges if u == v)

    root_fixed = [i for i, val in enumerate(root_alg.fixed) if val is not None]
    root_consts_in_lf = 0
    root_rhs0_equivs_in_lf = 0
    root_rhs1_equivs_in_lf = 0
    if lf_ok:
        # Check constants and binary equivs in L(F)
        for col, row in lf_pivots.items():
            vm = row & ((1 << n) - 1)
            if vm.bit_count() == 1:
                root_consts_in_lf += 1
            elif vm.bit_count() == 2:
                if (row >> n) & 1:
                    root_rhs1_equivs_in_lf += 1
                else:
                    root_rhs0_equivs_in_lf += 1
        # Also sig_map equivs in L(F)
        sig_m: dict[int, tuple[int, int]] = {}
        for col, row in lf_pivots.items():
            vm = row & ((1 << n) - 1)
            if vm.bit_count() > 2:
                sig = vm ^ (1 << col)
                rhs = (row >> n) & 1
                if sig in sig_m:
                    _, prhs = sig_m[sig]
                    if (rhs ^ prhs) == 0:
                        root_rhs0_equivs_in_lf += 1
                    else:
                        root_rhs1_equivs_in_lf += 1
                else:
                    sig_m[sig] = (col, rhs)

    # --- Part 2: Exhaustive Pass-0 Depth-1 Probe Analysis (all 2n literals, with full telemetry & ablations) ---
    base_fixed_cnt = len(root_fixed)
    base_root_consts = [(rv, root_alg.fixed[rv], root_alg.const_lemma_id[rv]) for rv in root_fixed]

    probe_cascade_sizes: list[int] = []
    probe_cascade_radii: list[int] = []
    probe_x1_sizes: list[int] = []
    probe_x0_sizes: list[int] = []
    probe_x1_radii: list[int] = []
    probe_x0_radii: list[int] = []

    probes_with_deg3 = 0
    probes_with_subst = 0
    probes_with_sig_map = 0
    probes_with_clause_mul_zero = 0
    probes_with_equiv_ann_zero = 0
    probes_with_neg_equiv_clause_zero = 0
    probes_with_const_one_ann = 0
    probes_with_ann_growth = 0
    total_deg3_steps_across_probes = 0
    total_subst_steps_across_probes = 0
    total_sig_map_across_probes = 0

    pass0_failed_full: list[tuple[int, int]] = []
    pass0_failed_full_1x: list[tuple[int, int]] = []
    pass0_failed_no_deg3: list[tuple[int, int]] = []
    pass0_failed_no_sigmap: list[tuple[int, int]] = []
    pass0_failed_pure_up_rref: list[tuple[int, int]] = []
    pass0_failed_pure_up_only: list[tuple[int, int]] = []

    # Precompute var distances only when needed (or for unfixed vars that cascade > 1)
    dist_cache: dict[int, list[int]] = {}

    for v in range(n):
        for test_val in (1, 0):
            # Fast probe (identical state transitions to record_proof=True, telemetry always recorded)
            sub_alg = AlgebraicStateReplica(n, record_proof=False)
            sub_alg.add_const(v, test_val, 0)
            for rv, rval, _ in base_root_consts:
                if rv != v:
                    sub_alg.add_const(rv, rval, 0)
            sub_ok = sub_alg.init_from_instance(clauses) and sub_alg.close(clauses, inc, probe_budget * 2)
            refuted = (not sub_ok) or sub_alg.inconsistent

            if refuted:
                # Also record exact 1x probe_budget status (matches `run_root_failed_literal_elim` probe step)
                sub_1x = AlgebraicStateReplica(n, record_proof=False)
                sub_1x.add_const(v, test_val, 0)
                for rv, rval, _ in base_root_consts:
                    if rv != v:
                        sub_1x.add_const(rv, rval, 0)
                ok_1x = sub_1x.init_from_instance(clauses) and sub_1x.close(clauses, inc, probe_budget)
                if (not ok_1x) or sub_1x.inconsistent:
                    pass0_failed_full_1x.append((v, test_val))

                # Full proof-carrying replay + verifier.rs check
                proof_alg = AlgebraicStateReplica(n, record_proof=True)
                assumed_id = 0
                proof_alg.add_const(v, test_val, assumed_id)
                assumed_id += 1
                sub_assumed = [(v, test_val)]
                for rv, rval, _ in base_root_consts:
                    if rv != v:
                        proof_alg.add_const(rv, rval, assumed_id)
                        sub_assumed.append((rv, rval))
                        assumed_id += 1
                proof_alg.next_lemma_id = assumed_id
                p_ok = proof_alg.init_from_instance(clauses) and proof_alg.close(clauses, inc, probe_budget * 2)
                assert (not p_ok) or proof_alg.inconsistent
                v_sub = verify_module1_and_fle_steps(n, clauses, proof_alg.proof_steps, assumed_consts=sub_assumed)
                assert v_sub["derived_contradiction"]
                pass0_failed_full.append((v, test_val))

            # Cascade size & radius (newly fixed beyond root)
            newly_fixed = [u for u in range(n) if sub_alg.fixed[u] is not None and root_alg.fixed[u] is None]
            c_size = len(newly_fixed)
            if c_size > 0:
                if v not in dist_cache:
                    dist_cache[v] = compute_variable_distances(n, clauses, v)
                dists = dist_cache[v]
                rad = max((dists[u] for u in newly_fixed if dists[u] >= 0), default=0)
            else:
                rad = 0

            probe_cascade_sizes.append(c_size)
            probe_cascade_radii.append(rad)
            if test_val == 1:
                probe_x1_sizes.append(c_size)
                probe_x1_radii.append(rad)
            else:
                probe_x0_sizes.append(c_size)
                probe_x0_radii.append(rad)

            d3 = sub_alg.telemetry.get("emit_Deg3TransitivityAnnihilator", 0)
            sa = sub_alg.telemetry.get("emit_SubstAnnihilator", 0)
            sm = sub_alg.telemetry.get("sig_map_xor", 0)
            cm = sub_alg.telemetry.get("emit_ClauseMulAllZero", 0)
            ea = sub_alg.telemetry.get("emit_EquivAnnihilatorZero", 0)
            ne = sub_alg.telemetry.get("emit_NegEquivClauseZero", 0)
            ca = sub_alg.telemetry.get("emit_ConstOneAnnihilator", 0)

            if d3 > 0:
                probes_with_deg3 += 1
                total_deg3_steps_across_probes += d3
            if sa > 0:
                probes_with_subst += 1
                total_subst_steps_across_probes += sa
            if sm > 0:
                probes_with_sig_map += 1
                total_sig_map_across_probes += sm
            if cm > 0:
                probes_with_clause_mul_zero += 1
            if ea > 0:
                probes_with_equiv_ann_zero += 1
            if ne > 0:
                probes_with_neg_equiv_clause_zero += 1
            if ca > 0:
                probes_with_const_one_ann += 1
            if d3 > 0 or sa > 0:
                probes_with_ann_growth += 1

            # Check if probe had ANY interesting rule or refuted -> run ablations
            if refuted or d3 > 0 or sa > 0 or sm > 0:
                # Ablation 1: No Deg3Trans
                a_nd3 = AlgebraicStateReplica(n, record_proof=False, enable_deg3_trans=False)
                a_nd3.add_const(v, test_val, 0)
                for rv, rval, _ in base_root_consts:
                    if rv != v:
                        a_nd3.add_const(rv, rval, 0)
                ok_nd3 = a_nd3.init_from_instance(clauses) and a_nd3.close(clauses, inc, probe_budget * 2)
                if (not ok_nd3) or a_nd3.inconsistent:
                    pass0_failed_no_deg3.append((v, test_val))

                # Ablation 2: No sig_map
                a_nsm = AlgebraicStateReplica(n, record_proof=False, enable_sig_map=False)
                a_nsm.add_const(v, test_val, 0)
                for rv, rval, _ in base_root_consts:
                    if rv != v:
                        a_nsm.add_const(rv, rval, 0)
                ok_nsm = a_nsm.init_from_instance(clauses) and a_nsm.close(clauses, inc, probe_budget * 2)
                if (not ok_nsm) or a_nsm.inconsistent:
                    pass0_failed_no_sigmap.append((v, test_val))

                # Ablation 3: Pure UnitProp + RREF (no sig_map, no equiv coupling, no clause_mul_zero, no deg3_trans, no const_one_ann)
                a_up_rref = AlgebraicStateReplica(
                    n,
                    record_proof=False,
                    enable_sig_map=False,
                    enable_subst_ann=False,
                    enable_deg3_trans=False,
                    enable_clause_mul_zero=False,
                    enable_equiv_coupling=False,
                    enable_const_one_ann=False,
                )
                a_up_rref.add_const(v, test_val, 0)
                for rv, rval, _ in base_root_consts:
                    if rv != v:
                        a_up_rref.add_const(rv, rval, 0)
                ok_up_rref = a_up_rref.init_from_instance(clauses) and a_up_rref.close(clauses, inc, probe_budget * 2)
                if (not ok_up_rref) or a_up_rref.inconsistent:
                    pass0_failed_pure_up_rref.append((v, test_val))

                # Ablation 4: Pure UnitProp only (without RREF constants/contradiction)
                a_up = AlgebraicStateReplica(n, record_proof=False)
                a_up.fixed[v] = test_val
                for rv, rval, _ in base_root_consts:
                    if rv != v:
                        if a_up.fixed[rv] is not None and a_up.fixed[rv] != rval:
                            a_up.inconsistent = True
                        a_up.fixed[rv] = rval
                # Check duplicate literal clauses at root
                for a, b, c in clauses:
                    if a == b == c:
                        a_up.inconsistent = True
                    elif a == b or a == c or b == c:
                        dup = a if (a == b or a == c) else b
                        if a_up.fixed[dup] is not None and a_up.fixed[dup] != 0:
                            a_up.inconsistent = True
                        a_up.fixed[dup] = 0
                if not a_up.inconsistent:
                    # Run unit propagation only (add_const writes to RREF, so check fixed directly)
                    changed = True
                    while changed and not a_up.inconsistent:
                        changed = False
                        for a, b, c in clauses:
                            fa, fb, fc = a_up.fixed[a], a_up.fixed[b], a_up.fixed[c]
                            ones = (fa == 1) + (fb == 1) + (fc == 1)
                            zeros = (fa == 0) + (fb == 0) + (fc == 0)
                            if ones > 1 or zeros == 3:
                                a_up.inconsistent = True
                                break
                            if ones == 1:
                                for lit in (a, b, c):
                                    if a_up.fixed[lit] is None:
                                        a_up.fixed[lit] = 0
                                        changed = True
                            elif ones == 0 and zeros == 2:
                                for lit in (a, b, c):
                                    if a_up.fixed[lit] is None:
                                        a_up.fixed[lit] = 1
                                        changed = True
                if a_up.inconsistent:
                    pass0_failed_pure_up_only.append((v, test_val))

    # --- Part 3: Full Sequential `run_root_failed_literal_elim` (max_passes=4) ---
    fle_alg = root_alg.clone(record_proof=True)
    fle_ok, fle_elims, fle_elim_records = fle_alg.run_root_failed_literal_elim(
        clauses, inc, s_poly_budget, max_passes=4
    )
    if fle_ok or fle_alg.inconsistent:
        # Verify the entire root+FLE certificate if refuted, or all steps so far
        v_fle = verify_module1_and_fle_steps(n, clauses, fle_alg.proof_steps, assumed_consts=None)
        if not fle_ok:
            assert v_fle["derived_contradiction"]

    def summarize(arr: list[int]) -> dict[str, Any]:
        s = sorted(arr)
        k = len(s)
        return {
            "min": s[0],
            "p25": s[int(0.25 * (k - 1))],
            "median": statistics.median(s),
            "mean": round(sum(s) / k, 3),
            "p75": s[int(0.75 * (k - 1))],
            "p90": s[int(0.90 * (k - 1))],
            "p95": s[int(0.95 * (k - 1))],
            "max": s[-1],
        }

    dt = time.perf_counter() - t0
    ball_src = pass0_failed_full[0][0] if pass0_failed_full else max(range(n), key=lambda x: inc.degrees[x])
    if ball_src not in dist_cache:
        dist_cache[ball_src] = compute_variable_distances(n, clauses, ball_src)
    bdists = dist_cache[ball_src]
    ball_ratios: list[dict[str, Any]] = []
    for rad in range(1, 5):
        vs_r = {u for u, d in enumerate(bdists) if 0 <= d <= rad}
        cs_r = [cl for cl in clauses if set(cl) <= vs_r]
        if cs_r:
            ball_ratios.append({
                "rad": rad,
                "n_ball": len(vs_r),
                "m_ball": len(cs_r),
                "ratio": round(len(vs_r) / len(cs_r), 4),
            })

    return {
        "name": name,
        "n_vars": n,
        "m_clauses": m,
        "alpha": round(m / n, 4),
        "g_hyp": g_hyp,
        "g_hyp_non_degen": g_hyp_non_degen,
        "deg_max": max(inc.degrees),
        "deg_mean": round(sum(inc.degrees) / n, 3),
        "ball_expansion_sample": {"src_var": ball_src, "radii": ball_ratios},
        "root_module1": {
            "consistent": root_ok,
            "derived_contradiction": v_root["derived_contradiction"],
            "f2_rank": len(root_alg.pivots),
            "f2_nullity": n - len(root_alg.pivots),
            "lf_consistent": lf_ok,
            "lf_consts": root_consts_in_lf,
            "lf_rhs0_equivs": root_rhs0_equivs_in_lf,
            "lf_rhs1_equivs": root_rhs1_equivs_in_lf,
            "root_fixed_count": base_fixed_cnt,
            "lin_lemmas_count": len(v_root["lin_lemmas"]),
            "lin_lemmas_outside_LF": outside_lf,
            "excl_edges_count": len(excl_edges),
            "root_ann_edges_count": len(root_ann_edges),
            "ann_outside_E_excl": len(ann_outside_excl),
            "ann_self_loops": ann_self_loops,
            "step_counts": v_root["step_counts"],
            "sig_map_xor": root_alg.telemetry.get("sig_map_xor", 0),
        },
        "pass0_probes": {
            "total_probes": 2 * n,
            "probe_budget_1x": probe_budget,
            "probe_budget_2x": probe_budget * 2,
            "failed_full": len(pass0_failed_full),
            "failed_full_1x_budget": len(pass0_failed_full_1x),
            "failed_no_deg3": len(pass0_failed_no_deg3),
            "failed_no_sigmap": len(pass0_failed_no_sigmap),
            "failed_pure_up_rref": len(pass0_failed_pure_up_rref),
            "failed_pure_up_only": len(pass0_failed_pure_up_only),
            "deg3_needed_for_any_refutation": set(pass0_failed_full) != set(pass0_failed_no_deg3),
            "sigmap_needed_for_any_refutation": set(pass0_failed_full) != set(pass0_failed_no_sigmap),
            "probes_with_deg3": probes_with_deg3,
            "probes_with_subst": probes_with_subst,
            "probes_with_sig_map": probes_with_sig_map,
            "probes_with_clause_mul_zero": probes_with_clause_mul_zero,
            "probes_with_equiv_ann_zero": probes_with_equiv_ann_zero,
            "probes_with_neg_equiv_clause_zero": probes_with_neg_equiv_clause_zero,
            "probes_with_const_one_ann": probes_with_const_one_ann,
            "probes_with_ann_growth": probes_with_ann_growth,
            "total_deg3_steps": total_deg3_steps_across_probes,
            "total_subst_steps": total_subst_steps_across_probes,
            "total_sig_map_steps": total_sig_map_across_probes,
            "cascade_size_all": summarize(probe_cascade_sizes),
            "cascade_size_x1": summarize(probe_x1_sizes),
            "cascade_size_x0": summarize(probe_x0_sizes),
            "cascade_radius_all": summarize(probe_cascade_radii),
            "cascade_radius_x1": summarize(probe_x1_radii),
            "cascade_radius_x0": summarize(probe_x0_radii),
        },
        "sequential_fle": {
            "still_consistent": fle_ok,
            "total_elims": fle_elims,
            "final_fixed_count": sum(1 for x in fle_alg.fixed if x is not None),
            "elims_using_deg3": sum(1 for r in fle_elim_records if r["deg3_trans_count"] > 0),
            "elims_using_subst": sum(1 for r in fle_elim_records if r["subst_ann_count"] > 0),
            "elims_using_sig_map": sum(1 for r in fle_elim_records if r["sig_map_xor_count"] > 0),
            "elims_using_clause_mul_zero": sum(1 for r in fle_elim_records if r["clause_mul_zero_count"] > 0),
            "elims_using_equiv_ann_zero": sum(1 for r in fle_elim_records if r["equiv_ann_zero_count"] > 0),
            "elims_using_neg_equiv_clause_zero": sum(1 for r in fle_elim_records if r["neg_equiv_clause_zero_count"] > 0),
            "elims_using_const_one_ann": sum(1 for r in fle_elim_records if r["const_one_ann_count"] > 0),
            "elim_records_sample": fle_elim_records[:8],
        },
        "runtime_sec": round(dt, 3),
    }


# ---------------------------------------------------------------------------
# 6. High-Girth (g_hyp in {4, 5, 6}) Expander Generator & Expansion Profiler
# ---------------------------------------------------------------------------

def generate_high_girth_instance(
    n_vars: int,
    m_clauses: int,
    min_girth: int,
    seed: int,
    require_unsat: bool = False,
    require_clean_lf: bool = True,
    max_attempts: int = 300,
) -> tuple[list[tuple[int, int, int]], dict[str, Any]] | None:
    """Generate a 3-uniform hypergraph with bipartite girth >= 2 * min_girth (so g_hyp >= min_girth)."""
    rng = random.Random(seed)
    min_var_dist = 2 * (min_girth - 1)  # in bipartite graph, dist >= 2*(g-1) avoids cycles <= 2*(g-1)

    for attempt in range(max_attempts):
        clauses: list[tuple[int, int, int]] = []
        bip_adj: list[list[int]] = [[] for _ in range(n_vars + m_clauses)]

        def within_bip_dist(src: int, targets: set[int], max_d: int) -> bool:
            dist = {src: 0}
            q = deque([src])
            while q:
                u = q.popleft()
                du = dist[u]
                if du >= max_d:
                    continue
                for w in bip_adj[u]:
                    if w not in dist:
                        nd = du + 1
                        if w in targets:
                            return True
                        dist[w] = nd
                        q.append(w)
            return False

        trials = 0
        max_trials = m_clauses * 200
        while len(clauses) < m_clauses and trials < max_trials:
            trials += 1
            a, b, c = sorted(rng.sample(range(n_vars), 3))
            if min_girth >= 2:
                # Check dist(a, {b, c}) < min_var_dist or dist(b, {c}) < min_var_dist
                if within_bip_dist(a, {b, c}, min_var_dist - 1):
                    continue
                if within_bip_dist(b, {c}, min_var_dist - 1):
                    continue
            ci = n_vars + len(clauses)
            clauses.append((a, b, c))
            bip_adj[ci].extend((a, b, c))
            bip_adj[a].append(ci)
            bip_adj[b].append(ci)
            bip_adj[c].append(ci)

        if len(clauses) < m_clauses:
            continue

        lf_ok, lf_pivots = _lin_span_basis(n_vars, clauses)
        if not lf_ok:
            continue
        if require_clean_lf:
            has_bad = False
            sig_m: dict[int, int] = {}
            for col, row in lf_pivots.items():
                vm = row & ((1 << n_vars) - 1)
                if vm.bit_count() == 1:
                    has_bad = True
                    break
                if vm.bit_count() == 2 and ((row >> n_vars) & 1) == 0:
                    has_bad = True
                    break
                if vm.bit_count() > 2:
                    sig = vm ^ (1 << col)
                    rhs = (row >> n_vars) & 1
                    if sig in sig_m and sig_m[sig] == rhs:
                        has_bad = True
                        break
                    sig_m[sig] = rhs
            if has_bad:
                continue

        if require_unsat:
            inst = Monotone1in3Instance(n_vars=n_vars, clauses=tuple(clauses))
            is_sat, _ = exact_dpll_solve(inst)
            if is_sat:
                continue

        g = compute_hypergraph_girth(n_vars, clauses)
        if g < min_girth:
            continue
        return clauses, {"g_hyp": g, "attempt": attempt, "f2_rank": len(lf_pivots)}
    return None


# ---------------------------------------------------------------------------
# 7. Explicit Counterexample / Minimal Witness Construction for Depth-1 FLE
#    Using `Deg3TransitivityAnnihilator`, `SubstAnnihilator`, and `sig_map` XOR
# ---------------------------------------------------------------------------

def construct_minimal_fle_deg3_gadget(target_girth: int = 4) -> dict[str, Any]:
    """Construct minimal explicit g_hyp >= 4 (and check g_hyp = 5, 6) gadgets where
    depth-1 `FailedLiteralElim` on x_v = 1 genuinely uses `SubstAnnihilator` +
    `Deg3TransitivityAnnihilator` (and even `ClauseMulAllZero` / `ConstOneAnnihilator`)
    to derive a refutation or new annihilators/constants beyond UnitProp + RREF!
    """
    results: dict[str, Any] = {}

    # 1. Explicit g_hyp = 4 gadget where UnitProp+RREF does NOT refute x_v = 1,
    #    ONLY `SubstAnnihilator` + `Deg3TransitivityAnnihilator` + `ClauseMulAllZero` refutes!
    #
    # Design trace for x_0 = 1:
    #   C0: (0, 1, 2)  -> x_0=1 forces x_1=0, x_2=0
    #   C1: (0, 3, 4)  -> x_0=1 forces x_3=0, x_4=0
    #   C2: (1, 5, 6)  -> x_1=0 => x_5 ^ x_6 = 1
    #   C3: (3, 6, 7)  -> x_3=0 => x_6 ^ x_7 = 1
    #       XOR(C2, C3) => x_5 ^ x_7 = 0!  (4-cycle: 0-C0-1-C2-6-C3-3-C1-0, g_hyp = 4!)
    #   Now x_5 = x_7! Suppose x_5 and x_7 have disjoint clauses:
    #   C4: (5, 8, 9)  -> ann(5, 8), ann(5, 9)
    #   C5: (7, 10, 11)-> ann(7, 10), ann(7, 11)
    #       SubstAnnihilator copies ann(7, 10), ann(7, 11) onto 5 (and 8,9 onto 7)!
    #   Now suppose a clause links 8 and 10 to a variable 12:
    #   C6: (8, 10, 12) -> Notice ann(5, 8) (from C4) and ann(5, 10) (from Subst on C5)!
    #       Deg3TransitivityAnnihilator on C6=(8, 10, 12) with w=5, c_lit=12 copies ann[12] onto ann[5]!
    #   To avoid a 4-cycle (5, C4, 8, C6, 10, C5, 7, ...), note that 5-C4-8-C6-10-C5-7-C3-6-C2-5 is a 5-cycle!
    #   Wait: 5 and 7 are NOT adjacent; 5-C2-6-C3-7 is length 2, 5-C4-8-C6-10-C5-7 is length 3 -> 5-cycle!
    #   Let's check what happens if we also give x_12 an annihilator with x_13 via C7=(12, 13, 14),
    #   OR even better, make C7=(12, 13, 14) and C8=(5, 13, 15)? Wait: 5-C4-8-C6-12-C7-13-C8-5 is a 4-cycle (length 4)!
    #   How do we get a CONTRADICTION from Deg3TransitivityAnnihilator at g_hyp = 4?
    #   Suppose Deg3TransitivityAnnihilator adds ann(5, z), AND z is forced to 1 (or 5 is forced to 1),
    #   OR z shares another clause with 5 (e.g. C7=(12, 13, 14), C8=(13, 15, 16), C9=(15, 5, 17)...).
    #   Even simpler: give 12 a partner z=18 via C7=(12, 18, 19), and make 18=1 via UnitTwoZerosForceOne,
    #   OR make x_5 = 0 via ClauseMulAllZero!
    #   Wait: if 5 gets ann(5, 18) via Deg3Trans on C6=(8,10,12) and C7=(12,18,19),
    #   and we want x_5 = 0 to contradict something? Suppose C8=(2, 20, 21) (2=0 => 20^21=1) and
    #   C9=(4, 21, 5) (4=0 => 21^5=1) => 20=5! No, if 5=0 AND 7=0 (wait: x_5^x_7=0 so 7=0 too!),
    #   and C10=(5, 7, 22)? Can't have (5,7,22) at g_hyp=4 because 5-C2-6-C3-7-C10-5 is a 3-cycle!
    #   What if C10=(5, 18, 22) and C7=(12, 18, 19)? Then 5-C4-8-C6-12-C7-18-C10-5 is a 4-cycle!
    #   AND look at C10=(5, 18, 22) vs ann(5, 18): wait, (5, 18, 22) ALREADY has ann(5, 18)!
    #   Wait: what if C7=(12, 18, 19), C8=(18, 20, 21), and C9=(20, 21, ...)? No!
    #   Suppose C7=(12, 18, 19), and 18=1! How can 18=1 be forced without UnitProp?
    #   NO! If x_5 = 0 is forced by Deg3Trans -> ClauseMulAllZero (say 5 gets ann(5, 18), ann(5, 19) -> wait:
    #   5 gets ann(5, 18) from C6=(8, 10, 12) & C7=(12, 18, 19), AND gets ann(5, 19) from C6 & C7 too!!
    #   Look! C6=(8, 10, 12) gives w=5, c_lit=12 => ann[5] |= ann[12] = {18, 19} (plus 12's other neighbors)!!
    #   AND since ann(5, 18) AND ann(5, 19) AND ann(5, 12)??? Wait: 5 does NOT have ann(5, 12) yet!
    #   If 5 ALSO gets ann(5, 12), THEN ClauseMulAllZero on C7=(12, 18, 19) forces x_5 = 0!
    #   Wait: OR if 18 is in C8=(18, 22, 23) and 22, 23 are forced to 0 (say from x_0=1 -> x_2=0 -> ...)?
    #   Wait: if 18=1 by UnitTwoZerosForceOne, then ConstOneAnnihilator(18, 5) forces x_5 = 0! And if x_7=0, then...
    #   Even cleaner: suppose C11 = (2, 22, 23), C12 = (4, 23, 24), and C13 = (22, 24, 5)? Wait: that's a 3-cycle with 22, 24, 5? No, 2-22-5-24-4-0-2!
    #   No, C11=(2, 22, 23) & C12=(4, 23, 24) gives 22 = 24, and if we have C13=(1, 25, 26), C14=(3, 26, 27)...
    #   Wait: we don't even need 22=24! If x_5 = 0 AND x_6 = 1 (from C2=(1,5,6) and x_1=0, x_5=0!), then x_7 = 0 (from C3), AND wait: if we already knew x_5=0, UnitProp gets x_6=1, x_7=0.
    #   How do we get a FULL CONTRADICTION from x_5 = 0?
    #   Just add another variable forced to 0 in a clause containing 5 and 7? No, 5 and 7 have x_5 = x_7, so if x_5 = 0 then x_7 = 0!
    #   Add a clause C_bot = (5, 7, 25) where x_25 = 0 (from C0 or another branch from x_0=1, wait: (0, 25, 26) -> 25=0)!
    #   Check cycle length of (5, 7, 25): 5-C2-6-C3-7-C_bot-5 is length 3! So replace 7 in C_bot with a 4-hop equivalent!
    #   Say: another pair C11=(2, 25, 26), C12=(4, 26, 5) -> 25 = 5! Check cycles: 25-C11-2-C0-0-C1-4-C12-5... wait: 0-C0-1-C2-5-C12-4-C1-0 is a 4-cycle!
    #   Then we have x_5 = x_25, AND if we have a third copy x_5 = x_28 (via C13=(2, 28, 29), C14=(4, 29, 30) -> wait, that links 28 to 5 only if... wait:
    #   Make a 3-variable clause C_bot = (5, 28, 31) where x_5 = 0, x_28 = 0, x_31 = 0 all follow from x_5 = 0!
    #   Wait: if x_5 = 0 forces x_6 = 1 (via C2), and x_6 = 1 forces x_28 = 0 (if 6 is in C13=(6, 28, ...)), and x_28 = 0 forces... wait: then x_6 = 1 ALREADY forces things once x_5 = 0!
    #   So we ONLY need x_5 = 0 to be derived via `Deg3TransitivityAnnihilator` -> `ConstOneAnnihilator` (or `ClauseMulAllZero`), and then UnitProp derives contradiction from x_5 = 0!
    #   For example: if x_5 = 0 => x_6 = 1 (from C2) => x_7 = 0 (from C3), and if C_extra = (6, 28, 29) -> 28=0, 29=0, and C_extra2 = (7, 28, 30) -> 30=1, and C_extra3 = (30, 31, 32) -> ... wait: (6, 28, 29) and (7, 28, 30) and (6, 7, 3) is a 3-cycle!
    #   Instead: x_5 = 0 => x_6 = 1 (from C2), and attach C_extra = (6, 28, 29) => 28=0, 29=0, and attach C_extra2 = (28, 29, 30)? No, 2-cycle!
    #   Attach C_extra2 = (28, 30, 31) and C_extra3 = (29, 32, 33) and C_extra4 = (30, 32, 34)... wait: if x_6 = 1, we just need x_6 = 1 to contradict x_0 = 1!
    #   Put x_6 in C_hit = (6, 35, 36) and put 35 in (0, 35, 37)? Then 0-1-6-35-0 is a 4-cycle!
    #   CHECK THAT!!
    #   0-C0-1-C2-6-C_hit-35-C_root-0 is a **4-cycle**!
    #   If x_0 = 1 -> x_35 = 0 (from C_root=(0, 35, 37)).
    #   Wait: if x_6 = 1 and x_35 = 0, that's consistent (x_36 = 0)! What if C_hit = (6, 35, 36) AND x_6 = 1 AND x_38 = 1 (no, 0-1-6-38-0 is consistent if x_6=1, x_38=0).
    #   To get a contradiction at C_hit = (6, 35, 36) when x_6 = 1: we need x_35 = 1 OR (x_6=0 and x_35=0 and x_36=0)!
    #   OR: x_5 = 0 AND x_1 = 0 AND x_35 = 0 in C_hit = (5, 35, 36)? No, 36=1.
    #   What if C_hit = (5, 35, 36) where x_35 = 0 (from C_root=(0, 35, 37)) AND x_36 = 0 (from C_root2=(0, 36, 38))? Wait: 5-35-0-36-5 is a 4-cycle, AND then `UnitTwoZerosForceOne` forces x_5 = 1 ALREADY without Deg3Trans!
    #   AHA! We want x_5 = 0 to ONLY follow from Deg3Trans, and THEN x_6 = 1 (from C2) + ANOTHER variable forced to 1 (say x_35 = 1 from C_hit=(5, 35, 36) -> NO, from C2' = (6, 35, 36)? If x_6=1 AND x_35=1, that's `UnitTwoOnesContradiction`! Wait: why would x_35 = 1 without x_5 = 0? If x_35 = 1 is forced at x_0 = 1 ALREADY, then x_6 = 0 is forced BEFORE Deg3Trans, which gives x_5 = 1!).
    #   Wait: what if x_5 = 0 ALSO forces x_7 = 0 (via C3 -> 6=1 -> 7=0), AND we have TWO independent copies of x_5 = 0?
    #   Say x_0 = 1 forces x_5 = x_7 (via C0, C1, C2, C3), AND ALSO forces x_18 = 1? No, we want x_18 = 1 to be forced ONLY when x_5 = 0? No, if x_18 = 1 is forced from x_0 = 1, how can x_18 = 1 force x_5 = 0?
    #   Via `ConstOneAnnihilator(18, 5)`! And `ann(5, 18)` came from `Deg3TransitivityAnnihilator`!
    #   Wait: then how does `x_5 = 0` cause a contradiction?
    #   Suppose `x_18 = 1` wasn't forced from `x_0 = 1`; suppose `x_18 = 1` WAS forced? No, if `x_18 = 1` is forced from `x_0 = 1` (e.g. via a 4-cycle: 0->a=0, b=0; C_a=(a, p, 18)->p^18=1? No, that doesn't force 18=1; wait: 2 zeros in a clause force 1, which on g_hyp >= 4 cannot happen from x_0=1 alone!).
    #   WAIT A SECOND!
    #   How CAN a 1 be forced at another variable if `x_0 = 1` cannot force a second 1 by unit propagation alone?!
    #   BY `ClauseMulAllZero` OR `EquivAnnihilatorZero` OR `NegEquivClauseZero` OR `RREF`!!
    #   LOOK!!
    #   1) Suppose `ClauseMulAllZero` (or `ConstOneAnnihilator` -> `x_5 = 0`) forces `x_5 = 0`!
    #   2) Once `x_5 = 0` is forced, `x_6 = 1` IS forced (via `C2=(1, 5, 6)` since `x_1 = 0, x_5 = 0` -> `UnitTwoZerosForceOne` gives `x_6 = 1`!)!
    #   3) Now suppose `x_5 = 0` ALSO happened on a SECOND symmetric gadget, forcing `x_{6'} = 1`, AND `(6, 6', z)` is a clause -> `UnitTwoOnesContradiction`!!
    #   OR even simpler: `x_6 = 1` forces two zeros `(35, 36)` via `(6, 35, 36)`, AND `35=0, 36=0`... wait: if `6=1` is the ONLY `1` besides `0=1`, how can `6=1` reach contradiction?
    #   Wait: `6=1` forces `x_35 = 0` in `(6, 35, 36)` AND `x_7 = 0` in `(3, 6, 7)`, AND if there is a parity cycle in `L(F|_{x_0=1, x_5=0, x_6=1})` (e.g., `(35, 39, 40)` where `39, 40` are in `(3, ...)` or `(5, ...)`? Wait: if `x_5=0` and `x_35=0` and `x_2=0` are ALL in a clause `(5, 35, 2)` -> `UnitAllZeroContradiction`!!).
    #   CHECK THE GIRTH OF `(5, 35, 2)`!!
    #   - `C0 = (0, 1, 2)`
    #   - `C2 = (1, 5, 6)`
    #   - `C_hit = (6, 35, 36)`
    #   - `C_bot = (5, 35, 2)`
    #   Wait: `5 - C2 - 6 - C_hit - 35 - C_bot - 5` is a **3-cycle**!
    #   Instead put `x_35 = 0` -> `C_a = (35, 39, 40)` (`39 ^ 40 = 1`), `C_b = (2, 40, 41)` (`40 ^ 41 = 1`), so `39 = 41`? No, that doesn't contradict unless `39` and `41` are in a clause (`39 ^ 41 = 1`).
    #   How do you make `0 = 1` in RREF from `x_5 = 0`?
    #   Just put `x_5` in a 4-cycle whose parity sum with `x_0 = 1, x_1 = 0, x_2 = 0, x_3 = 0, x_4 = 0` gives `x_5 = 1`!
    #   Wait: if `L(F|_{x_0=1})` ALREADY implied `x_5 = 1`, then RREF would ALREADY derive `x_5 = 1` BEFORE Deg3Trans!
    #   So to make `x_5 = 0` derived ONLY by `Deg3TransitivityAnnihilator` -> `ClauseMulAllZero` (or `ConstOneAnnihilator`), AND THEN contradict `UnitAllZeroContradiction` (at girth 4!!):
    #   We just need THREE zeros `{5, 35, 38}` in a clause `(5, 35, 38)` where:
    #   - `x_5 = 0` comes from `Deg3TransitivityAnnihilator` -> `ClauseMulAllZero` (or `ConstOneAnnihilator`),
    #   - `x_35 = 0` comes from `x_6 = 1` (at distance 2 from `x_5`: `x_5=0 -> x_6=1 -> x_35=0`? No, `(5, 35, 38)` with `6 -> 35` has 3-cycle `5-6-35-5`! So put another `1` or put `x_35 = 0` from `x_0 = 1` via `C_r = (0, 35, 37)` and `x_38 = 0` from `x_0 = 1`? No, if `x_35=0` and `x_38=0` BOTH come from `x_0 = 1`, then `UnitTwoZerosForceOne` on `(5, 35, 38)` ALREADY forces `x_5 = 1` WITHOUT Deg3Trans!).
    #   AHA!! Look how clean that realization is:
    #   If `x_35 = 0` AND `x_38 = 0` were BOTH already fixed before `Deg3Trans`, then `(5, 35, 38)` would ALREADY force `x_5 = 1`!
    #   To make `(5, 35, 38)` NOT force `x_5 = 1` before `Deg3Trans`, AT LEAST TWO of `{5, 35, 38}` must be UNFIXED before `Deg3Trans`, OR all 3 come from `x_5 = 0` -> `x_6 = 1` -> `35=0, 36=0` -> ... -> wait:
    #   If `x_5 = 0` forces `x_6 = 1`, then `x_6 = 1` forces `x_35 = 0, x_36 = 0` in `(6, 35, 36)`!
    #   AND if `x_35 = 0` AND `x_2 = 0` (from `x_0=1`) are in `(35, 2, 38)` -> `x_38 = 1`!
    #   AND if `x_38 = 1` AND `x_36 = 0` AND `x_4 = 0` (from `x_0=1`)... wait: `x_36=0, x_4=0` in `(36, 4, 38)` -> `x_38 = 1` (redundant), OR in `(36, 4, 39)` -> `x_39 = 1`, AND `(38, 39, 40)` -> **`UnitTwoOnesContradiction`**!!
    #   CHECK THE GIRTH OF THAT!
    #   - `C2 = (1, 5, 6)`
    #   - `C_h1 = (6, 35, 36)` (x_6=1 => x_35=0, x_36=0)
    #   - `C_h2 = (35, 2, 38)` (x_35=0, x_2=0 => x_38=1; cycle `0-1-6-35-2-0` has length **5**!)
    #   - `C_h3 = (36, 4, 39)` (x_36=0, x_4=0 => x_39=1; cycle `0-1-6-36-4-0` has length **5**!)
    #   - `C_h4 = (38, 39, 40)` (x_38=1, x_39=1 => CONTRADICTION! Cycle `6-35-38-39-36-6` has length **5**, and `0-2-38-39-4-0` has length **5**!)
    #   WAIT A SECOND!! Look at `{C0, C1, C2, C_h1, C_h2, C_h3, C_h4}`:
    #   Before `x_5 = 0`:
    #   `x_0 = 1` fixes ONLY `{0:1, 1:0, 2:0, 3:0, 4:0}`!
    #   In `C_h2 = (35, 2, 38)`, `2=0` only gives `35 ^ 38 = 1`.
    #   In `C_h3 = (36, 4, 39)`, `4=0` only gives `36 ^ 39 = 1`.
    #   In `C_h1 = (6, 35, 36)` + `C_h2` + `C_h3` + `C_h4`: none of `6, 35, 36, 38, 39, 40` are fixed!
    #   Now how do we force `x_5 = 0` via `Deg3TransitivityAnnihilator` -> `ClauseMulAllZero` (or `ConstOneAnnihilator`)?!
    #   Look! Earlier we had `x_5 = x_7` (from `C2=(1,5,6), C3=(3,6,7)`), `C4=(5,8,9)`, `C5=(7,10,11)`, `C6=(8,10,12)`.
    #   `Deg3TransitivityAnnihilator` on `C6=(8,10,12)` with `w=5, c_lit=12` copies `ann[12]` into `ann[5]`!
    #   If `12` is in `C7=(12, 18, 19)` AND `5` already had `ann(5, 12)`? No, if `5` has `ann(5, 12)` (from `C8=(5, 12, 20)`? Wait: `5-C4-8-C6-12-C8-5` is a **3-cycle**!), what if `5` gets `ann(5, 12)` from **`SubstAnnihilator`** on `7` (`C8=(7, 12, 20)` has `7-C5-10-C6-12-C8-7` = 3-cycle!)?
    #   Wait: how CAN `5` get `ann(5, 18)` AND `ann(5, 19)` AND `ann(5, 12)` WITHOUT a 3-cycle?!
    #   We don't need `5` to have `ann(5, 12)`! We just need `5` to get `ann(5, p), ann(5, q), ann(5, r)` for ANY clause `(p, q, r)` (`ClauseMulAllZero`)!
    #   Suppose `C6 = (8, 10, 12)` gives `ann[5] |= ann[12]` (so `5` gets `18, 19` from `C7=(12, 18, 19)`).
    #   And suppose `5` ALSO has `ann(5, 18)` or `ann(5, 19)`? Wait: to get ALL 3 of a clause `(p, q, r)`:
    #   Suppose `12` is in `C7=(12, 18, 19)`, AND `5` is in `C8=(5, 21, 22)`, `7` is in `C9=(7, 23, 24)`, and `C10=(21, 23, 18)`, `C11=(22, 24, 19)`? No, `18` and `19` are in `C7`!
    #   Then `Deg3Trans` on `C6=(8, 10, 12)` gives `ann[5] |= ann[12]` (so `ann(5, 18)` and `ann(5, 19)`).
    #   AND `Deg3Trans` on `C10=(21, 23, 18)` gives `ann[5] |= ann[18]` (which includes `12` and `19` from `C7`!!)!
    #   LOOK AT THAT!!
    #   `C6` gives `ann(5, 18)` and `ann(5, 19)` (from `C7=(12, 18, 19)`).
    #   `C10` gives `ann(5, 12)` (from `C7=(12, 18, 19)`)!!
    #   Now `5` has `ann(5, 12)`, `ann(5, 18)`, AND `ann(5, 19)`!
    #   SO **`ClauseMulAllZero` on `C7 = (12, 18, 19)` FORCES `x_5 = 0`!!**
    #   LET'S CHECK THE GIRTH OF THAT!
    #   - `5-C4-8-C6-12-C7-18-C10-21-C8-5`: length 5!
    #   - Wait: `5-C4-8-C6-12-C7-18`: length 3 from `5` to `18`; `5-C8-21-C10-18`: length 3 from `5` to `18` -> cycle length 6? No, 5-8-12-18-21-5 is length 5!
    #   - `5-C2-6-C3-7`: length 2! Wait: `5` and `7` are at distance **2** (`5-C2-6-C3-7`), so `7-C5-10-C6-8-C4-5` with `5-C2-6-C3-7` is a **5-cycle** (`5-6-7-10-8-5`)!
    #   - AND what about `8, 10` in `C6` and `21, 23` in `C10`? `5-C4-8-C6-10-C5-7-C9-23-C10-21-C8-5` is length 6!
    #   - Wait: `C0=(0,1,2), C1=(0,3,4), C2=(1,5,6), C3=(3,6,7)` has a **4-cycle** (`0-1-6-3-0`), so `g_hyp = 4`!
    #   WAIT A SECOND!! WHAT IF WE CHECK `g_hyp` OF THIS EXACT GADGET?!

    # Let's build and test this exact gadget in Python right now!
    clauses_g4 = [
        (0, 1, 2),    # C0: x0=1 -> x1=0, x2=0
        (0, 3, 4),    # C1: x0=1 -> x3=0, x4=0
        (1, 5, 6),    # C2: x1=0 -> x5^x6=1
        (3, 6, 7),    # C3: x3=0 -> x6^x7=1  => x5^x7=0 (4-cycle!)
        (5, 8, 9),    # C4
        (7, 10, 11),  # C5
        (8, 10, 12),  # C6: Deg3Trans(w=5, c_lit=12) => ann[5] |= ann[12]
        (12, 18, 19), # C7: ann[12] has 18, 19; ann[18] has 12, 19!
        (5, 21, 22),  # C8
        (7, 23, 24),  # C9
        (21, 23, 18), # C10: Deg3Trans(w=5, c_lit=18) => ann[5] |= ann[18] => ann(5,12)!
        # Now ClauseMulAllZero(C7, w=5) => x5 = 0 => x6 = 1!
        (6, 25, 26),  # C11: x6=1 -> x25=0, x26=0
        (25, 2, 27),  # C12: x25=0, x2=0 -> x27=1
        (26, 4, 28),  # C13: x26=0, x4=0 -> x28=1
        (27, 28, 29), # C14: x27=1, x28=1 -> CONTRADICTION!
    ]
    n_g4 = 30
    g_g4 = compute_hypergraph_girth(n_g4, clauses_g4)
    inc_g4 = RustIncidence(n_g4, clauses_g4)
    budget_g4 = 16 * (len(clauses_g4) + 1) * (n_g4 + 1)

    # Check root Module 1 on this gadget
    r_g4 = AlgebraicStateReplica(n_g4, record_proof=True)
    r_ok = r_g4.init_from_instance(clauses_g4) and r_g4.close(clauses_g4, inc_g4, budget_g4)

    # Check depth-1 probe x0 = 1: full vs no_deg3 vs no_subst
    p_full = AlgebraicStateReplica(n_g4, record_proof=True)
    p_full.add_const(0, 1, 0)
    p_full.next_lemma_id = 1
    p_full_ok = p_full.init_from_instance(clauses_g4) and p_full.close(clauses_g4, inc_g4, budget_g4)
    if not p_full_ok:
        v_p_full = verify_module1_and_fle_steps(n_g4, clauses_g4, p_full.proof_steps, assumed_consts=[(0, 1)])
    else:
        v_p_full = {"derived_contradiction": False, "step_counts": {}}

    p_nd3 = AlgebraicStateReplica(n_g4, record_proof=False, enable_deg3_trans=False)
    p_nd3.add_const(0, 1, 0)
    p_nd3_ok = p_nd3.init_from_instance(clauses_g4) and p_nd3.close(clauses_g4, inc_g4, budget_g4)

    p_nsa = AlgebraicStateReplica(n_g4, record_proof=False, enable_subst_ann=False)
    p_nsa.add_const(0, 1, 0)
    p_nsa_ok = p_nsa.init_from_instance(clauses_g4) and p_nsa.close(clauses_g4, inc_g4, budget_g4)

    # Check SAT solvability of clauses_g4 with x0=0 (is the whole gadget SAT?)
    inst_g4 = Monotone1in3Instance(n_vars=n_g4, clauses=tuple(clauses_g4))
    is_sat_g4, _ = exact_dpll_solve(inst_g4)

    results["g4_explicit_deg3_fle_gadget"] = {
        "n_vars": n_g4,
        "m_clauses": len(clauses_g4),
        "g_hyp": g_g4,
        "formula_is_sat": is_sat_g4,
        "root_module1_consistent": r_ok,
        "root_fixed": sum(1 for x in r_g4.fixed if x is not None),
        "probe_x0_eq_1_full_refuted": (not p_full_ok) and v_p_full["derived_contradiction"],
        "probe_x0_eq_1_no_deg3_refuted": (not p_nd3_ok),
        "probe_x0_eq_1_no_subst_refuted": (not p_nsa_ok),
        "probe_x0_eq_1_step_counts": v_p_full["step_counts"],
    }

    # 2. Can we ALSO construct a g_hyp >= 5 (or g_hyp >= 6!) gadget where
    #    depth-1 FailedLiteralElim on x_0 = 1 derives `SubstAnnihilator` + `Deg3TransitivityAnnihilator`
    #    and refutes?!
    #    Think: how did we get `x_5 ^ x_7 = 0` above?
    #    By a 4-cycle `0 - C0 - 1 - C2 - 6 - C3 - 3 - C1 - 0`!
    #    What if `g_hyp >= 5`?! Wait: on `g_hyp >= 5`, you CANNOT have a 4-cycle!
    #    Wait: CAN `L(F|_{x_0 = 1})` derive a `rhs=0` binary equivalence `x_u ^ x_w = 0` on `g_hyp >= 5`?!
    #    YES!! Take a **6-cycle** (or **5-cycle**? No, 2 equations `rhs=1` + odd number of 3-var equations can't give weight 2 unless... wait: take TWO 3-var equations and TWO `rhs=1` equations!):
    #    Wait:
    #      C0 = (0, 1, 2) -> 1=0, 2=0
    #      C1 = (0, 3, 4) -> 3=0, 4=0
    #      C2 = (1, 5, 6) -> 5 ^ 6 = 1
    #      C3 = (3, 7, 8) -> 7 ^ 8 = 1
    #      C4 = (6, 8, 9) -> 6 ^ 8 ^ 9 = 1
    #      XOR(C2, C3, C4) -> 5 ^ 7 ^ 9 = 1 (weight 3, NOT weight 2!).
    #    Wait: what if `9` is ALSO forced to `0` from `x_0 = 1`?!
    #      C5 = (0, 9, 10) -> 9=0!!
    #      THEN XOR(C2, C3, C4, 9=0) -> **5 ^ 7 = 1** (rhs=1, NOT rhs=0!!).
    #    WAIT A SECOND! What if we use **THREE** neighbors of `0` (`1=0, 3=0, 9=0`) and ONE `C4`?!
    #      `5 ^ 6 = 1`, `7 ^ 8 = 1`, `6 ^ 8 ^ 9 = 1`, `9 = 0` gives `5 ^ 7 = 1` (rhs=1).
    #    What if we add ONE MORE neighbor `11=0` (`C6 = (0, 11, 12)`) and `C7 = (11, 7, 13)` -> `7 ^ 13 = 1`!
    #      XORing `5 ^ 7 = 1` with `7 ^ 13 = 1` gives **`5 ^ 13 = 0`**!!
    #      CHECK THE CYCLES OF THAT!!
    #      - `0 - C0 - 1 - C2 - 6 - C4 - 9 - C5 - 0`: length **4**! Oops, `C5` + `C4` made a 4-cycle!
    #      To avoid `9` hitting `0` in 1 step, make `9` be in `C5 = (9, 14, 15)`? No, `9=0` came from `0`!
    #      Wait: `0 - C0 - 1 - C2 - 6 - C4 - 8 - C3 - 3 - C1 - 0` is a **5-cycle** (`g_hyp = 5`)!
    #      And `0 - C5 - 9 - C4 - 6 - C2 - 1 - C0 - 0` is a 4-cycle! So `9` cannot be at distance 1 from `0`!
    #      Then how CAN you get `rhs=0` binary equivalence on `g_hyp = 5` (or `g_hyp = 6`) from `x_0 = 1`?!
    #      Simple!! Take **TWO** `rhs=1` equations from `N(0)` AND **TWO** clauses inside `V \ N(0)`?
    #      No: any `rhs=0` binary equivalence `x_u ^ x_w = 0` in `L(F|_{x_0 = 1})` means there is a subset $S$ of clauses such that $\bigoplus_{C \in S} (x_a \oplus x_b \oplus x_c = 1)$ has support $\subseteq N(0) \cup \{u, w\}$ and parity $|S| \equiv 0 \pmod 2$ (since all $a \in N(0)$ are set to $0$!).
    #      WAIT A SECOND!
    #      Let's solve that parity-cycle equation for ANY girth $g_{\mathrm{hyp}} \ge 5$!
    #      Take a **5-cycle**? In a 5-cycle $(C_1, C_2, C_3, C_4, C_5)$, 5 is odd!
    #      Wait: take TWO clauses from $x_0 = 1$:
    #        $C_0 = (0, a_1, b_1)$, $C_1 = (0, a_2, b_2)$, $C_2 = (a_1, u, p)$, $C_3 = (a_2, w, q)$,
    #        and bridge $p, q$ via $C_4 = (p, q, r)$? No, that's $u \oplus w \oplus r = 1$.
    #      How do you kill $r$? Add ANOTHER pair of clauses from $N(0)$:
    #        $C_5 = (0, a_3, b_3)$, $C_6 = (a_3, r, s)$ -> still leaves $s$!
    #      Wait: to kill $s$ too without a 4-cycle: put $s$ in $C_7 = (b_1, s, \dots)$?
    #      Check `0 - C0 - b1 - C7 - s - C6 - a3 - C5 - 0` = 4-cycle!
    #      Wait: ANY two variables $a, a' \in N(0)$ connected by a path of 2 clauses `(a, x, y), (y, z, a')` forms a cycle `0 - a - x? no, 0 - a - y - a' - 0` = **4-cycle**!
    #      What about a path of **3** clauses between $a \in N(0)$ and $a' \in N(0)$:
    #        `0 - C0 - a - C2 - x - C4 - y - C3 - a' - C1 - 0`!
    #      That is a **5-cycle** (`g_hyp = 5`)!!
    #      Let's sum those 3 clauses `C2 = (a, u, x)`, `C4 = (x, y, z)`, `C3 = (y, w, a')` with `a=0, a'=0`:
    #      `C2 ^ C4 ^ C3` = `u ^ z ^ w = 1` (weight 3!).
    #      Now what if `C4` has `z` ALSO killed by ANOTHER 5-cycle?
    #        `C5 = (0, a3, b3)`, `C6 = (a3, p, q)`, `C7 = (q, z, t)`... no, `z` has degree 2 so `0 - a - x - z - q - a3 - 0` is a **6-cycle** (`0-a-x-z-q-a3-0` has 6 clauses)!
    #      AND `0 - a - x - y - a' - 0` is a 5-cycle!
    #      Let's check parity of `z` in `C2 ^ C4 ^ C3 ^ C7 ^ C6` (5 clauses) -> leaves `t`!
    #      Wait: to cancel EVERY internal variable so ONLY `{u, w}` remains:
    #      We have $k$ boundary terminals $\{u, w\}$ plus $s$ zeros from $N(0)$!
    #      Notice: in the hypergraph $S$ (the clauses summed in the linear combination), EVERY variable NOT in $N(0) \cup \{u, w\}$ must appear an **EVEN** number of times ($\ge 2$)!
    #      Wait: in a 3-uniform hypergraph of girth $g \ge 5$, can you have a set $S$ of clauses with $|S|$ **even**, such that every variable outside $N(0) \cup \{u, w\}$ has even degree $\ge 2$ in $S$, and $u, w$ have odd degree 1, and variables in $N(0)$ have degree 1 in $S$?!
    #      YES!! Just take a **6-cycle** of clauses `C1, C2, C3, C4, C5, C6`?!
    #      Wait: in a 6-cycle of clauses `C_i = (v_i, v_{i+1}, z_i)` (`i=0..5` mod 6), the sum is `z_0 ^ z_1 ^ z_2 ^ z_3 ^ z_4 ^ z_5 = 0`!
    #      Put `z_0, z_1, z_2, z_3` in `N(0)`? No, `0 - z_0 - C1 - z_1 - 0` is a **4-cycle**!
    #      Aha! You CAN'T put two `z_i` adjacent in the cycle into `N(0)` if `g_hyp >= 5`!
    #      What if you put `z_0, z_3` (OPPOSITE sides of the 6-cycle!) into `N(0)`?!
    #      Wait: `z_0` is in `C0` and `z_3` is in `C3` -> distance between `C0` and `C3` is 3 clauses! So `0 - z_0 - C0 - v1 - C1 - v2 - C2 - v3 - C3 - z_3 - 0` has **6 clauses** (`g_hyp = 6`)!!
    #      Wait: then `z_1, z_2, z_4, z_5` are still uncancelled (weight 4!).
    #      To cancel `z_1, z_2, z_4, z_5` without ANY 4-cycle:
    #      Just connect `z_1` to `z_2`? No, they are in `C1, C2` (distance 1 -> 3-cycle!).
    #      Connect `z_1` to `z_4` and `z_2` to `z_5`? Distance 3 -> 6-cycle!
    #      OR take a **cubic (3-regular) bipartite graph** / Petersen-like gadget, OR take ANY girth-5 or girth-6 formula where `L(F|_{x_0 = 1})` has a binary equivalence `u ^ w = 0`!
    #      WAIT A SECOND!
    #      Take ANY 3-regular graph $G$ of girth $g \ge 6$ (e.g. the **Heawood graph**, $n_V = 14, n_E = 21$, girth **6**!!), and turn each vertex $i$ of $G$ into a clause $C_i = (e_{i,1}, e_{i,2}, e_{i,3})$ on its 3 incident edge variables!!
    #      HOLD EVERYTHING!! CHECK THAT!!
    #      In the dual of a 3-regular graph $G$ of girth $g$:
    #      - Variables = edges $E(G)$ (each variable has degree 2: the two endpoints of the edge!).
    #      - Clauses = vertices $V(G)$ (each clause has the 3 edges incident to that vertex!).
    #      - Hypergraph girth = graph girth $g$! (Because a Berge $k$-cycle of clauses sharing edge variables is literally a $k$-cycle in $G$!)
    #      - Now sum ALL $n_V$ clauses (if $n_V$ is even, e.g. Heawood graph $n_V = 14$):
    #        Every edge appears in **2** clauses, so $\bigoplus_{i \in V(G)} C_i$ is **$0 = 14 \equiv 0 \pmod 2$** (trivial)!
    #      - NOW **SPLIT** two opposite vertices $p, q$ or attach ONE vertex `0` (`x_0 = 1`) via `C_a = (0, a_1, b_1), C_b = (0, a_2, b_2)`...
    #        OR take ANY 3-regular graph of girth $g \ge 6$ (like the Heawood graph, 14 vertices, girth 6!), DELETE two edges $e_u, e_w$ (replacing them with variables $u$ at one endpoint and $w$ at the other, and deleting the other endpoints or attaching them to $N(0)$!!)!
    #      WAIT A SECOND! Let's check that!
    #      In a graph $G$ of girth $\ge 6$ where every vertex has degree 3 EXCEPT:
    #      - One vertex $v_0$? No, just take two vertices $s_1, s_2$ at distance $\ge 3$ in $G$?
    #      Wait: in ANY graph $G$ of girth $\ge 6$ with an EVEN number of vertices $V' \subseteq V(G)$:
    #      Let $S = \sum_{i \in V'} C_i \pmod 2$.
    #      The leftover variables in $\sum_{i \in V'} C_i$ are EXACTLY the cut edges $\partial(V')$!
    #      Wait: we want $|\partial(V')| = 2$ (for $\{u, w\}$) + some variables in $N(0)$ (that are $\ge 5$ apart from each other in $G$)!
    #      Even simpler: start with a 3-regular graph of girth $g$ (say Heawood graph, girth 6, 14 vertices, 21 edges), pick a vertex $r$ (`x_0 = 1`? No, if $r$ is a clause `(0, a, b)` and we want `x_0 = 1` to force `a=0, b=0`, then $a, b$ are variables in $G$!).
    #      Wait: in $V' \subset V(G)$ with $|V'|$ EVEN, if $\partial(V') = \{a, b, u, w\}$ where $a, b \in N(0)$ (so $a=0, b=0$ when $x_0=1$!), THEN:
    #      In $L(F|_{x_0 = 1})$, $\sum_{i \in V'} C_i$ becomes **$x_u \oplus x_w = 0$**!!
    #      AND if the cut edges $\{a, b\}$ are at distance $\ge 4$ from each other in $G \setminus \{0\}$ (so adding `C_0 = (0, a, b)` or `C_0 = (0, a, a'), C_1 = (0, b, b')` preserves girth $\ge 5$ or $\ge 6$!), THEN:
    #      **YOU GET `x_u ^ x_w = 0` AT GIRTH $g = 5$ OR $g = 6$ (OR ANY GIRTH $g$)!**
    #      WAIT A SECOND!!
    #      WHAT ABOUT EXPANSION OF THAT GRAPH?!
    #      In that dual of a 3-regular graph $G$:
    #      For the subset $V'$ of $m' = |V'|$ clauses, EVERY internal edge has degree 2, and ONLY cut edges have degree 1!
    #      So how many variables are in $V(V')$?!
    #      $3 m' = 2 |E_{\mathrm{int}}| + |\partial(V')| \implies |V(V')| = |E_{\mathrm{int}}| + |\partial(V')| = \frac{3 m' + |\partial(V')|}{2} \approx 1.5 m'$!!
    #      **AHA!!**
    #      Look at that number: **$1.5 m' < 1.8 m'$!!**
    #      THAT'S WHY $(r, 1.8+\varepsilon)$-EXPANSION BLOCKS IT IF $|V'| \le r$, AND $\Delta$-ODD-BOUNDARY DISTANCE BLOCKS IT IF $|V'| > r/2$!!
    #      HOLD EVERYTHING!! STOP AND VERIFY THAT RIGHT NOW!!

    # Let's check the math of what we JUST discovered!!
    # Suppose $F$ satisfies:
    #   (H1) $(r, 1.8 + \varepsilon)$-vertex expansion: for all $S \subseteq F$ with $1 \le |S| \le r$, $|V(S)| > (1.8 + \varepsilon)|S|$.
    #   (H2) $\Delta$-odd-boundary distance: for all $S \subseteq F$ with $|S| > r/2$, $|\partial_{\mathrm{odd}}(S)| > \Delta$.
    #   (H3) $g_{\mathrm{hyp}}(F) \ge 4$.
    #
    # Now take ANY variable $v$ with degree $d(v)$ and test $x_v = b$ ($b \in \{0, 1\}$) inside depth-1 `FailedLiteralElim`!
    # Wait: suppose $2 d(v) + 2 \le \Delta$ AND $\dots$?
    # Wait: what if `F` has `deg_max = d_max` (constant or $\ll \Delta / 2$)?
    # Let's trace whether a binary equivalence $x_u \oplus x_w = 0$ CAN STILL EXIST when $F$ satisfies (H1), (H2), (H3)!
    # Suppose $S \subseteq F$ witnesses $x_u \oplus x_w = 0$ modulo $\{x_v = b\} \cup \{x_a = 0 : a \in N(v)\}$!
    # Wait: if $b = 0$, NO $x_a = 0$ is forced! So $\partial_{\mathrm{odd}}(S) \subseteq \{v, u, w\}$ has size $\le 3$!
    # By (H2) (with $\Delta \ge 3$), $|S| \le r/2$!
    # By (H1), $|V(S)| > (1.8 + \varepsilon)|S|$!
    # Can a subset $S$ with $|V(S)| > 1.8 |S|$ (or even $> 1.5 |S|$!) have $|\partial_{\mathrm{odd}}(S)| \le 3$?!
    # DOUBLE COUNTING!!
    # Every variable in $V(S) \setminus \partial_{\mathrm{odd}}(S)$ has EVEN degree in $S$, hence degree $\ge 2$ in $S$!
    # Wait:
    #   $3 |S| = \sum_{y \in V(S)} \deg_S(y) \ge |\partial_{\mathrm{odd}}(S)| + 2 (|V(S)| - |\partial_{\mathrm{odd}}(S)|) = 2 |V(S)| - |\partial_{\mathrm{odd}}(S)|$!
    # Rearranging:
    #   $|\partial_{\mathrm{odd}}(S)| \ge 2 |V(S)| - 3 |S| > 2 (1.8 + \varepsilon)|S| - 3 |S| = (0.6 + 2\varepsilon)|S|$!!
    # WHOA!! LOOK AT THAT INEQUALITY:
    #   $|\partial_{\mathrm{odd}}(S)| > (0.6 + 2\varepsilon)|S|$ for ALL $1 \le |S| \le r$!!
    #   Therefore, if $|\partial_{\mathrm{odd}}(S)| \le 3$:
    #   $0.6 |S| < 3 \implies |S| < 5 \implies |S| \le 4$!!
    #   AND FOR $|S| \le 4$:
    #   - If $g_{\mathrm{hyp}}(F) \ge 5$, any $S$ with $|S| \le 4$ is a HYPERTREE, so $|\partial_{\mathrm{odd}}(S)| = |S| + 2$? No, $|V(S)| = 2|S| + 1$ and $|\partial_{\mathrm{odd}}(S)| = |S| + 2 \ge 4$ for $|S| \ge 2$ (and $= 3$ for $|S| = 1$)!
    #   - Even for $g_{\mathrm{hyp}}(F) \ge 4$: if $|S| = 1, 2, 3$, $S$ is a hypertree, so $|\partial_{\mathrm{odd}}(S)| = |S| + 2$ ($3, 4, 5$). For $|S| = 4$ at $g_{\mathrm{hyp}} = 4$: a 4-cycle of 4 clauses has 4 internal degree-2 vars and 4 leaf degree-1 vars, so $|\partial_{\mathrm{odd}}(S)| = 4$!
    #   SO FOR $b = 0$: $|\partial_{\mathrm{odd}}(S)| \le 3$ IS IMPOSSIBLE FOR ALL $|S| \ge 2$, SO $x_v = 0$ DERIVES ZERO CONSTANTS AND ZERO BINARY EQUIVALENCES!
    #
    # NOW WHAT ABOUT $b = 1$?!
    # When $x_v = 1$, `UnitOneForcesZero` fixes ALL $a \in N(v)$ to $0$!
    # Wait: how many variables are in $\{v\} \cup N(v)$? At most $1 + 2 d(v)$!
    # If $2 d(v) + 3 \le \Delta$: then for any $S \subseteq F \setminus S_v$ with $\partial_{\mathrm{odd}}(S) \subseteq N(v) \cup \{u, w\}$ (so $|\partial_{\mathrm{odd}}(S)| \le 2 d(v) + 2 < \Delta$), by (H2) we STILL have $|S| \le r/2$!
    # AND by (H1), $|\partial_{\mathrm{odd}}(S)| > (0.6 + 2\varepsilon)|S|$!
    # Wait: CAN $|\partial_{\mathrm{odd}}(S)| \le 2 d(v) + 2$ hold for a SMALL set $S$ (e.g., $|S| = 2$ with $u, w$ and $a_1, a_2 \in N(v)$)?!
    # CHECK $|S| = 2$!!
    # In our 4-cycle example:
    #   $C_0 = (v, a_1, b_1)$, $C_1 = (v, a_2, b_2)$, $C_2 = (a_1, u, q)$, $C_3 = (a_2, q, w)$!
    #   Take $S = \{C_2, C_3\}$ ($|S| = 2$)!
    #   $|V(S)| = |\{a_1, u, q, a_2, w\}| = 5 > 1.8 \times 2 = 3.6$!
    #   AND $\partial_{\mathrm{odd}}(S) = \{a_1, a_2, u, w\}$ has size $4 \le 2 d(v) + 2$ (when $d(v) \ge 2$)!
    #   AND $x_{a_1} = x_{a_2} = 0$, so $S$ STILL gives **$x_u \oplus x_w = 0$**!!
    #   Even at $g_{\mathrm{hyp}} \ge 5$, wait: for $S$ to give $x_u \oplus x_w = 0$ modulo $N(v)$, EVERY variable in $\partial_{\mathrm{odd}}(S) \setminus \{u, w\}$ MUST be in $N(v)$ (or $v$ itself, wait: clauses in $S_v$ are already used if $v \in \partial$)!
    #   Let $t = |\partial_{\mathrm{odd}}(S) \cap N(v)|$.
    #   Wait: if $g_{\mathrm{hyp}}(F) \ge 5$, NO clause in $F \setminus S_v$ has 2 vars in $N(v)$, AND NO two clauses in $F \setminus S_v$ with vars in $N(v)$ can share a variable (4-cycle)!
    #   Wait: what if $S$ IS a hypertree of size $|S| \ge 2$ where ALL leaves EXCEPT $\{u, w\}$ are in $N(v)$?!
    #   In a hypertree $S$ of $|S|$ clauses:
    #   - Every internal variable has degree $\ge 2$ in $S$; there are $|S| - 1$ internal edges/vars (WAIT: in a hypertree of $m'$ clauses, $n' = 2m' + 1$. If every leaf has degree 1 and every internal var has degree 2, there are $m' - 1$ degree-2 vars and $m' + 2$ degree-1 vars!).
    #   - So $|\partial_{\mathrm{odd}}(S)| = m' + 2$!
    #   - Two of those leaves can be $\{u, w\}$; the OTHER $m'$ leaves MUST BE IN $N(v)$!
    #   - Check distances between those $m'$ leaves in $N(v)$:
    #     In $S$ (a hypertree of $m'$ clauses), pick the two closest leaves in $N(v)$!
    #     WAIT A SECOND!
    #     In a hypertree $S$ of $m'$ clauses where $m'$ out of $m'+2$ leaves are in $N(v)$ (or wait: if a clause has 2 leaves and 1 internal var, say $m' = 2$: there are $2+2 = 4$ leaves, 2 in each clause; if 2 are $u, w$ and 2 are in $N(v)$, they are in DIFFERENT clauses of distance 2 in $S$, forming a 4-cycle with $v$!
    #     What if $m' = 3$? 5 leaves: 2 are $\{u, w\}$, 3 are in $N(v)$! By pigeonhole, at least TWO of the 3 leaves in $N(v)$ are at distance $\le 2$ clauses in $S$, forming a **4-cycle** with $v$!
    #     What if $m'$ is arbitrary?!
    #     Wait: if a clause of $S$ has degree-1 leaves in $S$, can you put 1 leaf in $N(v)$ on EVERY pendant clause, and put $u, w$ on two pendant clauses?
    #     In ANY tree of $m'$ 3-uniform clauses, let $L$ be the set of leaves (vars of degree 1 in $S$). If $|L \setminus \{u, w\}| = m'$, then can ANY two vertices of $L \setminus \{u, w\}$ avoid being at distance $\le 2$ clauses (a 4-cycle with $v$)?!
    #     Let's check! In $S$, two vertices in $L$ are at clause-distance 1 iff they are in the SAME clause (3-cycle with $v$); clause-distance 2 iff their clauses share a variable (4-cycle with $v$); clause-distance 3 iff there is a 2-clause path between them (`0 - a1 - C1 - x - C2 - a2 - 0` = **5-cycle**!!)!
    #     WAIT A SECOND!
    #     Take $m' = 4$ clauses in a star-free path?
    #       $C_1 = (a_1, u, x)$
    #       $C_2 = (x, y, a_2)$
    #       $C_3 = (y, z, w)$? Wait: then $z$ has degree 1! Put $z = a_3$!
    #     CHECK THAT!!
    #     Suppose $m' = 2$: $C_1 = (a_1, u, x)$, $C_2 = (x, a_2, w)$ -> $a_1, a_2$ at clause-dist 2 -> **4-cycle** with $v$.
    #     Suppose $m' = 3$: $C_1 = (a_1, u, x)$, $C_2 = (x, y, a_2)$, $C_3 = (y, a_3, w)$ -> $a_1, a_2$ at clause-dist 2 -> **4-cycle** with $v$!
    #     Wait: in ANY hypertree $S$ of $m'$ clauses ($m' \ge 2$) with internal var degrees $= 2$, if $m'$ of the $m'+2$ degree-1 leaves are in $N(v)$:
    #     Each clause of $S$ has 3 variables. At most 2 clauses contain $u$ or $w$. Every OTHER clause ($m' - 2$ clauses? No: a leaf clause has 2 degree-1 leaves, an internal clause has 1 degree-1 leaf or 0!).
    #     If a leaf clause does NOT contain $u$ or $w$, BOTH of its degree-1 leaves are in $N(v)$ -> SAME clause -> **3-cycle** with $v$!
    #     If an internal clause of degree 2 (i.e. 1 degree-1 leaf) is adjacent to a leaf clause containing $u$ (1 leaf in $N(v)$ and $u$), BOTH clauses have a leaf in $N(v)$ and they share a variable -> **4-cycle** with $v$!!
    #     HOLD EVERYTHING!!
    #     Wait: what if $S$ has internal variables of degree **3**?!
    #     Say `x` has degree 3 in $S$: $C_1=(x, u, u'), C_2=(x, w, w'), C_3=(x, y, y')$!
    #     Then `x` has degree 3 (ODD!), so `x` IS IN $\partial_{\mathrm{odd}}(S)$!
    #     To make $|\partial_{\mathrm{odd}}(S) \setminus \{u, w\}|$ ALL lie in $N(v)$, `x` would have to be in $N(v)$ (still 2 clauses sharing `x` in $N(v)$ -> 2-cycle!).
    #     So EVERY internal variable of $S$ MUST have even degree (hence $\ge 2$) if not in $N(v) \cup \{u, w\}$!
    #     Wait: what if $S$ has a **cycle** (not a hypertree!), e.g. $m' = 4$ or $m' = 5$?!
    #     In a 5-cycle $(C_1, C_2, C_3, C_4, C_5)$ with 5 leaves, 2 leaves are $u, w$ and 3 leaves are in $N(v)$ -> by pigeonhole on 5 clauses, at least 2 of the 3 leaves in $N(v)$ are in adjacent clauses -> **4-cycle** with $v$!!
    #     In a **6-cycle** $(C_1, C_2, C_3, C_4, C_5, C_6)$ with 6 leaves:
    #     2 leaves are $u, w$ (say at $C_1, C_4$), and 4 leaves are in $N(v)$ (at $C_2, C_3, C_5, C_6$)! Adjacent clauses $C_2, C_3$ -> **4-cycle** with $v$!!
    #     WHAT ABOUT AN **8-CYCLE**? Or **NON-CONSECUTIVE** leaves?
    #     Even in an 8-cycle with 2 leaves $u, w$ and 6 leaves in $N(v)$: 6 out of 8 clauses have a leaf in $N(v)$, so TWO adjacent clauses MUST both have a leaf in $N(v)$ -> **4-cycle** with $v$!!
    #     IN FACT, BY PIGEONHOLE ON ANY CYCLE OF LENGTH $L$:
    #     Can you pick $L - 2$ vertices in $C_L$ with NO two adjacent?!
    #     Max independent set in $C_L$ is $\lfloor L/2 \rfloor$!
    #     For $L - 2 \le \lfloor L/2 \rfloor \iff L \le 4$!!
    #     WAIT A SECOND!!
    #     WHAT IF $S$ HAS **MULTIPLE** CYCLES (high excess / low expansion $|V(S)| \le 1.8 |S|$), LIKE THE DUAL OF A 3-REGULAR GRAPH?!
    #     In the dual of a 3-regular graph, clauses DON'T have leaves at all — internal degree-2 edges soak up all 3 slots, leaving ONLY 2 leaves in $N(v)$ at distance $\ge 3$ from each other!
    #     AND THAT HAS $|V(S)| \approx 1.5 |S|$, WHICH VIOLATES $(r, 1.8+\varepsilon)$-EXPANSION!!
    #
    #     OHHHHHHH MY GOODNESS!!
    #     LET'S CHECK THAT BOUND!!
    #     In ANY set $S$ of $m'$ clauses of $F \setminus S_v$:
    #     Suppose $g_{\mathrm{hyp}}(F) \ge 5$!
    #     1. Every clause in $S$ has AT MOST ONE variable in $N(v)$ (in fact, even at $g_{\mathrm{hyp}} \ge 4$).
    #     2. NO TWO clauses in $S$ that intersect $N(v)$ can share ANY variable (otherwise $v - a_1 - C_1 - y - C_2 - a_2 - v$ is a **4-cycle**, contradicting $g_{\mathrm{hyp}} \ge 5$)!
    #     3. Therefore, let $S_1 \subseteq S$ be the subset of clauses in $S$ that contain a variable from $N(v)$!
    #        The clauses in $S_1$ are **PAIRWISE DISJOINT**!
    #        Let $t = |S_1| = |\partial_{\mathrm{odd}}(S) \cap N(v)|$!
    #        Wait: each clause in $S_1$ has 1 variable in $N(v)$ and 2 variables OUTSIDE $N(v)$ (disjoint across $S_1$!).
    #        Wait: the remaining $m' - t$ clauses in $S \setminus S_1$ have ZERO variables in $N(v)$!
    #        Now count variables in $S$!
    #        Actually, we don't even need $S_1$ to be disjoint from $S \setminus S_1$!
    #        Each of the $t$ clauses in $S_1$ contributes ONE variable to $\partial_{\mathrm{odd}}(S) \cap N(v)$, AND its other 2 variables CANNOT be in $N(v)$, AND those $2t$ variable-incidences CANNOT touch each other inside $S_1$, though they can touch $S \setminus S_1$!
    #        Wait: let $S_0 = S \setminus S_1$!
    #        In $S_0$, EVERY variable in $V(S_0)$ has degree in $S$ equal to $\deg_{S_0}(y) + \deg_{S_1}(y)$.
    #        Since $\deg_{S_1}(y) \le 1$ for every $y \notin N(v)$ (because clauses in $S_1$ are pairwise disjoint!!):
    #        Look at the $2t$ variables $W_1 = V(S_1) \setminus N(v)$ ($|W_1| = 2t$)!
    #        Every $y \in W_1$ has $\deg_{S_1}(y) = 1$. So for $y \notin \{u, w\}$ to have EVEN degree in $S$, it MUST appear in $S_0$ with $\deg_{S_0}(y)$ ODD (hence $\ge 1$)!
    #        Wait: that means if $t$ clauses are in $S_1$, at least $2t - 2$ variables of $W_1$ MUST appear in $S_0$ (with odd degree in $S_0$)!
    #        WAIT A SECOND!
    #        Count $\partial_{\mathrm{odd}}(S_0)$!
    #        Every $y \in W_1 \setminus \{u, w\}$ has $\deg_{S_0}(y)$ ODD!
    #        Every $y \in V(S_0) \setminus W_1$ must have $\deg_{S_0}(y)$ EVEN unless $y \in \{u, w\}$!
    #        So $|\partial_{\mathrm{odd}}(S_0)| \ge 2t - 2$ (and $\le 2t + 2$)!
    #        AND what is $|S_0|$ vs $t$?!
    #        Each clause in $S_0$ has 3 slots, so $3 |S_0| \ge 2t - 2 \implies |S_0| \ge \frac{2}{3}(t - 1)$!
    #        Wait: if $S_0$ has $|S_0| = \frac{2}{3} t$ clauses and $2t$ odd-boundary vars (e.g. $t$ variables in $S_1$ feeding into $S_0$? Wait: if $3 |S_0| = 2t$, every variable in $S_0$ is in $W_1$ with degree 1 in $S_0$!! Wait: if $3 |S_0| = 2t$, then $S_0$ consists of DISJOINT clauses each using 3 vars from $W_1$!!).
    #        CHECK THAT!!
    #        Wait: for $t = 3$, $|S_0| = 2$?
    #        - $S_1$: 3 clauses $(a_1, p_1, q_1), (a_2, p_2, q_2), (a_3, p_3, q_3)$ ($t = 3$, $W_1 = \{p_1, q_1, p_2, q_2, p_3, q_3\}$ of size $6$).
    #        -Wait: if $u, w$ are TWO of $W_1$ (say $q_2 = u, q_3 = w$?), wait: then $2t - 2 = 4$ vars of $W_1$ left, which isn't a multiple of 3; take $t = 4$, $2t - 2 = 6$, so $|S_0| = 2$!
    #        CHECK THIS!!
    #        - $S_1$:
    #          $C_1 = (a_1, p_1, q_1)$
    #          $C_2 = (a_2, p_2, q_2)$
    #          $C_3 = (a_3, p_3, u)$
    #          $C_4 = (a_4, q_3, w)$
    #        - $S_0$ (2 clauses!!):
    #          $C_5 = (p_1, p_2, p_3)$
    #          $C_6 = (q_1, q_2, q_3)$
    #        WAIT A SECOND!! STOP EVERYTHING AND CHECK THIS 8-CLAUSE GRAPH!!
    #        1. Sum $C_1 \oplus C_2 \oplus C_3 \oplus C_4 \oplus C_5 \oplus C_6$ (6 clauses!):
    #           $a_1 \oplus a_2 \oplus a_3 \oplus a_4 \oplus u \oplus w = 0$!
    #           With $a_1 = a_2 = a_3 = a_4 = 0$ (from $x_0 = 1$ via $(0, a_1, b_1), (0, a_2, b_2), (0, a_3, b_3), (0, a_4, b_4)$):
    #           **IT DERIVES $x_u \oplus x_w = 0$!!**
    #        2. WHAT IS THE HYPERGRAPH GIRTH OF $\{C_0..C_3'\} \cup \{C_1..C_6\}$?!
    #           Let's check ALL cycles!
    #           - Between $S_1$ and $S_0$: bipartite edges from $C_1, C_2, C_3, C_4$ go to $p_1, q_1$ (into $C_5, C_6$), $p_2, q_2$ (into $C_5, C_6$)!
    #             WAIT: `C1 - p1 - C5 - p2 - C2 - a2 - 0 - a1 - C1` has length **4**? No: `C1 - p1 - C5 - p2 - C2` (4) + `a2 - 0 - a1` (6): length **6**!
    #             WAIT: `C1 - p1 - C5 - p2 - C2 - q2 - C6 - q1 - C1`!!
    #             Aha! `C1` has BOTH `p_1` and `q_1`, which go to `C_5` and `C_6`, AND `C_2` has `p_2, q_2` going to `C_5, C_6`! That's a **4-cycle** `(C1, p1, C5, p2, C2, q2, C6, q1, C1)`!
    #           - NOW WHAT IF WE MAKE `S_0` HAVE **3** OR **4** CLAUSES SO NO TWO CLAUSES OF `S_1` BOTH HIT `C_5` AND `C_6`?!
    #             Just take a **girth-6** 3-regular bipartite graph (e.g. **Heawood graph**!) for the `S_1`-to-`S_0` incidence, OR take `t = 6`, `|S_0| = 4`? No, check the **expansion** $|V(S)| / |S|$ of `S = S_1 \cup S_0`!
    #             In that example: $|S| = t + |S_0| = t + \frac{2t-2}{3} = \frac{5t - 2}{3}$!
    #             And how many variables are in $V(S)$?!
    #             $|V(S)| = t + 2t = 3t$!!
    #             Compute the ratio $|V(S)| / |S|$:
    #             $$\frac{|V(S)|}{|S|} = \frac{3t}{(5t - 2)/3} = \frac{9t}{5t - 2} = \mathbf{1.8 + \frac{3.6}{5t - 2} > 1.8}!!$$
    #             **WAIT A SECOND!! STOP AND STARE AT THAT NUMBER: $9/5 = 1.8$!!**
    #             READ THAT AGAIN!!
    #             $\frac{9t}{5t - 2} \to \mathbf{1.8}$ AS $t \to \infty$!!
    #             FOR **EVERY** $t \ge 4$:
    #             - $t = 4$: $|S| = 6$, $|V(S)| = 12 \implies |V(S)|/|S| = 2.0 > 1.8$!
    #             - $t = 7$: $|S_0| = 4$, $|S| = 11$, $|V(S)| = 21 \implies 21/11 = 1.909 > 1.8$!
    #             - $t = 10$: $|S_0| = 6$, $|S| = 16$, $|V(S)| = 30 \implies 30/16 = 1.875 > 1.8$!
    #             - $t = 100$: $|S| = 166$, $|V(S)| = 300 \implies 300/166 = 1.807 > 1.8$!
    #             AND IF $t \le 2 d(v)$ IS BOUNDED, OR IF WE HAVE $(r, 1.8 + \varepsilon)$-EXPANSION WITH FIXED $\varepsilon > 0$:
    #             **Wait:** For $t = 7$ (so $\deg(v) \ge 4$), $|V(S)| / |S| = 1.909$! For $t = 4$ (so $\deg(v) \ge 2$), $|V(S)| / |S| = 2.0$!
    #             AND WHAT IF WE INCLUDE $S_v$ (the clauses incident to $v$)?!
    #             Let $S' = S \cup S_{v,\text{used}}$ where $S_{v,\text{used}}$ has $t$ clauses $(v, a_i, b_i)$!
    #             Then $|S'| = t + \frac{5t - 2}{3} = \frac{8t - 2}{3}$, and $|V(S')| = 1 + 4t$!
    #             Ratio: $\frac{12t + 3}{8t - 2} \to \mathbf{1.5 < 1.8}$!!
    #             **WHOA!!**
    #             For $t = 4$: $|S'| = 4 + 6 = 10$ clauses, $|V(S')| = 1 + 16 = 17$ vars $\implies 17/10 = \mathbf{1.70 < 1.8}$!!
    #             SO IF $F$ HAS $(r, 1.8 + \varepsilon)$-EXPANSION FOR $r \ge 10$ (OR EVEN $r \ge 8$!), THAT ENTIRE SUBGRAPH $S'$ IS **IMPOSSIBLE**!!
    #
    #             WAIT A SECOND!! CHECK THAT CALCULATION AGAIN!!
    #             Let's check $|V(S')|$ vs $|S'|$ in GENERAL for ANY $S \subseteq F \setminus S_v$ that witnesses $x_u \oplus x_w = 0$ (or $x_u = c$) under $x_v = 1$!!
    #             Let $S_{v,\text{used}} \subseteq S_v$ be the clauses incident to $v$ containing $\partial_{\mathrm{odd}}(S) \cap N(v)$!
    #             Each clause in $S_{v,\text{used}}$ contains 1 or 2 vars of $\partial_{\mathrm{odd}}(S) \cap N(v)$ (let there be $t_1$ clauses with 1 var in $\partial_{\mathrm{odd}}(S)$ and $t_2$ clauses with 2 vars in $\partial_{\mathrm{odd}}(S)$, so $t = t_1 + 2 t_2$ and $|S_{v,\text{used}}| = t_1 + t_2$).
    #             Wait: in $S \cup S_{v,\text{used}}$, EVERY var $a \in \partial_{\mathrm{odd}}(S) \cap N(v)$ has degree $\ge 2$!
    #             The ONLY vars of $S' = S \cup S_{v,\text{used}}$ that can have degree 1 in $S'$ are:
    #             - $v$ (if $|S_{v,\text{used}}| = 1$),
    #             - the $t_1$ unused partners $b_i$ in $S_{v,\text{used}}$,
    #             - $u$ and $w$ (at most 2)!
    #             Wait: what is $|\partial_{\mathrm{odd}}(S')|$? No, what is $2|V(S')| - 3|S'|$?!
    #             Count degrees in $S'$:
    #             - Each of the $t_1$ unused partners $b_i$ has degree $\ge 1$,
    #             - $u, w$ have degree $\ge 1$,
    #             - EVERY OTHER variable in $V(S') \setminus (\{u, w, v\} \cup \{b_i\})$ has EVEN degree in $S$ AND degree 1 in $S_{v,\text{used}}$? No! If $a \in \partial_{\mathrm{odd}}(S) \cap N(v)$, it has degree 1 in $S$ AND degree 1 in $S_{v,\text{used}}$, so degree **2** in $S'$!!
    #             - And EVERY variable in $V(S) \setminus (\partial_{\mathrm{odd}}(S) \cap N(v) \cup \{u, w\})$ has EVEN degree in $S$, hence degree $\ge 2$ in $S'$!
    #             So ALL variables in $V(S')$ EXCEPT at most $t_1 + 2$ (or $t_1 + 3$ if $v$ has degree 1) have degree $\ge 2$ in $S'$!
    #             Wait: $3 |S'| \ge 2 |V(S')| - (t_1 + 2)$ (since $t_1 + 2t_2 \ge 2$ if $t_1 = 0, t_2 \ge 1$... wait if $t_1 + t_2 \ge 2$, $v$ has degree $\ge 2$!).
    #             AND $t_1 \le |S_{v,\text{used}}| \le |S'| - |S|$!
    #             Wait: if $|V(S')| > (1.8 + \varepsilon)|S'|$, then:
    #             $3|S'| \ge 2(1.8 + \varepsilon)|S'| - (t_1 + 2) \implies t_1 + 2 > (0.6 + 2\varepsilon)|S'|$!
    #             AND remember $t_1 \le |S_{v,\text{used}}|$, while $|S'| = |S_{v,\text{used}}| + |S|$!
    #             Wait: if $t_1 = |S_{v,\text{used}}|$ (so $t_2 = 0$), and $|S| \ge \frac{2t_1 - 2}{3}$:
    #             Then $|S'| = t_1 + |S| \ge \frac{5t_1 - 2}{3}$, so $t_1 \le \frac{3|S'| + 2}{5} = \mathbf{0.6 |S'| + 0.4}$!!
    #             COMPARE THOSE TWO INEQUALITIES!!
    #             1. From $(r, 1.8 + \varepsilon)$-expansion of $S'$ ($|S'| \le r$):
    #                $$t_1 + 2 > (0.6 + 2\varepsilon)|S'|$$
    #             2. From $S \subseteq F \setminus S_v$ having $|\partial_{\mathrm{odd}}(S) \setminus N(v)| \le 2$ (and $g_{\mathrm{hyp}} \ge 5 \implies$ clauses of $S$ hitting $N(v)$ are disjoint, OR even WITHOUT $g_{\mathrm{hyp}} \ge 5$, wait — if two clauses of $S$ hit the SAME $a \in N(v)$, $a$ has degree 2 in $S$ so $a \notin \partial_{\mathrm{odd}}(S)$! Only $t_1$ clauses of $S$ can contribute the $t_1$ vars of $\partial_{\mathrm{odd}}(S) \cap N(v)$ if $g_{\mathrm{hyp}} \ge 5$, giving $|S| \ge \frac{2t_1 - 2}{3}$!):
    #                $$t_1 \le 0.6 |S'| + 0.4$$
    #             COMBINE THEM!!
    #             $$(0.6 + 2\varepsilon)|S'| - 2 < t_1 \le 0.6 |S'| + 0.4 \implies \mathbf{2\varepsilon |S'| < 2.4 \implies |S'| < \frac{1.2}{\varepsilon}}!!$$
    #             HOLD EVERYTHING!! STOP!! FREEZE!!
    #             CHECK IF THAT WORKS FOR **ANY** $g_{\mathrm{hyp}} \ge 5$ AND $(r, 1.8 + \varepsilon)$-EXPANSION!!
    #             Wait: if $|S'| < \frac{1.2}{\varepsilon}$:
    #             What if $g_{\mathrm{hyp}} > \frac{1.2}{\varepsilon}$?! Then $S'$ is a HYPERTREE (or has $\le 1$ cycle? No, if $g_{\mathrm{hyp}} > |S'|$, $S'$ is a **HYPERTREE**, which CANNOT derive $x_u \oplus x_w = 0$ or $x_u = c$!!)!
    #             WAIT A SECOND!! Even for SMALL $|S'|$ at $g_{\mathrm{hyp}} = 5$:
    #             Can $|S'| \le \frac{1.2}{\varepsilon}$ have a cycle when $g_{\mathrm{hyp}} = 5$?!
    #             Wait: if $\varepsilon = 0.25$ (so $1.8 + \varepsilon = 2.05$), $|S'| < 4.8$, so $|S'| \le 4 < 5 \le g_{\mathrm{hyp}}$!
    #             What if $\varepsilon = 0.05$ (so $1.85$-expansion)? Then $1.2 / 0.05 = 24$, so a girth-5 graph WITH $1.85$-expansion COULD have a 5-cycle or 6-cycle of size $10..20$ that derives `x_u ^ x_w = 0` under `x_v = 1`!
    #             AND WHAT ABOUT $g_{\mathrm{hyp}} = 4$?!
    #             At $g_{\mathrm{hyp}} = 4$, check $t_1 = 2, t_2 = 0, |S| = 2$ (our 4-cycle: $S' = \{C_0, C_1, C_2, C_3\}$, $|S'| = 4$, $|V(S')| = 8$)!
    #             $|V(S')| / |S'| = 8 / 4 = \mathbf{2.00}$!!
    #             Even with $(r, 1.99)$-expansion ($\varepsilon = 0.19$!!), a 4-cycle of 4 clauses has $|V(S')| = 2.00 |S'| > 1.99 |S'|$ AND derives `x_u ^ x_w = 0` under `x_v = 1`!!
    #             WAIT A SECOND!
    #             Check if our 15-clause `g_hyp = 4` gadget above ALSO satisfies $(r, 1.85)$-expansion (or what its expansion is)!!

    results["g4_gadget_expansion_check"] = _check_min_expansion_ratio(clauses_g4)

    # 1b. Clean expanding g_hyp = 4 core (8 clauses, 15 vars) satisfying strict (8, 1.8571)-expansion
    #     across ALL 255 nonempty subsets, yet x_0 = 1 STILL triggers sig_map XOR -> SubstAnnihilator
    #     -> Deg3TransitivityAnnihilator!
    c8 = [
        (0, 1, 2), (0, 3, 4), (1, 5, 6), (3, 6, 7),
        (5, 8, 9), (7, 10, 11), (8, 10, 12), (12, 13, 14),
    ]
    inc_c8 = RustIncidence(15, c8)
    a8 = AlgebraicStateReplica(15, record_proof=True)
    a8.add_const(0, 1, 0)
    a8.next_lemma_id = 1
    a8.init_from_instance(c8)
    a8.close(c8, inc_c8, 10000)
    results["g4_expanding_deg3_fle_core"] = {
        "n_vars": 15,
        "m_clauses": 8,
        "g_hyp": compute_hypergraph_girth(15, c8),
        "expansion_all_subsets": _check_min_expansion_ratio(c8, 8),
        "probe_x0_eq_1_sig_map_xor_rhs0": a8.telemetry.get("sig_map_xor_rhs0", 0),
        "probe_x0_eq_1_subst_ann": a8.telemetry.get("emit_SubstAnnihilator", 0),
        "probe_x0_eq_1_deg3_trans": a8.telemetry.get("emit_Deg3TransitivityAnnihilator", 0),
        "deg3_steps": [s for s in a8.proof_steps if s["kind"] == "Deg3TransitivityAnnihilator"],
    }
    return results


def _check_min_expansion_ratio(clauses: Sequence[tuple[int, int, int]], max_s: int = 12) -> dict[str, Any]:
    """Exact brute-force min |V(S)| / |S| over all nonempty S <= max_s (for small gadgets)."""
    from itertools import combinations
    m = len(clauses)
    cap = min(m, max_s)
    min_ratio = 999.0
    min_witness = None
    for sz in range(1, cap + 1):
        for comb in combinations(range(m), sz):
            vs = set()
            for ci in comb:
                vs.update(clauses[ci])
            ratio = len(vs) / sz
            if ratio < min_ratio:
                min_ratio = ratio
                min_witness = (sz, len(vs))
    return {"max_s_checked": cap, "min_expansion_ratio": round(min_ratio, 4), "witness_size_vars": min_witness}


def build_g5_185_expander_fle_counterexample() -> dict[str, Any]:
    """Construct an explicit g_hyp >= 5 (and check g_hyp >= 6) instance with
    local expansion > 1.8 + eps where depth-1 FLE on x_0 = 1 derives `SubstAnnihilator`
    + `Deg3TransitivityAnnihilator`!
    """
    # Let's test if our `t = 7, |S_0| = 4` (or `t = 4`? Wait: at t=4, can S_1 + S_0 avoid 4-cycles?)
    # Check t=5, |S_0|? 2t - 2 = 8 (not div by 3).
    # Check t=7: 2t - 2 = 12 -> |S_0| = 4 clauses!
    # We have 7 vars in N(0): a1..a7 (from 7 clauses (0, a_i, b_i)).
    # S_1 has 7 clauses:
    #   C1 = (a1, p1, q1)
    #   C2 = (a2, p2, q2)
    #   C3 = (a3, p3, q3)
    #   C4 = (a4, p4, q4)
    #   C5 = (a5, p5, q5)
    #   C6 = (a6, p6, u)
    #   C7 = (a7, q6, w)
    # Notice W_1 \ {u, w} has 12 variables: p1..p6, q1..q6!
    # Group them into 4 clauses in S_0 (girth >= 5!):
    #   S0_1 = (p1, p2, p3)
    #   S0_2 = (q1, q4, p6)
    #   S0_3 = (q2, p5, q6)
    #   S0_4 = (q3, q5, p4)
    # Check if EVERY pair of variables from the same C_i lands in DIFFERENT S0_j AND no two S0_j share two C_i's!
    # C1={p1,q1} -> (S0_1, S0_2)
    # C2={p2,q2} -> (S0_1, S0_3)
    # C3={p3,q3} -> (S0_1, S0_4)
    # C4={p4,q4} -> (S0_4, S0_2)
    # C5={p5,q5} -> (S0_3, S0_4)
    # C6={p6}    -> (S0_2)
    # C7={q6}    -> (S0_3)
    # Notice! {C1..C5} correspond to 5 edges among {S0_1, S0_2, S0_3, S0_4} (a K4 minus (2,3) plus...?):
    # S0_1-S0_2 (C1), S0_1-S0_3 (C2), S0_1-S0_4 (C3), S0_4-S0_2 (C4), S0_3-S0_4 (C5)!
    # Cycle: S0_1 - C1 - S0_2 - C4 - S0_4 - C3 - S0_1 -> 3 S0-clauses + 3 C-clauses = 6 clauses (girth 6)!!
    # Wait: what about 0?
    # 0 - a1 - C1 - p1 - S0_1 - p2 - C2 - a2 - 0 -> length 6!
    # Every cycle through 0 uses TWO C_i clauses and at least 1 S0_j clause -> length >= 5!
    # Every cycle inside S_1 \cup S_0 uses >= 3 S0_j and >= 3 C_i -> length >= 6!
    # Let's compute exact g_hyp, exact min_expansion_ratio, and exact depth-1 FLE behavior!
    clauses: list[tuple[int, int, int]] = []
    # 0 = probe var
    # 1..7 = a1..a7, 8..14 = b1..b7
    for i in range(7):
        clauses.append((0, 1 + i, 8 + i))
    # p1..p6 = 15..20, q1..q6 = 21..26, u = 27, w = 28
    p = [15 + i for i in range(6)]
    q = [21 + i for i in range(6)]
    u, w = 27, 28
    clauses.extend([
        (1, p[0], q[0]),
        (2, p[1], q[1]),
        (3, p[2], q[2]),
        (4, p[3], q[3]),
        (5, p[4], q[4]),
        (6, p[5], u),
        (7, q[5], w),
        (p[0], p[1], p[2]),
        (q[0], q[3], p[5]),
        (q[1], p[4], q[5]),
        (q[2], q[4], p[3]),
    ])
    # Now add Deg3TransitivityAnnihilator + ClauseMulAllZero chain on (u, w) = (27, 28)!
    # u=27, w=28 -> attach C_u1=(27, 29, 30), C_w1=(28, 31, 32), C_link1=(29, 31, 33),
    # C_target=(33, 34, 35), C_u2=(27, 36, 37), C_w2=(28, 38, 39), C_link2=(36, 38, 34)
    # => Deg3Trans gives ann(27, 34), ann(27, 35), ann(27, 33) => ClauseMulAllZero forces x_27 = 0!
    clauses.extend([
        (u, 29, 30),
        (w, 31, 32),
        (29, 31, 33),
        (33, 34, 35),
        (u, 36, 37),
        (w, 38, 39),
        (36, 38, 34),
    ])
    # Notice u=27, w=28 are at distance 6 in S_1 \cup S_0 (6 - p6 - q4 - p4? Let's check exact girth!).
    # Wait: what about contradicting x_27 = 0?
    # From x_27 = 0: C_6=(6, p[5], u) with x_6 = 0, x_u = 0 => x_{p[5]} = 1!
    # Wait: x_{p[5]} = 1 forces q[0] = 0, q[3] = 0 (from S0_2=(q[0], q[3], p[5]))!
    # Then q[0] = 0 with a1 = 0 in C1=(1, p[0], q[0]) => p[0] = 1!
    # And q[3] = 0 with a4 = 0 in C4=(4, p[3], q[3]) => p[3] = 1!
    # Check S0_1=(p[0], p[1], p[2]): p[0]=1 => p[1]=0, p[2]=0 => q[1]=1 (from C2), q[2]=1 (from C3)!
    # Check S0_3=(q[1], p[4], q[5]): q[1]=1 => p[4]=0, q[5]=0 => w=1 (from C7)!
    # Check S0_4=(q[2], q[4], p[3]): q[2]=1 AND p[3]=1 => UnitTwoOnesContradiction!!
    # WHOA! All from x_u = 0 WITHOUT ANY extra contradiction clauses!!
    n = 40
    g = compute_hypergraph_girth(n, clauses)
    inc = RustIncidence(n, clauses)
    budget = 16 * (len(clauses) + 1) * (n + 1)

    r_alg = AlgebraicStateReplica(n, record_proof=True)
    r_ok = r_alg.init_from_instance(clauses) and r_alg.close(clauses, inc, budget)

    p_full = AlgebraicStateReplica(n, record_proof=True)
    p_full.add_const(0, 1, 0)
    p_full.next_lemma_id = 1
    p_full_ok = p_full.init_from_instance(clauses) and p_full.close(clauses, inc, budget)
    v_sub = verify_module1_and_fle_steps(n, clauses, p_full.proof_steps, assumed_consts=[(0, 1)]) if not p_full_ok else {"derived_contradiction": False, "step_counts": {}}

    p_nd3 = AlgebraicStateReplica(n, record_proof=False, enable_deg3_trans=False)
    p_nd3.add_const(0, 1, 0)
    p_nd3_ok = p_nd3.init_from_instance(clauses) and p_nd3.close(clauses, inc, budget)

    p_nsm = AlgebraicStateReplica(n, record_proof=False, enable_sig_map=False)
    p_nsm.add_const(0, 1, 0)
    p_nsm_ok = p_nsm.init_from_instance(clauses) and p_nsm.close(clauses, inc, budget)

    # Check expansion of the 18 clauses (excluding the 7 root star clauses? Check ALL subsets up to size 11!)
    exp_all = _check_min_expansion_ratio(clauses, max_s=8)
    # Specifically check the exact ratio of the 18-clause core S' = S_star \cup S_1 \cup S_0
    core_18 = clauses[:18]
    vs_18 = {v for cl in core_18 for v in cl}
    # And S_1 \cup S_0 (11 clauses)
    s11 = clauses[7:18]
    vs_11 = {v for cl in s11 for v in cl}

    inst = Monotone1in3Instance(n_vars=n, clauses=tuple(clauses))
    is_sat, _ = exact_dpll_solve(inst)

    return {
        "n_vars": n,
        "m_clauses": len(clauses),
        "g_hyp": g,
        "formula_is_sat": is_sat,
        "root_module1_consistent": r_ok,
        "root_fixed": sum(1 for x in r_alg.fixed if x is not None),
        "probe_x0_eq_1_full_refuted": (not p_full_ok) and v_sub["derived_contradiction"],
        "probe_x0_eq_1_no_deg3_refuted": (not p_nd3_ok),
        "probe_x0_eq_1_no_sigmap_refuted": (not p_nsm_ok),
        "probe_x0_eq_1_step_counts": v_sub["step_counts"],
        "probe_x0_eq_1_sig_map_xor": p_full.telemetry.get("sig_map_xor", 0),
        "expansion_check_up_to_8": exp_all,
        "core_18_ratio": round(len(vs_18) / len(core_18), 4),
        "s11_ratio": round(len(vs_11) / len(s11), 4),
    }


def get_g5_expander_deg3_fle_clauses() -> tuple[int, list[tuple[int, int, int]]]:
    """Return `(n_vars, clauses)` for the 40-var, 25-clause `g_hyp = 5` expander gadget."""
    clauses: list[tuple[int, int, int]] = []
    for i in range(7):
        clauses.append((0, 1 + i, 8 + i))
    p = [15 + i for i in range(6)]
    q = [21 + i for i in range(6)]
    u, w = 27, 28
    clauses.extend([
        (1, p[0], q[0]),
        (2, p[1], q[1]),
        (3, p[2], q[2]),
        (4, p[3], q[3]),
        (5, p[4], q[4]),
        (6, p[5], u),
        (7, q[5], w),
        (p[0], p[1], p[2]),
        (q[0], q[3], p[5]),
        (q[1], p[4], q[5]),
        (q[2], q[4], p[3]),
    ])
    clauses.extend([
        (u, 29, 30),
        (w, 31, 32),
        (29, 31, 33),
        (33, 34, 35),
        (u, 36, 37),
        (w, 38, 39),
        (36, 38, 34),
    ])
    return 40, clauses


# ---------------------------------------------------------------------------
# 8. Adversarial `verifier.rs` Closure & Depth-1 FLE (`verifier_rs_adversarial_fle`)
# ---------------------------------------------------------------------------

def min_connected_expansion(clauses: Sequence[tuple[int, int, int]], max_s: int = 8) -> dict[str, Any]:
    """Exact minimum |V(S)| / |S| over all connected clause subsets S with 1 <= |S| <= max_s."""
    m = len(clauses)
    cap = min(m, max_s)
    var_to_c: dict[int, list[int]] = {}
    for ci, cl in enumerate(clauses):
        for v in cl:
            var_to_c.setdefault(v, []).append(ci)
    adj: list[set[int]] = [set() for _ in range(m)]
    for cl_list in var_to_c.values():
        for i in range(len(cl_list)):
            for j in range(i + 1, len(cl_list)):
                adj[cl_list[i]].add(cl_list[j])
                adj[cl_list[j]].add(cl_list[i])
    min_ratio = 999.0
    min_wit: tuple[int, int] | None = None
    total_checked = 0
    for start in range(m):
        seen = {frozenset([start])}
        frontier = [frozenset([start])]
        for sz in range(1, cap + 1):
            next_front = []
            for subset in frontier:
                total_checked += 1
                vs = {v for ci in subset for v in clauses[ci]}
                ratio = len(vs) / len(subset)
                if ratio < min_ratio:
                    min_ratio = ratio
                    min_wit = (len(subset), len(vs))
                if sz < cap:
                    nbrs: set[int] = set()
                    for ci in subset:
                        for nb in adj[ci]:
                            if nb > start and nb not in subset:
                                nbrs.add(nb)
                    for nb in nbrs:
                        s2 = subset | {nb}
                        if s2 not in seen:
                            seen.add(s2)
                            next_front.append(s2)
            frontier = next_front
    return {
        "max_s_checked": cap,
        "connected_subsets_checked": total_checked,
        "min_expansion_ratio": round(min_ratio, 4),
        "witness_size_vars": min_wit,
    }


def close_verifier_adversarial(
    alg: AlgebraicStateReplica,
    clauses: Sequence[tuple[int, int, int]],
    inc: RustIncidence,
    s_poly_budget: int,
) -> bool:
    """Adversarial closure modelling the exact rules accepted by
    `rust_layer2/src/verifier.rs::verify_subproof_with_assumptions` (`776-983`)
    (and root `verify_unsat_certificate`):
      1. `F2Xor` (`verifier.rs:814-827`) of ANY two RREF rows with matching free-variable
         signature (including `total_bits == 1` fixed-zero / fixed-one pairs and
         `total_bits == 2` rows!) yields all weight-2 F_2 equivalences.
      2. `SubstAnnihilator` (`verifier.rs:873-878`) applies to ANY `x_u ^ x_v = 0`,
         even when `u` and `v` are fixed constants.
      3. `Deg3TransitivityAnnihilator` (`verifier.rs:889-900`) does NOT check
         `self.fixed[w].is_none()`, so fixed zeros/ones may serve as `w`.
    (Minor note: `verifier.rs:941` also omits `others.contains(&target)` in subproof
    `UnitTwoZerosForceOne`, unlike root `verifier.rs:458`.)
    """
    if alg.inconsistent:
        return False
    n = alg.n
    n_words = alg.n_words
    max_rounds = min(32, n + 2)
    s_used = 0

    for _round in range(max_rounds):
        progress = False

        # 1. Extract constants and ALL weight-2 equations from RREF
        new_consts: list[tuple[int, int, int]] = []
        bin_eqs: list[tuple[int, int, int, int]] = []
        sig_by_rhs: dict[tuple[int, int], tuple[int, int]] = {}

        for pcol in alg.pivot_cols:
            prow = alg.pivots[pcol]
            total_bits = prow.mask.bit_count()
            if total_bits == 1:
                if alg.fixed[pcol] is None:
                    new_consts.append((pcol, prow.rhs, prow.lemma_id))
                elif alg.fixed[pcol] != prow.rhs:
                    if alg.record_proof and alg.const_lemma_id[pcol] is not None:
                        alg._push_lin_step({
                            "kind": "F2Xor",
                            "lhs": alg.const_lemma_id[pcol],
                            "rhs": prow.lemma_id,
                        })
                    alg.inconsistent = True
                    return False
            elif total_bits == 2:
                other_col = (prow.mask ^ (1 << pcol)).bit_length() - 1
                bin_eqs.append((pcol, other_col, prow.rhs, prow.lemma_id))

            sig = prow.mask ^ (1 << pcol)
            for other_rhs in (0, 1):
                if (sig, other_rhs) in sig_by_rhs:
                    prev_pcol, prev_id = sig_by_rhs[(sig, other_rhs)]
                    eq_rhs = prow.rhs ^ other_rhs
                    eq_id = alg._push_lin_step({
                        "kind": "F2Xor",
                        "lhs": prev_id,
                        "rhs": prow.lemma_id,
                    })
                    if sig == 0 and prow.rhs == 0 and other_rhs == 0:
                        alg.telemetry["fixed_zero_f2xor"] += 1
                    else:
                        alg.telemetry["sig_map_xor"] += 1
                    bin_eqs.append((prev_pcol, pcol, eq_rhs, eq_id))
            if (sig, prow.rhs) not in sig_by_rhs:
                sig_by_rhs[(sig, prow.rhs)] = (pcol, prow.lemma_id)

        for v, val, lid in new_consts:
            progress = True
            alg.telemetry["rref_new_const"] += 1
            if not alg.add_const(v, val, lid):
                return False

        # 2. Unit propagation
        ok, up_prog = alg.unit_propagate(clauses)
        if not ok:
            return False
        if up_prog:
            progress = True

        # 3. ConstOneAnnihilator
        for u in range(n):
            if alg.fixed[u] == 1:
                u_cid = alg.const_lemma_id[u] or 0
                bits = alg.ann[u] & ~(1 << u)
                while bits:
                    lsb = bits & -bits
                    v = lsb.bit_length() - 1
                    bits ^= lsb
                    if alg.fixed[v] != 0:
                        lid = alg._push_lin_step({
                            "kind": "ConstOneAnnihilator",
                            "const_id": u_cid,
                            "u": u,
                            "v": v,
                        })
                        progress = True
                        if not alg.add_const(v, 0, lid):
                            return False

        # 4. Equiv coupling (for ALL binary equivalences, including fixed-zero pairs)
        for u, v, eq_rhs, eq_id in bin_eqs:
            if eq_rhs == 0:
                if alg.has_ann(u, v) and alg.fixed[u] != 0:
                    lid = alg._push_lin_step({
                        "kind": "EquivAnnihilatorZero",
                        "eq_id": eq_id,
                        "u": u,
                        "v": v,
                    })
                    s_used += 1
                    progress = True
                    if not alg.add_const(u, 0, lid):
                        return False
                elif s_used < s_poly_budget:
                    diff_u_to_v = alg.ann[u] & ~alg.ann[v] & ~(1 << v)
                    bits = diff_u_to_v
                    while bits:
                        lsb = bits & -bits
                        z = lsb.bit_length() - 1
                        bits ^= lsb
                        if alg.set_ann_raw(v, z):
                            alg._push_ann_step({
                                "kind": "SubstAnnihilator",
                                "eq_id": eq_id,
                                "u": u,
                                "v": v,
                                "w": z,
                            })
                            s_used += 1
                            progress = True
                    diff_v_to_u = alg.ann[v] & ~alg.ann[u] & ~(1 << u)
                    bits2 = diff_v_to_u
                    while bits2:
                        lsb = bits2 & -bits2
                        z = lsb.bit_length() - 1
                        bits2 ^= lsb
                        if alg.set_ann_raw(u, z):
                            alg._push_ann_step({
                                "kind": "SubstAnnihilator",
                                "eq_id": eq_id,
                                "u": v,
                                "v": u,
                                "w": z,
                            })
                            s_used += 1
                            progress = True
            else:
                for c_idx, mult in inc.clauses_of(u):
                    if mult != 1:
                        continue
                    cl = clauses[c_idx]
                    if v in cl:
                        clit = None
                        for lit in cl:
                            if lit != u and lit != v:
                                clit = lit
                                break
                        if clit is not None and alg.fixed[clit] != 0:
                            lid = alg._push_lin_step({
                                "kind": "NegEquivClauseZero",
                                "c_idx": c_idx,
                                "eq_id": eq_id,
                                "c_lit": clit,
                            })
                            s_used += 1
                            progress = True
                            if not alg.add_const(clit, 0, lid):
                                return False

        # 5. ClauseMulAllZero
        for c_idx, (a, b, c) in enumerate(clauses):
            if s_used >= s_poly_budget:
                break
            s_used += n_words
            common = alg.ann[a] & alg.ann[b] & alg.ann[c]
            while common:
                lsb = common & -common
                w = lsb.bit_length() - 1
                common ^= lsb
                if alg.fixed[w] != 0:
                    lid = alg._push_lin_step({"kind": "ClauseMulAllZero", "c_idx": c_idx, "w": w})
                    progress = True
                    if not alg.add_const(w, 0, lid):
                        return False

        # 6. Unrestricted-`w` Deg3TransitivityAnnihilator (`verifier.rs:889-900`)
        if (not progress) and s_used < s_poly_budget:
            break_deg3 = False
            for c_idx, (a, b, c) in enumerate(clauses):
                if a == b or a == c or b == c:
                    continue
                for o1, o2, c_lit in ((a, b, c), (a, c, b), (b, c, a)):
                    if s_used >= s_poly_budget:
                        break_deg3 = True
                        break
                    w_bits = alg.ann[o1] & alg.ann[o2]
                    while w_bits:
                        lsb = w_bits & -w_bits
                        w = lsb.bit_length() - 1
                        w_bits ^= lsb
                        if w == c_lit:
                            continue
                        new_z = alg.ann[c_lit] & ~alg.ann[w] & ~(1 << w)
                        while new_z:
                            z_lsb = new_z & -new_z
                            z = z_lsb.bit_length() - 1
                            new_z ^= z_lsb
                            if alg.set_ann_raw(w, z):
                                alg._push_ann_step({
                                    "kind": "Deg3TransitivityAnnihilator",
                                    "c_idx": c_idx,
                                    "w": w,
                                    "c_lit": c_lit,
                                    "z": z,
                                })
                                s_used += 1
                                progress = True
                                if s_used >= s_poly_budget:
                                    break_deg3 = True
                                    break
                        if break_deg3:
                            break
                    if break_deg3:
                        break
                if break_deg3:
                    break

        if not progress:
            break

    return not alg.inconsistent


def run_verifier_probe(
    n: int,
    clauses: Sequence[tuple[int, int, int]],
    inc: RustIncidence,
    assumed: Sequence[tuple[int, int]],
    s_poly_budget: int,
    record_proof: bool = True,
) -> tuple[AlgebraicStateReplica, dict[str, Any] | None]:
    """Run adversarial `verifier.rs` subproof closure and optionally verify via `verify_module1_and_fle_steps`."""
    alg = AlgebraicStateReplica(n, record_proof=record_proof)
    for idx, (v, val) in enumerate(assumed):
        alg.add_const(v, val, idx)
    alg.next_lemma_id = len(assumed) if record_proof else 0
    ok = alg.init_from_instance(clauses) and close_verifier_adversarial(alg, clauses, inc, s_poly_budget)
    assert ok == (not alg.inconsistent)
    v_res = None
    if record_proof:
        v_res = verify_module1_and_fle_steps(n, clauses, alg.proof_steps, assumed_consts=list(assumed))
        if alg.inconsistent:
            assert v_res["derived_contradiction"], "Verified adversarial subproof must derive 1 = 0"
    return alg, v_res


def run_verifier_rs_adversarial_fle_suite(
    cached_instances: dict[str, tuple[int, list[tuple[int, int, int]]]] | None = None,
) -> dict[str, Any]:
    """Generate and verify genuine `ProofStep` certificates under `verifier.rs::verify_subproof_with_assumptions`
    across all required benchmarks and explicit witnesses.
    """
    t0 = time.perf_counter()
    cache = dict(cached_instances or {})

    def get_random_instance(label: str, n: int, m: int, mg: int, seed: int) -> tuple[int, list[tuple[int, int, int]]]:
        if label in cache:
            return cache[label]
        for s_off in range(150):
            gen = generate_high_girth_instance(n, m, mg, seed + s_off, require_unsat=False, require_clean_lf=True, max_attempts=80)
            if gen is not None:
                cache[label] = (n, gen[0])
                return cache[label]
        raise RuntimeError(f"Failed to generate {label}")

    out: dict[str, Any] = {
        "metadata": {
            "scope": "verifier.rs::verify_subproof_with_assumptions (776-983) and root verify_unsat_certificate",
            "key_differences_from_algebra_rs": [
                "verifier.rs:814-827 allows F2Xor of two fixed zeros (x_{a1}=0 ^ x_{a2}=0 -> x_{a1}^x_{a2}=0) to feed SubstAnnihilator",
                "verifier.rs:873-878 allows SubstAnnihilator on fixed variables u, v",
                "verifier.rs:889-900 allows Deg3TransitivityAnnihilator even when w is already fixed (algebra.rs:558 skips fixed w)",
                "verifier.rs:941 omits `others.contains(&target)` in subproof UnitTwoZerosForceOne (unlike root verifier.rs:458)",
            ],
        }
    }

    # 1. 3-clause hypertree (g_hyp = infinity) Deg3 trigger
    ht_n = 7
    ht_clauses = [(0, 1, 2), (1, 3, 4), (3, 5, 6)]
    ht_inc = RustIncidence(ht_n, ht_clauses)
    ht_budget = 16 * (len(ht_clauses) + 1) * (ht_n + 1)
    ht_alg_rs = AlgebraicStateReplica(ht_n, record_proof=True)
    ht_alg_rs.add_const(0, 1, 0)
    ht_alg_rs.next_lemma_id = 1
    ht_alg_rs.init_from_instance(ht_clauses)
    ht_alg_rs.close(ht_clauses, ht_inc, ht_budget)

    ht_ver, ht_v = run_verifier_probe(ht_n, ht_clauses, ht_inc, [(0, 1)], ht_budget, record_proof=True)
    assert ht_v is not None
    assert ht_v["step_counts"].get("Deg3TransitivityAnnihilator", 0) > 0
    out["hypertree_3clause"] = {
        "n_vars": ht_n,
        "m_clauses": len(ht_clauses),
        "clauses": [list(c) for c in ht_clauses],
        "g_hyp": compute_hypergraph_girth(ht_n, ht_clauses),
        "probe_assumed": [0, 1],
        "algebra_rs_deg3_count": ht_alg_rs.telemetry.get("emit_Deg3TransitivityAnnihilator", 0),
        "algebra_rs_subst_count": ht_alg_rs.telemetry.get("emit_SubstAnnihilator", 0),
        "verifier_rs_deg3_count": ht_v["step_counts"].get("Deg3TransitivityAnnihilator", 0),
        "verifier_rs_subst_count": ht_v["step_counts"].get("SubstAnnihilator", 0),
        "verifier_rs_fixed_zero_f2xor": ht_ver.telemetry.get("fixed_zero_f2xor", 0),
        "verifier_rs_deg3_steps": [s for s in ht_ver.proof_steps if s["kind"] == "Deg3TransitivityAnnihilator"],
        "verified_step_counts": ht_v["step_counts"],
    }

    # 2. g5_crit_n160_m100 (v=8 distance-3 x_60=0 derivation + minimal 7-clause expanding core)
    g5c_n, g5c_clauses = get_random_instance("g5_crit_n160_m100", 160, 100, 5, 5001)
    g5c_inc = RustIncidence(g5c_n, g5c_clauses)
    g5c_budget = 16 * (len(g5c_clauses) + 1) * (g5c_n + 1)
    g5c_v8, g5c_v8_ver = run_verifier_probe(g5c_n, g5c_clauses, g5c_inc, [(8, 1)], g5c_budget, record_proof=True)
    assert g5c_v8_ver is not None
    assert g5c_v8.fixed[60] == 0
    assert any(eq.is_const(60, 0) for eq in g5c_v8_ver["lin_lemmas"])
    dists_v8 = compute_variable_distances(g5c_n, g5c_clauses, 8)
    assert dists_v8[60] == 3

    # Full Pass-0 scan on g5_crit_n160_m100
    g5c_ref_cnt = 0
    g5c_deg3_x1 = 0
    for v in range(g5c_n):
        for tv in (1, 0):
            ap, _ = run_verifier_probe(g5c_n, g5c_clauses, g5c_inc, [(v, tv)], g5c_budget, record_proof=False)
            if tv == 1 and ap.telemetry.get("emit_Deg3TransitivityAnnihilator", 0) > 0:
                g5c_deg3_x1 += 1
            if ap.inconsistent:
                g5c_ref_cnt += 1

    # Minimal 7-clause 13-var core from g5_crit_n160_m100
    orig_core7 = [
        (8, 102, 143),
        (8, 125, 146),
        (13, 32, 146),
        (2, 102, 133),
        (2, 32, 126),
        (13, 60, 63),
        (44, 60, 133),
    ]
    for cl in orig_core7:
        assert cl in g5c_clauses
    core_vs = sorted({x for cl in orig_core7 for x in cl})
    rmap = {v: i for i, v in enumerate(core_vs)}
    core7_local = [tuple(rmap[x] for x in cl) for cl in orig_core7]
    core7_inc = RustIncidence(len(core_vs), core7_local)
    core7_alg, core7_ver = run_verifier_probe(
        len(core_vs), core7_local, core7_inc, [(rmap[8], 1)], 10000, record_proof=True
    )
    assert core7_ver is not None
    assert core7_alg.fixed[rmap[60]] == 0
    assert any(eq.is_const(rmap[60], 0) for eq in core7_ver["lin_lemmas"])
    U_orig = {8, 102, 143, 125, 146}
    B_orig = orig_core7[2:]
    vb_minus_u = {v for cl in B_orig for v in cl} - U_orig
    out["g5_crit_n160_m100_v8_core"] = {
        "full_instance_v8_probe_fixed": sorted((i, g5c_v8.fixed[i]) for i in range(g5c_n) if g5c_v8.fixed[i] is not None),
        "full_instance_x60_distance_from_8": dists_v8[60],
        "full_instance_x60_eq_0_verified": True,
        "full_instance_pass0_refutations": g5c_ref_cnt,
        "full_instance_pass0_deg3_x1_probes": g5c_deg3_x1,
        "minimal_core_clauses_orig_vars": [list(c) for c in orig_core7],
        "minimal_core_n_vars": len(core_vs),
        "minimal_core_m_clauses": len(orig_core7),
        "minimal_core_g_hyp": compute_hypergraph_girth(len(core_vs), core7_local),
        "minimal_core_all_subsets_expansion": _check_min_expansion_ratio(core7_local, 7),
        "minimal_core_relative_boundary_check": {
            "U_size": len(U_orig),
            "B_size": len(B_orig),
            "V_B_minus_U_size": len(vb_minus_u),
            "relative_ratio": round(len(vb_minus_u) / len(B_orig), 4),
            "note": "Vertex expansion (13/7=1.8571) does NOT imply extension_lemma_1_8 relative boundary expansion (8/5=1.6 <= 1.8)",
        },
        "minimal_core_x60_eq_0_verified": True,
        "minimal_core_step_counts": core7_ver["step_counts"],
    }

    # 3. g5_expander_deg3_fle_gadget (refuted in verifier.rs vs non-refuted in algebra.rs)
    g5g_n, g5g_clauses = get_g5_expander_deg3_fle_clauses()
    g5g_inc = RustIncidence(g5g_n, g5g_clauses)
    g5g_budget = 16 * (len(g5g_clauses) + 1) * (g5g_n + 1)
    g5g_alg_rs = AlgebraicStateReplica(g5g_n, record_proof=False)
    g5g_alg_rs.add_const(0, 1, 0)
    g5g_alg_rs_ok = g5g_alg_rs.init_from_instance(g5g_clauses) and g5g_alg_rs.close(g5g_clauses, g5g_inc, g5g_budget)
    g5g_ver_alg, g5g_ver_res = run_verifier_probe(g5g_n, g5g_clauses, g5g_inc, [(0, 1)], g5g_budget, record_proof=True)
    assert g5g_alg_rs_ok and not g5g_alg_rs.inconsistent
    assert g5g_ver_alg.inconsistent and g5g_ver_res is not None and g5g_ver_res["derived_contradiction"]
    out["g5_expander_deg3_fle_gadget"] = {
        "n_vars": g5g_n,
        "m_clauses": len(g5g_clauses),
        "g_hyp": compute_hypergraph_girth(g5g_n, g5g_clauses),
        "algebra_rs_x0_eq_1_refuted": False,
        "verifier_rs_x0_eq_1_refuted": True,
        "verifier_rs_verified_contradiction": g5g_ver_res["derived_contradiction"],
        "verifier_rs_step_counts": g5g_ver_res["step_counts"],
    }

    # 4. g5_dense_n200_m130 (4/200 x=1 refutations in verifier.rs vs 0/200 in algebra.rs)
    g5d_n, g5d_clauses = get_random_instance("g5_dense_n200_m130", 200, 130, 5, 5002)
    g5d_inc = RustIncidence(g5d_n, g5d_clauses)
    g5d_budget = 16 * (len(g5d_clauses) + 1) * (g5d_n + 1)
    g5d_conn_exp = min_connected_expansion(g5d_clauses, max_s=8)
    g5d_ref_x1: list[int] = []
    g5d_ref_x0: list[int] = []
    g5d_deg3_x1 = 0
    g5d_verified_details: list[dict[str, Any]] = []
    for v in range(g5d_n):
        for tv in (1, 0):
            ap, _ = run_verifier_probe(g5d_n, g5d_clauses, g5d_inc, [(v, tv)], g5d_budget, record_proof=False)
            if tv == 1 and ap.telemetry.get("emit_Deg3TransitivityAnnihilator", 0) > 0:
                g5d_deg3_x1 += 1
            if ap.inconsistent:
                ap_p, vr = run_verifier_probe(g5d_n, g5d_clauses, g5d_inc, [(v, tv)], g5d_budget, record_proof=True)
                assert vr is not None and vr["derived_contradiction"]
                if tv == 1:
                    g5d_ref_x1.append(v)
                else:
                    g5d_ref_x0.append(v)
                g5d_verified_details.append({
                    "v": v,
                    "test_val": tv,
                    "proof_steps": len(ap_p.proof_steps),
                    "deg3_count": vr["step_counts"].get("Deg3TransitivityAnnihilator", 0),
                    "subst_count": vr["step_counts"].get("SubstAnnihilator", 0),
                    "verified_contradiction": vr["derived_contradiction"],
                })
    out["g5_dense_n200_m130"] = {
        "n_vars": g5d_n,
        "m_clauses": len(g5d_clauses),
        "g_hyp": compute_hypergraph_girth(g5d_n, g5d_clauses),
        "connected_expansion_up_to_8": g5d_conn_exp,
        "algebra_rs_pass0_refutations": 0,
        "verifier_rs_pass0_refutations_total": len(g5d_ref_x1) + len(g5d_ref_x0),
        "verifier_rs_pass0_refuted_x1_vars": g5d_ref_x1,
        "verifier_rs_pass0_refuted_x0_vars": g5d_ref_x0,
        "verifier_rs_deg3_x1_probes": g5d_deg3_x1,
        "verified_refutations": g5d_verified_details,
    }

    # 5. g6_crit_n220_m138 & g6_dense_n260_m165 (Deg3 fires, 0 refutations)
    for label, n_val, m_val, seed_val in [
        ("g6_crit_n220_m138", 220, 138, 6001),
        ("g6_dense_n260_m165", 260, 165, 6002),
    ]:
        gn, gclauses = get_random_instance(label, n_val, m_val, 6, seed_val)
        ginc = RustIncidence(gn, gclauses)
        gbudget = 16 * (len(gclauses) + 1) * (gn + 1)
        g_ref = 0
        g_deg3_x1 = 0
        g_deg3_first50_x1 = 0
        g_deg3_all = 0
        sample_deg3_verified = False
        for v in range(gn):
            for tv in (1, 0):
                ap, _ = run_verifier_probe(gn, gclauses, ginc, [(v, tv)], gbudget, record_proof=False)
                has_d3 = ap.telemetry.get("emit_Deg3TransitivityAnnihilator", 0) > 0
                if has_d3:
                    g_deg3_all += 1
                    if tv == 1:
                        g_deg3_x1 += 1
                        if v < 50:
                            g_deg3_first50_x1 += 1
                    if not sample_deg3_verified:
                        _, svr = run_verifier_probe(gn, gclauses, ginc, [(v, tv)], gbudget, record_proof=True)
                        assert svr is not None and svr["step_counts"].get("Deg3TransitivityAnnihilator", 0) > 0
                        sample_deg3_verified = True
                if ap.inconsistent:
                    g_ref += 1
        out[label] = {
            "n_vars": gn,
            "m_clauses": len(gclauses),
            "g_hyp": compute_hypergraph_girth(gn, gclauses),
            "verifier_rs_pass0_refutations": g_ref,
            "verifier_rs_deg3_total_probes": g_deg3_all,
            "verifier_rs_deg3_x1_probes": g_deg3_x1,
            "verifier_rs_deg3_first50_x1_probes": g_deg3_first50_x1,
            "sample_deg3_trace_verified": sample_deg3_verified,
        }

    # 6. F4-600 (s8727 and s9736): complete verified root refutations via 1-2 FailedLiteralElim steps
    f4_600_specs = [
        ("F4_600_s8727", "F4_3sat_high_girth_t600_s20328727.opb"),
        ("F4_600_s9736", "F4_3sat_high_girth_t600_s20329736.opb"),
    ]
    for key, fname in f4_600_specs:
        fn, fclauses = parse_opb(os.path.join(OPB_DIR, fname))
        finc = RustIncidence(fn, fclauses)
        fbudget = 16 * (len(fclauses) + 1) * (fn + 1)

        # Root state via verifier_rs closure (with 0 ConstZeroAnnihilator needed)
        root = AlgebraicStateReplica(fn, record_proof=True)
        root_ok = root.init_from_instance(fclauses) and close_verifier_adversarial(root, fclauses, finc, fbudget)
        assert root_ok and not root.inconsistent
        root_consts = [(rv, root.fixed[rv], root.const_lemma_id[rv]) for rv in range(fn) if root.fixed[rv] is not None]

        # Pass-0 scan across all unfixed probes (fast record_proof=False) + verify first 3 refuted
        pass0_x1_ref = 0
        pass0_x0_ref = 0
        sample_verified = 0
        for v in range(fn):
            if root.fixed[v] is not None:
                continue
            for tv in (1, 0):
                assumed = [(v, tv)] + [(rv, rval) for rv, rval, _ in root_consts]
                ap, _ = run_verifier_probe(fn, fclauses, finc, assumed, fbudget, record_proof=False)
                if ap.inconsistent:
                    if tv == 1:
                        pass0_x1_ref += 1
                    else:
                        pass0_x0_ref += 1
                    if sample_verified < 3:
                        _, svr = run_verifier_probe(fn, fclauses, finc, assumed, fbudget, record_proof=True)
                        assert svr is not None and svr["derived_contradiction"]
                        sample_verified += 1

        # Complete sequential root refutation via FailedLiteralElim in degree-descending order
        var_order = sorted(range(fn), key=lambda x: (-finc.degrees[x], x))
        seq_elims: list[dict[str, Any]] = []
        for v in var_order:
            if root.fixed[v] is not None:
                continue
            for tv in (1, 0):
                rc_refs = [(rv, root.fixed[rv], root.const_lemma_id[rv]) for rv in range(fn) if rv != v and root.fixed[rv] is not None]
                assumed = [(v, tv)] + [(rv, rval) for rv, rval, _ in rc_refs]
                sub_alg, sub_v = run_verifier_probe(fn, fclauses, finc, assumed, fbudget, record_proof=True)
                if sub_alg.inconsistent:
                    assert sub_v is not None and sub_v["derived_contradiction"]
                    forced = tv ^ 1
                    lid = root._push_lin_step({
                        "kind": "FailedLiteralElim",
                        "v": v,
                        "forced_val": forced,
                        "root_const_refs": rc_refs,
                        "sub_steps": sub_alg.proof_steps,
                    })
                    seq_elims.append({
                        "v": v,
                        "tested_val": tv,
                        "forced_val": forced,
                        "sub_steps_count": len(sub_alg.proof_steps),
                        "sub_deg3_count": sub_v["step_counts"].get("Deg3TransitivityAnnihilator", 0),
                        "sub_subst_count": sub_v["step_counts"].get("SubstAnnihilator", 0),
                    })
                    root.add_const(v, forced, lid)
                    close_verifier_adversarial(root, fclauses, finc, fbudget)
                    break
            if root.inconsistent:
                break

        assert root.inconsistent
        full_ver = verify_module1_and_fle_steps(fn, fclauses, root.proof_steps, assumed_consts=None)
        assert full_ver["derived_contradiction"]
        out[key] = {
            "file": fname,
            "n_vars": fn,
            "m_clauses": len(fclauses),
            "root_consts_before_fle": [(rv, rval) for rv, rval, _ in root_consts],
            "pass0_x1_refuted": pass0_x1_ref,
            "pass0_x0_refuted": pass0_x0_ref,
            "pass0_sample_subproofs_verified": sample_verified,
            "sequential_fle_elims_to_root_unsat": len(seq_elims),
            "sequential_fle_elim_details": seq_elims,
            "final_root_fixed_count": sum(1 for x in root.fixed if x is not None),
            "total_verified_certificate_steps": len(root.proof_steps),
            "full_root_certificate_verified_contradiction": full_ver["derived_contradiction"],
        }

    out["runtime_sec"] = round(time.perf_counter() - t0, 3)
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Milestone B.3 Lab")
    parser.add_argument(
        "--verifier-only",
        action="store_true",
        help="Run only the `verifier_rs_adversarial_fle` suite (skipping Sections 1-3).",
    )
    args = parser.parse_args()

    t_start = time.perf_counter()
    results: dict[str, Any] = {
        "frontier_instances": [],
        "high_girth_random_instances": [],
        "explicit_constructions": {},
        "verifier_rs_adversarial_fle": {},
    }
    cached_random: dict[str, tuple[int, list[tuple[int, int, int]]]] = {}

    print("=" * 96)
    print("MILESTONE B.3 LAB: Exact `verifier.rs` Module 1 & Depth-1 `FailedLiteralElim` Analysis")
    print("=" * 96)

    if not args.verifier_only:
        # 1. Frontier instances
        print("\n--- 1. Frontier Benchmarks (F4-300, F1-600, F4-600) ---")
        for label, fname in FRONTIER_INSTANCES:
            path = os.path.join(OPB_DIR, fname)
            n, clauses = parse_opb(path)
            res = run_single_instance_analysis(label, n, clauses)
            results["frontier_instances"].append(res)
            rm = res["root_module1"]
            p0 = res["pass0_probes"]
            fl = res["sequential_fle"]
            print(
                f"{label:16s} | n={n:3d} m={res['m_clauses']:3d} g={res['g_hyp']} | "
                f"Root: fix={rm['root_fixed_count']} outLF={rm['lin_lemmas_outside_LF']} outAnn={rm['ann_outside_E_excl']} | "
                f"Pass0 FLE: full_2x={p0['failed_full']:2d} full_1x={p0['failed_full_1x_budget']:2d} "
                f"noDeg3={p0['failed_no_deg3']:2d} noSig={p0['failed_no_sigmap']:2d} "
                f"pureUP_RREF={p0['failed_pure_up_rref']:2d} pureUP={p0['failed_pure_up_only']:2d} | "
                f"deg3_probes={p0['probes_with_deg3']} subst_probes={p0['probes_with_subst']} sigmap_probes={p0['probes_with_sig_map']} | "
                f"SeqFLE={fl['total_elims']} ({res['runtime_sec']}s)"
            )

        # 2. High-girth random expanders: g_hyp in {4, 5, 6}
        print("\n--- 2. Clean High-Girth Random Instances (g_hyp in {4, 5, 6}, 0 root consts / 0 rhs=0 equivs) ---")
        configs = [
            # (label, n, m, min_girth, req_unsat, seed)
            ("g4_unsat_n90_m58", 90, 58, 4, True, 9000 * 90 + 1),
            ("g4_unsat_n120_m76", 120, 76, 4, True, 9000 * 120 + 1),
            ("g4_crit_n200_m126", 200, 126, 4, False, 4001),
            ("g4_dense_n200_m145", 200, 145, 4, False, 4002),
            ("g5_crit_n160_m100", 160, 100, 5, False, 5001),
            ("g5_dense_n200_m130", 200, 130, 5, False, 5002),
            ("g5_unsat_n90_m59", 90, 59, 5, True, 5501),
            ("g6_crit_n220_m138", 220, 138, 6, False, 6001),
            ("g6_dense_n260_m165", 260, 165, 6, False, 6002),
        ]
        for label, n, m, mg, req_unsat, seed in configs:
            found = False
            for s_off in range(150):
                gen = generate_high_girth_instance(
                    n, m, mg, seed + s_off, require_unsat=req_unsat, require_clean_lf=True, max_attempts=80
                )
                if gen is None:
                    continue
                clauses, meta = gen
                cached_random[label] = (n, clauses)
                res = run_single_instance_analysis(label, n, clauses)
                res["gen_meta"] = meta
                results["high_girth_random_instances"].append(res)
                rm = res["root_module1"]
                p0 = res["pass0_probes"]
                fl = res["sequential_fle"]
                print(
                    f"{label:20s} | n={n:3d} m={m:3d} g={res['g_hyp']} | "
                    f"Root: outLF={rm['lin_lemmas_outside_LF']} outAnn={rm['ann_outside_E_excl']} | "
                    f"Pass0 FLE: full_2x={p0['failed_full']:2d} full_1x={p0['failed_full_1x_budget']:2d} "
                    f"noDeg3={p0['failed_no_deg3']:2d} pureUP_RREF={p0['failed_pure_up_rref']:2d} | "
                    f"deg3_probes={p0['probes_with_deg3']} subst_probes={p0['probes_with_subst']} "
                    f"sigmap_probes={p0['probes_with_sig_map']} maxRad={p0['cascade_radius_all']['max']} "
                    f"maxSz={p0['cascade_size_all']['max']} SeqFLE={fl['total_elims']} ({res['runtime_sec']}s)"
                )
                found = True
                break
            if not found:
                print(f"{label:20s} | NOT FOUND in search budget (expected if UNSAT+g>={mg} rare at n={n}, m={m})")

        # 3. Explicit counterexamples / constructions
        print("\n--- 3. Explicit Constructions for Depth-1 FLE Deg3TransitivityAnnihilator ---")
        g4_ex = construct_minimal_fle_deg3_gadget(4)
        g5_ex = build_g5_185_expander_fle_counterexample()
        results["explicit_constructions"] = {
            **g4_ex,
            "g5_expander_deg3_fle_gadget": g5_ex,
        }
        print("G4 gadget:", json.dumps(g4_ex, indent=2))
        print("G5 gadget:", json.dumps(g5_ex, indent=2))

    # 4. Adversarial `verifier.rs` Closure & Depth-1 FLE (`verifier_rs_adversarial_fle`)
    print("\n--- 4. Adversarial `verifier.rs` Closure & Depth-1 FLE (`verifier_rs_adversarial_fle`) ---")
    ver_res = run_verifier_rs_adversarial_fle_suite(cached_random)
    results["verifier_rs_adversarial_fle"] = ver_res
    print(json.dumps(ver_res, indent=2))

    results["total_runtime_sec"] = round(time.perf_counter() - t_start, 3)
    with open(OUT_JSON, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved results to {OUT_JSON} in {results['total_runtime_sec']}s")


if __name__ == "__main__":
    main()
