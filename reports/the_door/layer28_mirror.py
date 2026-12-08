#!/opt/homebrew/bin/python3.11
"""Faithful pure-Python 3.11 stdlib mirror of Rust Layer 2.8 (`GadgetSPCascade::layer28`).

Mirrors:
  - `rust_layer2/src/instance.rs` (`RustIncidence`)
  - `rust_layer2/src/algebra.rs` (`AlgebraicStateMirror`, bitmask F2 RREF + annihilators + Deg3 + FLE)
  - `rust_layer2/src/gadget.rs` (`peel_gadgets_and_inject_f2`)
  - `rust_layer2/src/cutting_planes.rs` (`run_cutting_planes_dual`)
  - `rust_layer2/src/sp.rs` (`SpWorkspace`, `NogoodStore`, `walksat_island_polish`)
  - `rust_layer2/src/solver_v25.rs` (`GadgetSPCascade::layer28` -> `run_layer28_mirror`)
  - `rust_layer2/src/verifier.rs` (`verify_unsat_certificate_mirror`)

Strictly Python 3.11 stdlib only (no numpy/scipy/cvxpy/networkx/sympy).
"""

from __future__ import annotations

from collections import deque
import csv
from dataclasses import dataclass
import math
from pathlib import Path
import sys
import time
from typing import Any, Sequence

_REPO_ROOT = Path(__file__).resolve().parents[2]
_SRC_DIR = _REPO_ROOT / "src"
if str(_SRC_DIR) not in sys.path:
    sys.path.insert(0, str(_SRC_DIR))

from monotone_1in3.instance import Monotone1in3Instance  # noqa: E402
from monotone_1in3.verifier import verify_assignment, verify_raw  # noqa: E402

MASK64 = 0xFFFFFFFFFFFFFFFF
MAX_COEFF_ABS = (1 << 31) - 2  # 2147483646 = i32::MAX - 1
_INT_ROW_STEP_KINDS = frozenset(
    {
        "IntegerClauseLift",
        "IntegerBoxBound",
        "IntegerConstLift",
        "IntegerEquivLift",
        "IntegerCut",
    }
)


# ---------------------------------------------------------------------------
# 1. OPB & Manifest Loaders
# ---------------------------------------------------------------------------


def _resolve_repo_path(path: str | Path) -> Path:
    p = Path(path)
    if not p.is_absolute() and not p.exists():
        candidate = _REPO_ROOT / p
        if candidate.exists():
            return candidate
    return p


def load_opb_instance(opb_path: str | Path) -> Monotone1in3Instance:
    """Parse a 1-based OPB Monotone 1-in-3 SAT file into a 0-based Monotone1in3Instance."""
    p = _resolve_repo_path(opb_path)
    n_vars: int | None = None
    expected_m: int | None = None
    clauses: list[tuple[int, int, int]] = []

    with p.open("r", encoding="utf-8") as fh:
        for raw_line in fh:
            line = raw_line.strip()
            if not line:
                continue
            if line.startswith("*"):
                tokens = line.split()
                for idx, tok in enumerate(tokens):
                    if tok == "#variable=" and idx + 1 < len(tokens):
                        n_vars = int(tokens[idx + 1])
                    elif tok == "#constraint=" and idx + 1 < len(tokens):
                        expected_m = int(tokens[idx + 1])
                continue

            if ";" in line:
                line = line.split(";", 1)[0].strip()
            if "=" not in line:
                raise ValueError(f"Invalid OPB constraint line in {p}: {raw_line!r}")
            lhs_str, rhs_str = line.split("=", 1)
            if int(rhs_str.strip()) != 1:
                raise ValueError(f"Expected RHS = 1 in {p}, got {rhs_str!r}")

            tokens = lhs_str.split()
            if len(tokens) % 2 != 0:
                raise ValueError(f"Malformed OPB LHS tokens in {p}: {lhs_str!r}")
            lits: list[int] = []
            for i in range(0, len(tokens), 2):
                coeff = int(tokens[i])
                var_tok = tokens[i + 1]
                if not var_tok.startswith("x"):
                    raise ValueError(f"Expected x<idx> token in {p}, got {var_tok!r}")
                if coeff <= 0:
                    raise ValueError(f"Expected positive coefficient in {p}, got {coeff}")
                v = int(var_tok[1:]) - 1
                lits.extend([v] * coeff)

            if len(lits) != 3:
                raise ValueError(f"Expected 3 literals in clause in {p}, got {lits!r}")
            clauses.append((lits[0], lits[1], lits[2]))

    if n_vars is None:
        max_v = max((max(cl) for cl in clauses), default=-1)
        n_vars = max_v + 1
    if expected_m is not None and len(clauses) != expected_m:
        raise ValueError(f"Expected {expected_m} constraints in {p}, found {len(clauses)}")

    return Monotone1in3Instance(
        n_vars=n_vars,
        clauses=tuple(clauses),
        metadata={"id": p.stem, "source_path": str(p)},
    )


def load_f7_manifest(manifest_path: str | Path = "benchmarks/f7/manifest.csv") -> list[dict[str, Any]]:
    """Load an F7 benchmark manifest CSV into a list of row dicts with integer fields parsed."""
    p = _resolve_repo_path(manifest_path)
    int_cols = ("target_n", "n_vars", "m_clauses", "g_hyp")
    rows: list[dict[str, Any]] = []
    with p.open("r", encoding="utf-8", newline="") as fh:
        reader = csv.DictReader(fh)
        for row in reader:
            parsed: dict[str, Any] = dict(row)
            for col in int_cols:
                val = parsed.get(col)
                if val is not None and val != "":
                    try:
                        parsed[col] = int(val)
                    except ValueError:
                        pass
            rows.append(parsed)
    return rows


# ---------------------------------------------------------------------------
# 2. Sparse CSR Incidence Mirror (`rust_layer2/src/instance.rs`)
# ---------------------------------------------------------------------------


class RustIncidence:
    """Exact mirror of `rust_layer2/src/instance.rs::Incidence`."""

    __slots__ = ("n_vars", "m_clauses", "var_clauses", "degrees")

    def __init__(
        self,
        n_vars: int,
        m_clauses: int,
        var_clauses: list[list[tuple[int, int]]],
        degrees: list[int],
    ) -> None:
        self.n_vars = n_vars
        self.m_clauses = m_clauses
        self.var_clauses = var_clauses
        self.degrees = degrees

    @classmethod
    def build(
        cls,
        n_vars_or_inst: int | Monotone1in3Instance,
        clauses: Sequence[tuple[int, int, int]] | None = None,
    ) -> RustIncidence:
        if isinstance(n_vars_or_inst, Monotone1in3Instance):
            n = n_vars_or_inst.n_vars
            cl_seq: Sequence[tuple[int, int, int]] = n_vars_or_inst.clauses
        else:
            if clauses is None:
                raise ValueError("clauses must be provided when n_vars is an int")
            n = n_vars_or_inst
            cl_seq = clauses

        m = len(cl_seq)
        degrees = [0] * n
        var_clauses: list[list[tuple[int, int]]] = [[] for _ in range(n)]

        for c_idx, (a, b, c) in enumerate(cl_seq):
            degrees[a] += 1
            degrees[b] += 1
            degrees[c] += 1
            if a == b and b == c:
                var_clauses[a].append((c_idx, 3))
            elif a == b:
                var_clauses[a].append((c_idx, 2))
                var_clauses[c].append((c_idx, 1))
            elif a == c:
                var_clauses[a].append((c_idx, 2))
                var_clauses[b].append((c_idx, 1))
            elif b == c:
                var_clauses[a].append((c_idx, 1))
                var_clauses[b].append((c_idx, 2))
            else:
                var_clauses[a].append((c_idx, 1))
                var_clauses[b].append((c_idx, 1))
                var_clauses[c].append((c_idx, 1))

        return cls(n, m, var_clauses, degrees)

    def clauses_of(self, v: int) -> list[tuple[int, int]]:
        return self.var_clauses[v]


def _unpack_clauses(
    inst_or_clauses: Monotone1in3Instance | Sequence[tuple[int, int, int]],
    n_vars: int,
    inc: RustIncidence | None = None,
) -> tuple[list[tuple[int, int, int]], RustIncidence]:
    if isinstance(inst_or_clauses, Monotone1in3Instance):
        clauses = list(inst_or_clauses.clauses)
    else:
        clauses = list(inst_or_clauses)
    if inc is None:
        inc = RustIncidence.build(n_vars, clauses)
    return clauses, inc


# ---------------------------------------------------------------------------
# 3. Algebraic State Mirror (`rust_layer2/src/algebra.rs`)
# ---------------------------------------------------------------------------


@dataclass
class F2Row:
    __slots__ = ("mask", "rhs", "lemma_id")
    mask: int
    rhs: int
    lemma_id: int


class AlgebraicStateMirror:
    """Bit-packed F2 linear RREF + quadratic annihilators + bounded Deg-3 closure."""

    def __init__(self, n: int, record_proof: bool = True) -> None:
        self.n = n
        self.n_words = (n + 63) // 64
        self.record_proof = record_proof
        self.inconsistent = False
        self.proof_steps: list[dict[str, Any]] = []
        self.next_lemma_id = 0

        self.pivots: dict[int, F2Row] = {}
        self.pivot_cols: list[int] = []
        self.pivot_mask = 0

        self.fixed: list[int | None] = [None] * n
        self.const_lemma_id: list[int | None] = [None] * n
        self.ann: list[int] = [0] * n

    def clone(self, record_proof: bool | None = None) -> AlgebraicStateMirror:
        rec = self.record_proof if record_proof is None else record_proof
        copy_obj = AlgebraicStateMirror.__new__(AlgebraicStateMirror)
        copy_obj.n = self.n
        copy_obj.n_words = self.n_words
        copy_obj.record_proof = rec
        copy_obj.inconsistent = self.inconsistent
        copy_obj.proof_steps = list(self.proof_steps) if rec else []
        copy_obj.next_lemma_id = self.next_lemma_id
        copy_obj.pivots = {
            col: F2Row(row.mask, row.rhs, row.lemma_id)
            for col, row in self.pivots.items()
        }
        copy_obj.pivot_cols = list(self.pivot_cols)
        copy_obj.pivot_mask = self.pivot_mask
        copy_obj.fixed = list(self.fixed)
        copy_obj.const_lemma_id = list(self.const_lemma_id)
        copy_obj.ann = list(self.ann)
        return copy_obj

    def _push_lin_step(self, step: dict[str, Any]) -> int:
        if self.record_proof:
            self.proof_steps.append(step)
            lid = self.next_lemma_id
            self.next_lemma_id += 1
            return lid
        return 0

    def _push_ann_step(self, step: dict[str, Any]) -> None:
        if self.record_proof:
            self.proof_steps.append(step)

    def has_ann(self, u: int, v: int) -> bool:
        return ((self.ann[u] >> v) & 1) == 1

    def set_ann_raw(self, u: int, v: int) -> bool:
        bit_v = 1 << v
        if self.ann[u] & bit_v:
            return False
        self.ann[u] |= bit_v
        self.ann[v] |= 1 << u
        return True

    def _add_f2_mask(self, row_mask: int, rhs: int, lemma_id: int) -> bool:
        if self.inconsistent:
            return False

        pivots = self.pivots
        pivot_cols = self.pivot_cols
        rhs &= 1

        if self.record_proof:
            for pcol in pivot_cols:
                if (row_mask >> pcol) & 1:
                    prow = pivots[pcol]
                    row_mask ^= prow.mask
                    rhs ^= prow.rhs
                    lemma_id = self._push_lin_step(
                        {"kind": "F2Xor", "lhs": lemma_id, "rhs": prow.lemma_id}
                    )
        else:
            overlap = row_mask & self.pivot_mask
            while overlap:
                lsb = overlap & -overlap
                pcol = lsb.bit_length() - 1
                overlap ^= lsb
                prow = pivots[pcol]
                row_mask ^= prow.mask
                rhs ^= prow.rhs

        if row_mask == 0:
            if rhs == 1:
                self.inconsistent = True
                return False
            return True

        lsb = row_mask & -row_mask
        p = lsb.bit_length() - 1
        if p >= self.n:
            if rhs == 1:
                self.inconsistent = True
                return False
            return True

        # Back-eliminate p from existing pivots to maintain full RREF
        p_bit = 1 << p
        if self.record_proof:
            for pcol in pivot_cols:
                prow = pivots[pcol]
                if prow.mask & p_bit:
                    next_id = self._push_lin_step(
                        {"kind": "F2Xor", "lhs": prow.lemma_id, "rhs": lemma_id}
                    )
                    prow.mask ^= row_mask
                    prow.rhs ^= rhs
                    prow.lemma_id = next_id
        else:
            for pcol in pivot_cols:
                prow = pivots[pcol]
                if prow.mask & p_bit:
                    prow.mask ^= row_mask
                    prow.rhs ^= rhs

        pivots[p] = F2Row(row_mask, rhs, lemma_id)
        pivot_cols.append(p)
        self.pivot_mask |= p_bit
        return True

    def add_const(self, v: int, val: int, lemma_id: int = 0) -> bool:
        cur = self.fixed[v]
        if cur is not None:
            if cur != val:
                if self.record_proof and self.const_lemma_id[v] is not None:
                    self._push_lin_step(
                        {
                            "kind": "F2Xor",
                            "lhs": self.const_lemma_id[v],
                            "rhs": lemma_id,
                        }
                    )
                self.inconsistent = True
                return False
            return True
        self.fixed[v] = val
        self.const_lemma_id[v] = lemma_id
        return self._add_f2_mask(1 << v, val & 1, lemma_id)

    def add_external_f2_eq(
        self,
        eq_vars: Sequence[int],
        rhs: int,
        step: dict[str, Any] | None = None,
    ) -> bool:
        if self.inconsistent:
            return False
        if step is None:
            step = {
                "kind": "ExternalF2Eq",
                "eq_vars": list(eq_vars),
                "rhs": rhs & 1,
            }
        lid = self._push_lin_step(step)
        mask = 0
        for v in eq_vars:
            mask ^= 1 << v
        return self._add_f2_mask(mask, rhs & 1, lid)

    def init_from_instance(
        self,
        inst_or_clauses: Monotone1in3Instance | Sequence[tuple[int, int, int]],
    ) -> bool:
        clauses = (
            inst_or_clauses.clauses
            if isinstance(inst_or_clauses, Monotone1in3Instance)
            else inst_or_clauses
        )
        for c_idx, (a, b, c) in enumerate(clauses):
            if a == b and b == c:
                self._push_lin_step({"kind": "TripleLiteralContradiction", "c_idx": c_idx})
                self.inconsistent = True
                return False
            if a == b or a == c or b == c:
                dup = a if (a == b or a == c) else b
                lid = self._push_lin_step(
                    {"kind": "DupLiteralZero", "c_idx": c_idx, "v": dup}
                )
                if not self.add_const(dup, 0, lid):
                    return False
            else:
                if self.set_ann_raw(a, b):
                    self._push_ann_step(
                        {"kind": "ClauseAnnihilator", "c_idx": c_idx, "u": a, "v": b}
                    )
                if self.set_ann_raw(b, c):
                    self._push_ann_step(
                        {"kind": "ClauseAnnihilator", "c_idx": c_idx, "u": b, "v": c}
                    )
                if self.set_ann_raw(a, c):
                    self._push_ann_step(
                        {"kind": "ClauseAnnihilator", "c_idx": c_idx, "u": a, "v": c}
                    )

            mask = (1 << a) ^ (1 << b) ^ (1 << c)
            lid = self._push_lin_step({"kind": "ClauseF2Axiom", "c_idx": c_idx})
            if not self._add_f2_mask(mask, 1, lid):
                return False
        return True

    def _unit_propagate(self, clauses: Sequence[tuple[int, int, int]]) -> tuple[bool, bool]:
        changed = True
        any_progress = False
        fixed = self.fixed
        const_lemma_id = self.const_lemma_id
        record_proof = self.record_proof

        while changed:
            changed = False
            for c_idx, (a, b, c) in enumerate(clauses):
                fa = fixed[a]
                fb = fixed[b]
                fc = fixed[c]
                if fa is None and fb is None and fc is None:
                    continue

                sum_ones = 0
                zero_cnt = 0
                unfixed_cnt = 0
                unfixed_var = -1
                o1 = o2 = 0
                z1 = z2 = z3 = 0

                for v, fv in ((a, fa), (b, fb), (c, fc)):
                    if fv == 1:
                        if sum_ones == 0:
                            o1 = (const_lemma_id[v] or 0) if record_proof else 0
                        elif sum_ones == 1:
                            o2 = (const_lemma_id[v] or 0) if record_proof else 0
                        sum_ones += 1
                    elif fv == 0:
                        if record_proof:
                            zid = const_lemma_id[v] or 0
                            if zero_cnt == 0:
                                z1 = zid
                            elif zero_cnt == 1:
                                z2 = zid
                            else:
                                z3 = zid
                        zero_cnt += 1
                    else:
                        unfixed_var = v
                        unfixed_cnt += 1

                if sum_ones > 1:
                    self._push_lin_step(
                        {"kind": "UnitTwoOnesContradiction", "c_idx": c_idx, "o1_id": o1, "o2_id": o2}
                    )
                    self.inconsistent = True
                    return False, any_progress

                if zero_cnt == 3:
                    self._push_lin_step(
                        {
                            "kind": "UnitAllZeroContradiction",
                            "c_idx": c_idx,
                            "z1_id": z1,
                            "z2_id": z2,
                            "z3_id": z3,
                        }
                    )
                    self.inconsistent = True
                    return False, any_progress

                if sum_ones == 1 and unfixed_cnt > 0:
                    u = a if fa == 1 else (b if fb == 1 else c)
                    u_id = (const_lemma_id[u] or 0) if record_proof else 0
                    for v in (a, b, c):
                        if fixed[v] is None:
                            lid = self._push_lin_step(
                                {
                                    "kind": "UnitOneForcesZero",
                                    "c_idx": c_idx,
                                    "const_id": u_id,
                                    "u": u,
                                    "target": v,
                                }
                            )
                            if not self.add_const(v, 0, lid):
                                return False, any_progress
                            changed = True
                            any_progress = True
                elif sum_ones == 0 and zero_cnt == 2 and unfixed_cnt == 1:
                    lid = self._push_lin_step(
                        {
                            "kind": "UnitTwoZerosForceOne",
                            "c_idx": c_idx,
                            "z1_id": z1,
                            "z2_id": z2,
                            "target": unfixed_var,
                        }
                    )
                    if not self.add_const(unfixed_var, 1, lid):
                        return False, any_progress
                    changed = True
                    any_progress = True

        return True, any_progress

    def close(
        self,
        inst_or_clauses: Monotone1in3Instance | Sequence[tuple[int, int, int]],
        inc: RustIncidence | None = None,
        s_poly_budget: int | None = None,
    ) -> bool:
        if self.inconsistent:
            return False
        clauses, inc = _unpack_clauses(inst_or_clauses, self.n, inc)
        if s_poly_budget is None:
            s_poly_budget = 16 * (len(clauses) + 1) * (self.n + 1)

        n = self.n
        n_words = self.n_words
        max_rounds = min(32, n + 2)
        s_used = 0
        fixed = self.fixed
        ann = self.ann
        pivots = self.pivots
        pivot_cols = self.pivot_cols
        var_clauses = inc.var_clauses

        for _round in range(max_rounds):
            progress = False

            # 1. Extract constants and binary equivalences from RREF
            new_consts: list[tuple[int, int, int]] = []
            bin_eqs: list[tuple[int, int, int, int]] = []
            sig_by_rhs: dict[int, list[tuple[int, int] | None]] = {}

            for pcol in pivot_cols:
                prow = pivots[pcol]
                pmask = prow.mask
                prow_rhs = prow.rhs & 1
                prow_lid = prow.lemma_id
                total_bits = pmask.bit_count()
                sig = pmask ^ (1 << pcol)

                if total_bits == 1:
                    fv = fixed[pcol]
                    if fv is None:
                        new_consts.append((pcol, prow_rhs, prow_lid))
                    elif fv != prow_rhs:
                        if self.record_proof and self.const_lemma_id[pcol] is not None:
                            self._push_lin_step(
                                {
                                    "kind": "F2Xor",
                                    "lhs": self.const_lemma_id[pcol],
                                    "rhs": prow_lid,
                                }
                            )
                        self.inconsistent = True
                        return False
                elif total_bits == 2:
                    other_col = sig.bit_length() - 1
                    bin_eqs.append((pcol, other_col, prow_rhs, prow_lid))

                reps = sig_by_rhs.get(sig)
                if reps is not None:
                    for other_rhs in (0, 1):
                        rep = reps[other_rhs]
                        if rep is not None:
                            prev_pcol, prev_id = rep
                            eq_rhs = prow_rhs ^ other_rhs
                            eq_id = self._push_lin_step(
                                {"kind": "F2Xor", "lhs": prev_id, "rhs": prow_lid}
                            )
                            bin_eqs.append((prev_pcol, pcol, eq_rhs, eq_id))
                    if reps[prow_rhs] is None:
                        reps[prow_rhs] = (pcol, prow_lid)
                else:
                    entry: list[tuple[int, int] | None] = [None, None]
                    entry[prow_rhs] = (pcol, prow_lid)
                    sig_by_rhs[sig] = entry

            for v, val, lid in new_consts:
                progress = True
                if not self.add_const(v, val, lid):
                    return False

            # 2. Unit propagation
            ok, up_prog = self._unit_propagate(clauses)
            if not ok:
                return False
            if up_prog:
                progress = True

            # 3. ConstOneAnnihilator
            for u in range(n):
                if fixed[u] == 1:
                    u_cid = (self.const_lemma_id[u] or 0) if self.record_proof else 0
                    bits = ann[u] & ~(1 << u)
                    while bits:
                        lsb = bits & -bits
                        v = lsb.bit_length() - 1
                        bits ^= lsb
                        if v < n and fixed[v] != 0:
                            lid = self._push_lin_step(
                                {
                                    "kind": "ConstOneAnnihilator",
                                    "const_id": u_cid,
                                    "u": u,
                                    "v": v,
                                }
                            )
                            progress = True
                            if not self.add_const(v, 0, lid):
                                return False

            # 4. Binary equivalences coupled with quadratic annihilators & clauses
            for u, v, eq_rhs, eq_id in bin_eqs:
                if eq_rhs == 0:
                    if (ann[u] >> v) & 1:
                        if fixed[u] != 0:
                            lid = self._push_lin_step(
                                {
                                    "kind": "EquivAnnihilatorZero",
                                    "eq_id": eq_id,
                                    "u": u,
                                    "v": v,
                                }
                            )
                            s_used += 1
                            progress = True
                            if not self.add_const(u, 0, lid):
                                return False
                    elif s_used < s_poly_budget:
                        diff_uv = (ann[u] & ~ann[v]) & ~(1 << v)
                        diff_vu = (ann[v] & ~ann[u]) & ~(1 << u)
                        if diff_uv or diff_vu:
                            for w_idx in range(n_words):
                                shift = w_idx << 6
                                chunk_uv = (diff_uv >> shift) & MASK64
                                while chunk_uv:
                                    lsb = chunk_uv & -chunk_uv
                                    z = shift + (lsb.bit_length() - 1)
                                    chunk_uv ^= lsb
                                    if z < n and z != v and self.set_ann_raw(v, z):
                                        self._push_ann_step(
                                            {
                                                "kind": "SubstAnnihilator",
                                                "eq_id": eq_id,
                                                "u": u,
                                                "v": v,
                                                "w": z,
                                            }
                                        )
                                        s_used += 1
                                        progress = True
                                chunk_vu = (diff_vu >> shift) & MASK64
                                while chunk_vu:
                                    lsb = chunk_vu & -chunk_vu
                                    z = shift + (lsb.bit_length() - 1)
                                    chunk_vu ^= lsb
                                    if z < n and z != u and self.set_ann_raw(u, z):
                                        self._push_ann_step(
                                            {
                                                "kind": "SubstAnnihilator",
                                                "eq_id": eq_id,
                                                "u": v,
                                                "v": u,
                                                "w": z,
                                            }
                                        )
                                        s_used += 1
                                        progress = True
                else:
                    for c_idx, mult in var_clauses[u]:
                        if mult != 1:
                            continue
                        cl = clauses[c_idx]
                        if v in cl:
                            clit = None
                            for lit in cl:
                                if lit != u and lit != v:
                                    clit = lit
                                    break
                            if clit is not None and fixed[clit] != 0:
                                lid = self._push_lin_step(
                                    {
                                        "kind": "NegEquivClauseZero",
                                        "c_idx": c_idx,
                                        "eq_id": eq_id,
                                        "c_lit": clit,
                                    }
                                )
                                s_used += 1
                                progress = True
                                if not self.add_const(clit, 0, lid):
                                    return False

            # 5. Clause-literal multiplication (bit-parallel)
            for c_idx, (a, b, c) in enumerate(clauses):
                if s_used >= s_poly_budget:
                    break
                s_used += n_words
                common = ann[a] & ann[b] & ann[c]
                while common:
                    lsb = common & -common
                    w = lsb.bit_length() - 1
                    common ^= lsb
                    if w < n and fixed[w] != 0:
                        lid = self._push_lin_step(
                            {"kind": "ClauseMulAllZero", "c_idx": c_idx, "w": w}
                        )
                        progress = True
                        if not self.add_const(w, 0, lid):
                            return False

            # 6. Bounded Degree-3 S-polynomial Transitivity (no fixed[w] guard)
            if not progress and s_used < s_poly_budget:
                break_deg3 = False
                for c_idx, (a, b, c) in enumerate(clauses):
                    if a == b or a == c or b == c:
                        continue
                    for o1, o2, c_lit in ((a, b, c), (a, c, b), (b, c, a)):
                        if s_used >= s_poly_budget:
                            break_deg3 = True
                            break
                        w_bits = (ann[o1] & ann[o2]) & ~(1 << c_lit)
                        ann_clit = ann[c_lit]
                        if not ann_clit:
                            continue
                        while w_bits:
                            lsb = w_bits & -w_bits
                            w = lsb.bit_length() - 1
                            w_bits ^= lsb
                            if w >= n:
                                continue
                            new_z = ann_clit & ~ann[w] & ~(1 << w)
                            while new_z:
                                z_lsb = new_z & -new_z
                                z = z_lsb.bit_length() - 1
                                new_z ^= z_lsb
                                if z < n and self.set_ann_raw(w, z):
                                    self._push_ann_step(
                                        {
                                            "kind": "Deg3TransitivityAnnihilator",
                                            "c_idx": c_idx,
                                            "w": w,
                                            "c_lit": c_lit,
                                            "z": z,
                                        }
                                    )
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

    def f2_rref(self) -> dict[str, Any]:
        """Return a non-mutating view of the current F2 RREF basis."""
        free_cols = [c for c in range(self.n) if c not in self.pivots]
        return {
            "inconsistent": self.inconsistent,
            "rank": len(self.pivot_cols),
            "nullity": self.n - len(self.pivot_cols),
            "pivot_cols": list(self.pivot_cols),
            "free_cols": free_cols,
            "pivots": {
                k: (row.mask, row.rhs, row.lemma_id)
                for k, row in self.pivots.items()
            },
        }

    def particular_f2_assignment(self) -> list[int]:
        """Extract the F2 RREF particular solution (setting free variables to 0)."""
        x = [val if val is not None else 0 for val in self.fixed]
        for pcol in self.pivot_cols:
            x[pcol] = self.pivots[pcol].rhs
        return x

    def run_root_failed_literal_elim(
        self,
        inst_or_clauses: Monotone1in3Instance | Sequence[tuple[int, int, int]],
        inc: RustIncidence | None = None,
        s_poly_budget: int | None = None,
        max_passes: int = 4,
    ) -> tuple[bool, int]:
        clauses, inc = _unpack_clauses(inst_or_clauses, self.n, inc)
        if s_poly_budget is None:
            s_poly_budget = 16 * (len(clauses) + 1) * (self.n + 1)
        probe_budget = max(512, s_poly_budget // (self.n + 1))
        return self.run_root_failed_literal_elim_with_budget(
            clauses,
            inc,
            probe_budget,
            s_poly_budget,
            max_passes,
            None,
        )

    def run_root_failed_literal_elim_with_budget(
        self,
        inst_or_clauses: Monotone1in3Instance | Sequence[tuple[int, int, int]],
        inc: RustIncidence | None = None,
        probe_budget: int | None = None,
        root_close_budget: int | None = None,
        max_passes: int = 4,
        max_vars_per_pass: int | None = None,
        enforce_root_const_only_subproof: bool = True,
        deadline: float | None = None,
    ) -> tuple[bool, int]:
        if self.inconsistent:
            return False, 0
        clauses, inc = _unpack_clauses(inst_or_clauses, self.n, inc)
        n = self.n
        if root_close_budget is None:
            root_close_budget = 16 * (len(clauses) + 1) * (n + 1)
        if probe_budget is None:
            probe_budget = max(512, root_close_budget // (n + 1))

        total_elims = 0
        var_order = sorted(range(n), key=lambda v: (-inc.degrees[v], v))

        for _pass in range(max_passes):
            pass_progress = False
            tested_unfixed = 0
            base_probe = self.clone(record_proof=False)

            for v in var_order:
                if self.fixed[v] is not None:
                    continue
                if max_vars_per_pass is not None and tested_unfixed >= max_vars_per_pass:
                    break
                if deadline is not None and time.perf_counter() >= deadline:
                    return (not self.inconsistent), total_elims
                tested_unfixed += 1

                for test_val in (1, 0):
                    if self.fixed[v] is not None:
                        break
                    if deadline is not None and time.perf_counter() >= deadline:
                        return (not self.inconsistent), total_elims

                    probe = base_probe.clone(record_proof=False)
                    ok = probe.add_const(v, test_val, 0) and probe.close(
                        clauses, inc, probe_budget
                    )
                    if ok:
                        continue

                    forced_val = test_val ^ 1
                    root_const_refs: list[tuple[int, int, int]] = []
                    sub_steps: list[dict[str, Any]] = []

                    if self.record_proof or enforce_root_const_only_subproof:
                        sub_alg = AlgebraicStateMirror(n, record_proof=self.record_proof)
                        assumed_id = 0
                        sub_alg.add_const(v, test_val, assumed_id)
                        assumed_id += 1
                        for rv in range(n):
                            if rv != v:
                                rval = self.fixed[rv]
                                rlid = self.const_lemma_id[rv]
                                if rval is not None and rlid is not None:
                                    root_const_refs.append((rv, rval, rlid))
                                    sub_alg.add_const(rv, rval, assumed_id)
                                    assumed_id += 1
                        sub_alg.next_lemma_id = assumed_id
                        sub_ok = sub_alg.init_from_instance(clauses) and sub_alg.close(
                            clauses, inc, probe_budget * 2
                        )
                        if sub_ok or not sub_alg.inconsistent:
                            continue
                        sub_steps = sub_alg.proof_steps

                    lid = self._push_lin_step(
                        {
                            "kind": "FailedLiteralElim",
                            "v": v,
                            "forced_val": forced_val,
                            "root_const_refs": root_const_refs,
                            "sub_steps": sub_steps,
                        }
                    )
                    total_elims += 1
                    pass_progress = True

                    root_ok = self.add_const(v, forced_val, lid) and self.close(
                        clauses, inc, root_close_budget
                    )
                    if not root_ok:
                        return False, total_elims

                    base_probe = self.clone(record_proof=False)
                    break

            if not pass_progress:
                break

        return (not self.inconsistent), total_elims


# ---------------------------------------------------------------------------
# 4. Local Gadget Peeling (`rust_layer2/src/gadget.rs`)
# ---------------------------------------------------------------------------


def peel_gadgets_and_inject_f2(
    inst_or_clauses: Monotone1in3Instance | Sequence[tuple[int, int, int]],
    inc: RustIncidence,
    alg: AlgebraicStateMirror,
) -> tuple[bool, int]:
    """Exact mirror of `rust_layer2/src/gadget.rs::peel_gadgets_and_inject_f2`."""
    clauses = (
        inst_or_clauses.clauses
        if isinstance(inst_or_clauses, Monotone1in3Instance)
        else inst_or_clauses
    )
    n = alg.n
    m = len(clauses)
    fixed = alg.fixed

    # 1. Binary negation chains (u, v, c0) where fixed[c0] == 0
    neg_adj: list[list[tuple[int, int, int]]] = [[] for _ in range(n)]
    in_neg_chain = [False] * n
    is_neg_clause = [False] * m

    for c_idx, (a, b, c) in enumerate(clauses):
        z_var: int | None = None
        others: list[int] = []
        for v in (a, b, c):
            if fixed[v] == 0 and z_var is None:
                z_var = v
            else:
                others.append(v)
        if z_var is not None and len(others) == 2 and others[0] != others[1]:
            u, v = others[0], others[1]
            if fixed[u] is None and fixed[v] is None:
                is_neg_clause[c_idx] = True
                in_neg_chain[u] = True
                in_neg_chain[v] = True
                neg_adj[u].append((v, c_idx, z_var))
                neg_adj[v].append((u, c_idx, z_var))

    neg_root = list(range(n))
    neg_parent: list[tuple[int, int, int] | None] = [None] * n
    neg_vis = [False] * n
    for start in range(n):
        if neg_vis[start] or not neg_adj[start]:
            continue
        q = deque([start])
        neg_vis[start] = True
        neg_root[start] = start
        while q:
            u = q.popleft()
            for v, c_idx, c0 in neg_adj[u]:
                if not neg_vis[v]:
                    neg_vis[v] = True
                    neg_root[v] = start
                    neg_parent[v] = (u, c_idx, c0)
                    q.append(v)

    # 2. Non-negation degrees and candidate auxiliaries
    non_neg_deg = [0] * n
    non_neg_clauses: list[list[int]] = [[] for _ in range(n)]
    for c_idx, (a, b, c) in enumerate(clauses):
        if is_neg_clause[c_idx]:
            continue
        uniq = sorted((a, b, c))
        prev = -1
        for v in uniq:
            if v != prev:
                non_neg_deg[v] += 1
                non_neg_clauses[v].append(c_idx)
                prev = v

    def is_aux_cand(v: int) -> bool:
        return fixed[v] is None and not in_neg_chain[v] and 1 <= non_neg_deg[v] <= 2

    # 3. Connected components of candidate auxiliaries
    visited = [False] * n
    groups: dict[tuple[int, ...], list[tuple[list[int], list[int], list[tuple[int, int, int]], int]]] = {}

    for start in range(n):
        if visited[start] or not is_aux_cand(start):
            continue
        stack = [start]
        visited[start] = True
        aux_set: list[int] = []
        clause_set: set[int] = set()

        while stack:
            u = stack.pop()
            aux_set.append(u)
            for c_idx in non_neg_clauses[u]:
                clause_set.add(c_idx)
                for lit in clauses[c_idx]:
                    if not visited[lit] and is_aux_cand(lit):
                        visited[lit] = True
                        stack.append(lit)

        if not aux_set or len(aux_set) > 4 or len(clause_set) > 8:
            continue

        aux_hash = set(aux_set)
        core_set: set[int] = set()
        extra_aux: list[int] = []
        extra_clauses: list[int] = []
        const_refs_map: dict[int, tuple[int, int]] = {}

        for c_idx in clause_set:
            for lit in clauses[c_idx]:
                if lit in aux_hash:
                    continue
                fval = fixed[lit]
                if fval is not None:
                    lid = alg.const_lemma_id[lit] or 0
                    const_refs_map[lit] = (fval, lid)
                else:
                    core_set.add(neg_root[lit])
                    cur = lit
                    while neg_parent[cur] is not None:
                        parent, neg_cidx, c0 = neg_parent[cur]  # type: ignore[misc]
                        if cur not in extra_aux:
                            extra_aux.append(cur)
                        if neg_cidx not in extra_clauses:
                            extra_clauses.append(neg_cidx)
                        c0_lid = alg.const_lemma_id[c0] or 0
                        const_refs_map[c0] = (0, c0_lid)
                        cur = parent

        core_vars = sorted(core_set)
        if not core_vars or len(core_vars) > 4:
            continue

        all_aux = sorted(set(aux_set) | set(extra_aux))
        if len(all_aux) > 8:
            continue

        all_clauses = sorted(clause_set | set(extra_clauses))
        const_refs = [(v, val, lid) for v, (val, lid) in sorted(const_refs_map.items())]

        # 4. Exact projected truth table over 2^|core_vars|
        n_core = len(core_vars)
        n_aux = len(all_aux)
        local_idx: dict[int, int] = {}
        for i, v in enumerate(core_vars):
            local_idx[v] = i
        for i, v in enumerate(all_aux):
            local_idx[v] = n_core + i
        local_vals = [2] * (n_core + n_aux + len(const_refs))
        for i, (v, val, _lid) in enumerate(const_refs):
            local_idx[v] = n_core + n_aux + i
            local_vals[n_core + n_aux + i] = val

        local_clauses: list[tuple[int, int, int]] = []
        mapping_ok = True
        for cid in all_clauses:
            a, b, c = clauses[cid]
            la = local_idx.get(a)
            lb = local_idx.get(b)
            lc = local_idx.get(c)
            if la is None or lb is None or lc is None:
                mapping_ok = False
                break
            local_clauses.append((la, lb, lc))
        if not mapping_ok:
            continue

        allowed_mask = 0
        for cmask in range(1 << n_core):
            for ci in range(n_core):
                local_vals[ci] = (cmask >> ci) & 1
            sat = False
            for amask in range(1 << n_aux):
                for ai in range(n_aux):
                    local_vals[n_core + ai] = (amask >> ai) & 1
                ok = True
                for la, lb, lc in local_clauses:
                    if local_vals[la] + local_vals[lb] + local_vals[lc] != 1:
                        ok = False
                        break
                if ok:
                    sat = True
                    break
            if sat:
                allowed_mask |= 1 << cmask

        groups.setdefault(tuple(core_vars), []).append(
            (all_clauses, all_aux, const_refs, allowed_mask)
        )

    # 5. Intersect truth tables per core variable tuple in sorted BTreeMap order
    injected = 0
    _ = inc
    for core_key in sorted(groups.keys()):
        core_vars = list(core_key)
        subs = groups[core_key]
        n_core = len(core_vars)
        full_mask = (1 << (1 << n_core)) - 1
        inter = full_mask
        for _cids, _aux, _crefs, amask in subs:
            inter &= amask
        if inter == full_mask:
            continue

        merged_consts_map: dict[int, tuple[int, int]] = {}
        sub_proof: list[tuple[list[int], list[int]]] = []
        for cids, aux, crefs, _amask in subs:
            sub_proof.append((cids, aux))
            for v, val, lid in crefs:
                merged_consts_map[v] = (val, lid)
        merged_consts = [
            (v, val, lid) for v, (val, lid) in sorted(merged_consts_map.items())
        ]

        if inter == 0:
            step = {
                "kind": "LocalClusterF2Axiom",
                "subclusters": sub_proof,
                "core_vars": core_vars,
                "const_refs": merged_consts,
                "eq_vars": [],
                "rhs": 1,
            }
            alg.add_external_f2_eq([], 1, step)
            return False, injected + 1

        for alpha in range(1, 1 << n_core):
            parity_seen: int | None = None
            constant_parity = True
            rem = inter
            while rem:
                lsb = rem & -rem
                x = lsb.bit_length() - 1
                rem ^= lsb
                p = (x & alpha).bit_count() & 1
                if parity_seen is None:
                    parity_seen = p
                elif parity_seen != p:
                    constant_parity = False
                    break
            if constant_parity and parity_seen is not None:
                eq_vars = [core_vars[ci] for ci in range(n_core) if (alpha >> ci) & 1]
                step = {
                    "kind": "LocalClusterF2Axiom",
                    "subclusters": sub_proof,
                    "core_vars": core_vars,
                    "const_refs": merged_consts,
                    "eq_vars": eq_vars,
                    "rhs": parity_seen,
                }
                injected += 1
                if not alg.add_external_f2_eq(eq_vars, parity_seen, step):
                    return False, injected

    return True, injected


# ---------------------------------------------------------------------------
# 5. Bounded Integer Cutting-Planes Dual (`rust_layer2/src/cutting_planes.rs`)
# ---------------------------------------------------------------------------


@dataclass
class _IntRow:
    __slots__ = ("lhs", "rhs")
    lhs: dict[int, int]
    rhs: int


@dataclass
class _IntEquality:
    __slots__ = ("upper_id", "lower_id", "coeffs", "active")
    upper_id: int
    lower_id: int
    coeffs: dict[int, int]
    active: bool


class _CutEngine:
    def __init__(self, n: int, alg: AlgebraicStateMirror) -> None:
        self.rows: list[_IntRow] = []
        self.int_row_offset = sum(
            1 for s in alg.proof_steps if s["kind"] in _INT_ROW_STEP_KINDS
        )
        self.box_lo: list[int | None] = [None] * n
        self.box_hi: list[int | None] = [None] * n
        self.alg = alg
        self.num_cuts = 0

    def _emit_step(self, step: dict[str, Any]) -> None:
        if self.alg.record_proof:
            self.alg.proof_steps.append(step)

    def lift_clause(self, clauses: Sequence[tuple[int, int, int]], c_idx: int, is_upper: bool) -> int:
        a, b, c = clauses[c_idx]
        sign = 1 if is_upper else -1
        lhs: dict[int, int] = {}
        lhs[a] = lhs.get(a, 0) + sign
        lhs[b] = lhs.get(b, 0) + sign
        lhs[c] = lhs.get(c, 0) + sign
        lhs = {k: v for k, v in sorted(lhs.items()) if v != 0}
        self._emit_step({"kind": "IntegerClauseLift", "c_idx": c_idx, "is_upper": is_upper})
        rid = len(self.rows)
        self.rows.append(_IntRow(lhs, sign))
        return rid

    def get_box_lo(self, v: int) -> int:
        rid = self.box_lo[v]
        if rid is not None:
            return rid
        self._emit_step({"kind": "IntegerBoxBound", "v": v, "is_upper": False})
        rid = len(self.rows)
        self.rows.append(_IntRow({v: -1}, 0))
        self.box_lo[v] = rid
        return rid

    def get_box_hi(self, v: int) -> int:
        rid = self.box_hi[v]
        if rid is not None:
            return rid
        self._emit_step({"kind": "IntegerBoxBound", "v": v, "is_upper": True})
        rid = len(self.rows)
        self.rows.append(_IntRow({v: 1}, 1))
        self.box_hi[v] = rid
        return rid

    def lift_const(self, v: int, val: int, const_id: int, is_upper: bool) -> int:
        self._emit_step(
            {
                "kind": "IntegerConstLift",
                "const_id": const_id,
                "v": v,
                "val": val,
                "is_upper": is_upper,
            }
        )
        if is_upper:
            lhs = {v: 1}
            rhs = val
        else:
            lhs = {v: -1}
            rhs = -val
        rid = len(self.rows)
        self.rows.append(_IntRow(lhs, rhs))
        return rid

    def lift_equiv(self, eq_id: int, u: int, v: int, u_minus_v: bool) -> int:
        self._emit_step(
            {
                "kind": "IntegerEquivLift",
                "eq_id": eq_id,
                "u": u,
                "v": v,
                "u_minus_v": u_minus_v,
            }
        )
        if u_minus_v:
            lhs = dict(sorted(((u, 1), (v, -1))))
        else:
            lhs = dict(sorted(((v, 1), (u, -1))))
        rid = len(self.rows)
        self.rows.append(_IntRow(lhs, 0))
        return rid

    def apply_cut(
        self,
        parent_rows: list[int],
        multipliers: list[int],
        divisor: int,
    ) -> int | None:
        if divisor < 1 or not parent_rows or len(parent_rows) != len(multipliers):
            return None
        combined: dict[int, int] = {}
        rhs_sum = 0
        for rid, mult in zip(parent_rows, multipliers):
            if mult < 0:
                return None
            if mult == 0:
                continue
            row = self.rows[rid]
            for v, c in row.lhs.items():
                combined[v] = combined.get(v, 0) + mult * c
            rhs_sum += mult * row.rhs

        new_lhs: dict[int, int] = {}
        lhs_vec: list[tuple[int, int]] = []
        for v in sorted(combined.keys()):
            coeff = combined[v]
            if coeff == 0:
                continue
            if coeff % divisor != 0:
                return None
            q = coeff // divisor
            if abs(q) > MAX_COEFF_ABS:
                return None
            new_lhs[v] = q
            lhs_vec.append((v, q))

        new_rhs = rhs_sum // divisor
        if abs(new_rhs) > MAX_COEFF_ABS:
            return None

        self.num_cuts += 1
        global_parent_rows = [rid + self.int_row_offset for rid in parent_rows]
        self._emit_step(
            {
                "kind": "IntegerCut",
                "parent_rows": global_parent_rows,
                "multipliers": multipliers,
                "divisor": divisor,
                "lhs": lhs_vec,
                "rhs": new_rhs,
            }
        )
        rid = len(self.rows)
        self.rows.append(_IntRow(new_lhs, new_rhs))
        return rid

    def emit_contradiction(self, row_id: int) -> None:
        self._emit_step(
            {"kind": "IntegerContradiction", "row_id": row_id + self.int_row_offset}
        )
        self.alg.inconsistent = True


def run_cutting_planes_dual(
    inst_or_clauses: Monotone1in3Instance | Sequence[tuple[int, int, int]],
    alg: AlgebraicStateMirror,
) -> tuple[bool, list[tuple[int, int]], int]:
    """Exact mirror of `rust_layer2/src/cutting_planes.rs::run_cutting_planes_dual`.

    Returns `(consistent, forced_unit_bounds, num_cuts)`.
    """
    clauses = (
        inst_or_clauses.clauses
        if isinstance(inst_or_clauses, Monotone1in3Instance)
        else inst_or_clauses
    )
    n = alg.n
    m = len(clauses)
    if alg.inconsistent:
        return False, [], 0
    if m == 0:
        return True, [], 0

    eng = _CutEngine(n, alg)
    n_words = alg.n_words

    # 1. Lift known root constants
    const_hi: list[int | None] = [None] * n
    const_lo: list[int | None] = [None] * n
    for v in range(n):
        val = alg.fixed[v]
        cid = alg.const_lemma_id[v]
        if val is not None and cid is not None:
            const_hi[v] = eng.lift_const(v, val, cid, True)
            const_lo[v] = eng.lift_const(v, val, cid, False)

    # 1b. Cross-lens F2 -> Z bridge
    equiv_pairs: list[tuple[int, int, int]] = []
    tail_buckets: dict[tuple[tuple[int, ...], int], list[tuple[int, int]]] = {}
    for pcol in alg.pivot_cols:
        if alg.fixed[pcol] is not None:
            continue
        prow = alg.pivots.get(pcol)
        if prow is None:
            continue
        tail = prow.mask ^ (1 << pcol)
        tail_pop = tail.bit_count()
        if tail_pop == 0:
            continue
        if tail_pop == 1 and (prow.rhs & 1) == 0:
            ov = tail.bit_length() - 1
            if alg.fixed[ov] is None:
                equiv_pairs.append((pcol, ov, prow.lemma_id))
        else:
            tail_words = tuple((tail >> (w * 64)) & MASK64 for w in range(n_words))
            tail_buckets.setdefault((tail_words, prow.rhs & 1), []).append(
                (pcol, prow.lemma_id)
            )

    for tk in sorted(tail_buckets.keys()):
        group = tail_buckets[tk]
        if len(group) >= 2:
            rep_p, rep_lid = group[0]
            for pk, lid_k in group[1:]:
                if alg.record_proof:
                    alg.proof_steps.append(
                        {"kind": "F2Xor", "lhs": rep_lid, "rhs": lid_k}
                    )
                    new_lid = alg.next_lemma_id
                    alg.next_lemma_id += 1
                else:
                    new_lid = 0
                equiv_pairs.append((pk, rep_p, new_lid))

    equiv_map: list[tuple[int, int, int] | None] = [None] * n
    for u, v, eq_id in equiv_pairs:
        r_uv = eng.lift_equiv(eq_id, u, v, True)
        r_vu = eng.lift_equiv(eq_id, u, v, False)
        equiv_map[u] = (v, r_uv, r_vu)

    # 2. Lift raw clauses into Z equalities + pairwise conflict edges
    eqs: list[_IntEquality] = []
    seen_eqs: set[tuple[tuple[tuple[int, int], ...], int]] = set()
    conflict_edge_row: dict[tuple[int, int], int] = {}
    conflict_adj: list[set[int]] = [set() for _ in range(n)]

    for c_idx in range(m):
        a, b, c = clauses[c_idx]
        up = eng.lift_clause(clauses, c_idx, True)
        lo = eng.lift_clause(clauses, c_idx, False)

        if a != b and a != c and b != c:
            for u, v, w in ((a, b, c), (a, c, b), (b, c, a)):
                if alg.fixed[u] is None and alg.fixed[v] is None:
                    eu = equiv_map[u]
                    ev = equiv_map[v]
                    cu = eu[0] if eu is not None else u
                    cv = ev[0] if ev is not None else v
                    if cu == cv:
                        continue
                    key = (cu, cv) if cu < cv else (cv, cu)
                    if key not in conflict_edge_row:
                        box_w = eng.get_box_lo(w)
                        pr = [up, box_w]
                        pm = [1, 1]
                        if eu is not None:
                            pr.append(eu[2])
                            pm.append(1)
                        if ev is not None:
                            pr.append(ev[2])
                            pm.append(1)
                        erow = eng.apply_cut(pr, pm, 1)
                        if erow is not None:
                            conflict_edge_row[key] = erow
                            conflict_adj[key[0]].add(key[1])
                            conflict_adj[key[1]].add(key[0])

        p_up = [up]
        m_up = [1]
        p_lo = [lo]
        m_lo = [1]
        row_terms = sorted(eng.rows[up].lhs.items())
        needs_subst = False
        for v, coeff in row_terms:
            clo = const_lo[v]
            chi = const_hi[v]
            if clo is not None and chi is not None:
                needs_subst = True
                p_up.append(clo)
                m_up.append(coeff)
                p_lo.append(chi)
                m_lo.append(coeff)
            else:
                ev = equiv_map[v]
                if ev is not None:
                    needs_subst = True
                    p_up.append(ev[2])
                    m_up.append(coeff)
                    p_lo.append(ev[1])
                    m_lo.append(coeff)
        if needs_subst:
            u2 = eng.apply_cut(p_up, m_up, 1)
            l2 = eng.apply_cut(p_lo, m_lo, 1)
            if u2 is not None and l2 is not None:
                up = u2
                lo = l2

        if not eng.rows[up].lhs and eng.rows[up].rhs < 0:
            eng.emit_contradiction(up)
            return False, [], eng.num_cuts
        if not eng.rows[lo].lhs and eng.rows[lo].rhs < 0:
            eng.emit_contradiction(lo)
            return False, [], eng.num_cuts

        coeffs = dict(eng.rows[up].lhs)
        if coeffs:
            eq_key = (tuple(sorted(coeffs.items())), eng.rows[up].rhs)
            if eq_key not in seen_eqs:
                seen_eqs.add(eq_key)
                eqs.append(_IntEquality(up, lo, coeffs, True))

    # 3. Bounded Z-linear equality chain elimination
    for _pass in range(n):
        var_eqs: list[list[int]] = [[] for _ in range(n)]
        for ei, eq in enumerate(eqs):
            if not eq.active:
                continue
            for v in eq.coeffs:
                var_eqs[v].append(ei)

        eliminated_any = False
        for v in range(n):
            if len(var_eqs[v]) != 2:
                continue
            e1, e2 = var_eqs[v][0], var_eqs[v][1]
            if not eqs[e1].active or not eqs[e2].active:
                continue
            c1 = eqs[e1].coeffs.get(v, 0)
            c2 = eqs[e2].coeffs.get(v, 0)
            if abs(c1) != 1 or abs(c2) != 1:
                continue
            if len(eqs[e1].coeffs) + len(eqs[e2].coeffs) > 64:
                continue
            if any(len(var_eqs[u]) == 1 for u in eqs[e1].coeffs if u != v) or any(
                len(var_eqs[u]) == 1 for u in eqs[e2].coeffs if u != v
            ):
                continue

            if c1 == c2:
                p_up = [eqs[e2].upper_id, eqs[e1].lower_id]
                p_lo = [eqs[e2].lower_id, eqs[e1].upper_id]
            else:
                p_up = [eqs[e2].upper_id, eqs[e1].upper_id]
                p_lo = [eqs[e2].lower_id, eqs[e1].lower_id]

            new_up = eng.apply_cut(p_up, [1, 1], 1)
            new_lo = eng.apply_cut(p_lo, [1, 1], 1)
            if new_up is not None and new_lo is not None:
                if not eng.rows[new_up].lhs and eng.rows[new_up].rhs < 0:
                    eng.emit_contradiction(new_up)
                    return False, [], eng.num_cuts
                if not eng.rows[new_lo].lhs and eng.rows[new_lo].rhs < 0:
                    eng.emit_contradiction(new_lo)
                    return False, [], eng.num_cuts
                new_coeffs = dict(eng.rows[new_up].lhs)
                eqs[e1].active = False
                eqs[e2].active = False
                if new_coeffs:
                    eqs.append(_IntEquality(new_up, new_lo, new_coeffs, True))
                eliminated_any = True
                break
        if not eliminated_any:
            break

    # 4. Conflict-graph maximal cliques -> divisor-2 Gomory-Chvatal cuts
    raw_3clauses: set[tuple[int, int, int]] = set()
    for a, b, c in clauses:
        ca = equiv_map[a][0] if equiv_map[a] is not None else a  # type: ignore[index]
        cb = equiv_map[b][0] if equiv_map[b] is not None else b  # type: ignore[index]
        cc = equiv_map[c][0] if equiv_map[c] is not None else c  # type: ignore[index]
        s3 = tuple(sorted((ca, cb, cc)))
        raw_3clauses.add((s3[0], s3[1], s3[2]))

    clique_rows: list[tuple[list[int], int]] = []
    seen_cliques: set[tuple[int, ...]] = set()
    seeds = sorted(
        (v for v in range(n) if len(conflict_adj[v]) >= 2),
        key=lambda v: (-len(conflict_adj[v]), v),
    )

    cand_cliques: list[list[int]] = []
    for seed in seeds:
        clique = [seed]
        seed_nbrs = conflict_adj[seed]
        cands = [
            (u, len(conflict_adj[u] & seed_nbrs))
            for u in seed_nbrs
        ]
        cands.sort(key=lambda item: (-item[1], -len(conflict_adj[item[0]]), item[0]))
        for u, _common in cands:
            u_nbrs = conflict_adj[u]
            if all(w in u_nbrs for w in clique):
                clique.append(u)
        if len(clique) < 3:
            continue
        clique.sort()
        if len(clique) == 3 and (clique[0], clique[1], clique[2]) in raw_3clauses:
            continue
        ckey = tuple(clique)
        if ckey not in seen_cliques:
            seen_cliques.add(ckey)
            cand_cliques.append(clique)

    cand_cliques.sort(key=lambda c: (-len(c), c))
    covered_in_clique = [False] * n
    for clique in cand_cliques:
        if any(covered_in_clique[v] for v in clique):
            continue
        r = len(clique)
        s_rows = [0]
        ok = True
        for k in range(1, r):
            erow = conflict_edge_row.get((clique[0], clique[k]))
            if erow is not None:
                s_rows.append(erow)
            else:
                ok = False
                break
        if not ok:
            continue
        for t in range(2, r):
            prev_row = s_rows[t - 1]
            next_s = list(s_rows)
            for k in range(t, r):
                erow = conflict_edge_row.get((clique[t - 1], clique[k]))
                if erow is None:
                    ok = False
                    break
                cut_row = eng.apply_cut([prev_row, s_rows[k], erow], [1, 1, 1], 2)
                if cut_row is None:
                    ok = False
                    break
                next_s[k] = cut_row
            if not ok:
                break
            s_rows = next_s
        if ok:
            final_clique_row = s_rows[r - 1]
            for v in clique:
                covered_in_clique[v] = True
            clique_rows.append((clique, final_clique_row))

    # 5. General global counting cancellation (bipartite BFS)
    lower_bounds: list[tuple[list[int], int, int]] = []
    for eq in eqs:
        if not eq.active:
            continue
        for rid in (eq.lower_id, eq.upper_id):
            lrow = eng.rows[rid]
            if (
                lrow.rhs <= -1
                and all(c == -1 for c in lrow.lhs.values())
                and all(covered_in_clique[v] for v in lrow.lhs.keys())
            ):
                lower_bounds.append((sorted(lrow.lhs.keys()), rid, -lrow.rhs))

    if clique_rows and lower_bounds:
        var_to_cliques: list[list[int]] = [[] for _ in range(n)]
        for ci, (cvars, _rid) in enumerate(clique_rows):
            for v in cvars:
                var_to_cliques[v].append(ci)
        var_to_lbs: list[list[int]] = [[] for _ in range(n)]
        for li, (lvars, _rid, _cap) in enumerate(lower_bounds):
            for v in lvars:
                var_to_lbs[v].append(li)

        visited_lb = [False] * len(lower_bounds)
        visited_clq = [False] * len(clique_rows)
        for start_lb in range(len(lower_bounds)):
            if visited_lb[start_lb]:
                continue
            comp_lbs: list[int] = []
            comp_clqs: list[int] = []
            q_lb = [start_lb]
            visited_lb[start_lb] = True

            while q_lb:
                li = q_lb.pop()
                comp_lbs.append(li)
                for v in lower_bounds[li][0]:
                    for ci in var_to_cliques[v]:
                        if not visited_clq[ci]:
                            visited_clq[ci] = True
                            comp_clqs.append(ci)
                            for u in clique_rows[ci][0]:
                                for li2 in var_to_lbs[u]:
                                    if not visited_lb[li2]:
                                        visited_lb[li2] = True
                                        q_lb.append(li2)

            if not comp_clqs:
                continue

            net: dict[int, int] = {}
            parent_rows: list[int] = []
            multipliers: list[int] = []
            rhs_balance = 0
            for ci in comp_clqs:
                rid = clique_rows[ci][1]
                parent_rows.append(rid)
                multipliers.append(1)
                row = eng.rows[rid]
                for v, c in row.lhs.items():
                    net[v] = net.get(v, 0) + c
                rhs_balance += row.rhs
            for li in comp_lbs:
                rid = lower_bounds[li][1]
                parent_rows.append(rid)
                multipliers.append(1)
                row = eng.rows[rid]
                for v, c in row.lhs.items():
                    net[v] = net.get(v, 0) + c
                rhs_balance += row.rhs

            extra_rhs = sum(-c for c in net.values() if c < 0)
            if rhs_balance + extra_rhs <= -1:
                for v, c in sorted(net.items()):
                    if c > 0:
                        parent_rows.append(eng.get_box_lo(v))
                        multipliers.append(c)
                    elif c < 0:
                        parent_rows.append(eng.get_box_hi(v))
                        multipliers.append(-c)
                final_row = eng.apply_cut(parent_rows, multipliers, 1)
                if final_row is not None:
                    if not eng.rows[final_row].lhs and eng.rows[final_row].rhs <= -1:
                        eng.emit_contradiction(final_row)
                        return False, [], eng.num_cuts

    # 6. Extract newly derived integer unit bounds
    forced: list[tuple[int, int]] = []
    for row in eng.rows:
        if len(row.lhs) == 1:
            v, c = next(iter(row.lhs.items()))
            if alg.fixed[v] is not None:
                continue
            if c > 0 and row.rhs <= 0:
                forced.append((v, 0))
            elif c < 0 and row.rhs <= c:
                forced.append((v, 1))
    forced = sorted(set(forced))
    return True, forced, eng.num_cuts


# ---------------------------------------------------------------------------
# 6. 1-in-3 Survey Propagation + Nogoods + WalkSAT (`rust_layer2/src/sp.rs`)
# ---------------------------------------------------------------------------


def _splitmix64_next(state: int) -> tuple[int, int]:
    state = (state + 0x9E3779B97F4A7C15) & MASK64
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    z ^= z >> 31
    return state, z


class NogoodStore:
    """Exact mirror of `rust_layer2/src/sp.rs::NogoodStore`."""

    def __init__(self, n: int) -> None:
        self.repulse_0 = [1.0] * n
        self.repulse_1 = [1.0] * n
        self.failed_prefixes: list[list[tuple[int, int]]] = []
        self.nogood_clauses: list[list[tuple[int, int]]] = []

    def add_nogood_clause(self, clause: list[tuple[int, int]]) -> None:
        if not clause or len(clause) > 3 or len(self.nogood_clauses) >= 256:
            return
        norm = sorted(set(clause))
        if norm not in self.nogood_clauses:
            self.nogood_clauses.append(norm)

    def find_unit_propagation(self, fixed: Sequence[int | None]) -> tuple[int, int] | None:
        for ng in self.nogood_clauses:
            unfixed_lit: tuple[int, int] | None = None
            all_others_match = True
            for v, forb in ng:
                fv = fixed[v]
                if fv is not None:
                    if fv != forb:
                        all_others_match = False
                        break
                else:
                    if unfixed_lit is not None:
                        all_others_match = False
                        break
                    unfixed_lit = (v, forb)
            if all_others_match and unfixed_lit is not None:
                return (unfixed_lit[0], unfixed_lit[1] ^ 1)
        return None

    def record_conflict(self, clamps: Sequence[tuple[int, int]]) -> None:
        if not clamps:
            return
        for offset, (v, val) in enumerate(reversed(clamps[-3:])):
            if offset == 0:
                decay = 0.45
            elif offset == 1:
                decay = 0.72
            else:
                decay = 0.85
            if val == 0:
                self.repulse_0[v] = max(self.repulse_0[v] * decay, 0.05)
            else:
                self.repulse_1[v] = max(self.repulse_1[v] * decay, 0.05)
        prefix_len = min(len(clamps), 4)
        self.failed_prefixes.append(list(clamps[:prefix_len]))

    def would_repeat_failed(
        self,
        current_clamps: Sequence[tuple[int, int]],
        v: int,
        val: int,
    ) -> bool:
        cur_len = len(current_clamps)
        next_len = cur_len + 1
        target = (v, val)
        for pref in self.failed_prefixes:
            if len(pref) == next_len and pref[-1] == target:
                ok = True
                for i in range(cur_len):
                    if pref[i] != current_clamps[i]:
                        ok = False
                        break
                if ok:
                    return True
        return False


class SpWorkspace:
    """Exact mirror of `rust_layer2/src/sp.rs::SpWorkspace`."""

    def __init__(self, n: int, m: int) -> None:
        self.n = n
        self.m = m
        self.u0: list[list[float]] = [[0.0, 0.0, 0.0] for _ in range(m)]
        self.u1: list[list[float]] = [[0.0, 0.0, 0.0] for _ in range(m)]
        self.p0: list[float] = [0.0] * n
        self.p1: list[float] = [0.0] * n
        self.p_star: list[float] = [1.0] * n
        self.prod_not1: list[float] = [1.0] * n
        self.prod_not0: list[float] = [1.0] * n
        self.prod_star: list[float] = [1.0] * n

    def init_surveys(self, restart_idx: int) -> None:
        state = (0x517CC1B727220A95 + ((restart_idx * 0x9E3779B97F4A7C15) & MASK64)) & MASK64
        scale = 1.0 / float(1 << 53)
        u0 = self.u0
        u1 = self.u1
        for c in range(self.m):
            u0c = u0[c]
            u1c = u1[c]
            for s in range(3):
                state, z1 = _splitmix64_next(state)
                a = 0.05 + 0.25 * float(z1 >> 11) * scale
                state, z2 = _splitmix64_next(state)
                b = 0.05 + 0.15 * float(z2 >> 11) * scale
                u0c[s] = a
                u1c[s] = b

    def run_sp(
        self,
        clauses: Sequence[tuple[int, int, int]],
        fixed: Sequence[int | None],
        nogoods: NogoodStore,
        max_sweeps: int,
        deadline: float | None = None,
    ) -> int:
        damping = 0.65
        one_minus_damp = 1.0 - damping
        eps = 1e-12
        tol = 1e-4
        sweeps_done = 0
        n = self.n
        u0 = self.u0
        u1 = self.u1
        rep0 = nogoods.repulse_0
        rep1 = nogoods.repulse_1

        # Pre-filter unsatisfied clauses once (fixed[] is invariant across SP sweeps)
        active_clauses: list[tuple[int, int, int, int, bool, bool, bool, int | None, int | None, int | None]] = []
        for c_idx, (a, b, c) in enumerate(clauses):
            fa = fixed[a]
            fb = fixed[b]
            fc = fixed[c]
            if fa == 1 or fb == 1 or fc == 1:
                u0[c_idx] = [0.0, 0.0, 0.0]
                u1[c_idx] = [0.0, 0.0, 0.0]
                continue
            active_clauses.append(
                (c_idx, a, b, c, fa is None, fb is None, fc is None, fa, fb, fc)
            )

        for sweep in range(max_sweeps):
            if deadline is not None and time.perf_counter() >= deadline:
                break
            sweeps_done = sweep + 1
            prod_not1 = [1.0] * n
            prod_not0 = [1.0] * n
            prod_star = [1.0] * n

            for c_idx, a, b, c, ua, ub, uc, _fa, _fb, _fc in active_clauses:
                u0c = u0[c_idx]
                u1c = u1[c_idx]
                if ua:
                    su0 = u0c[0]
                    su1 = u1c[0]
                    w1 = 1.0 - su1
                    w0 = 1.0 - su0
                    ws = 1.0 - su0 - su1
                    prod_not1[a] *= w1 if w1 > eps else eps
                    prod_not0[a] *= w0 if w0 > eps else eps
                    prod_star[a] *= ws if ws > eps else eps
                if ub:
                    su0 = u0c[1]
                    su1 = u1c[1]
                    w1 = 1.0 - su1
                    w0 = 1.0 - su0
                    ws = 1.0 - su0 - su1
                    prod_not1[b] *= w1 if w1 > eps else eps
                    prod_not0[b] *= w0 if w0 > eps else eps
                    prod_star[b] *= ws if ws > eps else eps
                if uc:
                    su0 = u0c[2]
                    su1 = u1c[2]
                    w1 = 1.0 - su1
                    w0 = 1.0 - su0
                    ws = 1.0 - su0 - su1
                    prod_not1[c] *= w1 if w1 > eps else eps
                    prod_not0[c] *= w0 if w0 > eps else eps
                    prod_star[c] *= ws if ws > eps else eps

            max_diff = 0.0
            for c_idx, a, b, c, ua, ub, uc, fa, fb, fc in active_clauses:
                u0c = u0[c_idx]
                u1c = u1[c_idx]

                if ua:
                    su0 = u0c[0]
                    su1 = u1c[0]
                    d1 = 1.0 - su1
                    d0 = 1.0 - su0
                    ds = 1.0 - su0 - su1
                    p_n1 = prod_not1[a] / (d1 if d1 > eps else eps)
                    p_n0 = prod_not0[a] / (d0 if d0 > eps else eps)
                    p_st = prod_star[a] / (ds if ds > eps else eps)
                    w0 = (p_n1 - p_st) * rep0[a] if p_n1 > p_st else 0.0
                    w1 = (p_n0 - p_st) * rep1[a] if p_n0 > p_st else 0.0
                    ws = p_st if p_st > eps else eps
                    z = w0 + w1 + ws
                    pi0_0, pi1_0, pis_0 = w0 / z, w1 / z, ws / z
                elif fa == 0:
                    pi0_0, pi1_0, pis_0 = 1.0, 0.0, 0.0
                else:
                    pi0_0, pi1_0, pis_0 = 0.0, 1.0, 0.0

                if ub:
                    su0 = u0c[1]
                    su1 = u1c[1]
                    d1 = 1.0 - su1
                    d0 = 1.0 - su0
                    ds = 1.0 - su0 - su1
                    p_n1 = prod_not1[b] / (d1 if d1 > eps else eps)
                    p_n0 = prod_not0[b] / (d0 if d0 > eps else eps)
                    p_st = prod_star[b] / (ds if ds > eps else eps)
                    w0 = (p_n1 - p_st) * rep0[b] if p_n1 > p_st else 0.0
                    w1 = (p_n0 - p_st) * rep1[b] if p_n0 > p_st else 0.0
                    ws = p_st if p_st > eps else eps
                    z = w0 + w1 + ws
                    pi0_1, pi1_1, pis_1 = w0 / z, w1 / z, ws / z
                elif fb == 0:
                    pi0_1, pi1_1, pis_1 = 1.0, 0.0, 0.0
                else:
                    pi0_1, pi1_1, pis_1 = 0.0, 1.0, 0.0

                if uc:
                    su0 = u0c[2]
                    su1 = u1c[2]
                    d1 = 1.0 - su1
                    d0 = 1.0 - su0
                    ds = 1.0 - su0 - su1
                    p_n1 = prod_not1[c] / (d1 if d1 > eps else eps)
                    p_n0 = prod_not0[c] / (d0 if d0 > eps else eps)
                    p_st = prod_star[c] / (ds if ds > eps else eps)
                    w0 = (p_n1 - p_st) * rep0[c] if p_n1 > p_st else 0.0
                    w1 = (p_n0 - p_st) * rep1[c] if p_n0 > p_st else 0.0
                    ws = p_st if p_st > eps else eps
                    z = w0 + w1 + ws
                    pi0_2, pi1_2, pis_2 = w0 / z, w1 / z, ws / z
                elif fc == 0:
                    pi0_2, pi1_2, pis_2 = 1.0, 0.0, 0.0
                else:
                    pi0_2, pi1_2, pis_2 = 0.0, 1.0, 0.0

                if ua:
                    raw_u1 = pi0_1 * pi0_2
                    raw_u0 = pi1_1 * (pi0_2 + pis_2) + pi1_2 * (pi0_1 + pis_1)
                    raw_us = pi0_1 * pis_2 + pis_1 * pi0_2 + pis_1 * pis_2
                    norm = raw_u1 + raw_u0 + raw_us
                    if norm < eps:
                        norm = eps
                    new_u0 = raw_u0 / norm
                    if new_u0 < 0.0:
                        new_u0 = 0.0
                    elif new_u0 > 1.0 - 1e-9:
                        new_u0 = 1.0 - 1e-9
                    hi_u1 = 1.0 - new_u0 - 1e-9
                    if hi_u1 < 0.0:
                        hi_u1 = 0.0
                    new_u1 = raw_u1 / norm
                    if new_u1 < 0.0:
                        new_u1 = 0.0
                    elif new_u1 > hi_u1:
                        new_u1 = hi_u1
                    old_u0 = u0c[0]
                    old_u1 = u1c[0]
                    upd_u0 = damping * new_u0 + one_minus_damp * old_u0
                    upd_u1 = damping * new_u1 + one_minus_damp * old_u1
                    d0_diff = abs(upd_u0 - old_u0)
                    d1_diff = abs(upd_u1 - old_u1)
                    if d0_diff > max_diff:
                        max_diff = d0_diff
                    if d1_diff > max_diff:
                        max_diff = d1_diff
                    u0c[0] = upd_u0
                    u1c[0] = upd_u1

                if ub:
                    raw_u1 = pi0_0 * pi0_2
                    raw_u0 = pi1_0 * (pi0_2 + pis_2) + pi1_2 * (pi0_0 + pis_0)
                    raw_us = pi0_0 * pis_2 + pis_0 * pi0_2 + pis_0 * pis_2
                    norm = raw_u1 + raw_u0 + raw_us
                    if norm < eps:
                        norm = eps
                    new_u0 = raw_u0 / norm
                    if new_u0 < 0.0:
                        new_u0 = 0.0
                    elif new_u0 > 1.0 - 1e-9:
                        new_u0 = 1.0 - 1e-9
                    hi_u1 = 1.0 - new_u0 - 1e-9
                    if hi_u1 < 0.0:
                        hi_u1 = 0.0
                    new_u1 = raw_u1 / norm
                    if new_u1 < 0.0:
                        new_u1 = 0.0
                    elif new_u1 > hi_u1:
                        new_u1 = hi_u1
                    old_u0 = u0c[1]
                    old_u1 = u1c[1]
                    upd_u0 = damping * new_u0 + one_minus_damp * old_u0
                    upd_u1 = damping * new_u1 + one_minus_damp * old_u1
                    d0_diff = abs(upd_u0 - old_u0)
                    d1_diff = abs(upd_u1 - old_u1)
                    if d0_diff > max_diff:
                        max_diff = d0_diff
                    if d1_diff > max_diff:
                        max_diff = d1_diff
                    u0c[1] = upd_u0
                    u1c[1] = upd_u1

                if uc:
                    raw_u1 = pi0_0 * pi0_1
                    raw_u0 = pi1_0 * (pi0_1 + pis_1) + pi1_1 * (pi0_0 + pis_0)
                    raw_us = pi0_0 * pis_1 + pis_0 * pi0_1 + pis_0 * pis_1
                    norm = raw_u1 + raw_u0 + raw_us
                    if norm < eps:
                        norm = eps
                    new_u0 = raw_u0 / norm
                    if new_u0 < 0.0:
                        new_u0 = 0.0
                    elif new_u0 > 1.0 - 1e-9:
                        new_u0 = 1.0 - 1e-9
                    hi_u1 = 1.0 - new_u0 - 1e-9
                    if hi_u1 < 0.0:
                        hi_u1 = 0.0
                    new_u1 = raw_u1 / norm
                    if new_u1 < 0.0:
                        new_u1 = 0.0
                    elif new_u1 > hi_u1:
                        new_u1 = hi_u1
                    old_u0 = u0c[2]
                    old_u1 = u1c[2]
                    upd_u0 = damping * new_u0 + one_minus_damp * old_u0
                    upd_u1 = damping * new_u1 + one_minus_damp * old_u1
                    d0_diff = abs(upd_u0 - old_u0)
                    d1_diff = abs(upd_u1 - old_u1)
                    if d0_diff > max_diff:
                        max_diff = d0_diff
                    if d1_diff > max_diff:
                        max_diff = d1_diff
                    u0c[2] = upd_u0
                    u1c[2] = upd_u1

            self.prod_not1 = prod_not1
            self.prod_not0 = prod_not0
            self.prod_star = prod_star

            if max_diff < tol:
                break

        # 3. Compute final global variable cavity biases
        p0 = self.p0
        p1 = self.p1
        p_star = self.p_star
        prod_not1 = self.prod_not1
        prod_not0 = self.prod_not0
        prod_star = self.prod_star
        for v in range(n):
            fv = fixed[v]
            if fv == 0:
                p0[v] = 1.0
                p1[v] = 0.0
                p_star[v] = 0.0
            elif fv is not None:
                p0[v] = 0.0
                p1[v] = 1.0
                p_star[v] = 0.0
            else:
                pn1 = prod_not1[v]
                pn0 = prod_not0[v]
                pst = prod_star[v]
                w0 = (pn1 - pst) * rep0[v] if pn1 > pst else 0.0
                w1 = (pn0 - pst) * rep1[v] if pn0 > pst else 0.0
                ws = pst if pst > eps else eps
                z = w0 + w1 + ws
                p0[v] = w0 / z
                p1[v] = w1 / z
                p_star[v] = ws / z

        # 4. Inject learned binary/ternary nogood cavity repulsion into marginals
        for ng in nogoods.nogood_clauses:
            if len(ng) < 2:
                continue
            already_avoided = False
            for v, forb in ng:
                fv = fixed[v]
                if fv is not None and fv != forb:
                    already_avoided = True
                    break
            if already_avoided:
                continue
            for idx, (v, forb) in enumerate(ng):
                if fixed[v] is not None:
                    continue
                other_forb_prob = 1.0
                for j, (u, u_forb) in enumerate(ng):
                    if j == idx:
                        continue
                    pu = p1[u] if u_forb == 1 else p0[u]
                    if pu < 0.05:
                        pu = 0.05
                    other_forb_prob *= pu
                penalty = 1.0 - 0.8 * other_forb_prob
                if penalty < 0.15:
                    penalty = 0.15
                elif penalty > 1.0:
                    penalty = 1.0
                if forb == 1:
                    p1[v] *= penalty
                else:
                    p0[v] *= penalty
                z = p0[v] + p1[v] + p_star[v]
                if z < eps:
                    z = eps
                p0[v] /= z
                p1[v] /= z
                p_star[v] /= z

        return sweeps_done

    def greedy_round(self, inc: RustIncidence, fixed: Sequence[int | None]) -> list[int]:
        n = self.n
        m = self.m
        cand = [0] * n
        clause_hits = [0] * m
        var_clauses = inc.var_clauses

        for i in range(n):
            if fixed[i] == 1:
                cand[i] = 1
                for c_idx, mult in var_clauses[i]:
                    clause_hits[c_idx] = min(255, clause_hits[c_idx] + mult)

        p1 = self.p1
        p0 = self.p0
        order = sorted(range(n), key=lambda v: (-(p1[v] - p0[v]), v))

        for v in order:
            if fixed[v] is not None:
                continue
            can_set = True
            for c_idx, mult in var_clauses[v]:
                if mult > 1 or clause_hits[c_idx] > 0:
                    can_set = False
                    break
            if can_set:
                cand[v] = 1
                for c_idx, mult in var_clauses[v]:
                    clause_hits[c_idx] = min(255, clause_hits[c_idx] + mult)

        return cand

    def pick_frozen_clamp(
        self,
        active_vars: Sequence[int],
        inc: RustIncidence,
        nogoods: NogoodStore,
        current_clamps: Sequence[tuple[int, int]],
    ) -> tuple[int, int] | None:
        best_v = -1
        best_val = 0
        best_score = -1.0
        p0 = self.p0
        p1 = self.p1
        p_star = self.p_star
        degrees = inc.degrees

        for v in active_vars:
            vp0 = p0[v]
            vp1 = p1[v]
            vps = p_star[v]
            polarization = abs(vp1 - vp0)
            frozen_weight = max(0.05, 1.0 - 0.75 * vps)
            deg_bonus = 1.0 + 0.25 * math.log1p(degrees[v])
            pref_val = 1 if vp1 >= vp0 else 0
            score = (polarization + 1e-3) * frozen_weight * deg_bonus

            if nogoods.would_repeat_failed(current_clamps, v, pref_val):
                alt = pref_val ^ 1
                if nogoods.would_repeat_failed(current_clamps, v, alt):
                    score *= 0.01
                else:
                    pref_val = alt
                    score *= 0.75

            if best_v == -1 or score > best_score:
                best_v = v
                best_val = pref_val
                best_score = score

        if best_v == -1:
            return None
        return best_v, best_val

    def walksat_island_polish(
        self,
        clauses: Sequence[tuple[int, int, int]],
        inc: RustIncidence,
        fixed: Sequence[int | None],
        seed: int,
    ) -> list[int] | None:
        n = self.n
        m = self.m
        assign = self.greedy_round(inc, fixed)
        hits = [0] * m
        unsat_list: list[int] = []
        unsat_pos = [-1] * m

        for c_idx, (a, b, c) in enumerate(clauses):
            h = assign[a] + assign[b] + assign[c]
            hits[c_idx] = h
            if h != 1:
                unsat_pos[c_idx] = len(unsat_list)
                unsat_list.append(c_idx)

        if not unsat_list:
            return assign

        max_flips = max(8 * n, 200)
        rng = (0x243F6A8885A308D3 ^ ((seed * 0x9E3779B97F4A7C15) & MASK64)) & MASK64
        var_clauses = inc.var_clauses

        for _step in range(max_flips):
            if not unsat_list:
                return assign
            rng, r1 = _splitmix64_next(rng)
            c_idx = unsat_list[r1 % len(unsat_list)]
            cl = clauses[c_idx]

            free_lits: list[int] = []
            for v in cl:
                if fixed[v] is None and v not in free_lits:
                    free_lits.append(v)
            n_free = len(free_lits)
            if n_free == 0:
                return None

            rng, r2 = _splitmix64_next(rng)
            if (r2 & 3) == 0:
                rng, r3 = _splitmix64_next(rng)
                chosen = free_lits[r3 % n_free]
            else:
                best_v = free_lits[0]
                best_delta = 1 << 30
                for v in free_lits:
                    old_val = assign[v]
                    delta = 0
                    for ci, mult in var_clauses[v]:
                        old_h = hits[ci]
                        if old_val == 0:
                            new_h = min(255, old_h + mult)
                        else:
                            new_h = max(0, old_h - mult)
                        was_sat = old_h == 1
                        now_sat = new_h == 1
                        if was_sat and not now_sat:
                            delta += 1
                        elif not was_sat and now_sat:
                            delta -= 1
                    if delta < best_delta:
                        best_delta = delta
                        best_v = v
                chosen = best_v

            old_val = assign[chosen]
            assign[chosen] = old_val ^ 1
            for ci, mult in var_clauses[chosen]:
                old_h = hits[ci]
                if old_val == 0:
                    new_h = min(255, old_h + mult)
                else:
                    new_h = max(0, old_h - mult)
                hits[ci] = new_h
                was_unsat = unsat_pos[ci] != -1
                now_unsat = new_h != 1
                if was_unsat and not now_unsat:
                    pos = unsat_pos[ci]
                    last = unsat_list.pop()
                    if pos < len(unsat_list):
                        unsat_list[pos] = last
                        unsat_pos[last] = pos
                    unsat_pos[ci] = -1
                elif not was_unsat and now_unsat:
                    unsat_pos[ci] = len(unsat_list)
                    unsat_list.append(ci)

        return assign if not unsat_list else None


# ---------------------------------------------------------------------------
# 7. Independent Proof-Carrying UNSAT Verifier (`rust_layer2/src/verifier.rs`)
# ---------------------------------------------------------------------------


def _is_const_eq(mask: int, rhs: int, v: int, val: int) -> bool:
    return rhs == val and mask == (1 << v)


def _is_pair_eq(mask: int, rhs: int, u: int, v: int, target_rhs: int) -> bool:
    return u != v and rhs == target_rhs and mask == ((1 << u) | (1 << v))


def _verify_subproof_with_assumptions(
    n: int,
    clauses: Sequence[tuple[int, int, int]],
    assumed_consts: list[tuple[int, int]],
    sub_steps: list[dict[str, Any]],
) -> tuple[bool, str]:
    lin_lemmas: list[tuple[int, int]] = [(1 << v, val & 1) for v, val in assumed_consts]
    ann = [0] * n
    derived = False

    for idx, step in enumerate(sub_steps):
        kind = step["kind"]
        if kind == "ClauseF2Axiom":
            c_idx = step["c_idx"]
            a, b, c = clauses[c_idx]
            mask = (1 << a) ^ (1 << b) ^ (1 << c)
            rhs = 1
            if mask == 0 and rhs == 1:
                derived = True
            lin_lemmas.append((mask, rhs))
        elif kind == "F2Xor":
            lhs_id = step["lhs"]
            rhs_id = step["rhs"]
            if lhs_id >= len(lin_lemmas) or rhs_id >= len(lin_lemmas):
                return False, f"substep {idx}: bad F2Xor"
            lm, lr = lin_lemmas[lhs_id]
            rm, rr = lin_lemmas[rhs_id]
            nm, nr = lm ^ rm, lr ^ rr
            if nm == 0 and nr == 1:
                derived = True
            lin_lemmas.append((nm, nr))
        elif kind == "ClauseAnnihilator":
            c_idx, u, v = step["c_idx"], step["u"], step["v"]
            cl = clauses[c_idx]
            if u == v or u not in cl or v not in cl:
                return False, f"substep {idx}: bad ClauseAnnihilator"
            ann[u] |= 1 << v
            ann[v] |= 1 << u
        elif kind == "DupLiteralZero":
            c_idx, v = step["c_idx"], step["v"]
            if clauses[c_idx].count(v) < 2:
                return False, f"substep {idx}: bad DupLiteralZero"
            lin_lemmas.append((1 << v, 0))
        elif kind == "TripleLiteralContradiction":
            c_idx = step["c_idx"]
            a, b, c = clauses[c_idx]
            if not (a == b == c):
                return False, f"substep {idx}: bad TripleLiteralContradiction"
            derived = True
            lin_lemmas.append((0, 1))
        elif kind == "EquivAnnihilatorZero":
            eq_id, u, v = step["eq_id"], step["u"], step["v"]
            if eq_id >= len(lin_lemmas) or not _is_pair_eq(*lin_lemmas[eq_id], u, v, 0):
                return False, f"substep {idx}: bad EquivAnnihilatorZero eq_id"
            if not ((ann[u] >> v) & 1):
                return False, f"substep {idx}: missing ann in EquivAnnihilatorZero"
            lin_lemmas.append((1 << u, 0))
        elif kind == "ConstOneAnnihilator":
            cid, u, v = step["const_id"], step["u"], step["v"]
            if cid >= len(lin_lemmas) or not _is_const_eq(*lin_lemmas[cid], u, 1):
                return False, f"substep {idx}: bad ConstOneAnnihilator const"
            if not ((ann[u] >> v) & 1):
                return False, f"substep {idx}: missing ann in ConstOneAnnihilator"
            lin_lemmas.append((1 << v, 0))
        elif kind == "SubstAnnihilator":
            eq_id, u, v, w = step["eq_id"], step["u"], step["v"], step["w"]
            if eq_id >= len(lin_lemmas) or not _is_pair_eq(*lin_lemmas[eq_id], u, v, 0):
                return False, f"substep {idx}: bad SubstAnnihilator eq_id"
            if not ((ann[u] >> w) & 1):
                return False, f"substep {idx}: missing ann in SubstAnnihilator"
            ann[v] |= 1 << w
            ann[w] |= 1 << v
        elif kind == "ClauseMulAllZero":
            c_idx, w = step["c_idx"], step["w"]
            a, b, c = clauses[c_idx]
            if not (((ann[w] >> a) & 1) and ((ann[w] >> b) & 1) and ((ann[w] >> c) & 1)):
                return False, f"substep {idx}: bad ClauseMulAllZero"
            lin_lemmas.append((1 << w, 0))
        elif kind == "Deg3TransitivityAnnihilator":
            c_idx, w, c_lit, z = step["c_idx"], step["w"], step["c_lit"], step["z"]
            cl = clauses[c_idx]
            if c_lit not in cl or not ((ann[c_lit] >> z) & 1):
                return False, f"substep {idx}: bad Deg3TransitivityAnnihilator"
            for lit in cl:
                if lit != c_lit and not ((ann[w] >> lit) & 1):
                    return False, f"substep {idx}: missing ann in Deg3Transitivity"
            ann[w] |= 1 << z
            ann[z] |= 1 << w
        elif kind == "NegEquivClauseZero":
            c_idx, eq_id, c_lit = step["c_idx"], step["eq_id"], step["c_lit"]
            cl = clauses[c_idx]
            others: list[int] = []
            found = False
            for lit in cl:
                if lit == c_lit and not found:
                    found = True
                else:
                    others.append(lit)
            if (
                not found
                or len(others) != 2
                or eq_id >= len(lin_lemmas)
                or not _is_pair_eq(*lin_lemmas[eq_id], others[0], others[1], 1)
            ):
                return False, f"substep {idx}: bad NegEquivClauseZero"
            lin_lemmas.append((1 << c_lit, 0))
        elif kind == "UnitOneForcesZero":
            c_idx, cid, u, target = step["c_idx"], step["const_id"], step["u"], step["target"]
            cl = clauses[c_idx]
            if (
                cid >= len(lin_lemmas)
                or not _is_const_eq(*lin_lemmas[cid], u, 1)
                or u not in cl
                or target not in cl
                or u == target
            ):
                return False, f"substep {idx}: bad UnitOneForcesZero"
            lin_lemmas.append((1 << target, 0))
        elif kind == "UnitTwoZerosForceOne":
            c_idx, z1_id, z2_id, target = step["c_idx"], step["z1_id"], step["z2_id"], step["target"]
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
                or z1_id >= len(lin_lemmas)
                or z2_id >= len(lin_lemmas)
                or not _is_const_eq(*lin_lemmas[z1_id], others[0], 0)
                or not _is_const_eq(*lin_lemmas[z2_id], others[1], 0)
            ):
                return False, f"substep {idx}: bad UnitTwoZerosForceOne"
            lin_lemmas.append((1 << target, 1))
        elif kind == "UnitAllZeroContradiction":
            c_idx, z1_id, z2_id, z3_id = step["c_idx"], step["z1_id"], step["z2_id"], step["z3_id"]
            a, b, c = clauses[c_idx]
            if (
                z1_id >= len(lin_lemmas)
                or z2_id >= len(lin_lemmas)
                or z3_id >= len(lin_lemmas)
                or not _is_const_eq(*lin_lemmas[z1_id], a, 0)
                or not _is_const_eq(*lin_lemmas[z2_id], b, 0)
                or not _is_const_eq(*lin_lemmas[z3_id], c, 0)
            ):
                return False, f"substep {idx}: bad UnitAllZeroContradiction"
            derived = True
            lin_lemmas.append((0, 1))
        elif kind == "UnitTwoOnesContradiction":
            c_idx, o1_id, o2_id = step["c_idx"], step["o1_id"], step["o2_id"]
            if o1_id >= len(lin_lemmas) or o2_id >= len(lin_lemmas):
                return False, f"substep {idx}: bad UnitTwoOnesContradiction"
            cnt = 0
            for lit in clauses[c_idx]:
                if _is_const_eq(*lin_lemmas[o1_id], lit, 1) or _is_const_eq(
                    *lin_lemmas[o2_id], lit, 1
                ):
                    cnt += 1
            if cnt < 2:
                return False, f"substep {idx}: bad UnitTwoOnesContradiction count"
            derived = True
            lin_lemmas.append((0, 1))
        else:
            return False, f"substep {idx}: disallowed step {kind}"

    if derived:
        return True, ""
    return False, "failed-literal subproof did not derive 1 = 0"


def verify_unsat_certificate_mirror(
    inst_or_clauses: Monotone1in3Instance | Sequence[tuple[int, int, int]],
    proof_steps: Sequence[dict[str, Any]],
    n_vars: int | None = None,
) -> tuple[bool, str]:
    """Independently verify a Layer 2.8 proof trace against raw clauses."""
    if isinstance(inst_or_clauses, Monotone1in3Instance):
        n = inst_or_clauses.n_vars
        clauses = inst_or_clauses.clauses
    else:
        clauses = tuple(inst_or_clauses)
        if n_vars is None:
            n = max((max(cl) for cl in clauses), default=-1) + 1
        else:
            n = n_vars

    m = len(clauses)
    lin_lemmas: list[tuple[int, int]] = []
    int_rows: list[tuple[list[tuple[int, int]], int]] = []
    ann = [0] * n
    derived_contradiction = False

    for idx, step in enumerate(proof_steps):
        kind = step["kind"]
        if kind == "ClauseF2Axiom":
            c_idx = step["c_idx"]
            if c_idx >= m:
                return False, f"step {idx}: bad clause {c_idx}"
            a, b, c = clauses[c_idx]
            mask = (1 << a) ^ (1 << b) ^ (1 << c)
            if mask == 0:
                derived_contradiction = True
            lin_lemmas.append((mask, 1))
        elif kind == "F2Xor":
            lhs_id = step["lhs"]
            rhs_id = step["rhs"]
            if lhs_id >= len(lin_lemmas) or rhs_id >= len(lin_lemmas):
                return False, f"step {idx}: bad F2Xor refs {lhs_id},{rhs_id}"
            lm, lr = lin_lemmas[lhs_id]
            rm, rr = lin_lemmas[rhs_id]
            nm, nr = lm ^ rm, lr ^ rr
            if nm == 0 and nr == 1:
                derived_contradiction = True
            lin_lemmas.append((nm, nr))
        elif kind == "ClauseAnnihilator":
            c_idx, u, v = step["c_idx"], step["u"], step["v"]
            if c_idx >= m or u == v:
                return False, f"step {idx}: invalid ClauseAnnihilator"
            cl = clauses[c_idx]
            if u not in cl or v not in cl:
                return False, f"step {idx}: literals {u},{v} not in clause {c_idx}"
            ann[u] |= 1 << v
            ann[v] |= 1 << u
        elif kind == "DupLiteralZero":
            c_idx, v = step["c_idx"], step["v"]
            if c_idx >= m or clauses[c_idx].count(v) < 2:
                return False, f"step {idx}: bad DupLiteralZero"
            lin_lemmas.append((1 << v, 0))
        elif kind == "TripleLiteralContradiction":
            c_idx = step["c_idx"]
            if c_idx >= m:
                return False, f"step {idx}: bad clause {c_idx}"
            a, b, c = clauses[c_idx]
            if not (a == b == c):
                return False, f"step {idx}: clause {c_idx} is not triple literal"
            derived_contradiction = True
            lin_lemmas.append((0, 1))
        elif kind == "EquivAnnihilatorZero":
            eq_id, u, v = step["eq_id"], step["u"], step["v"]
            if eq_id >= len(lin_lemmas) or not _is_pair_eq(*lin_lemmas[eq_id], u, v, 0):
                return False, f"step {idx}: invalid equiv ref {eq_id}"
            if not ((ann[u] >> v) & 1):
                return False, f"step {idx}: missing annihilator ({u},{v})"
            lin_lemmas.append((1 << u, 0))
        elif kind == "ConstOneAnnihilator":
            cid, u, v = step["const_id"], step["u"], step["v"]
            if cid >= len(lin_lemmas) or not _is_const_eq(*lin_lemmas[cid], u, 1):
                return False, f"step {idx}: invalid const=1 ref {cid}"
            if not ((ann[u] >> v) & 1):
                return False, f"step {idx}: missing annihilator ({u},{v})"
            lin_lemmas.append((1 << v, 0))
        elif kind == "ConstZeroAnnihilator":
            cid, u, v = step["const_id"], step["u"], step["v"]
            if cid >= len(lin_lemmas) or not _is_const_eq(*lin_lemmas[cid], u, 0):
                return False, f"step {idx}: invalid const=0 ref {cid}"
            ann[u] |= 1 << v
            ann[v] |= 1 << u
        elif kind == "SubstAnnihilator":
            eq_id, u, v, w = step["eq_id"], step["u"], step["v"], step["w"]
            if eq_id >= len(lin_lemmas) or not _is_pair_eq(*lin_lemmas[eq_id], u, v, 0):
                return False, f"step {idx}: invalid equiv ref {eq_id}"
            if not ((ann[u] >> w) & 1):
                return False, f"step {idx}: missing annihilator ({u},{w})"
            ann[v] |= 1 << w
            ann[w] |= 1 << v
        elif kind == "ClauseMulAllZero":
            c_idx, w = step["c_idx"], step["w"]
            if c_idx >= m:
                return False, f"step {idx}: bad clause {c_idx}"
            a, b, c = clauses[c_idx]
            if not (((ann[w] >> a) & 1) and ((ann[w] >> b) & 1) and ((ann[w] >> c) & 1)):
                return False, f"step {idx}: missing annihilators for w={w}"
            lin_lemmas.append((1 << w, 0))
        elif kind == "Deg3TransitivityAnnihilator":
            c_idx, w, c_lit, z = step["c_idx"], step["w"], step["c_lit"], step["z"]
            if c_idx >= m:
                return False, f"step {idx}: bad clause {c_idx}"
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
            if c_idx >= m or eq_id >= len(lin_lemmas):
                return False, f"step {idx}: bad refs in NegEquivClauseZero"
            cl = clauses[c_idx]
            others = []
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
            if c_idx >= m or cid >= len(lin_lemmas) or not _is_const_eq(*lin_lemmas[cid], u, 1):
                return False, f"step {idx}: bad UnitOneForcesZero"
            cl = clauses[c_idx]
            if u not in cl or target not in cl or u == target:
                return False, f"step {idx}: invalid literals in UnitOneForcesZero"
            lin_lemmas.append((1 << target, 0))
        elif kind == "UnitTwoZerosForceOne":
            c_idx, z1_id, z2_id, target = step["c_idx"], step["z1_id"], step["z2_id"], step["target"]
            if c_idx >= m or z1_id >= len(lin_lemmas) or z2_id >= len(lin_lemmas):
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
            if c_idx >= m or z1_id >= len(lin_lemmas) or z2_id >= len(lin_lemmas) or z3_id >= len(lin_lemmas):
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
            if c_idx >= m or o1_id >= len(lin_lemmas) or o2_id >= len(lin_lemmas):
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
        elif kind == "LocalClusterF2Axiom":
            subclusters = step["subclusters"]
            core_vars = step["core_vars"]
            const_refs = step["const_refs"]
            eq_vars = step["eq_vars"]
            rhs = step["rhs"] & 1
            if len(core_vars) > 4:
                return False, f"step {idx}: core_vars len > 4"
            fixed_map: list[tuple[int, int]] = []
            for v, val, lid in const_refs:
                if lid >= len(lin_lemmas) or not _is_const_eq(*lin_lemmas[lid], v, val):
                    return False, f"step {idx}: invalid const_ref ({v}={val}, {lid})"
                fixed_map.append((v, val))
            for cids, aux in subclusters:
                if len(aux) > 8:
                    return False, f"step {idx}: subcluster aux len > 8"
                for cid in cids:
                    if cid >= m:
                        return False, f"step {idx}: bad clause {cid}"
            assign = [2] * n
            for v, val in fixed_map:
                assign[v] = val
            n_core = len(core_vars)
            for mask in range(1 << n_core):
                for ci, cv in enumerate(core_vars):
                    assign[cv] = (mask >> ci) & 1
                all_sub_sat = True
                for cids, aux in subclusters:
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
                            return False, f"step {idx}: eq_var {ev} unassigned"
                        parity ^= val
                    if parity != rhs:
                        return False, f"step {idx}: LocalClusterF2Axiom violated"
            eq_mask = 0
            for ev in eq_vars:
                eq_mask ^= 1 << ev
            if eq_mask == 0 and rhs == 1:
                derived_contradiction = True
            lin_lemmas.append((eq_mask, rhs))
        elif kind == "IntegerClauseLift":
            c_idx = step["c_idx"]
            is_upper = step["is_upper"]
            if c_idx >= m:
                return False, f"step {idx}: bad clause {c_idx} in IntegerClauseLift"
            a, b, c = clauses[c_idx]
            sign = 1 if is_upper else -1
            acc: dict[int, int] = {}
            acc[a] = acc.get(a, 0) + sign
            acc[b] = acc.get(b, 0) + sign
            acc[c] = acc.get(c, 0) + sign
            lhs = sorted((k, v) for k, v in acc.items() if v != 0)
            int_rows.append((lhs, sign))
        elif kind == "IntegerBoxBound":
            v = step["v"]
            if v >= n:
                return False, f"step {idx}: bad var {v} in IntegerBoxBound"
            if step["is_upper"]:
                int_rows.append(([(v, 1)], 1))
            else:
                int_rows.append(([(v, -1)], 0))
        elif kind == "IntegerConstLift":
            cid, v, val, is_upper = step["const_id"], step["v"], step["val"], step["is_upper"]
            if cid >= len(lin_lemmas) or not _is_const_eq(*lin_lemmas[cid], v, val):
                return False, f"step {idx}: invalid const_id {cid} in IntegerConstLift"
            if is_upper:
                int_rows.append(([(v, 1)], val))
            else:
                int_rows.append(([(v, -1)], -val))
        elif kind == "IntegerEquivLift":
            eq_id, u, v, u_minus_v = step["eq_id"], step["u"], step["v"], step["u_minus_v"]
            if eq_id >= len(lin_lemmas) or u >= n or v >= n or u == v:
                return False, f"step {idx}: bad IntegerEquivLift args"
            if not _is_pair_eq(*lin_lemmas[eq_id], u, v, 0):
                return False, f"step {idx}: invalid eq_id {eq_id} in IntegerEquivLift"
            terms = [(u, 1), (v, -1)] if u_minus_v else [(v, 1), (u, -1)]
            terms.sort(key=lambda item: item[0])
            int_rows.append((terms, 0))
        elif kind == "IntegerCut":
            parent_rows = step["parent_rows"]
            multipliers = step["multipliers"]
            divisor = step["divisor"]
            lhs = step["lhs"]
            rhs = step["rhs"]
            if divisor < 1 or not parent_rows or len(parent_rows) != len(multipliers):
                return False, f"step {idx}: invalid IntegerCut header"
            combined: dict[int, int] = {}
            rhs_sum = 0
            for rid, mult in zip(parent_rows, multipliers):
                if rid >= len(int_rows):
                    return False, f"step {idx}: bad parent row {rid}"
                if mult < 0:
                    return False, f"step {idx}: negative multiplier {mult}"
                if mult == 0:
                    continue
                prow_lhs, prow_rhs = int_rows[rid]
                for v, c in prow_lhs:
                    combined[v] = combined.get(v, 0) + mult * c
                rhs_sum += mult * prow_rhs
            expected_lhs: list[tuple[int, int]] = []
            for v in sorted(combined.keys()):
                coeff = combined[v]
                if coeff == 0:
                    continue
                if coeff % divisor != 0:
                    return False, f"step {idx}: coeff {coeff} not divisible by {divisor}"
                expected_lhs.append((v, coeff // divisor))
            if rhs_sum // divisor != rhs:
                return False, f"step {idx}: IntegerCut rhs mismatch"
            if expected_lhs != sorted(lhs, key=lambda item: item[0]):
                return False, f"step {idx}: IntegerCut lhs mismatch"
            int_rows.append((expected_lhs, rhs))
        elif kind == "IntegerContradiction":
            row_id = step["row_id"]
            if row_id >= len(int_rows):
                return False, f"step {idx}: bad row_id {row_id}"
            r_lhs, r_rhs = int_rows[row_id]
            if r_lhs or r_rhs >= 0:
                return False, f"step {idx}: row {row_id} is not 0 <= -1"
            derived_contradiction = True
        elif kind == "FailedLiteralElim":
            v = step["v"]
            forced_val = step["forced_val"]
            root_const_refs = step["root_const_refs"]
            sub_steps = step["sub_steps"]
            if v >= n or forced_val > 1:
                return False, f"step {idx}: bad FailedLiteralElim var/val"
            assumed_consts = [(v, 1 - forced_val)]
            for rv, rval, lid in root_const_refs:
                if lid >= len(lin_lemmas) or not _is_const_eq(*lin_lemmas[lid], rv, rval):
                    return False, f"step {idx}: bad root_const_ref ({rv}={rval}, {lid})"
                assumed_consts.append((rv, rval))
            ok_sub, err_sub = _verify_subproof_with_assumptions(
                n, clauses, assumed_consts, sub_steps
            )
            if not ok_sub:
                return False, f"step {idx}: {err_sub}"
            lin_lemmas.append((1 << v, forced_val))
        else:
            return False, f"step {idx}: unknown step kind {kind}"

    if derived_contradiction:
        return True, ""
    return False, "certificate did not derive 1 = 0"


# ---------------------------------------------------------------------------
# 8. Main Layer 2.8 Cascade (`rust_layer2/src/solver_v25.rs`)
# ---------------------------------------------------------------------------


def run_layer28_mirror(
    instance: Monotone1in3Instance,
    time_limit_s: float = 60.0,
) -> dict[str, Any]:
    """Faithful pure-Python mirror of `GadgetSPCascade::layer28()`."""
    t0 = time.perf_counter()
    deadline = t0 + time_limit_s if time_limit_s > 0 else t0
    n = instance.n_vars
    m = instance.m_clauses

    if m == 0:
        assign = [0] * n
        vr = verify_assignment(instance, assign)
        return {
            "status": "VERIFIED_SAT" if vr.is_sat else "UNRESOLVED",
            "steps": 0,
            "flp_elims": 0,
            "cp_cuts": 0,
            "sp_restarts": 0,
            "reason": "TRIVIAL_EMPTY",
        }

    clauses = list(instance.clauses)
    inc = RustIncidence.build(n, clauses)
    s_poly_factor = 16
    s_poly_budget = s_poly_factor * (m + 1) * (n + 1)

    root_alg = AlgebraicStateMirror(n, record_proof=True)
    root_ok = root_alg.init_from_instance(clauses) and root_alg.close(
        clauses, inc, s_poly_budget // 2
    )

    gadget_eqs = 0
    cp_unsat = False
    flp_unsat = False
    flp_elims_total = 0
    cp_cuts_total = 0

    for _fp_round in range(3):
        if not root_ok:
            break
        if time.perf_counter() >= deadline:
            return {
                "status": "UNRESOLVED",
                "steps": len(root_alg.proof_steps),
                "flp_elims": flp_elims_total,
                "cp_cuts": cp_cuts_total,
                "sp_restarts": 0,
                "reason": "TIME_LIMIT_EXCEEDED",
            }
        prev_fixed = sum(1 for x in root_alg.fixed if x is not None)
        prev_pivots = len(root_alg.pivot_cols)

        g_ok, n_inj = peel_gadgets_and_inject_f2(clauses, inc, root_alg)
        gadget_eqs += n_inj
        root_ok = g_ok and root_alg.close(clauses, inc, s_poly_budget)

        if root_ok:
            saved_steps = len(root_alg.proof_steps)
            saved_lemma_id = root_alg.next_lemma_id
            cp_ok, _forced_units, n_cuts = run_cutting_planes_dual(clauses, root_alg)
            cp_cuts_total += n_cuts
            if not cp_ok:
                root_ok = False
                cp_unsat = True
                break
            del root_alg.proof_steps[saved_steps:]
            root_alg.next_lemma_id = saved_lemma_id

        cur_fixed = sum(1 for x in root_alg.fixed if x is not None)
        cur_pivots = len(root_alg.pivot_cols)
        if cur_fixed == prev_fixed and cur_pivots == prev_pivots:
            break

    if root_ok:
        flp_ok, flp_elims = root_alg.run_root_failed_literal_elim_with_budget(
            clauses,
            inc,
            probe_budget=max(512, s_poly_budget // (n + 1)),
            root_close_budget=s_poly_budget,
            max_passes=4,
            max_vars_per_pass=None,
            enforce_root_const_only_subproof=True,
            deadline=deadline,
        )
        flp_elims_total += flp_elims
        if not flp_ok:
            root_ok = False
            flp_unsat = True
        else:
            if time.perf_counter() >= deadline:
                return {
                    "status": "UNRESOLVED",
                    "steps": len(root_alg.proof_steps),
                    "flp_elims": flp_elims_total,
                    "cp_cuts": cp_cuts_total,
                    "sp_restarts": 0,
                    "reason": "TIME_LIMIT_EXCEEDED",
                }
            if flp_elims > 0:
                saved_steps = len(root_alg.proof_steps)
                saved_lemma_id = root_alg.next_lemma_id
                cp_ok, _forced_units, n_cuts = run_cutting_planes_dual(clauses, root_alg)
                cp_cuts_total += n_cuts
                if not cp_ok:
                    root_ok = False
                    cp_unsat = True
                else:
                    del root_alg.proof_steps[saved_steps:]
                    root_alg.next_lemma_id = saved_lemma_id

    if not root_ok:
        cert_steps = len(root_alg.proof_steps)
        cert_ok, cert_err = verify_unsat_certificate_mirror(instance, root_alg.proof_steps)
        if cert_ok:
            if flp_unsat:
                reason = "FAILED_LITERAL_ELIM_UNSAT_VERIFIED"
            elif cp_unsat:
                reason = "CUTTING_PLANES_Z_UNSAT_VERIFIED"
            elif gadget_eqs > 0:
                reason = "GADGET_PEEL_F2_UNSAT_VERIFIED"
            else:
                reason = "ROOT_ALGEBRAIC_UNSAT_VERIFIED"
            return {
                "status": "VERIFIED_UNSAT",
                "steps": cert_steps,
                "flp_elims": flp_elims_total,
                "cp_cuts": cp_cuts_total,
                "sp_restarts": 0,
                "reason": reason,
            }
        return {
            "status": "UNRESOLVED",
            "steps": cert_steps,
            "flp_elims": flp_elims_total,
            "cp_cuts": cp_cuts_total,
            "sp_restarts": 0,
            "reason": f"UNSAT_CERT_VERIFY_FAILED: {cert_err}",
        }

    f2_cand = root_alg.particular_f2_assignment()
    if verify_assignment(instance, f2_cand).is_sat:
        return {
            "status": "VERIFIED_SAT",
            "steps": 0,
            "flp_elims": flp_elims_total,
            "cp_cuts": cp_cuts_total,
            "sp_restarts": 0,
            "reason": "PHASE1_GADGET_F2_DIRECT_SAT",
        }

    # Phase 2: 1-in-3 Survey Propagation + Nogood Repulsion + WalkSAT Island Polish
    sp_base_alg = root_alg.clone(record_proof=False)
    sp = SpWorkspace(n, m)
    nogoods = NogoodStore(n)
    max_restarts = min(24, max(1, n))
    max_sp_sweeps = 32
    step_s_budget = max(256, s_poly_budget // (n + 1))
    restarts_used = 0

    for restart in range(max_restarts):
        if time.perf_counter() >= deadline:
            return {
                "status": "UNRESOLVED",
                "steps": len(root_alg.proof_steps),
                "flp_elims": flp_elims_total,
                "cp_cuts": cp_cuts_total,
                "sp_restarts": restarts_used,
                "reason": "TIME_LIMIT_EXCEEDED",
            }
        restarts_used = restart + 1
        state = sp_base_alg.clone(record_proof=False)
        sp.init_surveys(restart)
        clamps: list[tuple[int, int]] = []

        for round_idx in range(n):
            if time.perf_counter() >= deadline:
                return {
                    "status": "UNRESOLVED",
                    "steps": len(root_alg.proof_steps),
                    "flp_elims": flp_elims_total,
                    "cp_cuts": cp_cuts_total,
                    "sp_restarts": restarts_used,
                    "reason": "TIME_LIMIT_EXCEEDED",
                }
            active_vars = [v for v in range(n) if state.fixed[v] is None]
            if not active_vars:
                assign = [x if x is not None else 0 for x in state.fixed]
                if verify_assignment(instance, assign).is_sat:
                    return {
                        "status": "VERIFIED_SAT",
                        "steps": 0,
                        "flp_elims": flp_elims_total,
                        "cp_cuts": cp_cuts_total,
                        "sp_restarts": restarts_used,
                        "reason": "GADGET_SP_CASCADE_SAT",
                    }
                nogoods.record_conflict(clamps)
                break

            ng_ok = True
            while True:
                up_ng = nogoods.find_unit_propagation(state.fixed)
                if up_ng is None:
                    break
                nv, nval = up_ng
                if not (
                    state.add_const(nv, nval, 0)
                    and state.close(clauses, inc, step_s_budget)
                ):
                    ng_ok = False
                    break
            if not ng_ok:
                nogoods.record_conflict(clamps)
                break

            active_vars = [v for v in range(n) if state.fixed[v] is None]
            if not active_vars:
                assign = [x if x is not None else 0 for x in state.fixed]
                if verify_assignment(instance, assign).is_sat:
                    return {
                        "status": "VERIFIED_SAT",
                        "steps": 0,
                        "flp_elims": flp_elims_total,
                        "cp_cuts": cp_cuts_total,
                        "sp_restarts": restarts_used,
                        "reason": "NOGOOD_UNIT_CASCADE_SAT",
                    }
                nogoods.record_conflict(clamps)
                break

            sweeps = max_sp_sweeps if round_idx == 0 else max(8, max_sp_sweeps // 2)
            sp.run_sp(clauses, state.fixed, nogoods, sweeps, deadline=deadline)
            if time.perf_counter() >= deadline:
                return {
                    "status": "UNRESOLVED",
                    "steps": len(root_alg.proof_steps),
                    "flp_elims": flp_elims_total,
                    "cp_cuts": cp_cuts_total,
                    "sp_restarts": restarts_used,
                    "reason": "TIME_LIMIT_EXCEEDED",
                }

            cand = sp.greedy_round(inc, state.fixed)
            if verify_assignment(instance, cand).is_sat:
                return {
                    "status": "VERIFIED_SAT",
                    "steps": 0,
                    "flp_elims": flp_elims_total,
                    "cp_cuts": cp_cuts_total,
                    "sp_restarts": restarts_used,
                    "reason": "SP_GREEDY_SAT",
                }

            if len(active_vars) * 10 <= n * 3:
                seed = ((restart * 1009) + round_idx) & MASK64
                polished = sp.walksat_island_polish(clauses, inc, state.fixed, seed)
                if polished is not None and verify_assignment(instance, polished).is_sat:
                    return {
                        "status": "VERIFIED_SAT",
                        "steps": 0,
                        "flp_elims": flp_elims_total,
                        "cp_cuts": cp_cuts_total,
                        "sp_restarts": restarts_used,
                        "reason": "SP_WALKSAT_ISLAND_SAT",
                    }

            picked = sp.pick_frozen_clamp(active_vars, inc, nogoods, clamps)
            if picked is None:
                break
            clamp_v, clamp_val = picked
            clamps.append((clamp_v, clamp_val))

            ok = state.add_const(clamp_v, clamp_val, 0) and state.close(
                clauses, inc, step_s_budget
            )
            if not ok:
                nogoods.record_conflict(clamps)
                if clamps:
                    tail = clamps[-min(len(clamps), 3):]
                    test_alg = sp_base_alg.clone(record_proof=False)
                    tail_ok = True
                    for tv, tval in tail:
                        if not (
                            test_alg.add_const(tv, tval, 0)
                            and test_alg.close(clauses, inc, step_s_budget)
                        ):
                            tail_ok = False
                            break
                    if not tail_ok:
                        nogoods.add_nogood_clause(list(tail))
                break

            f2_c = state.particular_f2_assignment()
            if verify_assignment(instance, f2_c).is_sat:
                return {
                    "status": "VERIFIED_SAT",
                    "steps": 0,
                    "flp_elims": flp_elims_total,
                    "cp_cuts": cp_cuts_total,
                    "sp_restarts": restarts_used,
                    "reason": "GADGET_SP_F2_REDUCED_SAT",
                }

    # Phase 3: Escalated FLE Fallback (32x probe budget)
    if time.perf_counter() >= deadline:
        return {
            "status": "UNRESOLVED",
            "steps": len(root_alg.proof_steps),
            "flp_elims": flp_elims_total,
            "cp_cuts": cp_cuts_total,
            "sp_restarts": restarts_used,
            "reason": "TIME_LIMIT_EXCEEDED",
        }

    base_probe_budget = max(512, s_poly_budget // (n + 1))
    escalated_budget = max(s_poly_budget, 32 * base_probe_budget)
    esc_ok, esc_elims = root_alg.run_root_failed_literal_elim_with_budget(
        clauses,
        inc,
        escalated_budget,
        s_poly_budget,
        max_passes=6,
        max_vars_per_pass=64,
        enforce_root_const_only_subproof=True,
        deadline=deadline,
    )
    flp_elims_total += esc_elims
    esc_cp_unsat = False
    if esc_ok and esc_elims > 0:
        saved_steps = len(root_alg.proof_steps)
        saved_lemma_id = root_alg.next_lemma_id
        cp_ok, _forced_units, n_cuts = run_cutting_planes_dual(clauses, root_alg)
        cp_cuts_total += n_cuts
        if not cp_ok:
            esc_ok = False
            esc_cp_unsat = True
        else:
            del root_alg.proof_steps[saved_steps:]
            root_alg.next_lemma_id = saved_lemma_id

    if esc_ok:
        if time.perf_counter() >= deadline:
            return {
                "status": "UNRESOLVED",
                "steps": len(root_alg.proof_steps),
                "flp_elims": flp_elims_total,
                "cp_cuts": cp_cuts_total,
                "sp_restarts": restarts_used,
                "reason": "TIME_LIMIT_EXCEEDED",
            }
        esc_f2_cand = root_alg.particular_f2_assignment()
        if verify_assignment(instance, esc_f2_cand).is_sat:
            return {
                "status": "VERIFIED_SAT",
                "steps": 0,
                "flp_elims": flp_elims_total,
                "cp_cuts": cp_cuts_total,
                "sp_restarts": restarts_used,
                "reason": "ESCALATED_FLE_F2_DIRECT_SAT",
            }
        remaining_budget = min(32 * base_probe_budget, escalated_budget)
        rem_ok, rem_elims = root_alg.run_root_failed_literal_elim_with_budget(
            clauses,
            inc,
            remaining_budget,
            s_poly_budget,
            max_passes=4,
            max_vars_per_pass=None,
            enforce_root_const_only_subproof=True,
            deadline=deadline,
        )
        flp_elims_total += rem_elims
        if not rem_ok:
            esc_ok = False
        elif rem_elims > 0:
            saved_steps = len(root_alg.proof_steps)
            saved_lemma_id = root_alg.next_lemma_id
            cp_ok, _forced_units, n_cuts = run_cutting_planes_dual(clauses, root_alg)
            cp_cuts_total += n_cuts
            if not cp_ok:
                esc_ok = False
                esc_cp_unsat = True
            else:
                del root_alg.proof_steps[saved_steps:]
                root_alg.next_lemma_id = saved_lemma_id

    if not esc_ok:
        cert_steps = len(root_alg.proof_steps)
        cert_ok, cert_err = verify_unsat_certificate_mirror(instance, root_alg.proof_steps)
        if cert_ok:
            return {
                "status": "VERIFIED_UNSAT",
                "steps": cert_steps,
                "flp_elims": flp_elims_total,
                "cp_cuts": cp_cuts_total,
                "sp_restarts": restarts_used,
                "reason": (
                    "CUTTING_PLANES_Z_UNSAT_VERIFIED"
                    if esc_cp_unsat
                    else "FAILED_LITERAL_ELIM_UNSAT_VERIFIED"
                ),
            }
        return {
            "status": "UNRESOLVED",
            "steps": cert_steps,
            "flp_elims": flp_elims_total,
            "cp_cuts": cp_cuts_total,
            "sp_restarts": restarts_used,
            "reason": f"UNSAT_CERT_VERIFY_FAILED: {cert_err}",
        }

    if time.perf_counter() >= deadline:
        return {
            "status": "UNRESOLVED",
            "steps": len(root_alg.proof_steps),
            "flp_elims": flp_elims_total,
            "cp_cuts": cp_cuts_total,
            "sp_restarts": restarts_used,
            "reason": "TIME_LIMIT_EXCEEDED",
        }

    return {
        "status": "UNRESOLVED",
        "steps": 0,
        "flp_elims": flp_elims_total,
        "cp_cuts": cp_cuts_total,
        "sp_restarts": restarts_used,
        "reason": "MAX_SP_RESTARTS_EXHAUSTED",
    }


# ---------------------------------------------------------------------------
# 9. Reusable FLE-Only Closure Helper (for Control Baseline, Key 1, Key 2)
# ---------------------------------------------------------------------------


def run_fle_only_closure(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    fixed_init: dict[int, int] | None = None,
    extra_f2_eqs: list[tuple[list[int], int]] | None = None,
) -> dict[str, Any]:
    """Run F2 + Deg-3 closure + FLE with optional initial constants and extra F2 equations."""
    clause_list = list(clauses)
    inc = RustIncidence.build(n_vars, clause_list)
    s_poly_budget = 16 * (len(clause_list) + 1) * (n_vars + 1)
    probe_budget = max(512, s_poly_budget // (n_vars + 1))

    alg = AlgebraicStateMirror(n_vars, record_proof=False)
    ok = alg.init_from_instance(clause_list)

    if ok and fixed_init:
        for v in sorted(fixed_init.keys()):
            val = fixed_init[v]
            if not alg.add_const(v, val & 1, 0):
                ok = False
                break

    if ok and extra_f2_eqs:
        for eq_vars, rhs in extra_f2_eqs:
            if not alg.add_external_f2_eq(eq_vars, rhs & 1):
                ok = False
                break

    if ok:
        ok = alg.close(clause_list, inc, s_poly_budget)

    flp_elims = 0
    if ok:
        ok, flp_elims = alg.run_root_failed_literal_elim_with_budget(
            clause_list,
            inc,
            probe_budget=probe_budget,
            root_close_budget=s_poly_budget,
            max_passes=4,
            max_vars_per_pass=None,
            enforce_root_const_only_subproof=False,
        )

    consistent = ok and (not alg.inconsistent)
    particular = alg.particular_f2_assignment() if consistent else None
    f2_sat = (
        verify_raw(n_vars, clause_list, particular).is_sat
        if particular is not None
        else False
    )
    fixed_dict = {v: val for v, val in enumerate(alg.fixed) if val is not None}
    rref = alg.f2_rref()

    if not consistent:
        status = "UNSAT"
        reason = "FLE_ONLY_UNSAT"
    elif f2_sat:
        status = "SAT"
        reason = "FLE_ONLY_F2_SAT"
    else:
        status = "OPEN"
        reason = "FLE_ONLY_OPEN"

    return {
        "consistent": consistent,
        "status": status,
        "reason": reason,
        "fixed": fixed_dict,
        "fixed_list": list(alg.fixed),
        "n_fixed": len(fixed_dict),
        "flp_elims": flp_elims,
        "f2_rank": rref["rank"],
        "f2_nullity": rref["nullity"],
        "f2_rref": rref,
        "particular_f2_assignment": particular,
        "f2_sat": f2_sat,
    }


# ---------------------------------------------------------------------------
# 10. CLI Self-Test & Cross-Validation Suite
# ---------------------------------------------------------------------------


def _run_self_tests() -> int:
    failures = 0

    print("=== 1. Frontier L2.8 Exact Step-Count Cross-Validation ===")
    frontier_cases = [
        ("benchmarks/opb/F4_3sat_high_girth_t300_s20304511.opb", 33555),
        ("benchmarks/opb/F4_3sat_high_girth_t300_s20305520.opb", 24368),
        ("benchmarks/opb/F1_random_crit_n600_s20310565.opb", 34436),
        ("benchmarks/opb/F4_3sat_high_girth_t600_s20328727.opb", 192177),
        ("benchmarks/opb/F4_3sat_high_girth_t600_s20329736.opb", 191758),
    ]
    for path, exp_steps in frontier_cases:
        inst = load_opb_instance(path)
        t0 = time.perf_counter()
        res = run_layer28_mirror(inst, time_limit_s=60.0)
        dt = time.perf_counter() - t0
        ok = (
            res["status"] == "VERIFIED_UNSAT"
            and res["reason"] == "FAILED_LITERAL_ELIM_UNSAT_VERIFIED"
            and abs(res["steps"] - exp_steps) <= 10
        )
        if not ok:
            failures += 1
        delta = res["steps"] - exp_steps
        print(
            f"  [{'PASS' if ok else 'FAIL'}] {inst.metadata['id']} "
            f"status={res['status']} steps={res['steps']} (rust_l28={exp_steps}, delta={delta:+d}) "
            f"flp={res['flp_elims']} reason={res['reason']} t={dt:.3f}s"
        )

    print("\n=== 2. F5 Z-Cutting-Planes Cross-Validation ===")
    f5_cases = [
        "benchmarks/opb/F5_pigeonhole_PHP5_6_s20284331.opb",
        "benchmarks/opb/F5_pigeonhole_PHP7_8_s20308547.opb",
        "benchmarks/opb/F5_pigeonhole_PHP9_10_s20332763.opb",
    ]
    for path in f5_cases:
        inst = load_opb_instance(path)
        t0 = time.perf_counter()
        res = run_layer28_mirror(inst, time_limit_s=60.0)
        dt = time.perf_counter() - t0
        ok = (
            res["status"] == "VERIFIED_UNSAT"
            and res["reason"] == "CUTTING_PLANES_Z_UNSAT_VERIFIED"
            and res["cp_cuts"] > 0
            and res["flp_elims"] == 0
        )
        if not ok:
            failures += 1
        print(
            f"  [{'PASS' if ok else 'FAIL'}] {inst.metadata['id']} "
            f"status={res['status']} steps={res['steps']} cp_cuts={res['cp_cuts']} "
            f"flp={res['flp_elims']} reason={res['reason']} t={dt:.3f}s"
        )

    print("\n=== 3. F6 Gadget-Peel + F2 + Z-CP Cross-Validation ===")
    f6_cases = [
        ("benchmarks/opb/F6_hybrid_f2_z_unsat_trap_t150_s20262134.opb", "VERIFIED_UNSAT", "CUTTING_PLANES_Z_UNSAT_VERIFIED"),
        ("benchmarks/opb/F6_hybrid_f2_z_unsat_trap_t300_s20270206.opb", "VERIFIED_UNSAT", "CUTTING_PLANES_Z_UNSAT_VERIFIED"),
        ("benchmarks/opb/F6_hybrid_f2_z_unsat_trap_t600_s20274242.opb", "VERIFIED_UNSAT", "CUTTING_PLANES_Z_UNSAT_VERIFIED"),
        ("benchmarks/opb/F6_hybrid_f2_z_sat_ctrl_t150_s20265161.opb", "VERIFIED_SAT", None),
    ]
    for path, exp_status, exp_reason in f6_cases:
        inst = load_opb_instance(path)
        t0 = time.perf_counter()
        res = run_layer28_mirror(inst, time_limit_s=60.0)
        dt = time.perf_counter() - t0
        ok = res["status"] == exp_status and (exp_reason is None or res["reason"] == exp_reason)
        if not ok:
            failures += 1
        print(
            f"  [{'PASS' if ok else 'FAIL'}] {inst.metadata['id']} "
            f"status={res['status']} steps={res['steps']} cp_cuts={res['cp_cuts']} "
            f"reason={res['reason']} t={dt:.3f}s"
        )

    print("\n=== 4. Phase 2 SP + WalkSAT SAT Regression Check ===")
    sat_cases = [
        "benchmarks/opb/F2_planted_hard_n600_s20316619.opb",
        "benchmarks/opb/F4_3sat_high_girth_t600_s20327718.opb",
    ]
    for path in sat_cases:
        inst = load_opb_instance(path)
        t0 = time.perf_counter()
        res = run_layer28_mirror(inst, time_limit_s=60.0)
        dt = time.perf_counter() - t0
        ok = (
            res["status"] == "VERIFIED_SAT"
            and res["flp_elims"] == 0
            and "FAILED_LITERAL_ELIM" not in res["reason"]
        )
        if not ok:
            failures += 1
        print(
            f"  [{'PASS' if ok else 'FAIL'}] {inst.metadata['id']} "
            f"status={res['status']} sp_restarts={res['sp_restarts']} "
            f"flp={res['flp_elims']} reason={res['reason']} t={dt:.3f}s"
        )

    print("\n=== 5. run_fle_only_closure API & Soundness Check ===")
    f1_inst = load_opb_instance("benchmarks/opb/F1_random_crit_n150_s20262133.opb")
    base_res = run_fle_only_closure(f1_inst.n_vars, list(f1_inst.clauses))
    a0, b0, c0 = f1_inst.clauses[0]
    fixed_res = run_fle_only_closure(
        f1_inst.n_vars, list(f1_inst.clauses), fixed_init={a0: 1}
    )
    extra_eq_res = run_fle_only_closure(
        f1_inst.n_vars,
        list(f1_inst.clauses),
        extra_f2_eqs=[([a0, b0], 1)],
    )
    # In clause (a0, b0, c0), x_a0 ^ x_b0 = 1 implies x_c0 = 0!
    ok_api = (
        fixed_res["n_fixed"] >= 3
        and fixed_res["fixed"].get(b0) == 0
        and fixed_res["fixed"].get(c0) == 0
        and extra_eq_res["fixed"].get(c0) == 0
        and extra_eq_res["n_fixed"] > base_res["n_fixed"]
    )
    if not ok_api:
        failures += 1
    print(
        f"  [{'PASS' if ok_api else 'FAIL'}] {f1_inst.metadata['id']} "
        f"base_fixed={base_res['n_fixed']} fixed_init_fixed={fixed_res['n_fixed']} "
        f"extra_f2_fixed={extra_eq_res['n_fixed']} c0={extra_eq_res['fixed'].get(c0)}"
    )

    print(f"\nTotal failures: {failures}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(_run_self_tests())
