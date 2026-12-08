#!/opt/homebrew/bin/python3.11
"""
Export backward-cone pruned Layer 3.0 `ProofTree` UNSAT certificates (`layer3_proof_tree_v1` JSON)
for F7 (g_hyp = 6) benchmarks into pure Lean 4.36.0 modules under
`lean4_layer3/Monotone1in3Layer3/GeneratedCerts/`, and independently validate:
  1. Every emitted `.lean` file parsed directly back from disk against an exact Python mirror
     of `Certificate.lean` (`checkSubStep`, `checkStep`, `checkProofTree`, `verifyProofTree`).
  2. All 20 `reports/the_door/f7_certs/*.json` certificates against `Certificate.lean` semantics.

Strictly read-only on `benchmarks/f7/`, `reports/the_door/f7_certs/`, `rust_layer2/`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from typing import Any

WORKSPACE = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
F7_OPB_DIR = os.path.join(WORKSPACE, "benchmarks", "f7", "opb")
F7_CERT_DIR = os.path.join(WORKSPACE, "reports", "the_door", "f7_certs")
GEN_DIR = os.path.join(os.path.dirname(__file__), "Monotone1in3Layer3", "GeneratedCerts")

CHUNK_SIZE = 150
POSMAP_KEY_LIMIT = 1 << 19  # PosMap.set uses fuel 20 -> exact for keys < 2^19 = 524,288


def parse_opb(path: str) -> tuple[int, list[tuple[int, int, int]]]:
    """Parse a 1-indexed Monotone 1-in-3 OPB file into 0-indexed clauses."""
    clauses: list[tuple[int, int, int]] = []
    max_var = 0
    expected_n: int | None = None
    expected_m: int | None = None

    with open(path, "r", encoding="utf-8") as f:
        for raw_line in f:
            line = raw_line.strip()
            if not line:
                continue
            if line.startswith("*"):
                toks = line.split()
                i = 0
                while i + 1 < len(toks):
                    if toks[i] == "#variable=":
                        expected_n = int(toks[i + 1])
                        i += 2
                    elif toks[i] == "#constraint=":
                        expected_m = int(toks[i + 1])
                        i += 2
                    else:
                        i += 1
                continue

            semi_pos = line.find(";")
            assert semi_pos != -1, f"Missing ';' in OPB line: {line}"
            eq_part = line[:semi_pos].strip()
            lhs, rhs = eq_part.split("=")
            assert int(rhs.strip()) == 1, f"Non-1 RHS in OPB: {line}"
            toks = lhs.strip().split()
            vars_in_cl: list[int] = []
            i = 0
            while i < len(toks):
                assert toks[i] in ("+1", "1"), f"Unexpected coeff {toks[i]} in {line}"
                vtok = toks[i + 1]
                assert vtok.startswith("x"), f"Unexpected var {vtok} in {line}"
                v = int(vtok[1:]) - 1
                assert v >= 0
                vars_in_cl.append(v)
                max_var = max(max_var, v + 1)
                i += 2
            assert len(vars_in_cl) == 3, f"Expected 3-literal clause: {line}"
            clauses.append((vars_in_cl[0], vars_in_cl[1], vars_in_cl[2]))

    n_vars = expected_n if expected_n is not None else max_var
    assert n_vars >= max_var
    if expected_m is not None:
        assert expected_m == len(clauses)
    return n_vars, clauses


# ---------------------------------------------------------------------------
# Exact Certificate.lean Primitive Mirrors
# ---------------------------------------------------------------------------

def _toggle_var(v: int, lst: list[int]) -> list[int]:
    out = list(lst)
    for i, u in enumerate(out):
        if u == v:
            del out[i]
            return out
    out.append(v)
    return out


def _f2_xor_reduce(l1: list[int], l2: list[int]) -> list[int]:
    acc = list(l1)
    for v in l2:
        acc = _toggle_var(v, acc)
    return acc


def _insert_term(c: int, v: int, acc: list[tuple[int, int]]) -> list[tuple[int, int]]:
    out = list(acc)
    for i, (c2, v2) in enumerate(out):
        if v == v2:
            s = c + c2
            if s == 0:
                del out[i]
            else:
                out[i] = (s, v2)
            return out
    if c == 0:
        return out
    out.append((c, v))
    return out


def _simplify_coeffs(l: list[tuple[int, int]]) -> list[tuple[int, int]]:
    acc: list[tuple[int, int]] = []
    for c, v in l:
        acc = _insert_term(c, v, acc)
    return acc


def _coeffs_eq(a: list[tuple[int, int]], b: list[tuple[int, int]]) -> bool:
    return len(_simplify_coeffs(list(a) + [(-c, v) for c, v in b])) == 0


def _odd_parity_vars(l: list[tuple[int, int]]) -> list[int]:
    acc: list[int] = []
    for c, v in reversed(l):
        if c % 2 != 0:
            acc = _toggle_var(v, acc)
    return acc


def _lin_comb(terms: list[tuple[int, tuple[list[tuple[int, int]], int]]]) -> tuple[list[tuple[int, int]], int]:
    coeffs: list[tuple[int, int]] = []
    rhs = 0
    for lam, (rc, rrhs) in terms:
        for c, v in rc:
            coeffs.append((lam * c, v))
        rhs += lam * rrhs
    return coeffs, rhs


# ---------------------------------------------------------------------------
# Lean Formatting Helpers
# ---------------------------------------------------------------------------

def _bool_lean(val: int | bool) -> str:
    return "true" if bool(val) else "false"


def _int_arg_lean(val: int) -> str:
    return f"({val})" if val < 0 else str(val)


def _int_tuple_list_lean(pairs: list[tuple[int, int]]) -> str:
    inner = ", ".join(f"({a}, {b})" for a, b in pairs)
    return f"[{inner}]"


def _nat_list_lean(vals: list[int]) -> str:
    return "[" + ", ".join(str(v) for v in vals) + "]"


def _emit_chunked_list(
    lines: list[str],
    prefix: str,
    elem_type: str,
    items: list[str],
    is_private: bool = True,
) -> None:
    vis = "private " if is_private else ""
    chunks = [items[i : i + CHUNK_SIZE] for i in range(0, len(items), CHUNK_SIZE)]
    if not chunks:
        lines.append(f"{vis}def {prefix} : {elem_type} := []")
        return
    if len(chunks) == 1:
        lines.append(f"{vis}def {prefix} : {elem_type} := [")
        for idx, item in enumerate(chunks[0]):
            comma = "," if idx + 1 < len(chunks[0]) else ""
            lines.append(f"  {item}{comma}")
        lines.append("]")
        return
    chunk_names: list[str] = []
    for c_idx, chunk in enumerate(chunks):
        cname = f"{prefix}_{c_idx}"
        chunk_names.append(cname)
        lines.append(f"private def {cname} : {elem_type} := [")
        for idx, item in enumerate(chunk):
            comma = "," if idx + 1 < len(chunk) else ""
            lines.append(f"  {item}{comma}")
        lines.append("]")
    lines.append(f"{vis}def {prefix} : {elem_type} := " + " ++ ".join(chunk_names))


# ---------------------------------------------------------------------------
# Path-Persistent State Tracker & Lean Step Emitter
# ---------------------------------------------------------------------------

class LeanPathState:
    """Tracks exact `(f2Map, f2Count, intMap, intCount, annMap, refuted)` along a ProofTree path."""

    def __init__(
        self,
        clauses: list[tuple[int, int, int]],
        f2_map: dict[int, tuple[list[int], bool]] | None = None,
        f2_count: int = 0,
        int_map: dict[int, tuple[list[tuple[int, int]], int]] | None = None,
        int_count: int = 0,
        ann_set: set[tuple[int, int]] | None = None,
        refuted: bool = False,
    ) -> None:
        self.clauses = clauses
        self.f2_map: dict[int, tuple[list[int], bool]] = dict(f2_map) if f2_map else {}
        self.f2_count = f2_count
        self.int_map: dict[int, tuple[list[tuple[int, int]], int]] = dict(int_map) if int_map else {}
        self.int_count = int_count
        self.ann_set: set[tuple[int, int]] = set(ann_set) if ann_set else set()
        self.refuted = refuted

    def clone(self) -> "LeanPathState":
        return LeanPathState(
            self.clauses,
            self.f2_map,
            self.f2_count,
            self.int_map,
            self.int_count,
            self.ann_set,
            self.refuted,
        )

    def push_f2(self, vs: list[int], rhs: bool) -> int:
        assert self.f2_count < POSMAP_KEY_LIMIT
        lid = self.f2_count
        self.f2_map[lid] = (vs, rhs)
        self.f2_count += 1
        return lid

    def push_int(self, coeffs: list[tuple[int, int]], rhs: int) -> int:
        assert self.int_count < POSMAP_KEY_LIMIT
        rid = self.int_count
        self.int_map[rid] = (coeffs, rhs)
        self.int_count += 1
        return rid

    def push_ann(self, u: int, v: int) -> None:
        assert u < POSMAP_KEY_LIMIT and v < POSMAP_KEY_LIMIT
        p = (u, v) if u <= v else (v, u)
        self.ann_set.add(p)

    def has_ann(self, u: int, v: int) -> bool:
        p = (u, v) if u <= v else (v, u)
        return p in self.ann_set

    def is_const(self, lid: int, v: int, val: bool) -> bool:
        c = self.f2_map.get(lid)
        return c is not None and c[0] == [v] and c[1] == val

    def is_pair_eq(self, lid: int, u: int, v: int, rhs: bool) -> bool:
        c = self.f2_map.get(lid)
        return c is not None and u != v and (c[0] == [u, v] or c[0] == [v, u]) and c[1] == rhs

    def find_f2_contradiction_lid(self) -> int | None:
        for lid, (vs, rhs) in self.f2_map.items():
            if len(vs) == 0 and rhs is True:
                return lid
        return None

    def resolve_parents(self, parents: list[tuple[int, int]]) -> list[tuple[int, tuple[list[tuple[int, int]], int]]]:
        res: list[tuple[int, tuple[list[tuple[int, int]], int]]] = []
        for rid, mult in parents:
            assert mult >= 0, f"Negative multiplier {mult}"
            assert rid in self.int_map, f"Missing int row {rid}"
            res.append((mult, self.int_map[rid]))
        return res

    def apply_step(self, step: dict[str, Any], is_sub: bool) -> None:
        k = step["kind"]
        if k == "ClauseF2Axiom":
            a, b, c = self.clauses[step["c_idx"]]
            self.push_f2(_f2_xor_reduce([a, b], [c]), True)
        elif k == "F2Xor":
            c1, c2 = self.f2_map[step["lhs"]], self.f2_map[step["rhs"]]
            self.push_f2(_f2_xor_reduce(c1[0], c2[0]), c1[1] ^ c2[1])
        elif k == "ClauseAnnihilator":
            u, v = step["u"], step["v"]
            cl = self.clauses[step["c_idx"]]
            assert u != v and u in cl and v in cl
            self.push_ann(u, v)
        elif k == "DupLiteralZero":
            a, b, c = self.clauses[step["c_idx"]]
            v = step["v"]
            assert (a == v and b == v) or (a == v and c == v) or (b == v and c == v)
            self.push_f2([v], False)
        elif k == "TripleLiteralContradiction":
            a, b, c = self.clauses[step["c_idx"]]
            assert a == b == c
            self.push_f2([], True)
            self.refuted = True
        elif k == "EquivAnnihilatorZero":
            u, v = step["u"], step["v"]
            assert self.is_pair_eq(step["eq_id"], u, v, False) and self.has_ann(u, v)
            self.push_f2([u], False)
        elif k == "ConstOneAnnihilator":
            u, v = step["u"], step["v"]
            assert self.is_const(step["const_id"], u, True) and self.has_ann(u, v)
            self.push_f2([v], False)
        elif k == "ConstZeroAnnihilator":
            assert not is_sub
            u, v = step["u"], step["v"]
            assert self.is_const(step["const_id"], u, False)
            self.push_ann(u, v)
        elif k == "SubstAnnihilator":
            u, v, w = step["u"], step["v"], step["w"]
            assert self.is_pair_eq(step["eq_id"], u, v, False) and self.has_ann(u, w)
            self.push_ann(v, w)
        elif k == "ClauseMulAllZero":
            a, b, c = self.clauses[step["c_idx"]]
            w = step["w"]
            assert self.has_ann(w, a) and self.has_ann(w, b) and self.has_ann(w, c)
            self.push_f2([w], False)
        elif k == "Deg3TransitivityAnnihilator":
            cl = self.clauses[step["c_idx"]]
            w, c_lit, z = step["w"], step["c_lit"], step["z"]
            assert c_lit in cl and self.has_ann(c_lit, z)
            for lit in cl:
                if lit != c_lit:
                    assert self.has_ann(w, lit)
            self.push_ann(w, z)
        elif k == "NegEquivClauseZero":
            a, b, c = self.clauses[step["c_idx"]]
            c_lit, eq_id = step["c_lit"], step["eq_id"]
            if a == c_lit:
                assert self.is_pair_eq(eq_id, b, c, True)
            elif b == c_lit:
                assert self.is_pair_eq(eq_id, a, c, True)
            elif c == c_lit:
                assert self.is_pair_eq(eq_id, a, b, True)
            else:
                raise AssertionError("c_lit not in clause")
            self.push_f2([c_lit], False)
        elif k == "UnitOneForcesZero":
            cl = self.clauses[step["c_idx"]]
            u, target = step["u"], step["target"]
            assert self.is_const(step["const_id"], u, True) and u != target and u in cl and target in cl
            self.push_f2([target], False)
        elif k == "UnitTwoZerosForceOne":
            a, b, c = self.clauses[step["c_idx"]]
            target = step["target"]
            l1, l2 = self.f2_map[step["z1_id"]], self.f2_map[step["z2_id"]]
            ok = (
                (a == target and ((l1[0] == [b] and l2[0] == [c]) or (l1[0] == [c] and l2[0] == [b])))
                or (b == target and ((l1[0] == [a] and l2[0] == [c]) or (l1[0] == [c] and l2[0] == [a])))
                or (c == target and ((l1[0] == [a] and l2[0] == [b]) or (l1[0] == [b] and l2[0] == [a])))
            )
            assert ok and not l1[1] and not l2[1]
            self.push_f2([target], True)
        elif k == "UnitAllZeroContradiction":
            a, b, c = self.clauses[step["c_idx"]]
            assert (
                self.is_const(step["z1_id"], a, False)
                and self.is_const(step["z2_id"], b, False)
                and self.is_const(step["z3_id"], c, False)
            )
            self.push_f2([], True)
            self.refuted = True
        elif k == "UnitTwoOnesContradiction":
            a, b, c = self.clauses[step["c_idx"]]
            o1, o2 = step["o1_id"], step["o2_id"]
            cnt = sum(1 for v in (a, b, c) if self.is_const(o1, v, True) or self.is_const(o2, v, True))
            assert cnt >= 2
            self.push_f2([], True)
            self.refuted = True
        elif k == "LocalClusterF2Axiom":
            assert not is_sub
            for rv, rval, rlid in step["const_refs"]:
                assert self.is_const(rlid, rv, bool(rval))
            self.push_f2(list(step["eq_vars"]), bool(step["rhs"]))
        elif k == "FailedLiteralElim":
            assert not is_sub
            sub_st = LeanPathState(self.clauses)
            sub_st.push_f2([step["v"]], not bool(step["forced_val"]))
            for rv, rval, rlid in step["root_const_refs"]:
                assert self.is_const(rlid, rv, bool(rval))
                sub_st.push_f2([rv], bool(rval))
            for ss in step["sub_steps"]:
                sub_st.apply_step(ss, is_sub=True)
            if not sub_st.refuted:
                assert sub_st.find_f2_contradiction_lid() is not None, "FLE subproof unclosed"
            self.push_f2([step["v"]], bool(step["forced_val"]))
        elif k == "IntegerClauseLift":
            assert not is_sub
            a, b, c = self.clauses[step["c_idx"]]
            if step["is_upper"]:
                self.push_int([(1, a), (1, b), (1, c)], 1)
            else:
                self.push_int([(-1, a), (-1, b), (-1, c)], -1)
        elif k == "IntegerBoxBound":
            assert not is_sub
            v = step["v"]
            if step["is_upper"]:
                self.push_int([(1, v)], 1)
            else:
                self.push_int([(-1, v)], 0)
        elif k == "IntegerConstLift":
            assert not is_sub
            assert self.is_const(step["const_id"], step["v"], bool(step["val"]))
            iv = int(step["val"])
            v = step["v"]
            if step["is_upper"]:
                self.push_int([(1, v)], iv)
            else:
                self.push_int([(-1, v)], -iv)
        elif k == "IntegerEquivLift":
            assert not is_sub
            u, v = step["u"], step["v"]
            assert self.is_pair_eq(step["eq_id"], u, v, False)
            if step["u_minus_v"]:
                self.push_int([(1, u), (-1, v)], 0)
            else:
                self.push_int([(1, v), (-1, u)], 0)
        elif k == "IntegerCut":
            assert not is_sub
            d = step["divisor"]
            assert d > 0
            parents = list(zip(step["parent_rows"], step["multipliers"]))
            terms = self.resolve_parents(parents)
            raw_c, raw_r = _lin_comb(terms)
            simp = _simplify_coeffs(raw_c)
            assert all(c % d == 0 for c, _ in simp)
            self.push_int([(c // d, v) for c, v in simp], raw_r // d)
        elif k == "IntegerContradiction":
            assert not is_sub
            cs, rhs = self.int_map[step["row_id"]]
            assert cs == [] and rhs < 0
            self.refuted = True
        elif k == "IntegerAntiEquivLift":
            assert not is_sub
            u, v = step["u"], step["v"]
            assert self.is_pair_eq(step["eq_id"], u, v, True)
            if step["is_upper"]:
                self.push_int([(1, u), (1, v)], 1)
            else:
                self.push_int([(-1, u), (-1, v)], -1)
        elif k == "IntegerAnnLift":
            assert not is_sub
            u, v = step["u"], step["v"]
            assert u != v and self.has_ann(u, v)
            self.push_int([(1, u), (1, v)], 1)
        elif k == "IntegerCliqueLift":
            assert not is_sub
            vs = step["vars"]
            assert len(vs) > 0
            for i in range(len(vs)):
                for j in range(i + 1, len(vs)):
                    assert vs[i] != vs[j] and self.has_ann(vs[i], vs[j])
            self.push_int([(1, v) for v in vs], 1)
        elif k == "ZImpliedConstToF2":
            assert not is_sub
            parents = [tuple(p) for p in step["parents"]]
            assert len(parents) > 0
            terms = self.resolve_parents(parents)
            raw_c, raw_r = _lin_comb(terms)
            simp = _simplify_coeffs(raw_c)
            assert len(simp) == 1 and simp[0][1] == step["v"]
            c = simp[0][0]
            if step["val"]:
                assert c < 0 and raw_r < 0
            else:
                assert c > 0 and raw_r < c
            self.push_f2([step["v"]], bool(step["val"]))
        elif k == "ZImpliedAnnToF2":
            assert not is_sub
            u, v = step["u"], step["v"]
            parents = [tuple(p) for p in step["parents"]]
            assert u != v and len(parents) > 0
            terms = self.resolve_parents(parents)
            raw_c, raw_r = _lin_comb(terms)
            simp = _simplify_coeffs(raw_c)
            assert len(simp) == 2
            (c1, w1), (c2, w2) = simp
            assert (w1 == u and w2 == v) or (w1 == v and w2 == u)
            assert c1 > 0 and c2 > 0 and raw_r < c1 + c2
            self.push_ann(u, v)
        elif k == "ZImpliedEquivToF2":
            assert not is_sub
            u, v = step["u"], step["v"]
            d_up, d_lo = step["d_up"], step["d_lo"]
            up_parents = [tuple(p) for p in step["up_parents"]]
            lo_parents = [tuple(p) for p in step["lo_parents"]]
            assert u != v and up_parents and lo_parents and d_up > 0 and d_lo > 0
            uc, ur = _lin_comb(self.resolve_parents(up_parents))
            lc, lr = _lin_comb(self.resolve_parents(lo_parents))
            if step["rhs"]:
                assert _coeffs_eq(uc, [(d_up, u), (d_up, v)])
                assert _coeffs_eq(lc, [(-d_lo, u), (-d_lo, v)])
                assert ur < 2 * d_up and lr < 0
            else:
                assert _coeffs_eq(uc, [(d_up, u), (-d_up, v)])
                assert _coeffs_eq(lc, [(-d_lo, u), (d_lo, v)])
                assert ur < d_up and lr < d_lo
            self.push_f2([u, v], bool(step["rhs"]))
        elif k == "ZImpliedEqualityToF2":
            assert not is_sub
            d_up, d_lo, kval = step["d_up"], step["d_lo"], step["k"]
            assert d_up > 0 and d_lo > 0
            up_parents = [tuple(p) for p in step["up_parents"]]
            lo_parents = [tuple(p) for p in step["lo_parents"]]
            uc, ur = _lin_comb(self.resolve_parents(up_parents))
            lc, lr = _lin_comb(self.resolve_parents(lo_parents))
            coeffs = [(c, v) for v, c in step["coeffs"]]
            assert _coeffs_eq(uc, [(d_up * c, v) for c, v in coeffs])
            assert _coeffs_eq(lc, [((-d_lo) * c, v) for c, v in coeffs])
            assert ur < d_up * (kval + 1) and lr < d_lo * (-kval + 1)
            self.push_f2(_odd_parity_vars(coeffs), (kval % 2) == 1)
        else:
            raise ValueError(f"Unsupported step kind: {k}")


def _format_non_fle_step(step: dict[str, Any]) -> str:
    k = step["kind"]
    if k == "ClauseF2Axiom":
        return f".clauseF2Axiom {step['c_idx']}"
    if k == "F2Xor":
        return f".f2Xor {step['lhs']} {step['rhs']}"
    if k == "ClauseAnnihilator":
        return f".clauseAnnihilator {step['c_idx']} {step['u']} {step['v']}"
    if k == "DupLiteralZero":
        return f".dupLiteralZero {step['c_idx']} {step['v']}"
    if k == "TripleLiteralContradiction":
        return f".tripleLiteralContradiction {step['c_idx']}"
    if k == "EquivAnnihilatorZero":
        return f".equivAnnihilatorZero {step['eq_id']} {step['u']} {step['v']}"
    if k == "ConstOneAnnihilator":
        return f".constOneAnnihilator {step['const_id']} {step['u']} {step['v']}"
    if k == "ConstZeroAnnihilator":
        return f".constZeroAnnihilator {step['const_id']} {step['u']} {step['v']}"
    if k == "SubstAnnihilator":
        return f".substAnnihilator {step['eq_id']} {step['u']} {step['v']} {step['w']}"
    if k == "ClauseMulAllZero":
        return f".clauseMulAllZero {step['c_idx']} {step['w']}"
    if k == "Deg3TransitivityAnnihilator":
        return f".deg3TransitivityAnnihilator {step['c_idx']} {step['w']} {step['c_lit']} {step['z']}"
    if k == "NegEquivClauseZero":
        return f".negEquivClauseZero {step['c_idx']} {step['eq_id']} {step['c_lit']}"
    if k == "LocalClusterF2Axiom":
        subs = ", ".join(
            f"({_nat_list_lean(cids)}, {_nat_list_lean(aux)})"
            for cids, aux in step["subclusters"]
        )
        crefs = ", ".join(
            f"({rv}, {_bool_lean(rval)}, {rlid})"
            for rv, rval, rlid in step["const_refs"]
        )
        return (
            f".localClusterF2 [{subs}] {_nat_list_lean(step['core_vars'])} "
            f"[{crefs}] {_nat_list_lean(step['eq_vars'])} {_bool_lean(step['rhs'])}"
        )
    if k == "IntegerClauseLift":
        return f".integerClauseLift {step['c_idx']} {_bool_lean(step['is_upper'])}"
    if k == "IntegerBoxBound":
        return f".integerBoxBound {step['v']} {_bool_lean(step['is_upper'])}"
    if k == "IntegerConstLift":
        return (
            f".integerConstLift {step['const_id']} {step['v']} "
            f"{_bool_lean(step['val'])} {_bool_lean(step['is_upper'])}"
        )
    if k == "IntegerEquivLift":
        return (
            f".integerEquivLift {step['eq_id']} {step['u']} {step['v']} "
            f"{_bool_lean(step['u_minus_v'])}"
        )
    if k == "UnitOneForcesZero":
        return f".unitOneForcesZero {step['c_idx']} {step['const_id']} {step['u']} {step['target']}"
    if k == "UnitTwoZerosForceOne":
        return f".unitTwoZerosForceOne {step['c_idx']} {step['z1_id']} {step['z2_id']} {step['target']}"
    if k == "UnitAllZeroContradiction":
        return f".unitAllZeroContradiction {step['c_idx']} {step['z1_id']} {step['z2_id']} {step['z3_id']}"
    if k == "UnitTwoOnesContradiction":
        return f".unitTwoOnesContradiction {step['c_idx']} {step['o1_id']} {step['o2_id']}"
    if k == "IntegerCut":
        parents = list(zip(step["parent_rows"], step["multipliers"]))
        return f".integerCut {_int_tuple_list_lean(parents)} {_int_arg_lean(step['divisor'])}"
    if k == "IntegerContradiction":
        return f".integerContradiction {step['row_id']}"
    if k == "IntegerAntiEquivLift":
        return (
            f".integerAntiEquivLift {step['eq_id']} {step['u']} {step['v']} "
            f"{_bool_lean(step['is_upper'])}"
        )
    if k == "IntegerAnnLift":
        return f".integerAnnLift {step['u']} {step['v']}"
    if k == "IntegerCliqueLift":
        return f".integerCliqueLift {_nat_list_lean(step['vars'])}"
    if k == "ZImpliedConstToF2":
        parents = [(p[0], p[1]) for p in step["parents"]]
        return f".zImpliedConstToF2 {_int_tuple_list_lean(parents)} {step['v']} {_bool_lean(step['val'])}"
    if k == "ZImpliedAnnToF2":
        parents = [(p[0], p[1]) for p in step["parents"]]
        return f".zImpliedAnnToF2 {_int_tuple_list_lean(parents)} {step['u']} {step['v']}"
    if k == "ZImpliedEquivToF2":
        up_p = [(p[0], p[1]) for p in step["up_parents"]]
        lo_p = [(p[0], p[1]) for p in step["lo_parents"]]
        return (
            f".zImpliedEquivToF2 {_int_tuple_list_lean(up_p)} {_int_tuple_list_lean(lo_p)} "
            f"{step['u']} {step['v']} {_bool_lean(step['rhs'])} "
            f"{_int_arg_lean(step['d_up'])} {_int_arg_lean(step['d_lo'])}"
        )
    if k == "ZImpliedEqualityToF2":
        up_p = [(p[0], p[1]) for p in step["up_parents"]]
        lo_p = [(p[0], p[1]) for p in step["lo_parents"]]
        coeffs = [(c, v) for v, c in step["coeffs"]]
        return (
            f".zImpliedEqualityToF2 {_int_tuple_list_lean(up_p)} {_int_tuple_list_lean(lo_p)} "
            f"{_int_tuple_list_lean(coeffs)} {_int_arg_lean(step['k'])} "
            f"{_int_arg_lean(step['d_up'])} {_int_arg_lean(step['d_lo'])}"
        )
    raise ValueError(f"Unsupported step kind: {k}")


def export_f7_cert(
    json_filename: str,
    namespace_name: str,
    out_filename: str,
) -> dict[str, Any]:
    json_path = os.path.join(F7_CERT_DIR, json_filename)
    opb_filename = json_filename.replace(".json", ".opb")
    opb_path = os.path.join(F7_OPB_DIR, opb_filename)

    with open(json_path, "r", encoding="utf-8") as f:
        cert_data = json.load(f)
    assert cert_data["format"] == "layer3_proof_tree_v1"

    n_vars, clauses = parse_opb(opb_path)
    assert n_vars == cert_data["n_vars"]
    assert len(clauses) == cert_data["m_clauses"]

    lines: list[str] = [
        "import Monotone1in3Layer3.Certificate",
        "",
        f"/-! Auto-generated by `lean4_layer3/export_f7_certs.py` from `{json_filename}`",
        f"    (n = {n_vars}, m = {len(clauses)}, raw_steps = {cert_data['raw_step_count']}, "
        f"pruned_steps = {cert_data['pruned_step_count']}, splits = {cert_data['split_count']}, "
        f"max_depth = {cert_data['max_depth']}, max_int_bits = {cert_data['max_int_bits']}, "
        f"max_farkas_int_bits = {cert_data['max_farkas_int_bits']}). -/",
        f"namespace Monotone1in3.{namespace_name}",
        "open Monotone1in3",
        "",
    ]

    formula_items = [f"({a}, {b}, {c})" for a, b, c in clauses]
    _emit_chunked_list(lines, "formula", "Formula1in3", formula_items, is_private=False)
    lines.append("")

    stats = {
        "fle_count": 0,
        "pruned_sub_steps": 0,
        "lean_sub_steps": 0,
        "lean_root_steps": 0,
        "leaf_count": 0,
        "split_count": 0,
        "max_depth": 0,
        "added_f2_contras": 0,
    }

    def emit_step_list(
        steps: list[dict[str, Any]],
        st: LeanPathState,
        def_name: str,
        is_leaf: bool,
    ) -> None:
        items: list[str] = []
        for step in steps:
            if step["kind"] == "FailedLiteralElim":
                sub_st = LeanPathState(clauses)
                sub_st.push_f2([step["v"]], not bool(step["forced_val"]))
                for rv, rval, rlid in step["root_const_refs"]:
                    assert st.is_const(rlid, rv, bool(rval))
                    sub_st.push_f2([rv], bool(rval))
                sub_items: list[str] = []
                for ss in step["sub_steps"]:
                    sub_st.apply_step(ss, is_sub=True)
                    sub_items.append(_format_non_fle_step(ss))
                stats["pruned_sub_steps"] += len(step["sub_steps"])
                if not sub_st.refuted:
                    contra_lid = sub_st.find_f2_contradiction_lid()
                    assert contra_lid is not None, "FLE subproof did not derive F2 contradiction"
                    sub_items.append(f".f2Contradiction {contra_lid}")
                sub_name = f"fle_{stats['fle_count']}_sub"
                stats["fle_count"] += 1
                stats["lean_sub_steps"] += len(sub_items)
                _emit_chunked_list(lines, sub_name, "List UnifiedProofStep", sub_items, is_private=True)
                lines.append("")
                st.apply_step(step, is_sub=False)
                refs_str = ", ".join(
                    f"({rv}, {_bool_lean(rval)}, {rlid})"
                    for rv, rval, rlid in step["root_const_refs"]
                )
                items.append(
                    f".failedLiteralElim {step['v']} {_bool_lean(step['forced_val'])} [{refs_str}] {sub_name}"
                )
            else:
                st.apply_step(step, is_sub=False)
                items.append(_format_non_fle_step(step))

        if is_leaf and not st.refuted:
            contra_lid = st.find_f2_contradiction_lid()
            assert contra_lid is not None, "Leaf did not derive contradiction"
            items.append(f".f2Contradiction {contra_lid}")
            st.refuted = True
            stats["added_f2_contras"] += 1

        stats["lean_root_steps"] += len(items)
        _emit_chunked_list(lines, def_name, "List UnifiedProofStep", items, is_private=True)
        lines.append("")

    def build_tree_expr(node: dict[str, Any], st: LeanPathState, depth: int, indent: str) -> str:
        stats["max_depth"] = max(stats["max_depth"], depth)
        if node["kind"] == "Leaf":
            leaf_id = stats["leaf_count"]
            stats["leaf_count"] += 1
            leaf_name = f"leaf_{leaf_id}_steps"
            emit_step_list(node["steps"], st, leaf_name, is_leaf=True)
            return f"{indent}(.leaf {leaf_name})"

        if node["kind"] == "Split":
            split_id = stats["split_count"]
            stats["split_count"] += 1
            prefix_name = f"split_{split_id}_prefix"
            emit_step_list(node["prefix"], st, prefix_name, is_leaf=False)

            coeffs = [(int(c), int(v)) for v, c in node["coeffs"]]
            le_rhs = int(node["le_rhs"])
            ge_rhs = int(node["ge_rhs"])
            assert len(coeffs) > 0 and ge_rhs <= le_rhs + 1

            if len(coeffs) > 12:
                coeffs_name = f"split_{split_id}_coeffs"
                _emit_chunked_list(
                    lines,
                    coeffs_name,
                    "List (Int × Nat)",
                    [f"({c}, {v})" for c, v in coeffs],
                    is_private=True,
                )
                lines.append("")
                coeffs_expr = coeffs_name
            else:
                coeffs_expr = _int_tuple_list_lean(coeffs)

            st_le = st.clone()
            st_le.push_int(coeffs, le_rhs)
            le_expr = build_tree_expr(node["le_branch"], st_le, depth + 1, indent + "  ")

            st_ge = st.clone()
            st_ge.push_int([(-c, v) for c, v in coeffs], -ge_rhs)
            ge_expr = build_tree_expr(node["ge_branch"], st_ge, depth + 1, indent + "  ")

            return (
                f"{indent}(.split {prefix_name} {coeffs_expr} "
                f"{_int_arg_lean(le_rhs)} {_int_arg_lean(ge_rhs)}\n"
                f"{le_expr}\n"
                f"{ge_expr})"
            )

        raise ValueError(f"Unknown ProofTree node kind: {node['kind']}")

    init_state = LeanPathState(clauses)
    tree_expr = build_tree_expr(cert_data["tree"], init_state, 0, "  ")
    # Strip outer parens on top-level certTree body for clean Lean style
    if tree_expr.startswith("  (") and tree_expr.endswith(")"):
        tree_expr = "  " + tree_expr[3:-1]

    lines.append("def certTree : ProofTree :=")
    lines.append(tree_expr)
    lines.append("")
    lines.append(f"end Monotone1in3.{namespace_name}")
    lines.append("")

    out_path = os.path.join(GEN_DIR, out_filename)
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))

    return {
        "json_filename": json_filename,
        "opb_filename": opb_filename,
        "out_path": out_path,
        "n_vars": n_vars,
        "m_clauses": len(clauses),
        "raw_step_count": cert_data["raw_step_count"],
        "pruned_step_count": cert_data["pruned_step_count"],
        "max_int_bits": cert_data["max_int_bits"],
        "max_farkas_int_bits": cert_data["max_farkas_int_bits"],
        "farkas_lift_count": cert_data["farkas_lift_count"],
        "lean_root_steps": stats["lean_root_steps"],
        "lean_sub_steps": stats["lean_sub_steps"],
        "lean_combined_steps": stats["lean_root_steps"] + stats["lean_sub_steps"],
        "leaf_count": stats["leaf_count"],
        "split_count": stats["split_count"],
        "max_depth": stats["max_depth"],
        "added_f2_contras": stats["added_f2_contras"],
        "line_count": len(lines),
    }


# ---------------------------------------------------------------------------
# Independent Lean-Semantics Replay Validator (Parses Exported .lean File)
# ---------------------------------------------------------------------------

def _tokenize_lean_expr(s: str) -> list[str]:
    tokens: list[str] = []
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch.isspace():
            i += 1
        elif ch in "()[],":
            tokens.append(ch)
            i += 1
        else:
            j = i
            while j < n and (not s[j].isspace()) and s[j] not in "()[],":
                j += 1
            tokens.append(s[i:j])
            i = j
    return tokens


class _ExprParser:
    def __init__(self, tokens: list[str], list_defs: dict[str, list[str]]) -> None:
        self.toks = tokens
        self.pos = 0
        self.list_defs = list_defs

    def peek(self) -> str | None:
        return self.toks[self.pos] if self.pos < len(self.toks) else None

    def next(self) -> str:
        tok = self.toks[self.pos]
        self.pos += 1
        return tok

    def expect(self, expected: str) -> None:
        got = self.next()
        assert got == expected, f"Expected {expected!r}, got {got!r}"

    def parse_bool(self) -> bool:
        tok = self.next()
        if tok == "true":
            return True
        if tok == "false":
            return False
        raise ValueError(f"Invalid Lean bool token: {tok!r}")

    def parse_int(self) -> int:
        if self.peek() == "(":
            self.next()
            val = int(self.next())
            self.expect(")")
            return val
        return int(self.next())

    def parse_nat(self) -> int:
        val = int(self.next())
        assert val >= 0
        return val

    def parse_nat_list(self) -> list[int]:
        self.expect("[")
        out: list[int] = []
        while self.peek() != "]":
            out.append(self.parse_nat())
            if self.peek() == ",":
                self.next()
        self.expect("]")
        return out

    def parse_int_nat_pair(self) -> tuple[int, int]:
        self.expect("(")
        a = self.parse_int()
        self.expect(",")
        b = self.parse_nat()
        self.expect(")")
        return (a, b)

    def parse_int_nat_list(self) -> list[tuple[int, int]]:
        if self.peek() != "[":
            name = self.next()
            raw_items = self.list_defs[name]
            out: list[tuple[int, int]] = []
            for item in raw_items:
                p = _ExprParser(_tokenize_lean_expr(item), self.list_defs)
                out.append(p.parse_int_nat_pair())
            return out
        self.expect("[")
        out = []
        while self.peek() != "]":
            out.append(self.parse_int_nat_pair())
            if self.peek() == ",":
                self.next()
        self.expect("]")
        return out

    def parse_nat_int_list(self) -> list[tuple[int, int]]:
        self.expect("[")
        out: list[tuple[int, int]] = []
        while self.peek() != "]":
            self.expect("(")
            a = self.parse_nat()
            self.expect(",")
            b = self.parse_int()
            self.expect(")")
            out.append((a, b))
            if self.peek() == ",":
                self.next()
        self.expect("]")
        return out

    def parse_const_refs(self) -> list[tuple[int, bool, int]]:
        self.expect("[")
        out: list[tuple[int, bool, int]] = []
        while self.peek() != "]":
            self.expect("(")
            rv = self.parse_nat()
            self.expect(",")
            rval = self.parse_bool()
            self.expect(",")
            rlid = self.parse_nat()
            self.expect(")")
            out.append((rv, rval, rlid))
            if self.peek() == ",":
                self.next()
        self.expect("]")
        return out

    def parse_subclusters(self) -> list[tuple[list[int], list[int]]]:
        self.expect("[")
        out: list[tuple[list[int], list[int]]] = []
        while self.peek() != "]":
            self.expect("(")
            cids = self.parse_nat_list()
            self.expect(",")
            aux = self.parse_nat_list()
            self.expect(")")
            out.append((cids, aux))
            if self.peek() == ",":
                self.next()
        self.expect("]")
        return out

    def parse_step(self) -> tuple[str, tuple[Any, ...]]:
        ctor = self.next()
        assert ctor.startswith("."), f"Expected constructor, got {ctor!r}"
        cname = ctor[1:]
        if cname in ("clauseF2Axiom", "tripleLiteralContradiction", "f2Contradiction", "integerContradiction"):
            return (cname, (self.parse_nat(),))
        if cname in ("f2Xor", "dupLiteralZero", "clauseMulAllZero", "integerAnnLift"):
            return (cname, (self.parse_nat(), self.parse_nat()))
        if cname in (
            "clauseAnnihilator",
            "equivAnnihilatorZero",
            "constOneAnnihilator",
            "constZeroAnnihilator",
            "negEquivClauseZero",
        ):
            return (cname, (self.parse_nat(), self.parse_nat(), self.parse_nat()))
        if cname in (
            "substAnnihilator",
            "deg3TransitivityAnnihilator",
            "unitOneForcesZero",
            "unitTwoZerosForceOne",
            "unitAllZeroContradiction",
        ):
            return (cname, (self.parse_nat(), self.parse_nat(), self.parse_nat(), self.parse_nat()))
        if cname == "unitTwoOnesContradiction":
            return (cname, (self.parse_nat(), self.parse_nat(), self.parse_nat()))
        if cname == "localClusterF2":
            subs = self.parse_subclusters()
            core = self.parse_nat_list()
            crefs = self.parse_const_refs()
            eqv = self.parse_nat_list()
            rhs = self.parse_bool()
            return (cname, (subs, core, crefs, eqv, rhs))
        if cname in ("integerClauseLift", "integerBoxBound"):
            return (cname, (self.parse_nat(), self.parse_bool()))
        if cname == "integerConstLift":
            return (cname, (self.parse_nat(), self.parse_nat(), self.parse_bool(), self.parse_bool()))
        if cname in ("integerEquivLift", "integerAntiEquivLift"):
            return (cname, (self.parse_nat(), self.parse_nat(), self.parse_nat(), self.parse_bool()))
        if cname == "integerCut":
            parents = self.parse_nat_int_list()
            divisor = self.parse_int()
            return (cname, (parents, divisor))
        if cname == "integerCliqueLift":
            return (cname, (self.parse_nat_list(),))
        if cname == "failedLiteralElim":
            v = self.parse_nat()
            fval = self.parse_bool()
            refs = self.parse_const_refs()
            sub_name = self.next()
            sub_steps = [
                _ExprParser(_tokenize_lean_expr(si), self.list_defs).parse_step()
                for si in self.list_defs[sub_name]
            ]
            return (cname, (v, fval, refs, sub_steps))
        if cname == "zImpliedConstToF2":
            parents = self.parse_nat_int_list()
            v = self.parse_nat()
            val = self.parse_bool()
            return (cname, (parents, v, val))
        if cname == "zImpliedAnnToF2":
            parents = self.parse_nat_int_list()
            u = self.parse_nat()
            v = self.parse_nat()
            return (cname, (parents, u, v))
        if cname == "zImpliedEquivToF2":
            up_p = self.parse_nat_int_list()
            lo_p = self.parse_nat_int_list()
            u = self.parse_nat()
            v = self.parse_nat()
            rhs = self.parse_bool()
            d_up = self.parse_int()
            d_lo = self.parse_int()
            return (cname, (up_p, lo_p, u, v, rhs, d_up, d_lo))
        if cname == "zImpliedEqualityToF2":
            up_p = self.parse_nat_int_list()
            lo_p = self.parse_nat_int_list()
            coeffs = self.parse_int_nat_list()
            k = self.parse_int()
            d_up = self.parse_int()
            d_lo = self.parse_int()
            return (cname, (up_p, lo_p, coeffs, k, d_up, d_lo))
        raise ValueError(f"Unknown Lean step constructor: {cname}")

    def parse_step_list_ref(self) -> list[tuple[str, tuple[Any, ...]]]:
        if self.peek() == "[":
            self.next()
            out: list[tuple[str, tuple[Any, ...]]] = []
            while self.peek() != "]":
                out.append(self.parse_step())
                if self.peek() == ",":
                    self.next()
            self.expect("]")
            return out
        name = self.next()
        return [
            _ExprParser(_tokenize_lean_expr(si), self.list_defs).parse_step()
            for si in self.list_defs[name]
        ]

    def parse_proof_tree(self) -> tuple[str, Any]:
        wrapped = False
        if self.peek() == "(":
            self.next()
            wrapped = True
        head = self.next()
        if head in (".leaf", "ProofTree.leaf"):
            steps = self.parse_step_list_ref()
            if wrapped:
                self.expect(")")
            return ("leaf", steps)
        if head in (".split", "ProofTree.split"):
            prefix = self.parse_step_list_ref()
            coeffs = self.parse_int_nat_list()
            le_rhs = self.parse_int()
            ge_rhs = self.parse_int()
            le_branch = self.parse_proof_tree()
            ge_branch = self.parse_proof_tree()
            if wrapped:
                self.expect(")")
            return ("split", (prefix, coeffs, le_rhs, ge_rhs, le_branch, ge_branch))
        raise ValueError(f"Unexpected ProofTree head: {head!r}")


def _parse_lean_tree_module(lean_path: str) -> tuple[list[tuple[int, int, int]], tuple[str, Any]]:
    """Parse an exported `GeneratedCerts/F7*.lean` file directly from disk."""
    with open(lean_path, "r", encoding="utf-8") as f:
        text = f.read()

    defs: dict[str, list[str]] = {}
    concats: dict[str, list[str]] = {}
    tree_lines: list[str] = []

    lines = text.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        m_list = re.match(r"^(?:private )?def (\w+) : [^=]+ := \[$", line)
        if m_list:
            name = m_list.group(1)
            items: list[str] = []
            i += 1
            while i < len(lines) and lines[i].strip() != "]":
                item = lines[i].strip().rstrip(",")
                if item:
                    items.append(item)
                i += 1
            defs[name] = items
            i += 1
            continue

        if line == "def certTree : ProofTree :=":
            i += 1
            while i < len(lines) and not lines[i].strip().startswith("end "):
                if lines[i].strip():
                    tree_lines.append(lines[i])
                i += 1
            continue

        m_concat = re.match(r"^(?:private )?def (\w+) : [^=]+ := (.+)$", line)
        if m_concat:
            name = m_concat.group(1)
            rhs = m_concat.group(2).strip()
            if rhs == "[]":
                defs[name] = []
            else:
                concats[name] = [p.strip() for p in rhs.split("++")]
        i += 1

    resolved_lists: dict[str, list[str]] = {}

    def resolve_list(name: str) -> list[str]:
        if name in resolved_lists:
            return resolved_lists[name]
        if name in defs:
            resolved_lists[name] = defs[name]
            return defs[name]
        if name in concats:
            res: list[str] = []
            for part in concats[name]:
                res.extend(resolve_list(part))
            resolved_lists[name] = res
            return res
        raise KeyError(f"Missing Lean def: {name}")

    for k in list(defs.keys()) + list(concats.keys()):
        resolve_list(k)

    formula: list[tuple[int, int, int]] = []
    for item in resolved_lists["formula"]:
        m = re.fullmatch(r"\((\d+),\s*(\d+),\s*(\d+)\)", item)
        assert m, f"Bad clause syntax: {item}"
        formula.append((int(m.group(1)), int(m.group(2)), int(m.group(3))))

    tree_parser = _ExprParser(_tokenize_lean_expr("\n".join(tree_lines)), resolved_lists)
    tree = tree_parser.parse_proof_tree()
    assert tree_parser.peek() is None, f"Unconsumed tokens in certTree: {tree_parser.toks[tree_parser.pos:]}"
    return formula, tree


def _step_tuple_to_json_dict(ctor: str, args: tuple[Any, ...]) -> dict[str, Any]:
    if ctor == "clauseF2Axiom":
        return {"kind": "ClauseF2Axiom", "c_idx": args[0]}
    if ctor == "f2Xor":
        return {"kind": "F2Xor", "lhs": args[0], "rhs": args[1]}
    if ctor == "clauseAnnihilator":
        return {"kind": "ClauseAnnihilator", "c_idx": args[0], "u": args[1], "v": args[2]}
    if ctor == "dupLiteralZero":
        return {"kind": "DupLiteralZero", "c_idx": args[0], "v": args[1]}
    if ctor == "tripleLiteralContradiction":
        return {"kind": "TripleLiteralContradiction", "c_idx": args[0]}
    if ctor == "equivAnnihilatorZero":
        return {"kind": "EquivAnnihilatorZero", "eq_id": args[0], "u": args[1], "v": args[2]}
    if ctor == "constOneAnnihilator":
        return {"kind": "ConstOneAnnihilator", "const_id": args[0], "u": args[1], "v": args[2]}
    if ctor == "constZeroAnnihilator":
        return {"kind": "ConstZeroAnnihilator", "const_id": args[0], "u": args[1], "v": args[2]}
    if ctor == "substAnnihilator":
        return {"kind": "SubstAnnihilator", "eq_id": args[0], "u": args[1], "v": args[2], "w": args[3]}
    if ctor == "clauseMulAllZero":
        return {"kind": "ClauseMulAllZero", "c_idx": args[0], "w": args[1]}
    if ctor == "deg3TransitivityAnnihilator":
        return {
            "kind": "Deg3TransitivityAnnihilator",
            "c_idx": args[0],
            "w": args[1],
            "c_lit": args[2],
            "z": args[3],
        }
    if ctor == "negEquivClauseZero":
        return {"kind": "NegEquivClauseZero", "c_idx": args[0], "eq_id": args[1], "c_lit": args[2]}
    if ctor == "localClusterF2":
        subs, core, crefs, eqv, rhs = args
        return {
            "kind": "LocalClusterF2Axiom",
            "subclusters": subs,
            "core_vars": core,
            "const_refs": [(rv, int(rval), rlid) for rv, rval, rlid in crefs],
            "eq_vars": eqv,
            "rhs": int(rhs),
        }
    if ctor == "integerClauseLift":
        return {"kind": "IntegerClauseLift", "c_idx": args[0], "is_upper": args[1]}
    if ctor == "integerBoxBound":
        return {"kind": "IntegerBoxBound", "v": args[0], "is_upper": args[1]}
    if ctor == "integerConstLift":
        return {
            "kind": "IntegerConstLift",
            "const_id": args[0],
            "v": args[1],
            "val": int(args[2]),
            "is_upper": args[3],
        }
    if ctor == "integerEquivLift":
        return {"kind": "IntegerEquivLift", "eq_id": args[0], "u": args[1], "v": args[2], "u_minus_v": args[3]}
    if ctor == "unitOneForcesZero":
        return {"kind": "UnitOneForcesZero", "c_idx": args[0], "const_id": args[1], "u": args[2], "target": args[3]}
    if ctor == "unitTwoZerosForceOne":
        return {"kind": "UnitTwoZerosForceOne", "c_idx": args[0], "z1_id": args[1], "z2_id": args[2], "target": args[3]}
    if ctor == "unitAllZeroContradiction":
        return {"kind": "UnitAllZeroContradiction", "c_idx": args[0], "z1_id": args[1], "z2_id": args[2], "z3_id": args[3]}
    if ctor == "unitTwoOnesContradiction":
        return {"kind": "UnitTwoOnesContradiction", "c_idx": args[0], "o1_id": args[1], "o2_id": args[2]}
    if ctor == "integerCut":
        parents, divisor = args
        return {
            "kind": "IntegerCut",
            "parent_rows": [p[0] for p in parents],
            "multipliers": [p[1] for p in parents],
            "divisor": divisor,
        }
    if ctor == "f2Contradiction":
        return {"kind": "F2Contradiction", "lemma_id": args[0]}
    if ctor == "integerContradiction":
        return {"kind": "IntegerContradiction", "row_id": args[0]}
    if ctor == "failedLiteralElim":
        v, fval, refs, sub_steps = args
        return {
            "kind": "FailedLiteralElim",
            "v": v,
            "forced_val": int(fval),
            "root_const_refs": [(rv, int(rval), rlid) for rv, rval, rlid in refs],
            "sub_steps": [_step_tuple_to_json_dict(sc, sa) for sc, sa in sub_steps],
        }
    if ctor == "integerAntiEquivLift":
        return {"kind": "IntegerAntiEquivLift", "eq_id": args[0], "u": args[1], "v": args[2], "is_upper": args[3]}
    if ctor == "integerAnnLift":
        return {"kind": "IntegerAnnLift", "u": args[0], "v": args[1]}
    if ctor == "integerCliqueLift":
        return {"kind": "IntegerCliqueLift", "vars": args[0]}
    if ctor == "zImpliedConstToF2":
        return {"kind": "ZImpliedConstToF2", "parents": args[0], "v": args[1], "val": int(args[2])}
    if ctor == "zImpliedAnnToF2":
        return {"kind": "ZImpliedAnnToF2", "parents": args[0], "u": args[1], "v": args[2]}
    if ctor == "zImpliedEquivToF2":
        return {
            "kind": "ZImpliedEquivToF2",
            "up_parents": args[0],
            "lo_parents": args[1],
            "u": args[2],
            "v": args[3],
            "rhs": int(args[4]),
            "d_up": args[5],
            "d_lo": args[6],
        }
    if ctor == "zImpliedEqualityToF2":
        return {
            "kind": "ZImpliedEqualityToF2",
            "up_parents": args[0],
            "lo_parents": args[1],
            "coeffs": [[v, c] for c, v in args[2]],
            "k": args[3],
            "d_up": args[4],
            "d_lo": args[5],
        }
    raise ValueError(f"Unknown parsed step ctor: {ctor}")


def validate_lean_tree_semantics(lean_path: str) -> dict[str, int]:
    """Replay exact `Certificate.lean` `verifyProofTree` semantics on the `.lean` file on disk."""
    formula, tree = _parse_lean_tree_module(lean_path)

    counts = {
        "clauses": len(formula),
        "lean_root_steps": 0,
        "lean_sub_steps": 0,
        "leaves": 0,
        "splits": 0,
        "max_depth": 0,
    }

    def run_lean_steps(
        steps: list[tuple[str, tuple[Any, ...]]],
        st: LeanPathState,
        is_sub: bool,
    ) -> None:
        for ctor, args in steps:
            if ctor == "f2Contradiction":
                (lid,) = args
                c = st.f2_map[lid]
                assert c[0] == [] and c[1] is True, f"f2Contradiction {lid} not 0=1"
                st.refuted = True
            elif ctor == "failedLiteralElim":
                assert not is_sub
                v, fval, refs, sub_steps = args
                sub_st = LeanPathState(formula)
                sub_st.push_f2([v], not fval)
                for rv, rval, rlid in refs:
                    assert st.is_const(rlid, rv, rval)
                    sub_st.push_f2([rv], rval)
                run_lean_steps(sub_steps, sub_st, is_sub=True)
                assert sub_st.refuted, "FLE subproof did not set refuted := true"
                counts["lean_sub_steps"] += len(sub_steps)
                st.push_f2([v], fval)
            else:
                st.apply_step(_step_tuple_to_json_dict(ctor, args), is_sub=is_sub)

    def check_node(node: tuple[str, Any], st: LeanPathState, depth: int) -> None:
        counts["max_depth"] = max(counts["max_depth"], depth)
        tag, payload = node
        if tag == "leaf":
            counts["leaves"] += 1
            counts["lean_root_steps"] += len(payload)
            run_lean_steps(payload, st, is_sub=False)
            assert st.refuted, f"Leaf at depth {depth} did not end with st.refuted = true"
        elif tag == "split":
            counts["splits"] += 1
            prefix, coeffs, le_rhs, ge_rhs, le_branch, ge_branch = payload
            assert len(coeffs) > 0 and ge_rhs <= le_rhs + 1, "Invalid split guard"
            counts["lean_root_steps"] += len(prefix)
            run_lean_steps(prefix, st, is_sub=False)

            st_le = st.clone()
            st_le.push_int(coeffs, le_rhs)
            check_node(le_branch, st_le, depth + 1)

            st_ge = st.clone()
            st_ge.push_int([(-c, v) for c, v in coeffs], -ge_rhs)
            check_node(ge_branch, st_ge, depth + 1)
        else:
            raise ValueError(f"Unknown parsed ProofTree tag: {tag}")

    check_node(tree, LeanPathState(formula), 0)
    counts["lean_combined_steps"] = counts["lean_root_steps"] + counts["lean_sub_steps"]
    return counts


def validate_all_f7_json_certs() -> int:
    """Replay exact `Certificate.lean` semantics over all JSON certs in `reports/the_door/f7_certs/`."""
    json_files = sorted(f for f in os.listdir(F7_CERT_DIR) if f.endswith(".json"))
    assert len(json_files) == 20, f"Expected 20 F7 certs, found {len(json_files)}"

    def check_json_node(clauses: list[tuple[int, int, int]], node: dict[str, Any], st: LeanPathState) -> None:
        if node["kind"] == "Leaf":
            for step in node["steps"]:
                st.apply_step(step, is_sub=False)
            if not st.refuted:
                assert st.find_f2_contradiction_lid() is not None, "JSON leaf unclosed"
        elif node["kind"] == "Split":
            coeffs = [(int(c), int(v)) for v, c in node["coeffs"]]
            le_rhs, ge_rhs = int(node["le_rhs"]), int(node["ge_rhs"])
            assert len(coeffs) > 0 and ge_rhs <= le_rhs + 1
            for step in node["prefix"]:
                st.apply_step(step, is_sub=False)
            st_le = st.clone()
            st_le.push_int(coeffs, le_rhs)
            check_json_node(clauses, node["le_branch"], st_le)
            st_ge = st.clone()
            st_ge.push_int([(-c, v) for c, v in coeffs], -ge_rhs)
            check_json_node(clauses, node["ge_branch"], st_ge)
        else:
            raise ValueError(node["kind"])

    for jf in json_files:
        with open(os.path.join(F7_CERT_DIR, jf), "r", encoding="utf-8") as f:
            d = json.load(f)
        opb_path = os.path.join(F7_OPB_DIR, jf.replace(".json", ".opb"))
        n_vars, clauses = parse_opb(opb_path)
        assert n_vars == d["n_vars"] and len(clauses) == d["m_clauses"]
        check_json_node(clauses, d["tree"], LeanPathState(clauses))

    return len(json_files)


def main() -> None:
    parser = argparse.ArgumentParser(description="Export and validate F7 Layer 3.0 Lean 4 certificates.")
    parser.add_argument(
        "--validate-only",
        action="store_true",
        help="Skip rewriting .lean files and only validate existing exported F7 cert(s) + all 20 JSON certs.",
    )
    args = parser.parse_args()

    # Smallest/cleanest n=120 F7 (g_hyp=6) backward-cone pruned certificate:
    specs = [
        ("F7_rand_g6_n120_m94_s121001.json", "F7120s121001Cert", "F7120s121001Cert.lean"),
    ]

    for json_name, ns_name, lean_name in specs:
        out_path = os.path.join(GEN_DIR, lean_name)
        if not args.validate_only:
            res = export_f7_cert(json_name, ns_name, lean_name)
            replay = validate_lean_tree_semantics(res["out_path"])
            assert replay["clauses"] == res["m_clauses"]
            assert replay["lean_root_steps"] == res["lean_root_steps"]
            assert replay["lean_sub_steps"] == res["lean_sub_steps"]
            assert replay["lean_combined_steps"] == res["lean_combined_steps"]
            assert replay["leaves"] == res["leaf_count"]
            assert replay["splits"] == res["split_count"]
            assert replay["max_depth"] == res["max_depth"]
            print(
                f"[OK] {json_name} -> {lean_name}: "
                f"n={res['n_vars']}, m={res['m_clauses']}, "
                f"raw={res['raw_step_count']} -> pruned={res['pruned_step_count']} -> "
                f"lean={res['lean_root_steps']}+{res['lean_sub_steps']}={res['lean_combined_steps']} "
                f"(leaves={res['leaf_count']}, splits={res['split_count']}, depth={res['max_depth']}, "
                f"max_int_bits={res['max_int_bits']}, max_farkas_bits={res['max_farkas_int_bits']}, "
                f"farkas_lifts={res['farkas_lift_count']}, lines={res['line_count']}; "
                f"1:1 disk Lean replay verified)"
            )
        else:
            replay = validate_lean_tree_semantics(out_path)
            print(f"[OK] Validated {lean_name} from disk: {replay}")

    n_json = validate_all_f7_json_certs()
    print(f"[OK] All {n_json}/20 F7 JSON certificates replayed cleanly under Certificate.lean semantics.")


if __name__ == "__main__":
    main()
