#!/opt/homebrew/bin/python3.11
"""
Export backward-cone pruned Layer 2.8 UNSAT certificates for F4 benchmarks into
pure Lean 4.36.0 modules under `lean4_layer3/Monotone1in3Layer3/GeneratedCerts/`,
and independently validate every exported Lean constructor/argument against both
`verify_module1_and_fle_steps` and an exact Python mirror of `Certificate.lean`.

Strictly read-only on `reports/open_problem_figures/`, `rust_layer2/`, `src/`, `tests/`.
"""

from __future__ import annotations

import json
import os
import re
import sys
from typing import Any

WORKSPACE = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
OPB_DIR = os.path.join(WORKSPACE, "benchmarks", "opb")
GEN_DIR = os.path.join(os.path.dirname(__file__), "Monotone1in3Layer3", "GeneratedCerts")
ANATOMY_JSON = os.path.join(
    WORKSPACE, "reports", "open_problem_figures", "f4_fle_anatomy_results.json"
)

sys.path.insert(0, os.path.join(WORKSPACE, "src"))
sys.path.insert(0, os.path.join(WORKSPACE, "reports", "open_problem_figures"))

from f4_fle_anatomy import prune_certificate, run_fle_with_config  # noqa: E402
from module1_fle_cascade_lab import (  # noqa: E402
    LinEq,
    RustIncidence,
    parse_opb,
    verify_module1_and_fle_steps,
)

CHUNK_SIZE = 150


def _bool_lean(val: int | bool) -> str:
    return "true" if bool(val) else "false"


def _find_contra_lid(
    clauses: list[tuple[int, int, int]],
    steps: list[dict[str, Any]],
    assumed_consts: list[tuple[int, int]] | None = None,
) -> tuple[int, int]:
    """Return `(contra_lid, total_lin_lemmas)` matching `Certificate.lean`'s `f2Count`."""
    lin_lemmas: list[LinEq] = []
    if assumed_consts is not None:
        for v, val in assumed_consts:
            lin_lemmas.append(LinEq(mask=(1 << v), rhs=(val & 1)))

    contra_lid: int | None = None
    for step in steps:
        k = step["kind"]
        if k == "ClauseF2Axiom":
            a, b, c = clauses[step["c_idx"]]
            eq = LinEq(mask=(1 << a) ^ (1 << b) ^ (1 << c), rhs=1)
            lid = len(lin_lemmas)
            lin_lemmas.append(eq)
            if eq.is_contradiction() and contra_lid is None:
                contra_lid = lid
        elif k == "F2Xor":
            eq = LinEq(
                mask=lin_lemmas[step["lhs"]].mask ^ lin_lemmas[step["rhs"]].mask,
                rhs=lin_lemmas[step["lhs"]].rhs ^ lin_lemmas[step["rhs"]].rhs,
            )
            lid = len(lin_lemmas)
            lin_lemmas.append(eq)
            if eq.is_contradiction() and contra_lid is None:
                contra_lid = lid
        elif k == "DupLiteralZero":
            lin_lemmas.append(LinEq(mask=(1 << step["v"]), rhs=0))
        elif k == "TripleLiteralContradiction":
            lid = len(lin_lemmas)
            lin_lemmas.append(LinEq(mask=0, rhs=1))
            if contra_lid is None:
                contra_lid = lid
        elif k == "EquivAnnihilatorZero":
            lin_lemmas.append(LinEq(mask=(1 << step["u"]), rhs=0))
        elif k == "ConstOneAnnihilator":
            lin_lemmas.append(LinEq(mask=(1 << step["v"]), rhs=0))
        elif k == "ClauseMulAllZero":
            lin_lemmas.append(LinEq(mask=(1 << step["w"]), rhs=0))
        elif k == "NegEquivClauseZero":
            lin_lemmas.append(LinEq(mask=(1 << step["c_lit"]), rhs=0))
        elif k == "UnitOneForcesZero":
            lin_lemmas.append(LinEq(mask=(1 << step["target"]), rhs=0))
        elif k == "UnitTwoZerosForceOne":
            lin_lemmas.append(LinEq(mask=(1 << step["target"]), rhs=1))
        elif k in ("UnitAllZeroContradiction", "UnitTwoOnesContradiction"):
            lid = len(lin_lemmas)
            lin_lemmas.append(LinEq(mask=0, rhs=1))
            if contra_lid is None:
                contra_lid = lid
        elif k == "FailedLiteralElim":
            lin_lemmas.append(LinEq(mask=(1 << step["v"]), rhs=(step["forced_val"] & 1)))
        elif k in ("ClauseAnnihilator", "ConstZeroAnnihilator", "SubstAnnihilator", "Deg3TransitivityAnnihilator"):
            pass
        else:
            raise ValueError(f"Unsupported step kind: {k}")

    assert contra_lid is not None, "Trace did not derive a contradiction lemma"
    return contra_lid, len(lin_lemmas)


def _format_simple_step(step: dict[str, Any]) -> str:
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
    if k == "UnitOneForcesZero":
        return f".unitOneForcesZero {step['c_idx']} {step['const_id']} {step['u']} {step['target']}"
    if k == "UnitTwoZerosForceOne":
        return f".unitTwoZerosForceOne {step['c_idx']} {step['z1_id']} {step['z2_id']} {step['target']}"
    if k == "UnitAllZeroContradiction":
        return f".unitAllZeroContradiction {step['c_idx']} {step['z1_id']} {step['z2_id']} {step['z3_id']}"
    if k == "UnitTwoOnesContradiction":
        return f".unitTwoOnesContradiction {step['c_idx']} {step['o1_id']} {step['o2_id']}"
    raise ValueError(f"Unexpected simple step kind: {k}")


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


def generate_and_export(
    opb_filename: str,
    namespace_name: str,
    out_filename: str,
) -> dict[str, Any]:
    opb_path = os.path.join(OPB_DIR, opb_filename)
    n_vars, clauses = parse_opb(opb_path)
    inc = RustIncidence(n_vars, clauses)

    run_res = run_fle_with_config(
        n_vars,
        clauses,
        inc,
        fixed_zero_f2xor=True,
        weight2_sig_by_rhs=True,
        fixed_w_deg3=True,
        probe_budget=None,
        max_rounds=32,
        record_proof=True,
    )
    assert run_res["unsat"], f"{opb_filename} did not refute"

    raw_steps = run_res["root_alg"].proof_steps
    raw_ver = verify_module1_and_fle_steps(n_vars, clauses, raw_steps, assumed_consts=None)
    assert raw_ver["derived_contradiction"]

    pruned_res = prune_certificate(n_vars, clauses, raw_steps, assumed_consts=None)
    pruned_steps = pruned_res["pruned_steps"]
    pruned_ver = verify_module1_and_fle_steps(n_vars, clauses, pruned_steps, assumed_consts=None)
    assert pruned_ver["derived_contradiction"]

    lines: list[str] = [
        "import Monotone1in3Layer3.Certificate",
        "",
        f"/-! Auto-generated by `lean4_layer3/export_f4_certs.py` from `{opb_filename}`",
        f"    (n = {n_vars}, m = {len(clauses)}, raw_root_steps = {len(raw_steps)}, pruned_root_steps = {len(pruned_steps)}). -/",
        f"namespace Monotone1in3.{namespace_name}",
        "open Monotone1in3",
        "",
    ]

    formula_items = [f"({a}, {b}, {c})" for a, b, c in clauses]
    _emit_chunked_list(lines, "formula", "Formula1in3", formula_items, is_private=False)
    lines.append("")

    # Emit FLE subproofs first
    fle_sub_defs: dict[int, str] = {}
    fle_counter = 0
    pruned_sub_total = 0
    lean_sub_total = 0

    for sidx, step in enumerate(pruned_steps):
        if step["kind"] != "FailedLiteralElim":
            continue
        sub_steps = step["sub_steps"]
        pruned_sub_total += len(sub_steps)
        sub_assumed = [(step["v"], 1 - step["forced_val"])] + [
            (rv, rval) for rv, rval, _ in step["root_const_refs"]
        ]
        sub_contra_lid, _ = _find_contra_lid(clauses, sub_steps, assumed_consts=sub_assumed)
        sub_items = [_format_simple_step(st) for st in sub_steps]
        sub_items.append(f".f2Contradiction {sub_contra_lid}")
        lean_sub_total += len(sub_items)
        sub_name = f"fle_{fle_counter}_sub"
        fle_sub_defs[sidx] = sub_name
        fle_counter += 1
        _emit_chunked_list(lines, sub_name, "List UnifiedProofStep", sub_items, is_private=True)
        lines.append("")

    root_contra_lid, _ = _find_contra_lid(clauses, pruned_steps, assumed_consts=None)
    cert_items: list[str] = []
    for sidx, step in enumerate(pruned_steps):
        if step["kind"] == "FailedLiteralElim":
            refs_str = ", ".join(
                f"({rv}, {_bool_lean(rval)}, {rlid})"
                for rv, rval, rlid in step["root_const_refs"]
            )
            cert_items.append(
                f".failedLiteralElim {step['v']} {_bool_lean(step['forced_val'])} [{refs_str}] {fle_sub_defs[sidx]}"
            )
        else:
            cert_items.append(_format_simple_step(step))
    cert_items.append(f".f2Contradiction {root_contra_lid}")

    _emit_chunked_list(lines, "cert", "List UnifiedProofStep", cert_items, is_private=False)
    lines.append("")
    lines.append(f"end Monotone1in3.{namespace_name}")
    lines.append("")

    out_path = os.path.join(GEN_DIR, out_filename)
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))

    return {
        "opb_filename": opb_filename,
        "out_path": out_path,
        "n_vars": n_vars,
        "m_clauses": len(clauses),
        "raw_root_steps": len(raw_steps),
        "pruned_root_steps": len(pruned_steps),
        "pruned_sub_steps": pruned_sub_total,
        "pruned_combined_steps": len(pruned_steps) + pruned_sub_total,
        "lean_root_steps": len(cert_items),
        "lean_sub_steps": lean_sub_total,
        "lean_combined_steps": len(cert_items) + lean_sub_total,
        "pruned_root_step_counts": pruned_ver["step_counts"],
    }


# ---------------------------------------------------------------------------
# Independent Lean-Semantics Replay Validator (Parses Exported .lean File)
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


def _parse_bool(tok: str) -> bool:
    if tok == "true":
        return True
    if tok == "false":
        return False
    raise ValueError(f"Invalid Lean bool token: {tok!r}")


def _parse_lean_cert_module(lean_path: str) -> tuple[list[tuple[int, int, int]], list[tuple[str, tuple[Any, ...]]]]:
    """Parse an exported `GeneratedCerts/*.lean` file directly from disk."""
    with open(lean_path, "r", encoding="utf-8") as f:
        text = f.read()

    defs: dict[str, list[str]] = {}
    concats: dict[str, list[str]] = {}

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
        m_concat = re.match(r"^(?:private )?def (\w+) : [^=]+ := (.+)$", line)
        if m_concat:
            name = m_concat.group(1)
            rhs = m_concat.group(2).strip()
            if rhs == "[]":
                defs[name] = []
            else:
                concats[name] = [p.strip() for p in rhs.split("++")]
        i += 1

    def resolve_list(name: str) -> list[str]:
        if name in defs:
            return defs[name]
        if name in concats:
            res: list[str] = []
            for part in concats[name]:
                res.extend(resolve_list(part))
            return res
        raise KeyError(f"Missing Lean def: {name}")

    formula_raw = resolve_list("formula")
    formula: list[tuple[int, int, int]] = []
    for item in formula_raw:
        m = re.fullmatch(r"\((\d+),\s*(\d+),\s*(\d+)\)", item)
        assert m, f"Bad clause syntax: {item}"
        formula.append((int(m.group(1)), int(m.group(2)), int(m.group(3))))

    def parse_step(item: str) -> tuple[str, tuple[Any, ...]]:
        if item.startswith(".failedLiteralElim "):
            m = re.fullmatch(
                r"\.failedLiteralElim (\d+) (true|false) \[(.*)\] (\w+)", item
            )
            assert m, f"Bad failedLiteralElim syntax: {item}"
            v = int(m.group(1))
            fval = _parse_bool(m.group(2))
            refs_raw = m.group(3).strip()
            refs: list[tuple[int, bool, int]] = []
            if refs_raw:
                for rm in re.finditer(r"\((\d+),\s*(true|false),\s*(\d+)\)", refs_raw):
                    refs.append((int(rm.group(1)), _parse_bool(rm.group(2)), int(rm.group(3))))
            sub_items = resolve_list(m.group(4))
            sub_steps = [parse_step(si) for si in sub_items]
            return ("failedLiteralElim", (v, fval, refs, sub_steps))
        parts = item.split()
        ctor = parts[0][1:]
        args = tuple(int(p) for p in parts[1:])
        return (ctor, args)

    cert_steps = [parse_step(si) for si in resolve_list("cert")]
    return formula, cert_steps


def validate_lean_cert_semantics(lean_path: str) -> dict[str, int]:
    """Replay exact `Certificate.lean` semantics on the parsed `.lean` file from disk."""
    formula, cert_steps = _parse_lean_cert_module(lean_path)

    def run_steps(
        steps: list[tuple[str, tuple[Any, ...]]],
        init_f2: list[tuple[list[int], bool]],
        is_sub: bool,
    ) -> tuple[bool, int]:
        f2_map: dict[int, tuple[list[int], bool]] = {i: c for i, c in enumerate(init_f2)}
        f2_count = len(init_f2)
        ann_map: set[tuple[int, int]] = set()
        refuted = False
        sub_count = 0

        def push_f2(vars_lst: list[int], rhs: bool) -> None:
            nonlocal f2_count
            f2_map[f2_count] = (vars_lst, rhs)
            f2_count += 1

        def has_ann(u: int, v: int) -> bool:
            p = (u, v) if u <= v else (v, u)
            return p in ann_map

        def push_ann(u: int, v: int) -> None:
            p = (u, v) if u <= v else (v, u)
            ann_map.add(p)

        def is_const(lid: int, v: int, val: bool) -> bool:
            c = f2_map.get(lid)
            return c is not None and c[0] == [v] and c[1] == val

        def is_pair_eq(lid: int, u: int, v: int, rhs: bool) -> bool:
            c = f2_map.get(lid)
            return (
                c is not None
                and u != v
                and (c[0] == [u, v] or c[0] == [v, u])
                and c[1] == rhs
            )

        for ctor, args in steps:
            if ctor == "clauseF2Axiom":
                (c_idx,) = args
                a, b, c = formula[c_idx]
                push_f2(_f2_xor_reduce([a, b], [c]), True)
            elif ctor == "f2Xor":
                lhs, rhs = args
                c1, c2 = f2_map[lhs], f2_map[rhs]
                push_f2(_f2_xor_reduce(c1[0], c2[0]), c1[1] ^ c2[1])
            elif ctor == "clauseAnnihilator":
                c_idx, u, v = args
                cl = formula[c_idx]
                assert u != v and u in cl and v in cl
                push_ann(u, v)
            elif ctor == "dupLiteralZero":
                c_idx, v = args
                a, b, c = formula[c_idx]
                assert (a == v and b == v) or (a == v and c == v) or (b == v and c == v)
                push_f2([v], False)
            elif ctor == "tripleLiteralContradiction":
                (c_idx,) = args
                a, b, c = formula[c_idx]
                assert a == b == c
                push_f2([], True)
                refuted = True
            elif ctor == "equivAnnihilatorZero":
                eq_id, u, v = args
                assert is_pair_eq(eq_id, u, v, False) and has_ann(u, v)
                push_f2([u], False)
            elif ctor == "constOneAnnihilator":
                const_id, u, v = args
                assert is_const(const_id, u, True) and has_ann(u, v)
                push_f2([v], False)
            elif ctor == "constZeroAnnihilator":
                assert not is_sub
                const_id, u, v = args
                assert is_const(const_id, u, False)
                push_ann(u, v)
            elif ctor == "substAnnihilator":
                eq_id, u, v, w = args
                assert is_pair_eq(eq_id, u, v, False) and has_ann(u, w)
                push_ann(v, w)
            elif ctor == "clauseMulAllZero":
                c_idx, w = args
                a, b, c = formula[c_idx]
                assert has_ann(w, a) and has_ann(w, b) and has_ann(w, c)
                push_f2([w], False)
            elif ctor == "deg3TransitivityAnnihilator":
                c_idx, w, c_lit, z = args
                cl = formula[c_idx]
                assert c_lit in cl and has_ann(c_lit, z)
                for lit in cl:
                    if lit != c_lit:
                        assert has_ann(w, lit)
                push_ann(w, z)
            elif ctor == "negEquivClauseZero":
                c_idx, eq_id, c_lit = args
                a, b, c = formula[c_idx]
                if a == c_lit:
                    assert is_pair_eq(eq_id, b, c, True)
                elif b == c_lit:
                    assert is_pair_eq(eq_id, a, c, True)
                elif c == c_lit:
                    assert is_pair_eq(eq_id, a, b, True)
                else:
                    raise AssertionError("c_lit not in clause")
                push_f2([c_lit], False)
            elif ctor == "unitOneForcesZero":
                c_idx, const_id, u, target = args
                cl = formula[c_idx]
                assert is_const(const_id, u, True) and u != target and u in cl and target in cl
                push_f2([target], False)
            elif ctor == "unitTwoZerosForceOne":
                c_idx, z1_id, z2_id, target = args
                a, b, c = formula[c_idx]
                l1, l2 = f2_map[z1_id], f2_map[z2_id]
                ok = (
                    (a == target and ((l1[0] == [b] and l2[0] == [c]) or (l1[0] == [c] and l2[0] == [b])))
                    or (b == target and ((l1[0] == [a] and l2[0] == [c]) or (l1[0] == [c] and l2[0] == [a])))
                    or (c == target and ((l1[0] == [a] and l2[0] == [b]) or (l1[0] == [b] and l2[0] == [a])))
                )
                assert ok and not l1[1] and not l2[1]
                push_f2([target], True)
            elif ctor == "unitAllZeroContradiction":
                c_idx, z1_id, z2_id, z3_id = args
                a, b, c = formula[c_idx]
                assert is_const(z1_id, a, False) and is_const(z2_id, b, False) and is_const(z3_id, c, False)
                push_f2([], True)
                refuted = True
            elif ctor == "unitTwoOnesContradiction":
                c_idx, o1_id, o2_id = args
                cl = formula[c_idx]
                cnt = sum(1 for lit in cl if is_const(o1_id, lit, True) or is_const(o2_id, lit, True))
                assert cnt >= 2
                push_f2([], True)
                refuted = True
            elif ctor == "f2Contradiction":
                (lid,) = args
                c = f2_map[lid]
                assert c[0] == [] and c[1] is True
                refuted = True
            elif ctor == "failedLiteralElim":
                assert not is_sub
                v, fval, refs, sub_steps = args
                for rv, rval, rlid in refs:
                    assert is_const(rlid, rv, rval)
                sub_init = [([v], not fval)] + [([rv], rval) for rv, rval, _ in refs]
                sub_refuted, _ = run_steps(sub_steps, sub_init, is_sub=True)
                assert sub_refuted
                sub_count += len(sub_steps)
                push_f2([v], fval)
            else:
                raise ValueError(f"Unknown/unsupported Lean constructor in F4 cert: {ctor}")

        return refuted, sub_count

    refuted, total_sub = run_steps(cert_steps, [], is_sub=False)
    assert refuted, f"{lean_path} did not end refuted"
    return {
        "clauses": len(formula),
        "lean_root_steps": len(cert_steps),
        "lean_sub_steps": total_sub,
        "lean_combined_steps": len(cert_steps) + total_sub,
    }


def main() -> None:
    specs = [
        ("F4_3sat_high_girth_t300_s20304511.opb", "F4300s4511Cert", "F4300s4511Cert.lean"),
        ("F4_3sat_high_girth_t600_s20329736.opb", "F4600s9736Cert", "F4600s9736Cert.lean"),
    ]
    with open(ANATOMY_JSON, "r", encoding="utf-8") as f:
        anatomy = json.load(f)

    # Extract reference counts from f4_fle_anatomy_results.json
    ref_300 = next(
        row
        for row in anatomy["section4_cross_family_sweep"]["instances"]
        if row["label"] == "F4_3sat_high_girth_t300_s20304511.opb"
    )
    ref_600 = anatomy["section1_subproof_dissection"]["F4_600_s9736"]
    refs = {
        "F4_3sat_high_girth_t300_s20304511.opb": {
            "n_vars": ref_300["n_vars"],
            "m_clauses": ref_300["m_clauses"],
            "pruned_root_steps": ref_300["pruned_root_steps"],
            "pruned_combined_steps": ref_300["pruned_combined_steps"],
            "pruned_root_step_counts": ref_300["pruned_root_step_counts"],
        },
        "F4_3sat_high_girth_t600_s20329736.opb": {
            "n_vars": ref_600["n_vars"],
            "m_clauses": ref_600["m_clauses"],
            "pruned_root_steps": ref_600["pruned_root_steps_count"],
            "pruned_combined_steps": ref_600["pruned_combined_steps"],
            "pruned_root_step_counts": ref_600["pruned_root_step_counts"],
        },
    }

    for opb_name, ns_name, lean_name in specs:
        res = generate_and_export(opb_name, ns_name, lean_name)
        ref = refs[opb_name]
        assert res["n_vars"] == ref["n_vars"]
        assert res["m_clauses"] == ref["m_clauses"]
        assert res["pruned_root_steps"] == ref["pruned_root_steps"]
        assert res["pruned_combined_steps"] == ref["pruned_combined_steps"]
        assert res["pruned_root_step_counts"] == ref["pruned_root_step_counts"]

        replay = validate_lean_cert_semantics(res["out_path"])
        assert replay["clauses"] == res["m_clauses"]
        assert replay["lean_root_steps"] == res["lean_root_steps"]
        assert replay["lean_sub_steps"] == res["lean_sub_steps"]
        assert replay["lean_combined_steps"] == res["lean_combined_steps"]

        print(
            f"[OK] {opb_name} -> {lean_name}: "
            f"n={res['n_vars']}, m={res['m_clauses']}, "
            f"pruned={res['pruned_root_steps']}+{res['pruned_sub_steps']}={res['pruned_combined_steps']}, "
            f"lean={res['lean_root_steps']}+{res['lean_sub_steps']}={res['lean_combined_steps']} "
            f"(1:1 JSON parity + Lean replay verified)"
        )


if __name__ == "__main__":
    main()
