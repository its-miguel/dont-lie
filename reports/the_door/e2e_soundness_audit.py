#!/opt/homebrew/bin/python3.11
"""Independent End-to-End Soundness Audit for Paper III (The Door).

Verifies all five soundness subsystems across the F7 locked vault,
Control Baseline, Keys 1-4, solver AST/import hygiene, live self-tests /
certificate spot-checks, and parallel workspace ownership boundaries.

Usage:
    /opt/homebrew/bin/python3.11 reports/the_door/e2e_soundness_audit.py
    /opt/homebrew/bin/python3.11 reports/the_door/e2e_soundness_audit.py --self-test
    /opt/homebrew/bin/python3.11 reports/the_door/e2e_soundness_audit.py --full-l28
"""

from __future__ import annotations

import argparse
import ast
import csv
from datetime import datetime, timezone
import json
import math
from pathlib import Path
import statistics
import subprocess
import sys
import time
from typing import Any, Sequence

from pysat.formula import CNF
from pysat.solvers import Cadical195
import z3

_SCRIPT_PATH = Path(__file__).resolve()
_DOOR_DIR = _SCRIPT_PATH.parent
_REPO_ROOT = _DOOR_DIR.parents[1]
_SRC_DIR = _REPO_ROOT / "src"

for p in (str(_DOOR_DIR), str(_SRC_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import baseline_deg_branch_fle  # noqa: E402
import f7_generator_and_audit  # noqa: E402
import key1_bidirectional_sp  # noqa: E402
import key2_sp_quotient  # noqa: E402
import key3_sos_sdp  # noqa: E402
import key4_tensor_dual  # noqa: E402
import layer28_mirror  # noqa: E402
from monotone_1in3.instance import Monotone1in3Instance  # noqa: E402

PYTHON_BIN = "/opt/homebrew/bin/python3.11"

MANIFEST_HEADER = [
    "suite",
    "instance_id",
    "family",
    "target_n",
    "n_vars",
    "m_clauses",
    "ground_truth",
    "cnf_path",
    "opb_path",
    "cert_method",
    "g_hyp",
]

EXPECTED_SCALES = [120, 180, 250, 350, 500]

FORBIDDEN_IMPORT_ROOTS = frozenset(
    {
        "z3",
        "pysat",
        "cryptominisat",
        "pycryptosat",
        "numpy",
        "scipy",
        "cvxpy",
        "networkx",
        "sympy",
        "ortools",
        "pulp",
        "highspy",
        "quimb",
        "cotengra",
        "subprocess",
        "ctypes",
        "cffi",
        "multiprocessing",
        "importlib",
    }
)

FORBIDDEN_CALL_NAMES = frozenset({"eval", "exec", "compile", "__import__"})
FORBIDDEN_NAME_REFS = frozenset(
    {
        "getattr",
        "__builtins__",
        "globals",
        "locals",
        "vars",
        "importlib",
        "eval",
        "exec",
        "compile",
        "__import__",
    }
)
DANGEROUS_OS_EXACT = frozenset(
    {"system", "popen", "forkpty", "posix_spawn", "posix_spawnp"}
)


def _is_dangerous_os_func(name: str) -> bool:
    return name in DANGEROUS_OS_EXACT or name.startswith(("spawn", "exec"))


FORBIDDEN_ATTR_CALLS = frozenset(
    {
        ("os", "system"),
        ("os", "popen"),
        ("subprocess", "run"),
        ("subprocess", "Popen"),
        ("subprocess", "call"),
        ("subprocess", "check_call"),
        ("subprocess", "check_output"),
    }
)

EXPECTED_DOOR_FILES = frozenset(
    {
        "layer28_mirror.py",
        "f7_generator_and_audit.py",
        "f7_audit.json",
        "baseline_deg_branch_fle.py",
        "results_baseline.json",
        "key1_bidirectional_sp.py",
        "results_key1.json",
        "key2_sp_quotient.py",
        "results_key2.json",
        "key3_sos_sdp.py",
        "results_key3.json",
        "key4_tensor_dual.py",
        "results_key4.json",
        "e2e_soundness_audit.py",
        "e2e_audit.json",
        "door_metrics.json",
        "door_discovery_report.md",
        # Phase 5 deliverables:
        "f7_certs",
        "rust_layer30_f7_results.json",
        "generate_paper3_figures.py",
        "paper3_fig1_f7_locked_vault.png",
        "paper3_fig1_f7_locked_vault.pdf",
        "paper3_fig2_keys_head_to_head.png",
        "paper3_fig2_keys_head_to_head.pdf",
        "paper3_fig3_rust_layer30_performance.png",
        "paper3_fig3_rust_layer30_performance.pdf",
        "paper3_fig4_lean4_proof_tree_pipeline.png",
        "paper3_fig4_lean4_proof_tree_pipeline.pdf",
        "paper3_figures_manifest.json",
    }
)


# ---------------------------------------------------------------------------
# Reusable Pure Helpers (also exercised by --self-test negative injections)
# ---------------------------------------------------------------------------


def _resolve_path(path: str | Path) -> Path:
    p = Path(path)
    if p.is_absolute():
        return p
    return _REPO_ROOT / p


def load_manifest_strict(manifest_path: Path) -> tuple[list[dict[str, Any]], list[str]]:
    errors: list[str] = []
    rows: list[dict[str, Any]] = []
    if not manifest_path.exists():
        return [], [f"Missing manifest: {manifest_path}"]

    with manifest_path.open("r", encoding="utf-8", newline="") as fh:
        reader = csv.reader(fh)
        try:
            header = next(reader)
        except StopIteration:
            return [], ["Empty manifest.csv"]
        if header != MANIFEST_HEADER:
            errors.append(f"Unexpected manifest header: {header!r} != {MANIFEST_HEADER!r}")
        for line_no, raw_vals in enumerate(reader, start=2):
            if len(raw_vals) != len(MANIFEST_HEADER):
                errors.append(f"Manifest line {line_no}: expected {len(MANIFEST_HEADER)} cols, got {len(raw_vals)}")
                continue
            row = dict(zip(MANIFEST_HEADER, raw_vals))
            for col in ("target_n", "n_vars", "m_clauses", "g_hyp"):
                try:
                    row[col] = int(row[col])
                except ValueError:
                    errors.append(f"Manifest line {line_no}: non-integer {col}={row[col]!r}")
            rows.append(row)

    if len(rows) != 20:
        errors.append(f"Expected 20 manifest rows, found {len(rows)}")
    return rows, errors


def check_opb_cnf_equivalence(
    inst: Monotone1in3Instance,
    cnf_nv: int,
    cnf_clauses: Sequence[Sequence[int]],
) -> tuple[bool, str]:
    if cnf_nv != inst.n_vars:
        return False, f"CNF nv={cnf_nv} != OPB n_vars={inst.n_vars}"
    expected_m4 = 4 * inst.m_clauses
    if len(cnf_clauses) != expected_m4:
        return False, f"CNF clause count={len(cnf_clauses)} != 4*m={expected_m4}"
    for ci, (a, b, c) in enumerate(inst.clauses):
        aa, bb, cc = a + 1, b + 1, c + 1
        expected_block = [
            [aa, bb, cc],
            [-aa, -bb],
            [-aa, -cc],
            [-bb, -cc],
        ]
        actual_block = [list(cl) for cl in cnf_clauses[4 * ci : 4 * ci + 4]]
        if actual_block != expected_block:
            return (
                False,
                f"OPB/CNF mismatch at clause {ci}: actual={actual_block!r} != expected={expected_block!r}",
            )
    return True, ""


def validate_nonnegative_proof_indices(
    steps: Sequence[dict[str, Any]],
    *,
    path: str = "root",
) -> list[str]:
    """Recursively verify zero negative indices in algebraic proof steps and FLE sub_steps."""
    index_fields = (
        "c_idx",
        "lhs",
        "rhs",
        "eq_id",
        "const_id",
        "z1_id",
        "z2_id",
        "z3_id",
        "o1_id",
        "o2_id",
        "u",
        "v",
        "w",
        "c_lit",
        "z",
        "target",
        "forced_val",
        "val",
        "row_id",
        "rid",
    )
    errs: list[str] = []
    for idx, step in enumerate(steps):
        if not isinstance(step, dict):
            errs.append(f"{path}[{idx}]: non-dict step")
            continue
        for fld in index_fields:
            if fld in step:
                val = step[fld]
                if fld == "rhs" and step.get("kind") in ("ExternalF2Eq", "BranchAssumeEq", "F2EquivToZ"):
                    pass
                if type(val) is not int:
                    errs.append(f"{path}[{idx}].{fld}: expected int, got {type(val).__name__}")
                elif val < 0:
                    errs.append(
                        f"{path}[{idx}]({step.get('kind')}): negative index {fld}={val}"
                    )
        if "root_const_refs" in step:
            refs = step["root_const_refs"]
            if not isinstance(refs, (list, tuple)):
                errs.append(f"{path}[{idx}]: non-list root_const_refs={refs!r}")
            else:
                for ref in refs:
                    if (
                        not isinstance(ref, (list, tuple))
                        or len(ref) != 3
                        or any(type(x) is not int or x < 0 for x in ref)
                    ):
                        errs.append(f"{path}[{idx}]: invalid/negative root_const_refs item={ref!r}")
        if step.get("kind") == "FailedLiteralElim" and "sub_steps" in step:
            errs.extend(
                validate_nonnegative_proof_indices(
                    step["sub_steps"], path=f"{path}[{idx}].sub_steps"
                )
            )
    return errs


def check_ast_hygiene_source(
    source_text: str,
    filename: str,
    *,
    allow_monotone_1in3: bool = False,
) -> tuple[bool, dict[str, Any], list[str]]:
    errors: list[str] = []
    tree = ast.parse(source_text, filename=filename)

    allowed_roots = set(sys.stdlib_module_names) | {"__future__", "layer28_mirror"}
    if allow_monotone_1in3:
        allowed_roots.add("monotone_1in3")

    imported_modules: set[str] = set()
    forbidden_imports: list[str] = []
    forbidden_calls: list[str] = []

    os_aliases: set[str] = set()
    importlib_aliases: set[str] = set()
    subprocess_aliases: set[str] = set()
    direct_dangerous_os: set[str] = set()

    # First collect import bindings so aliased modules/functions are caught regardless of order.
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                mod = alias.name
                root = mod.split(".")[0]
                bound = alias.asname or root
                imported_modules.add(mod)
                if mod == "os":
                    os_aliases.add(bound)
                if root == "importlib":
                    importlib_aliases.add(bound)
                if root == "subprocess":
                    subprocess_aliases.add(bound)
                if root in FORBIDDEN_IMPORT_ROOTS or root not in allowed_roots:
                    forbidden_imports.append(f"line {node.lineno}: import {mod}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root = mod.split(".")[0]
            imported_modules.add(mod)
            if root in FORBIDDEN_IMPORT_ROOTS or root not in allowed_roots:
                forbidden_imports.append(f"line {node.lineno}: from {mod} import ...")
            elif root == "monotone_1in3":
                allowed_sub = {
                    "monotone_1in3.bitwidth",
                    "monotone_1in3.instance",
                    "monotone_1in3.primitives",
                    "monotone_1in3.verifier",
                }
                if mod not in allowed_sub:
                    forbidden_imports.append(f"line {node.lineno}: disallowed monotone_1in3 import {mod}")
            elif mod == "os" or root == "os":
                for alias in node.names:
                    if alias.name == "*" or _is_dangerous_os_func(alias.name):
                        forbidden_imports.append(
                            f"line {node.lineno}: from {mod} import {alias.name}"
                        )
                        if alias.name != "*":
                            direct_dangerous_os.add(alias.asname or alias.name)

    for node in ast.walk(tree):
        if isinstance(node, ast.Name):
            if node.id in FORBIDDEN_NAME_REFS:
                forbidden_calls.append(f"line {node.lineno}: forbidden name reference {node.id}")
            elif node.id in direct_dangerous_os:
                forbidden_calls.append(f"line {node.lineno}: forbidden direct os name {node.id}")
        elif isinstance(node, ast.Attribute):
            if node.attr in ("__builtins__", "import_module", "__import__"):
                forbidden_calls.append(f"line {node.lineno}: forbidden attribute .{node.attr}")
            elif isinstance(node.value, ast.Name):
                if node.value.id in os_aliases and _is_dangerous_os_func(node.attr):
                    forbidden_calls.append(f"line {node.lineno}: {node.value.id}.{node.attr}")
                elif node.value.id in importlib_aliases:
                    forbidden_calls.append(f"line {node.lineno}: {node.value.id}.{node.attr}")
                elif node.value.id in subprocess_aliases:
                    forbidden_calls.append(f"line {node.lineno}: {node.value.id}.{node.attr}")
        elif isinstance(node, ast.Call):
            if not isinstance(node.func, (ast.Name, ast.Attribute)):
                forbidden_calls.append(
                    f"line {node.lineno}: dynamic non-Name/Attribute call {ast.dump(node.func)}"
                )
            elif isinstance(node.func, ast.Name) and node.func.id in (
                FORBIDDEN_CALL_NAMES | FORBIDDEN_NAME_REFS | direct_dangerous_os
            ):
                forbidden_calls.append(f"line {node.lineno}: {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                pair = (node.func.value.id, node.func.attr)
                if (
                    pair in FORBIDDEN_ATTR_CALLS
                    or (node.func.value.id in os_aliases and _is_dangerous_os_func(node.func.attr))
                    or node.func.value.id in importlib_aliases
                    or node.func.value.id in subprocess_aliases
                ):
                    forbidden_calls.append(f"line {node.lineno}: {pair[0]}.{pair[1]}()")

    forbidden_imports = list(dict.fromkeys(forbidden_imports))
    forbidden_calls = list(dict.fromkeys(forbidden_calls))

    for msg in forbidden_imports:
        errors.append(f"{filename}: forbidden import {msg}")
    for msg in forbidden_calls:
        errors.append(f"{filename}: forbidden dynamic/process call {msg}")

    info = {
        "imported_modules": sorted(imported_modules),
        "forbidden_imports": forbidden_imports,
        "forbidden_calls": forbidden_calls,
    }
    return len(errors) == 0, info, errors


def validate_solver_json_payload(
    solver_key: str,
    data: dict[str, Any],
    manifest_rows: list[dict[str, Any]],
) -> tuple[bool, dict[str, Any], list[str]]:
    """Validate schema, soundness flags, zero false claims, and aggregate arithmetic."""
    errors: list[str] = []
    manifest_ids = [r["instance_id"] for r in manifest_rows]
    manifest_by_id = {r["instance_id"]: r for r in manifest_rows}

    if not isinstance(data, dict):
        return False, {"false_claim_count": 1}, [f"{solver_key}: root payload is not a dict"]

    per_inst = data.get("per_instance")
    by_scale = data.get("by_scale")
    overall = data.get("overall_summary")
    if not isinstance(per_inst, list) or not isinstance(by_scale, dict) or not isinstance(overall, dict):
        return False, {"false_claim_count": 1}, [f"{solver_key}: missing per_instance/by_scale/overall_summary"]

    if len(per_inst) != len(manifest_rows):
        errors.append(f"{solver_key}: expected {len(manifest_rows)} per_instance rows, got {len(per_inst)}")

    got_ids = [r.get("instance_id") for r in per_inst]
    if got_ids != manifest_ids:
        errors.append(f"{solver_key}: per_instance instance_id order mismatch with manifest.csv")

    false_claims = 0
    solved_rows = 0
    status_counts: dict[str, int] = {}

    for row in per_inst:
        iid = row.get("instance_id", "<unknown>")
        m_row = manifest_by_id.get(iid)
        if m_row is not None:
            if row.get("n_vars") != m_row["n_vars"] or row.get("m_clauses") != m_row["m_clauses"]:
                errors.append(f"{solver_key}/{iid}: n_vars/m_clauses mismatch with manifest")
            if "g_hyp" in row and row["g_hyp"] != m_row["g_hyp"]:
                errors.append(f"{solver_key}/{iid}: g_hyp mismatch with manifest")
            if row.get("family") != m_row["family"]:
                errors.append(f"{solver_key}/{iid}: family mismatch with manifest")

        st = row.get("status")
        status_counts[str(st)] = status_counts.get(str(st), 0) + 1

        if st in ("VERIFIED_SAT", "FALSE_UNSAT", "ERROR", None):
            false_claims += 1
            errors.append(f"{solver_key}/{iid}: invalid/false status={st!r} on UNSAT F7")
        elif st == "VERIFIED_UNSAT":
            solved_rows += 1
            if row.get("soundness_verified") is not True:
                false_claims += 1
                errors.append(f"{solver_key}/{iid}: VERIFIED_UNSAT without soundness_verified=True")
            if solver_key == "key1" and row.get("solved") is not True:
                errors.append(f"{solver_key}/{iid}: VERIFIED_UNSAT with solved={row.get('solved')!r}")
            if solver_key == "key4" and (row.get("solve_rate") != 1.0 or row.get("false_claim") is not False):
                false_claims += 1
                errors.append(f"{solver_key}/{iid}: invalid key4 solved flags")
        elif st in ("TIMEOUT", "UNRESOLVED", "UNRESOLVED_MEM_CAP", "UNRESOLVED_TIMEOUT"):
            if solver_key == "baseline":
                ws = row.get("witness_summary", {})
                if row.get("soundness_verified") is not True:
                    errors.append(f"{solver_key}/{iid}: baseline TIMEOUT expected soundness_verified=True")
                if ws.get("open_stack_at_timeout", 0) <= 0:
                    errors.append(f"{solver_key}/{iid}: baseline TIMEOUT with open_stack_at_timeout <= 0")
            elif solver_key == "key1":
                if row.get("solved") is not False or row.get("soundness_verified") is not False:
                    errors.append(f"{solver_key}/{iid}: key1 TIMEOUT expected solved=False, soundness_verified=False")
            elif solver_key == "key4":
                if row.get("false_claim") is not False or row.get("soundness_verified") is not False or row.get("solve_rate") != 0.0:
                    errors.append(f"{solver_key}/{iid}: key4 unresolved flag mismatch")
        else:
            errors.append(f"{solver_key}/{iid}: unknown status={st!r}")

    # Dialect-specific aggregate checks
    if solver_key in ("baseline", "key2", "key3"):
        req_overall = ("total", "solved", "solve_rate", "verdict", "notes")
        for k in req_overall:
            if k not in overall:
                errors.append(f"{solver_key}: missing overall_summary.{k}")
        if overall.get("total") != len(per_inst):
            errors.append(f"{solver_key}: overall.total mismatch")
        if overall.get("solved") != solved_rows:
            errors.append(f"{solver_key}: overall.solved={overall.get('solved')} != {solved_rows}")
        exp_rate = round(solved_rows / len(per_inst), 4) if per_inst else 0.0
        if overall.get("solve_rate") != exp_rate:
            errors.append(f"{solver_key}: overall.solve_rate={overall.get('solve_rate')} != {exp_rate}")

        for sc in EXPECTED_SCALES:
            sc_s = str(sc)
            b = by_scale.get(sc_s)
            if not isinstance(b, dict):
                errors.append(f"{solver_key}: missing by_scale[{sc_s}]")
                continue
            sub = [r for r in per_inst if r.get("n_vars") == sc]
            sub_solved = sum(1 for r in sub if r.get("status") == "VERIFIED_UNSAT")
            if b.get("total") != len(sub) or b.get("solved") != sub_solved:
                errors.append(f"{solver_key}: by_scale[{sc_s}] total/solved mismatch")
            if b.get("solve_rate") != round(sub_solved / len(sub), 4):
                errors.append(f"{solver_key}: by_scale[{sc_s}] solve_rate mismatch")
            med_rt = float(statistics.median(r["runtime_sec"] for r in sub))
            if abs(float(b.get("median_runtime_sec", -1)) - med_rt) > 1e-4:
                errors.append(f"{solver_key}: by_scale[{sc_s}] median_runtime_sec mismatch")
            med_br = statistics.median(r["iterations_or_branches"] for r in sub)
            if b.get("median_branches") != med_br:
                errors.append(f"{solver_key}: by_scale[{sc_s}] median_branches mismatch")
            if b.get("max_int_bits") != max(r["max_int_bits"] for r in sub):
                errors.append(f"{solver_key}: by_scale[{sc_s}] max_int_bits mismatch")
            if b.get("peak_memory_bytes") != max(r["peak_memory_bytes"] for r in sub):
                errors.append(f"{solver_key}: by_scale[{sc_s}] peak_memory_bytes mismatch")
            if solver_key == "key2":
                med_2way = statistics.median(
                    r.get("witness_summary", {}).get("two_way_branch_splits", -1) for r in sub
                )
                if b.get("median_two_way_splits") != med_2way:
                    errors.append(f"key2: by_scale[{sc_s}] median_two_way_splits mismatch")

        if solver_key == "key2":
            if overall.get("all_soundness_verified") is not True or not all(
                r.get("soundness_verified") is True for r in per_inst
            ):
                errors.append("key2: overall.all_soundness_verified must be True and match all rows")
            st_a = overall.get("stage_a_summary")
            if not isinstance(st_a, dict):
                errors.append("key2: missing overall_summary.stage_a_summary")
            else:
                exp_sp_conv = sum(1 for r in per_inst if r.get("stage_a", {}).get("sp_converged") is True)
                exp_bp_conv = sum(1 for r in per_inst if r.get("stage_a", {}).get("bp_converged") is True)
                exp_root_fle = sum(r.get("stage_a", {}).get("root_fle_elims", 0) for r in per_inst)
                exp_collapsed = sum(1 for r in per_inst if r.get("stage_a", {}).get("probe_collapsed") is True)
                exp_l2_init = max(r.get("stage_a", {}).get("l2_null_initial", -1) for r in per_inst)
                exp_l2_after_med = float(
                    statistics.median(r.get("stage_a", {}).get("l2_null_after_probe", -1) for r in per_inst)
                )
                if st_a.get("sp_converged_count") != exp_sp_conv:
                    errors.append("key2: stage_a_summary.sp_converged_count mismatch")
                if st_a.get("bp_converged_count") != exp_bp_conv:
                    errors.append("key2: stage_a_summary.bp_converged_count mismatch")
                if st_a.get("root_fle_elims_total") != exp_root_fle:
                    errors.append("key2: stage_a_summary.root_fle_elims_total mismatch")
                if st_a.get("stage_a_probe_collapsed_count") != exp_collapsed:
                    errors.append("key2: stage_a_summary.stage_a_probe_collapsed_count mismatch")
                if st_a.get("l2_null_initial_max") != exp_l2_init:
                    errors.append("key2: stage_a_summary.l2_null_initial_max mismatch")
                if abs(float(st_a.get("l2_null_after_probe_median", -1)) - exp_l2_after_med) > 1e-4:
                    errors.append("key2: stage_a_summary.l2_null_after_probe_median mismatch")

            comp = data.get("comparison_vs_maxdeg", {})
            ablation_rows = comp.get("per_instance_ablation", [])
            agg = comp.get("aggregate", {})
            if not isinstance(comp, dict) or not ablation_rows or not agg:
                errors.append("key2: missing comparison_vs_maxdeg / per_instance_ablation / aggregate")
            else:
                if comp.get("instances_compared") != len(ablation_rows):
                    errors.append("key2: comparison_vs_maxdeg.instances_compared mismatch")
                pm = agg.get("pure_maxdeg_total_splits", 0)
                ps = agg.get("pure_sp_quotient_total_splits", 0)
                kt = agg.get("key2_full_total_tree_splits", 0)
                k2 = agg.get("key2_full_two_way_splits", 0)
                exp_pm = sum(r["pure_maxdeg"]["tree_splits"] for r in ablation_rows)
                exp_ps = sum(r["pure_sp_quotient_no_lookahead"]["tree_splits"] for r in ablation_rows)
                exp_kt = sum(r["key2_sp_quotient_lookahead4"]["tree_splits"] for r in ablation_rows)
                exp_k2 = sum(r["key2_sp_quotient_lookahead4"]["two_way_splits"] for r in ablation_rows)
                if pm != exp_pm or ps != exp_ps or kt != exp_kt or k2 != exp_k2:
                    errors.append("key2: comparison_vs_maxdeg split totals mismatch per_instance_ablation")
                exp_pm_rt = sum(r["pure_maxdeg"]["runtime_sec"] for r in ablation_rows)
                exp_ps_rt = sum(r["pure_sp_quotient_no_lookahead"]["runtime_sec"] for r in ablation_rows)
                exp_k2_rt = sum(r["key2_sp_quotient_lookahead4"]["runtime_sec"] for r in ablation_rows)
                if abs(float(agg.get("pure_maxdeg_total_runtime_sec", -1)) - exp_pm_rt) > 1e-4:
                    errors.append("key2: comparison_vs_maxdeg pure_maxdeg_total_runtime_sec mismatch")
                if abs(float(agg.get("pure_sp_quotient_total_runtime_sec", -1)) - exp_ps_rt) > 1e-4:
                    errors.append("key2: comparison_vs_maxdeg pure_sp_quotient_total_runtime_sec mismatch")
                if abs(float(agg.get("key2_full_total_runtime_sec", -1)) - exp_k2_rt) > 1e-4:
                    errors.append("key2: comparison_vs_maxdeg key2_full_total_runtime_sec mismatch")
                if pm <= 0:
                    errors.append("key2: invalid comparison_vs_maxdeg denominator")
                else:
                    if abs(agg.get("sp_no_lookahead_vs_maxdeg_split_ratio", -1) - round(ps / pm, 4)) > 1e-4:
                        errors.append("key2: sp_no_lookahead_vs_maxdeg_split_ratio mismatch")
                    if abs(agg.get("key2_tree_splits_vs_maxdeg_ratio", -1) - round(kt / pm, 4)) > 1e-4:
                        errors.append("key2: key2_tree_splits_vs_maxdeg_ratio mismatch")
                    if abs(agg.get("key2_two_way_splits_vs_maxdeg_ratio", -1) - round(k2 / pm, 4)) > 1e-4:
                        errors.append("key2: key2_two_way_splits_vs_maxdeg_ratio mismatch")

        if solver_key == "key3":
            for row in per_inst:
                ws = row.get("witness_summary", {})
                sd = ws.get("standalone_root_sdp", {})
                fb = ws.get("sdp_feedback_loop", {})
                if sd.get("padberg_cuts_closed_root") is not False:
                    errors.append(f"key3/{row.get('instance_id')}: expected padberg_cuts_closed_root=False")
                if fb.get("feedback_status") != "VERIFIED_UNSAT":
                    errors.append(f"key3/{row.get('instance_id')}: expected feedback_status=VERIFIED_UNSAT")

    elif solver_key == "key1":
        if overall.get("total_instances") != len(per_inst):
            errors.append("key1: overall.total_instances mismatch")
        if overall.get("solved_count") != solved_rows:
            errors.append("key1: overall.solved_count mismatch")
        if abs(float(overall.get("solve_rate", -1)) - round(solved_rows / len(per_inst), 6)) > 1e-6:
            errors.append("key1: overall.solve_rate mismatch")
        solved_list = [r for r in per_inst if r.get("solved")]
        exp_all_sound = len(solved_list) > 0 and all(bool(r["soundness_verified"]) for r in solved_list)
        if overall.get("all_soundness_verified") != exp_all_sound:
            errors.append("key1: overall.all_soundness_verified mismatch")
        if abs(float(overall.get("total_runtime_sec", -1)) - sum(r["runtime_sec"] for r in per_inst)) > 1e-4:
            errors.append("key1: overall.total_runtime_sec mismatch")
        if abs(float(overall.get("avg_runtime_sec", -1)) - sum(r["runtime_sec"] for r in per_inst) / len(per_inst)) > 1e-4:
            errors.append("key1: overall.avg_runtime_sec mismatch")
        if overall.get("total_iterations_or_branches") != sum(r["iterations_or_branches"] for r in per_inst):
            errors.append("key1: overall.total_iterations_or_branches mismatch")
        if overall.get("max_proof_depth") != max(r["proof_depth"] for r in per_inst):
            errors.append("key1: overall.max_proof_depth mismatch")
        if overall.get("max_int_bits") != max(r["max_int_bits"] for r in per_inst):
            errors.append("key1: overall.max_int_bits mismatch")
        if overall.get("max_peak_memory_bytes") != max(r["peak_memory_bytes"] for r in per_inst):
            errors.append("key1: overall.max_peak_memory_bytes mismatch")
        if overall.get("max_solve_peak_rss_bytes") != max(r["solve_peak_rss_bytes"] for r in per_inst):
            errors.append("key1: overall.max_solve_peak_rss_bytes mismatch")
        if overall.get("max_solve_build_verify_peak_rss_bytes") != max(
            r["solve_build_verify_peak_rss_bytes"] for r in per_inst
        ):
            errors.append("key1: overall.max_solve_build_verify_peak_rss_bytes mismatch")

        for sc in EXPECTED_SCALES:
            sc_s = str(sc)
            b = by_scale.get(sc_s)
            if not isinstance(b, dict):
                errors.append(f"key1: missing by_scale[{sc_s}]")
                continue
            sub = [r for r in per_inst if r.get("n_vars") == sc]
            sub_solved = [r for r in sub if r.get("solved")]
            if b.get("count") != len(sub) or b.get("solved_count") != len(sub_solved):
                errors.append(f"key1: by_scale[{sc_s}] count/solved_count mismatch")
            if abs(float(b.get("solve_rate", -1)) - round(len(sub_solved) / len(sub), 6)) > 1e-6:
                errors.append(f"key1: by_scale[{sc_s}] solve_rate mismatch")
            if abs(float(b.get("avg_runtime_sec", -1)) - sum(r["runtime_sec"] for r in sub) / len(sub)) > 1e-4:
                errors.append(f"key1: by_scale[{sc_s}] avg_runtime_sec mismatch")
            if abs(float(b.get("max_runtime_sec", -1)) - max(r["runtime_sec"] for r in sub)) > 1e-4:
                errors.append(f"key1: by_scale[{sc_s}] max_runtime_sec mismatch")
            if abs(float(b.get("avg_iterations_or_branches", -1)) - sum(r["iterations_or_branches"] for r in sub) / len(sub)) > 1e-4:
                errors.append(f"key1: by_scale[{sc_s}] avg_iterations_or_branches mismatch")
            if abs(float(b.get("avg_proof_depth", -1)) - sum(r["proof_depth"] for r in sub) / len(sub)) > 1e-4:
                errors.append(f"key1: by_scale[{sc_s}] avg_proof_depth mismatch")
            if b.get("max_proof_depth") != max(r["proof_depth"] for r in sub):
                errors.append(f"key1: by_scale[{sc_s}] max_proof_depth mismatch")
            if b.get("max_int_bits") != max(r["max_int_bits"] for r in sub):
                errors.append(f"key1: by_scale[{sc_s}] max_int_bits mismatch")
            if b.get("max_peak_memory_bytes") != max(r["peak_memory_bytes"] for r in sub):
                errors.append(f"key1: by_scale[{sc_s}] max_peak_memory_bytes mismatch")
            if b.get("max_solve_peak_rss_bytes") != max(r["solve_peak_rss_bytes"] for r in sub):
                errors.append(f"key1: by_scale[{sc_s}] max_solve_peak_rss_bytes mismatch")
            if b.get("max_solve_build_verify_peak_rss_bytes") != max(
                r["solve_build_verify_peak_rss_bytes"] for r in sub
            ):
                errors.append(f"key1: by_scale[{sc_s}] max_solve_build_verify_peak_rss_bytes mismatch")
            exp_sc_sound = len(sub_solved) > 0 and all(bool(r["soundness_verified"]) for r in sub_solved)
            if b.get("all_soundness_verified") != exp_sc_sound:
                errors.append(f"key1: by_scale[{sc_s}] all_soundness_verified mismatch")

    elif solver_key == "key4":
        if overall.get("total_instances") != len(per_inst):
            errors.append("key4: overall.total_instances mismatch")
        if overall.get("solved_count") != solved_rows:
            errors.append("key4: overall.solved_count mismatch")
        if abs(float(overall.get("solve_rate", -1)) - round(solved_rows / len(per_inst), 6)) > 1e-6:
            errors.append("key4: overall.solve_rate mismatch")
        if overall.get("verified_unsat_count") != status_counts.get("VERIFIED_UNSAT", 0):
            errors.append("key4: overall.verified_unsat_count mismatch")
        if overall.get("verified_sat_count") != 0:
            false_claims += 1
            errors.append("key4: overall.verified_sat_count != 0")
        if overall.get("false_claim_count") != 0:
            false_claims += int(overall.get("false_claim_count", 1))
            errors.append("key4: overall.false_claim_count != 0")
        if overall.get("soundness_verified_count") != sum(1 for r in per_inst if r.get("soundness_verified")):
            errors.append("key4: overall.soundness_verified_count mismatch")
        if overall.get("unresolved_mem_cap_count") != status_counts.get("UNRESOLVED_MEM_CAP", 0):
            errors.append("key4: overall.unresolved_mem_cap_count mismatch")
        if overall.get("unresolved_timeout_count") != status_counts.get("UNRESOLVED_TIMEOUT", 0):
            errors.append("key4: overall.unresolved_timeout_count mismatch")
        if abs(float(overall.get("total_runtime_sec", -1)) - sum(r["runtime_sec"] for r in per_inst)) > 1e-4:
            errors.append("key4: overall.total_runtime_sec mismatch")
        if abs(float(overall.get("avg_runtime_sec", -1)) - sum(r["runtime_sec"] for r in per_inst) / len(per_inst)) > 1e-4:
            errors.append("key4: overall.avg_runtime_sec mismatch")
        if overall.get("max_peak_memory_bytes") != max(r["peak_memory_bytes"] for r in per_inst):
            errors.append("key4: overall.max_peak_memory_bytes mismatch")
        if overall.get("max_int_bits") != max(r["max_int_bits"] for r in per_inst):
            errors.append("key4: overall.max_int_bits mismatch")

        w_bounds = [
            ("min_primal_w_max", "max_primal_w_max", lambda m: m["primal_widths"]["min_fill"]),
            ("min_dual_clique_w_max", "max_dual_clique_w_max", lambda m: m["dual_clique_widths"]["min_fill"]),
            ("min_bipartite_w_max", "max_bipartite_w_max", lambda m: m["bipartite_widths"]["min_fill"]),
            ("min_seq_min_cut_width", "max_seq_min_cut_width", lambda m: m["dual_hypergraph_widths"]["seq_min_cut_width"]),
            ("min_quotient_w_max", "max_quotient_w_max", lambda m: m["f2_quotient_widths"]["greedy_min_cut"]),
        ]
        for min_k, max_k, fn in w_bounds:
            vals = [fn(r["key4_metrics"]) for r in per_inst]
            if overall.get(min_k) != min(vals) or overall.get(max_k) != max(vals):
                errors.append(f"key4: overall.{min_k}/{max_k} mismatch")

        for sc in EXPECTED_SCALES:
            sc_s = str(sc)
            b = by_scale.get(sc_s)
            if not isinstance(b, dict):
                errors.append(f"key4: missing by_scale[{sc_s}]")
                continue
            sub = [r for r in per_inst if r.get("n_vars") == sc]
            sub_solved = sum(1 for r in sub if r.get("status") == "VERIFIED_UNSAT")
            if b.get("n_vars") != sc or b.get("count") != len(sub) or b.get("solved_count") != sub_solved:
                errors.append(f"key4: by_scale[{sc_s}] n_vars/count/solved_count mismatch")
            if abs(float(b.get("solve_rate", -1)) - round(sub_solved / len(sub), 6)) > 1e-6:
                errors.append(f"key4: by_scale[{sc_s}] solve_rate mismatch")
            if b.get("soundness_verified_count") != sum(1 for r in sub if r.get("soundness_verified") is True):
                errors.append(f"key4: by_scale[{sc_s}] soundness_verified_count mismatch")
            if b.get("false_claim_count") != 0:
                false_claims += int(b.get("false_claim_count", 1))
                errors.append(f"key4: by_scale[{sc_s}] false_claim_count != 0")
            if abs(float(b.get("avg_runtime_sec", -1)) - sum(r["runtime_sec"] for r in sub) / len(sub)) > 1e-4:
                errors.append(f"key4: by_scale[{sc_s}] avg_runtime_sec mismatch")
            if abs(float(b.get("max_runtime_sec", -1)) - max(r["runtime_sec"] for r in sub)) > 1e-4:
                errors.append(f"key4: by_scale[{sc_s}] max_runtime_sec mismatch")
            if abs(float(b.get("avg_iterations_or_branches", -1)) - sum(r["iterations_or_branches"] for r in sub) / len(sub)) > 1e-4:
                errors.append(f"key4: by_scale[{sc_s}] avg_iterations_or_branches mismatch")
            if abs(float(b.get("avg_proof_depth", -1)) - sum(r["proof_depth"] for r in sub) / len(sub)) > 1e-4:
                errors.append(f"key4: by_scale[{sc_s}] avg_proof_depth mismatch")
            if b.get("min_proof_depth") != min(r["proof_depth"] for r in sub) or b.get("max_proof_depth") != max(r["proof_depth"] for r in sub):
                errors.append(f"key4: by_scale[{sc_s}] min/max_proof_depth mismatch")
            if b.get("max_int_bits") != max(r["max_int_bits"] for r in sub):
                errors.append(f"key4: by_scale[{sc_s}] max_int_bits mismatch")
            if b.get("max_peak_memory_bytes") != max(r["peak_memory_bytes"] for r in sub):
                errors.append(f"key4: by_scale[{sc_s}] max_peak_memory_bytes mismatch")
            width_avgs = [
                ("avg_primal_min_fill", lambda m: m["primal_widths"]["min_fill"]),
                ("avg_dual_clique_min_fill", lambda m: m["dual_clique_widths"]["min_fill"]),
                ("avg_bipartite_min_fill", lambda m: m["bipartite_widths"]["min_fill"]),
                ("avg_fiedler_cutwidth", lambda m: m["dual_hypergraph_widths"]["fiedler_cutwidth"]),
                ("avg_fm_bisect_width", lambda m: m["dual_hypergraph_widths"]["fm_bisect_width"]),
                ("avg_seq_min_cut_width", lambda m: m["dual_hypergraph_widths"]["seq_min_cut_width"]),
                ("avg_f2_quotient_greedy_min_cut", lambda m: m["f2_quotient_widths"]["greedy_min_cut"]),
            ]
            for wk, wfn in width_avgs:
                exp_w = sum(wfn(r["key4_metrics"]) for r in sub) / len(sub)
                if abs(float(b.get(wk, -1)) - exp_w) > 1e-4:
                    errors.append(f"key4: by_scale[{sc_s}] {wk} mismatch")
    else:
        errors.append(f"Unknown solver_key {solver_key!r}")

    summary = {
        "solver_name": data.get("solver_name"),
        "instances": len(per_inst),
        "solved": solved_rows,
        "status_counts": status_counts,
        "false_claim_count": false_claims,
    }
    return len(errors) == 0, summary, errors


# ---------------------------------------------------------------------------
# Subsystem 1: F7 Vault & Blindness Audit
# ---------------------------------------------------------------------------


def _z3_check_unsat(n_vars: int, clauses: Sequence[tuple[int, int, int]], timeout_ms: int) -> tuple[bool, str]:
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    xs = [z3.Bool(f"x_{i}") for i in range(n_vars)]
    for a, b, c in clauses:
        solver.add(z3.PbEq([(xs[a], 1), (xs[b], 1), (xs[c], 1)], 1))
    res = solver.check()
    return res == z3.unsat, str(res)


def _cadical_check_unsat(cnf_clauses: Sequence[Sequence[int]]) -> bool:
    with Cadical195(bootstrap_with=cnf_clauses) as sat:
        return sat.solve() is False


def audit_f7_vault_and_blindness(
    manifest_path: Path,
    *,
    full_l28: bool = False,
    oracle_timeout: float = 30.0,
) -> dict[str, Any]:
    errors: list[str] = []
    rows, man_errs = load_manifest_strict(manifest_path)
    errors.extend(man_errs)

    f7_audit_path = _DOOR_DIR / "f7_audit.json"
    if not f7_audit_path.exists():
        return {"passed": False, "errors": errors + [f"Missing {f7_audit_path}"]}
    f7_audit = json.loads(f7_audit_path.read_text(encoding="utf-8"))
    f7_by_id = {r["instance_id"]: r for r in f7_audit.get("instances", [])}

    opb_files = sorted((_REPO_ROOT / "benchmarks/f7/opb").glob("*.opb"))
    cnf_files = sorted((_REPO_ROOT / "benchmarks/f7/dimacs").glob("*.cnf"))
    manifest_opb_stems = sorted(Path(r["opb_path"]).name for r in rows)
    manifest_cnf_stems = sorted(Path(r["cnf_path"]).name for r in rows)
    if [p.name for p in opb_files] != manifest_opb_stems:
        errors.append("OPB directory files do not match manifest.csv bijection")
    if [p.name for p in cnf_files] != manifest_cnf_stems:
        errors.append("DIMACS CNF directory files do not match manifest.csv bijection")

    oracles_unsat_count = 0
    min_g_hyp = 999
    max_l2_null = 0
    live_l28_checked = 0
    per_instance_records: list[dict[str, Any]] = []

    timeout_ms = int(max(1000.0, oracle_timeout * 1000.0))

    for row in rows:
        iid = row["instance_id"]
        if row["suite"] != "f7_vault" or row["family"] != "F7-rand" or row["ground_truth"] != "UNSAT":
            errors.append(f"{iid}: unexpected manifest metadata {row}")
        opb_p = _resolve_path(row["opb_path"])
        cnf_p = _resolve_path(row["cnf_path"])
        inst = layer28_mirror.load_opb_instance(opb_p)
        cnf = CNF(from_file=str(cnf_p))

        if inst.n_vars != row["n_vars"] or inst.m_clauses != row["m_clauses"]:
            errors.append(f"{iid}: OPB dimensions {(inst.n_vars, inst.m_clauses)} != manifest {(row['n_vars'], row['m_clauses'])}")

        eq_ok, eq_err = check_opb_cnf_equivalence(inst, cnf.nv, cnf.clauses)
        if not eq_ok:
            errors.append(f"{iid}: {eq_err}")

        hygiene_ok, hygiene_errs = inst.validate_hygiene()
        deg_cnt = sum(1 for a, b, c in inst.clauses if len({a, b, c}) != 3)
        dup_cnt = len(inst.clauses) - len({tuple(sorted(cl)) for cl in inst.clauses})
        if not hygiene_ok or deg_cnt != 0 or dup_cnt != 0:
            errors.append(f"{iid}: hygiene failed ({hygiene_errs}), deg={deg_cnt}, dup={dup_cnt}")

        g_hyp, g_bip = f7_generator_and_audit.compute_hypergraph_girth_and_bip(inst.n_vars, inst.clauses)
        min_g_hyp = min(min_g_hyp, g_hyp)
        if g_hyp < 6 or g_bip != 2 * g_hyp or g_hyp != row["g_hyp"]:
            errors.append(f"{iid}: girth mismatch g_hyp={g_hyp}, g_bip={g_bip}, manifest={row['g_hyp']}")

        clq = f7_generator_and_audit.analyze_g_excl_cliques(inst.n_vars, inst.clauses)
        if clq["omega_G_excl"] != 3 or clq["k4_cliques_count"] != 0:
            errors.append(f"{iid}: G_excl clique violation {clq}")

        f2_ok, f2_rank, free_vars, expr_masks, root_consts, root_equiv = (
            f7_generator_and_audit.solve_f2_rref(inst.n_vars, inst.clauses)
        )
        if not f2_ok or f2_rank != inst.m_clauses or len(free_vars) != inst.n_vars - inst.m_clauses or root_consts != 0 or root_equiv != 0:
            errors.append(f"{iid}: F2 L(F) consistency/anchor failure")

        l2 = f7_generator_and_audit.compute_lambda2_rank(len(free_vars), expr_masks, inst.clauses)
        l2_null = l2["l2_nullity"]
        max_l2_null = max(max_l2_null, l2_null)
        if l2_null != 0:
            errors.append(f"{iid}: L2_null={l2_null} != 0")

        cad_unsat = _cadical_check_unsat(cnf.clauses)
        z3_unsat, z3_res = _z3_check_unsat(inst.n_vars, inst.clauses, timeout_ms)
        if cad_unsat and z3_unsat:
            oracles_unsat_count += 1
        else:
            errors.append(f"{iid}: oracle UNSAT check failed cadical={cad_unsat}, z3={z3_res}")

        fa = f7_by_id.get(iid)
        if fa is None:
            errors.append(f"{iid}: missing from f7_audit.json")
        else:
            if (
                fa.get("g_hyp") != g_hyp
                or fa.get("g_bip") != g_bip
                or fa.get("f2_consistent") is not True
                or fa.get("f2_rank") != f2_rank
                or fa.get("L2_null") != l2_null
                or fa.get("omega_G_excl") != 3
                or fa.get("k4_cliques_count") != 0
                or fa.get("PC2_ref") is not False
                or fa.get("PC3_ref") is not False
                or fa.get("layer28_status") != "UNRESOLVED"
                or fa.get("layer28_steps") != 0
                or fa.get("layer28_flp_elims") != 0
            ):
                errors.append(f"{iid}: cross-check mismatch with f7_audit.json")

        l28_status = "SKIPPED_REPRESENTATIVE"
        if full_l28 or inst.n_vars in (120, 180):
            l28_res = layer28_mirror.run_layer28_mirror(inst, time_limit_s=30.0)
            live_l28_checked += 1
            l28_status = l28_res["status"]
            if (
                l28_res["status"] != "UNRESOLVED"
                or l28_res["steps"] != 0
                or l28_res["flp_elims"] != 0
            ):
                errors.append(f"{iid}: live Layer 2.8 unexpectedly solved/eliminated: {l28_res}")

        per_instance_records.append(
            {
                "instance_id": iid,
                "n_vars": inst.n_vars,
                "m_clauses": inst.m_clauses,
                "opb_cnf_eq": eq_ok,
                "hygiene_ok": hygiene_ok,
                "g_hyp": g_hyp,
                "g_bip": g_bip,
                "f2_rank": f2_rank,
                "l2_null": l2_null,
                "omega_G_excl": clq["omega_G_excl"],
                "cadical_unsat": cad_unsat,
                "z3_unsat": z3_unsat,
                "live_l28_status": l28_status,
            }
        )

    f7_sum = f7_audit.get("summary", {})
    if (
        f7_sum.get("layer28_solved_count") != 0
        or f7_sum.get("pc2_refuted_count") != 0
        or f7_sum.get("pc3_refuted_count") != 0
        or f7_sum.get("all_oracles_unsat_count") != 20
        or f7_sum.get("round_trip_verified") is not True
    ):
        errors.append(f"f7_audit.json summary invariant mismatch: {f7_sum}")

    return {
        "passed": len(errors) == 0,
        "instances_checked": len(rows),
        "oracles_unsat_count": oracles_unsat_count,
        "l2_null_max": max_l2_null,
        "min_g_hyp": min_g_hyp if rows else 0,
        "live_l28_checked": live_l28_checked,
        "f7_audit_summary_cross_check": {
            "layer28_solved_count": f7_sum.get("layer28_solved_count"),
            "pc2_refuted_count": f7_sum.get("pc2_refuted_count"),
            "pc3_refuted_count": f7_sum.get("pc3_refuted_count"),
            "all_oracles_unsat_count": f7_sum.get("all_oracles_unsat_count"),
            "round_trip_verified": f7_sum.get("round_trip_verified"),
        },
        "per_instance": per_instance_records,
        "errors": errors,
    }


# ---------------------------------------------------------------------------
# Subsystem 2: Solver JSON Schemas & Math Audit
# ---------------------------------------------------------------------------


def audit_solver_json_schemas_and_math(manifest_rows: list[dict[str, Any]]) -> dict[str, Any]:
    targets = [
        ("baseline", _DOOR_DIR / "results_baseline.json"),
        ("key1", _DOOR_DIR / "results_key1.json"),
        ("key2", _DOOR_DIR / "results_key2.json"),
        ("key3", _DOOR_DIR / "results_key3.json"),
        ("key4", _DOOR_DIR / "results_key4.json"),
    ]
    errors: list[str] = []
    per_solver: dict[str, Any] = {}
    total_false_claims = 0

    for key, path in targets:
        if not path.exists():
            errors.append(f"Missing solver results JSON: {path}")
            continue
        data = json.loads(path.read_text(encoding="utf-8"))
        ok, summary, errs = validate_solver_json_payload(key, data, manifest_rows)
        per_solver[key] = summary
        total_false_claims += int(summary.get("false_claim_count", 0))
        errors.extend(errs)

    return {
        "passed": len(errors) == 0 and total_false_claims == 0,
        "files_checked": len(targets),
        "false_claim_count": total_false_claims,
        "per_solver": per_solver,
        "errors": errors,
    }


def validate_door_metrics_payload(
    dm: dict[str, Any],
    f7_audit: dict[str, Any],
    solver_payloads: dict[str, dict[str, Any]],
) -> tuple[bool, dict[str, Any], list[str]]:
    """Verify reports/the_door/door_metrics.json against f7_audit.json and all 5 results_*.json."""
    errors: list[str] = []
    if not isinstance(dm, dict):
        return False, {}, ["door_metrics.json root is not a dict"]

    for req_top in ("metadata", "f7_suite_summary", "f7_by_scale", "solvers", "telemetry_methodology_and_caveats"):
        if req_top not in dm:
            errors.append(f"door_metrics: missing top-level key {req_top!r}")

    f7_insts = f7_audit.get("instances", [])
    f7_sum = f7_audit.get("summary", {})
    dm_f7_sum = dm.get("f7_suite_summary", {})
    dm_f7_scales = dm.get("f7_by_scale", {})

    # 1. F7 suite summary & by-scale reconciliation
    for k in (
        "layer28_solved_count",
        "pc2_refuted_count",
        "pc3_refuted_count",
        "all_oracles_unsat_count",
        "round_trip_verified",
    ):
        if dm_f7_sum.get(k) != f7_sum.get(k):
            errors.append(f"door_metrics.f7_suite_summary.{k}={dm_f7_sum.get(k)} != f7_audit={f7_sum.get(k)}")
    if dm_f7_sum.get("total_instances") != len(f7_insts):
        errors.append("door_metrics.f7_suite_summary.total_instances mismatch")
    if dm_f7_sum.get("min_g_hyp") != min((r["g_hyp"] for r in f7_insts), default=0):
        errors.append("door_metrics.f7_suite_summary.min_g_hyp mismatch")
    if dm_f7_sum.get("max_L2_null") != max((r["L2_null"] for r in f7_insts), default=-1):
        errors.append("door_metrics.f7_suite_summary.max_L2_null mismatch")
    if abs(float(dm_f7_sum.get("layer28_total_runtime_sec", -1)) - sum(r["layer28_runtime_s"] for r in f7_insts)) > 1e-3:
        errors.append("door_metrics.f7_suite_summary.layer28_total_runtime_sec mismatch")
    if abs(float(dm_f7_sum.get("layer28_avg_runtime_sec", -1)) - sum(r["layer28_runtime_s"] for r in f7_insts) / len(f7_insts)) > 1e-4:
        errors.append("door_metrics.f7_suite_summary.layer28_avg_runtime_sec mismatch")
    if abs(float(dm_f7_sum.get("pc3_avg_runtime_sec", -1)) - sum(r["pc3_runtime_s"] for r in f7_insts) / len(f7_insts)) > 1e-4:
        errors.append("door_metrics.f7_suite_summary.pc3_avg_runtime_sec mismatch")

    for sc in EXPECTED_SCALES:
        sc_s = str(sc)
        sub = [r for r in f7_insts if r["n_vars"] == sc]
        ds = dm_f7_scales.get(sc_s)
        if not isinstance(ds, dict):
            errors.append(f"door_metrics.f7_by_scale[{sc_s}] missing")
            continue
        if ds.get("count") != len(sub) or ds.get("n_vars") != sc or ds.get("m_clauses") != sub[0]["m_clauses"]:
            errors.append(f"door_metrics.f7_by_scale[{sc_s}] count/n_vars/m_clauses mismatch")
        if ds.get("k_f2_nullity") != sub[0]["f2_nullity"]:
            errors.append(f"door_metrics.f7_by_scale[{sc_s}] k_f2_nullity mismatch")
        if abs(float(ds.get("alpha", -1)) - round(sub[0]["alpha"], 6)) > 1e-6:
            errors.append(f"door_metrics.f7_by_scale[{sc_s}] alpha mismatch")
        if abs(float(ds.get("layer28_avg_runtime_sec", -1)) - sum(r["layer28_runtime_s"] for r in sub) / len(sub)) > 1e-4:
            errors.append(f"door_metrics.f7_by_scale[{sc_s}] layer28_avg_runtime_sec mismatch")
        if abs(float(ds.get("pc3_avg_runtime_sec", -1)) - sum(r["pc3_runtime_s"] for r in sub) / len(sub)) > 1e-4:
            errors.append(f"door_metrics.f7_by_scale[{sc_s}] pc3_avg_runtime_sec mismatch")
        orac = ds.get("oracles", {})
        if abs(float(orac.get("cadical195_avg_sec", -1)) - sum(r["oracles"]["cadical195"]["time_s"] for r in sub) / len(sub)) > 1e-6:
            errors.append(f"door_metrics.f7_by_scale[{sc_s}].oracles.cadical195_avg_sec mismatch")
        if abs(float(orac.get("cryptominisat5_avg_sec", -1)) - sum(r["oracles"]["cryptominisat5"]["time_s"] for r in sub) / len(sub)) > 1e-6:
            errors.append(f"door_metrics.f7_by_scale[{sc_s}].oracles.cryptominisat5_avg_sec mismatch")
        if abs(float(orac.get("z3_pbeq_avg_sec", -1)) - sum(r["oracles"]["z3_pbeq"]["time_s"] for r in sub) / len(sub)) > 1e-6:
            errors.append(f"door_metrics.f7_by_scale[{sc_s}].oracles.z3_pbeq_avg_sec mismatch")

    solvers = dm.get("solvers", {})

    # 2. Layer28_Mirror
    l28 = solvers.get("Layer28_Mirror", {})
    l28_ov = l28.get("overall_summary", {})
    if l28_ov.get("total") != len(f7_insts) or l28_ov.get("solved") != 0 or l28_ov.get("solve_rate") != 0.0:
        errors.append("door_metrics.Layer28_Mirror overall total/solved/solve_rate mismatch")
    if abs(float(l28_ov.get("total_runtime_sec", -1)) - sum(r["layer28_runtime_s"] for r in f7_insts)) > 1e-3:
        errors.append("door_metrics.Layer28_Mirror total_runtime_sec mismatch")

    # 3. Control_MaxDeg_FLE
    rb = solver_payloads["baseline"]
    cb = solvers.get("Control_MaxDeg_FLE", {})
    cb_ov = cb.get("overall_summary", {})
    for k in ("total", "solved", "solve_rate"):
        if cb_ov.get(k) != rb["overall_summary"].get(k):
            errors.append(f"door_metrics.Control_MaxDeg_FLE.overall_summary.{k} mismatch")
    if abs(float(cb_ov.get("total_runtime_sec", -1)) - sum(r["runtime_sec"] for r in rb["per_instance"])) > 1e-4:
        errors.append("door_metrics.Control_MaxDeg_FLE total_runtime_sec mismatch")
    if abs(float(cb_ov.get("median_runtime_sec", -1)) - float(statistics.median(r["runtime_sec"] for r in rb["per_instance"]))) > 1e-4:
        errors.append("door_metrics.Control_MaxDeg_FLE median_runtime_sec mismatch")
    for sc in EXPECTED_SCALES:
        sc_s = str(sc)
        for k, v in rb["by_scale"][sc_s].items():
            if cb.get("by_scale", {}).get(sc_s, {}).get(k) != v:
                errors.append(f"door_metrics.Control_MaxDeg_FLE.by_scale[{sc_s}].{k} mismatch")

    # 4. Key1_Bidirectional_Z_F2_SP
    rk1 = solver_payloads["key1"]
    k1 = solvers.get("Key1_Bidirectional_Z_F2_SP", {})
    k1_ov = k1.get("overall_summary", {})
    for k, v in rk1["overall_summary"].items():
        got = k1_ov.get(k)
        if isinstance(v, float):
            if abs(float(got if got is not None else -1) - v) > 1e-4:
                errors.append(f"door_metrics.Key1.overall_summary.{k} mismatch")
        elif got != v:
            errors.append(f"door_metrics.Key1.overall_summary.{k} mismatch")
    if k1_ov.get("total_sp_branches") != sum(r["sp_branches"] for r in rk1["per_instance"]):
        errors.append("door_metrics.Key1.overall_summary.total_sp_branches mismatch")
    if k1_ov.get("total_z_to_f2_lifts") != sum(r["z_to_f2_lifts"] for r in rk1["per_instance"]):
        errors.append("door_metrics.Key1.overall_summary.total_z_to_f2_lifts mismatch")
    for sc in EXPECTED_SCALES:
        sc_s = str(sc)
        dm_sc = k1.get("by_scale", {}).get(sc_s, {})
        for k, v in rk1["by_scale"][sc_s].items():
            got = dm_sc.get(k)
            if isinstance(v, float):
                if abs(float(got if got is not None else -1) - v) > 1e-4:
                    errors.append(f"door_metrics.Key1.by_scale[{sc_s}].{k} mismatch")
            elif got != v:
                errors.append(f"door_metrics.Key1.by_scale[{sc_s}].{k} mismatch")

    # 5. Key2_SP_F2_Quotient (+ ablation)
    rk2 = solver_payloads["key2"]
    k2 = solvers.get("Key2_SP_F2_Quotient", {})
    k2_ov = k2.get("overall_summary", {})
    for k in ("total", "solved", "solve_rate", "all_soundness_verified", "stage_a_summary"):
        if k2_ov.get(k) != rk2["overall_summary"].get(k):
            errors.append(f"door_metrics.Key2.overall_summary.{k} mismatch")
    if k2.get("comparison_vs_maxdeg") != rk2.get("comparison_vs_maxdeg"):
        errors.append("door_metrics.Key2.comparison_vs_maxdeg mismatch")
    for sc in EXPECTED_SCALES:
        sc_s = str(sc)
        for k, v in rk2["by_scale"][sc_s].items():
            if k2.get("by_scale", {}).get(sc_s, {}).get(k) != v:
                errors.append(f"door_metrics.Key2.by_scale[{sc_s}].{k} mismatch")

    # 6. Key3_Deg2_SoS_SDP (standalone_root_sos + spectral_feedback_fle)
    rk3 = solver_payloads["key3"]
    k3 = solvers.get("Key3_Deg2_SoS_SDP", {})
    k3_root = k3.get("standalone_root_sos", {})
    exp_root_unsat_total = sum(
        1
        for r in rk3["per_instance"]
        if r.get("witness_summary", {}).get("standalone_root_sdp", {}).get("r_linear_infeasible")
    )
    if k3_root.get("total") != len(rk3["per_instance"]):
        errors.append("door_metrics.Key3.standalone_root_sos.total mismatch")
    if k3_root.get("proved_unsat_at_root") != exp_root_unsat_total or k3_root.get("proved_unsat_at_root") != 0:
        errors.append(
            f"door_metrics.Key3.standalone_root_sos.proved_unsat_at_root={k3_root.get('proved_unsat_at_root')} != {exp_root_unsat_total}"
        )
    k3_root_scales = k3_root.get("by_scale", {})
    root_scale_sum = 0
    for sc in EXPECTED_SCALES:
        sc_s = str(sc)
        dm_sc = k3_root_scales.get(sc_s)
        if not isinstance(dm_sc, dict):
            errors.append(f"door_metrics.Key3.standalone_root_sos.by_scale[{sc_s}] missing")
            continue
        sub_sd = [
            r["witness_summary"]["standalone_root_sdp"]
            for r in rk3["per_instance"]
            if r["n_vars"] == sc
        ]
        exp_sc_unsat = sum(1 for s in sub_sd if s.get("r_linear_infeasible"))
        got_sc_unsat = dm_sc.get("proved_unsat_at_root")
        root_scale_sum += int(got_sc_unsat if got_sc_unsat is not None else -1)
        if got_sc_unsat != exp_sc_unsat or got_sc_unsat != 0:
            errors.append(
                f"door_metrics.Key3.standalone_root_sos.by_scale[{sc_s}].proved_unsat_at_root={got_sc_unsat} != {exp_sc_unsat}"
            )
        if dm_sc.get("strictly_feasible_count") != sum(1 for s in sub_sd if s.get("feasible")):
            errors.append(f"door_metrics.Key3.standalone.by_scale[{sc_s}].strictly_feasible_count mismatch")
        if dm_sc.get("padberg_cuts_closed_root_count") != sum(1 for s in sub_sd if s.get("padberg_cuts_closed_root")):
            errors.append(f"door_metrics.Key3.standalone.by_scale[{sc_s}].padberg_cuts_closed_root_count mismatch")
        if dm_sc.get("padberg_violated_counts") != [s["padberg_violated_count"] for s in sub_sd]:
            errors.append(f"door_metrics.Key3.standalone.by_scale[{sc_s}].padberg_violated_counts mismatch")
        if "dr_converged_not_primal_tol_count" in dm_sc:
            exp_dr_tol = sum(1 for s in sub_sd if s.get("converged") and not s.get("feasible"))
            if dm_sc["dr_converged_not_primal_tol_count"] != exp_dr_tol:
                errors.append(
                    f"door_metrics.Key3.standalone.by_scale[{sc_s}].dr_converged_not_primal_tol_count mismatch"
                )
    if root_scale_sum != k3_root.get("proved_unsat_at_root"):
        errors.append("door_metrics.Key3.standalone_root_sos proved_unsat_at_root scale sum mismatch")

    k3_fb = k3.get("spectral_feedback_fle", {})
    if k3_fb.get("total") != 20 or k3_fb.get("solved") != 20 or k3_fb.get("solve_rate") != 1.0:
        errors.append("door_metrics.Key3.spectral_feedback_fle must be 20/20 solved")
    if k3_fb.get("soundness_verified_count") != 20:
        errors.append("door_metrics.Key3.spectral_feedback_fle soundness_verified_count != 20")
    for sc in EXPECTED_SCALES:
        sc_s = str(sc)
        for k, v in rk3["by_scale"][sc_s].items():
            if k3_fb.get("by_scale", {}).get(sc_s, {}).get(k) != v:
                errors.append(f"door_metrics.Key3.spectral_feedback_fle.by_scale[{sc_s}].{k} mismatch")

    # 7. Key4_Tensor_Dual_MinCut (+ width_scaling_curves)
    rk4 = solver_payloads["key4"]
    k4 = solvers.get("Key4_Tensor_Dual_MinCut", {})
    for k, v in rk4["overall_summary"].items():
        if k4.get("overall_summary", {}).get(k) != v:
            errors.append(f"door_metrics.Key4.overall_summary.{k} mismatch")
    for sc in EXPECTED_SCALES:
        sc_s = str(sc)
        for k, v in rk4["by_scale"][sc_s].items():
            if k4.get("by_scale", {}).get(sc_s, {}).get(k) != v:
                errors.append(f"door_metrics.Key4.by_scale[{sc_s}].{k} mismatch")
    w_curves = k4.get("width_scaling_curves", {})
    curve_map = {
        "seq_min_cut_width": "avg_seq_min_cut_width",
        "primal_min_fill": "avg_primal_min_fill",
        "dual_clique_min_fill": "avg_dual_clique_min_fill",
        "bipartite_min_fill": "avg_bipartite_min_fill",
        "fiedler_cutwidth": "avg_fiedler_cutwidth",
        "fm_bisect_width": "avg_fm_bisect_width",
        "f2_quotient_greedy_min_cut": "avg_f2_quotient_greedy_min_cut",
    }
    if w_curves.get("scales") != EXPECTED_SCALES:
        errors.append("door_metrics.Key4.width_scaling_curves.scales mismatch")
    for ck, bk in curve_map.items():
        exp_curve = [rk4["by_scale"][str(sc)][bk] for sc in EXPECTED_SCALES]
        if w_curves.get(ck) != exp_curve:
            errors.append(f"door_metrics.Key4.width_scaling_curves.{ck} mismatch")

    summary = {
        "key3_standalone_proved_unsat_at_root": k3_root.get("proved_unsat_at_root"),
        "key3_feedback_solved": k3_fb.get("solved"),
        "key4_solved": k4.get("overall_summary", {}).get("solved_count"),
        "scales_verified": len(EXPECTED_SCALES),
    }
    return len(errors) == 0, summary, errors


def audit_door_metrics_consistency() -> dict[str, Any]:
    dm_path = _DOOR_DIR / "door_metrics.json"
    f7_path = _DOOR_DIR / "f7_audit.json"
    if not dm_path.exists():
        return {"passed": False, "errors": [f"Missing {dm_path}"]}
    if not f7_path.exists():
        return {"passed": False, "errors": [f"Missing {f7_path}"]}

    dm = json.loads(dm_path.read_text(encoding="utf-8"))
    f7_audit = json.loads(f7_path.read_text(encoding="utf-8"))
    solver_payloads = {
        "baseline": json.loads((_DOOR_DIR / "results_baseline.json").read_text(encoding="utf-8")),
        "key1": json.loads((_DOOR_DIR / "results_key1.json").read_text(encoding="utf-8")),
        "key2": json.loads((_DOOR_DIR / "results_key2.json").read_text(encoding="utf-8")),
        "key3": json.loads((_DOOR_DIR / "results_key3.json").read_text(encoding="utf-8")),
        "key4": json.loads((_DOOR_DIR / "results_key4.json").read_text(encoding="utf-8")),
    }
    ok, summary, errs = validate_door_metrics_payload(dm, f7_audit, solver_payloads)
    return {
        "passed": ok,
        "summary": summary,
        "errors": errs,
    }


# ---------------------------------------------------------------------------
# Subsystem 3: AST & Import Hygiene Audit
# ---------------------------------------------------------------------------


def audit_ast_and_import_hygiene() -> dict[str, Any]:
    files = [
        ("layer28_mirror.py", True),
        ("baseline_deg_branch_fle.py", False),
        ("key1_bidirectional_sp.py", False),
        ("key2_sp_quotient.py", False),
        ("key3_sos_sdp.py", True),
        ("key4_tensor_dual.py", False),
    ]
    errors: list[str] = []
    per_file: dict[str, Any] = {}

    for fname, allow_m1in3 in files:
        fpath = _DOOR_DIR / fname
        if not fpath.exists():
            errors.append(f"Missing Python module: {fpath}")
            continue
        ok, info, errs = check_ast_hygiene_source(
            fpath.read_text(encoding="utf-8"), fname, allow_monotone_1in3=allow_m1in3
        )
        per_file[fname] = {"passed": ok, **info}
        errors.extend(errs)

    return {
        "passed": len(errors) == 0,
        "files_checked": len(files),
        "per_file": per_file,
        "errors": errors,
    }


# ---------------------------------------------------------------------------
# Subsystem 4: Live Self-Tests, Spot-Check Certificates, & Negative-Index Audit
# ---------------------------------------------------------------------------


def _run_subprocess_check(args: list[str], timeout_s: float = 60.0) -> tuple[bool, float, str, str]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        [PYTHON_BIN, *args],
        cwd=str(_REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    dt = time.perf_counter() - t0
    return proc.returncode == 0, round(dt, 4), proc.stdout, proc.stderr


def _collect_leaf_assumptions(root: Any) -> list[tuple[tuple[int, int], ...]]:
    leaves: list[tuple[tuple[int, int], ...]] = []

    def walk(node: Any) -> None:
        if hasattr(node, "assumptions"):
            leaves.append(tuple(node.assumptions))
        elif hasattr(node, "child_1") and hasattr(node, "child_0"):
            walk(node.child_1)
            walk(node.child_0)

    walk(root)
    return leaves


def _replay_leaf_steps(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    inc: layer28_mirror.RustIncidence,
    assumptions: Sequence[tuple[int, int]],
    *,
    budgets: Sequence[int],
    probe_budget: int,
    fle_passes: int,
) -> list[dict[str, Any]]:
    for try_fle in (False, True):
        for close_budget in budgets:
            alg = layer28_mirror.AlgebraicStateMirror(n_vars, record_proof=True)
            for aid, (av, aval) in enumerate(assumptions):
                alg.add_const(av, aval, aid)
            alg.next_lemma_id = len(assumptions)
            ok = alg.init_from_instance(clauses)
            if ok:
                ok = alg.close(clauses, inc, close_budget)
            if ok and try_fle:
                ok, _ = alg.run_root_failed_literal_elim_with_budget(
                    clauses,
                    inc,
                    probe_budget=probe_budget,
                    root_close_budget=close_budget,
                    max_passes=fle_passes,
                    max_vars_per_pass=None,
                    enforce_root_const_only_subproof=True,
                    deadline=None,
                )
            if not ok and alg.inconsistent:
                return alg.proof_steps
    return []


def _probe_layer28_neg_index_gap() -> dict[str, Any]:
    """Probe layer28_mirror.py:2396 (_verify_subproof_with_assumptions) with synthetic negative index."""
    clauses = [(0, 1, 2)]
    assumed = [(0, 1), (1, 1)]
    forged_substeps = [
        {"kind": "UnitOneForcesZero", "c_idx": 0, "const_id": 0, "u": 0, "target": 2},
        {"kind": "ClauseF2Axiom", "c_idx": 0},
        {"kind": "F2Xor", "lhs": 0, "rhs": 1},
        {"kind": "F2Xor", "lhs": 4, "rhs": 2},
        {"kind": "F2Xor", "lhs": -1, "rhs": 3},
    ]
    mirror_accepted, mirror_msg = layer28_mirror._verify_subproof_with_assumptions(
        3, clauses, assumed, forged_substeps
    )
    strict_errs = validate_nonnegative_proof_indices(forged_substeps, path="probe")
    return {
        "layer28_mirror_line": 2396,
        "layer28_mirror_neg_index_gap_present": bool(mirror_accepted),
        "layer28_mirror_probe_msg": mirror_msg,
        "strict_nonneg_validator_rejected": len(strict_errs) > 0,
        "strict_nonneg_validator_errors": strict_errs,
        "hardening_advisory": (
            "layer28_mirror._verify_subproof_with_assumptions lacks `< 0` bounds checks on "
            "lemma/clause/variable indices (Rust Layer 3.0 usize & Lean 4 Fin must enforce `0 <= idx < len`)."
        ),
    }


def _collect_key1_neg_index_errors(node: dict[str, Any], path: str = "root") -> list[str]:
    errs: list[str] = []
    for p_idx, ph in enumerate(node.get("phases", [])):
        errs.extend(
            validate_nonnegative_proof_indices(
                ph.get("f2_steps", []), path=f"{path}.phases[{p_idx}].f2_steps"
            )
        )
    if node.get("kind") == "SP_BRANCH":
        errs.extend(_collect_key1_neg_index_errors(node["left"], f"{path}.L"))
        errs.extend(_collect_key1_neg_index_errors(node["right"], f"{path}.R"))
    return errs


def audit_live_selftests_and_spot_checks(manifest_rows: list[dict[str, Any]]) -> dict[str, Any]:
    errors: list[str] = []
    selftests: dict[str, Any] = {}
    spot_checks: dict[str, Any] = {}

    # 1. Subprocess --self-test (Keys 1, 3, 4)
    for key_name, script_rel in (
        ("key1", "reports/the_door/key1_bidirectional_sp.py"),
        ("key3", "reports/the_door/key3_sos_sdp.py"),
        ("key4", "reports/the_door/key4_tensor_dual.py"),
    ):
        ok, dt, out, err = _run_subprocess_check([script_rel, "--self-test"], timeout_s=60.0)
        selftests[key_name] = {"passed": ok, "runtime_sec": dt}
        if not ok:
            errors.append(f"{key_name} --self-test failed: {err or out}")

    # 2. Subprocess --dry-run (Baseline & Key 2)
    def _extract_json_stdout(txt: str) -> dict[str, Any]:
        idx = txt.find("{")
        if idx < 0:
            raise ValueError(f"No JSON object found in stdout: {txt[:200]!r}")
        return json.loads(txt[idx:])

    ok_b, dt_b, out_b, err_b = _run_subprocess_check(
        [
            "reports/the_door/baseline_deg_branch_fle.py",
            "--dry-run",
            "--instance-ids",
            "F7_rand_g6_n120_m94_s121001",
        ],
        timeout_s=45.0,
    )
    if ok_b:
        try:
            pb = _extract_json_stdout(out_b)
            r0 = pb["per_instance"][0]
            ok_b = r0["status"] == "VERIFIED_UNSAT" and r0["soundness_verified"] is True
        except Exception as exc:
            ok_b = False
            err_b = str(exc)
    selftests["baseline_dry_run_n120"] = {"passed": ok_b, "runtime_sec": dt_b}
    if not ok_b:
        errors.append(f"baseline --dry-run failed: {err_b}")

    ok_k2, dt_k2, out_k2, err_k2 = _run_subprocess_check(
        [
            "reports/the_door/key2_sp_quotient.py",
            "--dry-run",
            "--skip-ablation",
            "--instance-ids",
            "F7_rand_g6_n120_m94_s121001",
            "F7_rand_g6_n250_m198_s251985",
        ],
        timeout_s=45.0,
    )
    if ok_k2:
        try:
            pk2 = _extract_json_stdout(out_k2)
            rows_k2 = pk2["per_instance"]
            ok_k2 = len(rows_k2) == 2 and all(
                r["status"] == "VERIFIED_UNSAT" and r["soundness_verified"] is True
                for r in rows_k2
            )
        except Exception as exc:
            ok_k2 = False
            err_k2 = str(exc)
    selftests["key2_dry_run_n120_n250"] = {"passed": ok_k2, "runtime_sec": dt_k2}
    if not ok_k2:
        errors.append(f"key2 --dry-run failed: {err_k2}")

    # 3. Live Python API certificate & witness spot-checks
    by_id = {r["instance_id"]: r for r in manifest_rows}
    inst120 = layer28_mirror.load_opb_instance(_resolve_path(by_id["F7_rand_g6_n120_m94_s121001"]["opb_path"]))
    inst250 = layer28_mirror.load_opb_instance(_resolve_path(by_id["F7_rand_g6_n250_m198_s251985"]["opb_path"]))

    live_neg_indices_found = 0

    # Key 1 spot-check (n=120 and n=250)
    for tag, inst in (("n120", inst120), ("n250", inst250)):
        t0 = time.perf_counter()
        st1, rec1 = key1_bidirectional_sp.SpSplitter(inst, timeout_sec=30.0).solve()
        if st1 != "UNSAT" or rec1 is None:
            errors.append(f"Key 1 API spot-check {tag} failed to solve: {st1}")
            spot_checks[f"key1_{tag}"] = {"passed": False, "status": st1}
        else:
            cert1 = key1_bidirectional_sp.build_key1_certificate(inst, rec1)
            ok1, err1 = key1_bidirectional_sp.verify_key1_certificate(inst, cert1)
            neg1 = _collect_key1_neg_index_errors(cert1["root"])
            live_neg_indices_found += len(neg1)
            if not ok1 or neg1:
                errors.append(f"Key 1 cert check {tag} failed: ok={ok1}, err={err1}, neg={neg1[:3]}")
            spot_checks[f"key1_{tag}"] = {
                "passed": bool(ok1 and not neg1),
                "runtime_sec": round(time.perf_counter() - t0, 4),
                "neg_indices": len(neg1),
            }

    # Control Baseline spot-check (n=120)
    t0 = time.perf_counter()
    inc120 = layer28_mirror.RustIncidence.build(inst120)
    res_b = baseline_deg_branch_fle.solve_instance(
        inst120.n_vars, inst120.clauses, time_limit_sec=20.0, measure_memory=False
    )
    if res_b.get("status") == "VERIFIED_UNSAT" and res_b.get("_proof_tree") is not None:
        ok_bt, leaf_cnt, err_bt = baseline_deg_branch_fle.verify_proof_tree(
            inst120.n_vars, inst120.clauses, inc120, res_b["_proof_tree"]
        )
        leaves = _collect_leaf_assumptions(res_b["_proof_tree"])
        s_poly_b = 16 * (inst120.m_clauses + 1) * (inst120.n_vars + 1)
        step_b = max(512, s_poly_b // (inst120.n_vars + 1))
        neg_b: list[str] = []
        for li, assumps in enumerate(leaves):
            steps_lf = _replay_leaf_steps(
                inst120.n_vars,
                inst120.clauses,
                inc120,
                assumps,
                budgets=(step_b, s_poly_b),
                probe_budget=step_b,
                fle_passes=max(8, 4 * (len(assumps) + 1)),
            )
            ok_lf, err_lf = baseline_deg_branch_fle.verify_assumed_certificate(
                inst120.n_vars, inst120.clauses, assumps, steps_lf
            )
            if not ok_lf:
                errors.append(f"Baseline leaf {li} failed: {err_lf}")
            neg_b.extend(validate_nonnegative_proof_indices(steps_lf, path=f"baseline.leaf[{li}]"))
        live_neg_indices_found += len(neg_b)
        if not ok_bt or neg_b:
            errors.append(f"Baseline proof tree check failed: ok={ok_bt}, err={err_bt}, neg={neg_b[:3]}")
        spot_checks["baseline_n120"] = {
            "passed": bool(ok_bt and not neg_b),
            "leaves_verified": leaf_cnt,
            "runtime_sec": round(time.perf_counter() - t0, 4),
            "neg_indices": len(neg_b),
        }
    else:
        errors.append(f"Baseline API spot-check n120 failed: {res_b.get('status')}")
        spot_checks["baseline_n120"] = {"passed": False}

    # Key 2 spot-check (n=120 and n=250)
    for tag, inst in (("n120", inst120), ("n250", inst250)):
        t0 = time.perf_counter()
        inc_i = layer28_mirror.RustIncidence.build(inst)
        res_k2 = key2_sp_quotient.solve_key2_branch_fle(
            inst.n_vars, inst.clauses, time_limit_sec=20.0, measure_memory=False
        )
        if res_k2.get("status") == "VERIFIED_UNSAT" and res_k2.get("_proof_tree") is not None:
            ok_k2t, leaf_cnt_k2, _int_k2, _dep_k2, _bits_k2, err_k2t = key2_sp_quotient.verify_branch_fle_proof_tree(
                inst.n_vars, inst.clauses, inc_i, res_k2["_proof_tree"]
            )
            leaves_k2 = _collect_leaf_assumptions(res_k2["_proof_tree"])
            s_bud_k2 = max(4096, 128 * (inst.m_clauses + 1))
            probe_bud_k2 = max(512, 4 * (inst.m_clauses + 1))
            full_bud_k2 = 16 * (inst.m_clauses + 1) * (inst.n_vars + 1)
            neg_k2: list[str] = []
            for li, assumps in enumerate(leaves_k2):
                steps_lf = _replay_leaf_steps(
                    inst.n_vars,
                    inst.clauses,
                    inc_i,
                    assumps,
                    budgets=(probe_bud_k2, s_bud_k2, 4 * s_bud_k2, full_bud_k2),
                    probe_budget=probe_bud_k2,
                    fle_passes=4,
                )
                neg_k2.extend(validate_nonnegative_proof_indices(steps_lf, path=f"key2_{tag}.leaf[{li}]"))
            live_neg_indices_found += len(neg_k2)
            if not ok_k2t or neg_k2:
                errors.append(f"Key 2 {tag} tree check failed: ok={ok_k2t}, err={err_k2t}")
            spot_checks[f"key2_{tag}"] = {
                "passed": bool(ok_k2t and not neg_k2),
                "leaves_verified": leaf_cnt_k2,
                "runtime_sec": round(time.perf_counter() - t0, 4),
                "neg_indices": len(neg_k2),
            }
        else:
            errors.append(f"Key 2 API spot-check {tag} failed: {res_k2.get('status')}")
            spot_checks[f"key2_{tag}"] = {"passed": False}

    # Key 3 spot-check: K4 DualWitnessExtractor + StrictSoundnessGate + F7 n=120 + verify_leaf_proof_steps
    t0 = time.perf_counter()
    k4_clauses = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    k4_cert = key3_sos_sdp.DualWitnessExtractor.solve_and_extract(
        4, k4_clauses, use_rlt_box=False, max_iters=400
    )
    k4_gate = (
        key3_sos_sdp.StrictSoundnessGate.verify_dual_witness(k4_cert)
        if k4_cert is not None
        else None
    )
    k3_res120 = key3_sos_sdp.SpectralFeedbackBrancher.solve_instance(
        inst120, time_limit_s=30.0, root_sdp_budget_s=10.0, verify_leaves=True
    )
    ok_leaf_k3, err_leaf_k3 = key3_sos_sdp.verify_leaf_proof_steps(
        3,
        [(0, 1, 2)],
        [(0, 1), (1, 1)],
        [],
        [
            {"kind": "BranchAssumeConst", "v": 0, "val": 1},
            {"kind": "BranchAssumeConst", "v": 1, "val": 1},
            {"kind": "UnitTwoOnesContradiction", "c_idx": 0, "o1_id": 0, "o2_id": 1},
        ],
    )
    k3_ok = (
        k4_gate is not None
        and k4_gate.passed
        and k3_res120.get("status") == "VERIFIED_UNSAT"
        and k3_res120.get("soundness_verified") is True
        and ok_leaf_k3
    )
    if not k3_ok:
        errors.append(f"Key 3 spot-check failed: k4_gate={k4_gate}, k3_res120={k3_res120.get('status')}, leaf={err_leaf_k3}")
    spot_checks["key3_k4_and_n120"] = {
        "passed": k3_ok,
        "k4_gate_method": k4_gate.method if k4_gate else None,
        "n120_status": k3_res120.get("status"),
        "runtime_sec": round(time.perf_counter() - t0, 4),
    }

    # Key 4 spot-check (n=120 and n=250 + direct verify_annihilating_step)
    for tag, inst in (("n120", inst120), ("n250", inst250)):
        t0 = time.perf_counter()
        res_k4 = key4_tensor_dual.solve_instance_key4(
            inst, timeout_s=30.0, compute_widths=False
        )
        ok4 = (
            res_k4.get("status") == "VERIFIED_UNSAT"
            and res_k4.get("soundness_verified") is True
            and res_k4.get("false_claim") is False
        )
        if not ok4:
            errors.append(f"Key 4 API spot-check {tag} failed: {res_k4}")
        spot_checks[f"key4_{tag}"] = {
            "passed": ok4,
            "status": res_k4.get("status"),
            "runtime_sec": round(time.perf_counter() - t0, 4),
        }

    # Direct verify_annihilating_step check on pure 1-in-3 clauses
    ok_ann_pos = key4_tensor_dual.verify_annihilating_step(
        3, [(0, 1, 2), (0, 1, 2)], [0, 1], 1, [0, 1, 2], {0: 1}, False
    )
    ok_ann_neg = key4_tensor_dual.verify_annihilating_step(
        3, [(0, 1, 2), (0, 1, 2)], [0, 1], 1, [0, 1, 2], {1: 1, 2: 1, 4: 1}, False
    )
    if not ok_ann_pos or ok_ann_neg:
        errors.append(f"Key 4 verify_annihilating_step probe failed: pos={ok_ann_pos}, neg={ok_ann_neg}")
    spot_checks["key4_verify_annihilating_step"] = {
        "passed": bool(ok_ann_pos and not ok_ann_neg)
    }

    # Layer 2.8 negative-index gap audit
    neg_audit = _probe_layer28_neg_index_gap()
    neg_audit["live_solver_neg_indices_found"] = live_neg_indices_found
    if live_neg_indices_found != 0:
        errors.append(f"Found {live_neg_indices_found} negative indices in live solver proof steps!")
    if not neg_audit["strict_nonneg_validator_rejected"]:
        errors.append("Strict nonnegative validator failed to reject synthetic negative index")

    return {
        "passed": len(errors) == 0,
        "selftests": selftests,
        "spot_checks": spot_checks,
        "layer28_neg_index_audit": neg_audit,
        "errors": errors,
    }


# ---------------------------------------------------------------------------
# Subsystem 5: Workspace Boundary Compliance Audit
# ---------------------------------------------------------------------------


def _classify_git_path(path_str: str) -> str:
    p = path_str.strip()
    if p.startswith("benchmarks/f7/") or p == "benchmarks/f7" or p.startswith("reports/the_door/") or p == "reports/the_door":
        return "session_b_owned"
    session_a_prefixes = (
        "lean4_layer3/",
        "rust_layer2/src/",
        "paper/",
        "reports/open_problem_figures/",
        "reports/rust_layer28_",
        "reports/lemma_b_working_notes.md",
    )
    if any(p == pref or p.startswith(pref) for pref in session_a_prefixes):
        return "session_a_parallel"
    return "unexpected"


def audit_workspace_boundary_compliance() -> dict[str, Any]:
    errors: list[str] = []
    dot_agents_absent = not (_REPO_ROOT / ".agents").exists()
    if not dot_agents_absent:
        errors.append(f"Forbidden .agents directory exists in workspace root: {_REPO_ROOT / '.agents'}")

    f7_dir = _REPO_ROOT / "benchmarks/f7"
    f7_items = {p.name for p in f7_dir.iterdir()} if f7_dir.exists() else set()
    f7_opbs = list((f7_dir / "opb").glob("*.opb")) if (f7_dir / "opb").exists() else []
    f7_cnfs = list((f7_dir / "dimacs").glob("*.cnf")) if (f7_dir / "dimacs").exists() else []
    f7_bijection_ok = (
        f7_items == {"manifest.csv", "opb", "dimacs"}
        and len(f7_opbs) == 20
        and len(f7_cnfs) == 20
        and {p.stem for p in f7_opbs} == {p.stem for p in f7_cnfs}
    )
    if not f7_bijection_ok:
        errors.append(f"Unexpected benchmarks/f7 layout: items={sorted(f7_items)}, opb={len(f7_opbs)}, cnf={len(f7_cnfs)}")

    door_items = {p.name for p in _DOOR_DIR.iterdir()} if _DOOR_DIR.exists() else set()
    allowed_door = EXPECTED_DOOR_FILES | {"__pycache__"}
    unexpected_door = sorted(door_items - allowed_door)
    if unexpected_door:
        errors.append(f"Unexpected files in reports/the_door: {unexpected_door}")

    f7_certs_dir = _DOOR_DIR / "f7_certs"
    if f7_certs_dir.exists():
        if not f7_certs_dir.is_dir():
            errors.append("Expected reports/the_door/f7_certs to be a directory")
        else:
            cert_items = {p.name for p in f7_certs_dir.iterdir()}
            expected_cert_items = {f"{p.stem}.json" for p in f7_opbs}
            if expected_cert_items and cert_items != expected_cert_items:
                missing_c = sorted(expected_cert_items - cert_items)
                extra_c = sorted(cert_items - expected_cert_items)
                errors.append(
                    f"reports/the_door/f7_certs mismatch: missing={missing_c}, extra={extra_c}"
                )

    git_classified: dict[str, list[str]] = {
        "session_b_owned": [],
        "session_a_parallel": [],
        "unexpected": [],
    }
    if (_REPO_ROOT / ".git").exists():
        gs = subprocess.run(
            ["git", "status", "--short"],
            cwd=str(_REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=15,
        )
        for line in gs.stdout.splitlines():
            if not line.strip():
                continue
            path_part = line[3:].strip()
            if " -> " in path_part:
                path_part = path_part.split(" -> ", 1)[1].strip()
            cls = _classify_git_path(path_part)
            git_classified[cls].append(line)

    if git_classified["unexpected"]:
        errors.append(f"Unexpected git paths outside Session B/A boundaries: {git_classified['unexpected']}")

    return {
        "passed": len(errors) == 0,
        "dot_agents_absent": dot_agents_absent,
        "f7_bijection_ok": f7_bijection_ok,
        "door_files_present": sorted(door_items),
        "unexpected_door_files": unexpected_door,
        "git_status_summary": {k: len(v) for k, v in git_classified.items()},
        "unexpected_git_paths": git_classified["unexpected"],
        "errors": errors,
    }


# ---------------------------------------------------------------------------
# Negative-Injection Self-Test Suite (--self-test)
# ---------------------------------------------------------------------------


def run_self_tests() -> int:
    print("Running e2e_soundness_audit.py negative-injection self-tests...")
    manifest_rows, man_errs = load_manifest_strict(_REPO_ROOT / "benchmarks/f7/manifest.csv")
    assert not man_errs and len(manifest_rows) == 20, f"Manifest load failed: {man_errs}"

    # 1. Malformed solver JSON schema, false-claim, & hardened aggregate injection
    base_data = json.loads((_DOOR_DIR / "results_baseline.json").read_text(encoding="utf-8"))
    k1_data = json.loads((_DOOR_DIR / "results_key1.json").read_text(encoding="utf-8"))
    k2_data = json.loads((_DOOR_DIR / "results_key2.json").read_text(encoding="utf-8"))
    k3_data = json.loads((_DOOR_DIR / "results_key3.json").read_text(encoding="utf-8"))
    k4_data = json.loads((_DOOR_DIR / "results_key4.json").read_text(encoding="utf-8"))

    for sname, sdata in (
        ("baseline", base_data),
        ("key1", k1_data),
        ("key2", k2_data),
        ("key3", k3_data),
        ("key4", k4_data),
    ):
        ok_orig, _, errs_orig = validate_solver_json_payload(sname, sdata, manifest_rows)
        assert ok_orig, f"Valid {sname} JSON unexpectedly failed: {errs_orig}"

    tampered_sat = json.loads(json.dumps(base_data))
    tampered_sat["per_instance"][0]["status"] = "VERIFIED_SAT"
    ok_sat, sum_sat, _ = validate_solver_json_payload("baseline", tampered_sat, manifest_rows)
    assert not ok_sat and sum_sat["false_claim_count"] >= 1, "Failed to reject VERIFIED_SAT injection!"

    tampered_math = json.loads(json.dumps(base_data))
    tampered_math["overall_summary"]["solved"] = 999
    ok_math, _, _ = validate_solver_json_payload("baseline", tampered_math, manifest_rows)
    assert not ok_math, "Failed to reject overall_summary.solved mismatch!"

    tampered_k4_rate = json.loads(json.dumps(k4_data))
    tampered_k4_rate["overall_summary"]["solve_rate"] = 0.99
    ok_k4_rate, _, _ = validate_solver_json_payload("key4", tampered_k4_rate, manifest_rows)
    assert not ok_k4_rate, "Failed to reject tampered key4.overall_summary.solve_rate!"

    tampered_k1_iters = json.loads(json.dumps(k1_data))
    tampered_k1_iters["by_scale"]["120"]["avg_iterations_or_branches"] += 10.0
    ok_k1_iters, _, _ = validate_solver_json_payload("key1", tampered_k1_iters, manifest_rows)
    assert not ok_k1_iters, "Failed to reject tampered key1.by_scale['120'].avg_iterations_or_branches!"

    tampered_k2_2way = json.loads(json.dumps(k2_data))
    tampered_k2_2way["by_scale"]["120"]["median_two_way_splits"] = 999
    ok_k2_2way, _, _ = validate_solver_json_payload("key2", tampered_k2_2way, manifest_rows)
    assert not ok_k2_2way, "Failed to reject tampered key2.by_scale['120'].median_two_way_splits!"
    print("  [PASS] Negative Test 1: Malformed schema, false-claim, & Key 1/2/4 aggregate tampering rejected.")

    # 2. Forbidden AST import / dynamic call / bypass injection
    for bad_src in (
        "import z3\n",
        "from numpy import array\n",
        "import subprocess\n",
        "x = eval('1 + 1')\n",
        "m = __import__('pysat')\n",
        'x = getattr(__builtins__, "eval")("1+1")\n',
        'import importlib\nimportlib.import_module("z3")\n',
        'from importlib import import_module\nimport_module("z3")\n',
        'import os as o\no.system("true")\n',
        'from os import system\nsystem("true")\n',
        'from os import popen as p\np("true")\n',
        'x = globals()["eval"]("1+1")\n',
        "x = locals()\n",
        "x = vars()\n",
        "x = (lambda: 1)()\n",
    ):
        ok_ast, _, _ = check_ast_hygiene_source(bad_src, "injected.py")
        assert not ok_ast, f"Failed to reject forbidden AST snippet: {bad_src!r}"

    # Verify legitimate os.fork/pipe/wait4 RSS probing stays allowed
    ok_fork, _, errs_fork = check_ast_hygiene_source(
        "import os\npid = os.fork()\nos.wait4(pid, 0)\n", "rss_probe.py"
    )
    assert ok_fork, f"Legitimate os.fork/os.wait4 was wrongly rejected: {errs_fork}"
    print("  [PASS] Negative Test 2: Forbidden AST import/alias/getattr/dynamic call injections rejected.")

    # 3. OPB/CNF mismatch injection
    first_opb = _resolve_path(manifest_rows[0]["opb_path"])
    first_cnf = _resolve_path(manifest_rows[0]["cnf_path"])
    inst0 = layer28_mirror.load_opb_instance(first_opb)
    cnf0 = CNF(from_file=str(first_cnf))
    ok_eq, err_eq = check_opb_cnf_equivalence(inst0, cnf0.nv, cnf0.clauses)
    assert ok_eq, f"Valid OPB/CNF failed: {err_eq}"

    bad_cnf_clauses = [list(c) for c in cnf0.clauses]
    bad_cnf_clauses[0][0] = -bad_cnf_clauses[0][0]
    ok_bad_eq, _ = check_opb_cnf_equivalence(inst0, cnf0.nv, bad_cnf_clauses)
    assert not ok_bad_eq, "Failed to reject OPB/CNF literal flip mismatch!"
    print("  [PASS] Negative Test 3: OPB/CNF mismatch injection rejected.")

    # 4. Negative-index substep probe (layer28_mirror gap vs strict validator)
    neg_probe = _probe_layer28_neg_index_gap()
    assert neg_probe["layer28_mirror_neg_index_gap_present"] is True, (
        "Expected layer28_mirror:2396 to accept synthetic -1 index (gap verification)"
    )
    assert neg_probe["strict_nonneg_validator_rejected"] is True, (
        "Strict nonnegative validator must reject -1 substep index!"
    )
    print("  [PASS] Negative Test 4: layer28_mirror:2396 negative-index gap probed & strict guard rejected.")

    # 5. door_metrics.json consistency & Key 3 proved_unsat_at_root tampering
    f7_audit = json.loads((_DOOR_DIR / "f7_audit.json").read_text(encoding="utf-8"))
    dm_data = json.loads((_DOOR_DIR / "door_metrics.json").read_text(encoding="utf-8"))
    solver_payloads = {
        "baseline": base_data,
        "key1": k1_data,
        "key2": k2_data,
        "key3": k3_data,
        "key4": k4_data,
    }
    ok_dm, _, errs_dm = validate_door_metrics_payload(dm_data, f7_audit, solver_payloads)
    assert ok_dm, f"Valid door_metrics.json unexpectedly failed: {errs_dm}"

    tampered_dm = json.loads(json.dumps(dm_data))
    tampered_dm["solvers"]["Key3_Deg2_SoS_SDP"]["standalone_root_sos"]["by_scale"]["180"]["proved_unsat_at_root"] = 1
    ok_bad_dm, _, errs_bad_dm = validate_door_metrics_payload(tampered_dm, f7_audit, solver_payloads)
    assert not ok_bad_dm, "Failed to reject door_metrics.json Key3 by_scale['180'].proved_unsat_at_root = 1!"
    print("  [PASS] Negative Test 5: door_metrics.json consistency & Key3 proved_unsat_at_root tampering rejected.")

    # 6. Workspace boundary compliance & Phase 5 allowlist / stray-file rejection
    bnd = audit_workspace_boundary_compliance()
    assert bnd["passed"], f"Workspace boundary compliance failed on repo: {bnd['errors']}"
    assert bnd["dot_agents_absent"], ".agents directory must be absent"
    assert bnd["f7_bijection_ok"], "benchmarks/f7 bijection failed"
    assert "rogue_stray_file.txt" not in EXPECTED_DOOR_FILES
    assert _classify_git_path(".agents/foo") == "unexpected"
    assert _classify_git_path("src/monotone_1in3/solver.py") == "unexpected"
    assert _classify_git_path("benchmarks/f7/manifest.csv") == "session_b_owned"
    assert _classify_git_path("reports/the_door/f7_certs/F7_rand_g6_n120_m94_s121001.json") == "session_b_owned"
    assert _classify_git_path("paper/the_door_paper.tex") == "session_a_parallel"
    assert _classify_git_path("rust_layer2/src/solver_v30.rs") == "session_a_parallel"
    assert _classify_git_path("lean4_layer3/Monotone1in3Layer3/Certificate.lean") == "session_a_parallel"
    print("  [PASS] Negative Test 6: Phase 5 boundary allowlist passes & unauthorized/stray paths rejected.")
    print("ALL E2E AUDIT SELF-TESTS PASSED.")
    return 0


# ---------------------------------------------------------------------------
# Main Orchestration
# ---------------------------------------------------------------------------


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Independent E2E Soundness Audit for Paper III (The Door)."
    )
    parser.add_argument(
        "--manifest",
        default="benchmarks/f7/manifest.csv",
        help="Path to F7 manifest CSV (default: benchmarks/f7/manifest.csv).",
    )
    parser.add_argument(
        "--output",
        default="reports/the_door/e2e_audit.json",
        help="Output audit JSON path (default: reports/the_door/e2e_audit.json).",
    )
    parser.add_argument(
        "--full-l28",
        action="store_true",
        default=False,
        help="Re-run Layer 2.8 mirror on all 20 instances instead of n in {120, 180}.",
    )
    parser.add_argument(
        "--skip-live-solvers",
        action="store_true",
        default=False,
        help="Skip live solver subprocess --self-test/--dry-run and API spot-checks.",
    )
    parser.add_argument(
        "--oracle-timeout",
        type=float,
        default=30.0,
        help="Per-instance Z3 timeout in seconds (default: 30.0).",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        default=False,
        help="Run negative-injection self-tests without modifying workspace files.",
    )
    parser.add_argument(
        "--check-only",
        action="store_true",
        default=False,
        help="Run full E2E audit without overwriting --output JSON.",
    )
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_tests()

    t_start = time.perf_counter()
    manifest_p = _resolve_path(args.manifest)
    manifest_rows, _ = load_manifest_strict(manifest_p)

    gate_f7 = audit_f7_vault_and_blindness(
        manifest_p, full_l28=args.full_l28, oracle_timeout=args.oracle_timeout
    )
    gate_schemas = audit_solver_json_schemas_and_math(manifest_rows)
    gate_door_metrics = audit_door_metrics_consistency()
    gate_ast = audit_ast_and_import_hygiene()
    if args.skip_live_solvers:
        gate_live = {
            "passed": True,
            "skipped": True,
            "selftests": {},
            "spot_checks": {},
            "layer28_neg_index_audit": _probe_layer28_neg_index_gap(),
            "errors": [],
        }
    else:
        gate_live = audit_live_selftests_and_spot_checks(manifest_rows)
    gate_boundary = audit_workspace_boundary_compliance()

    false_claim_count = int(gate_schemas.get("false_claim_count", 0))
    gates = {
        "f7_vault_and_blindness": gate_f7,
        "solver_json_schemas_and_math": gate_schemas,
        "door_metrics_consistency": gate_door_metrics,
        "ast_and_import_hygiene": gate_ast,
        "live_selftests_and_spot_checks": gate_live,
        "workspace_boundary_compliance": gate_boundary,
    }
    overall_passed = (
        false_claim_count == 0
        and all(bool(g.get("passed")) for g in gates.values())
    )

    payload = {
        "audit_name": "Paper_III_The_Door_E2E_Soundness_Audit",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_executable": sys.executable,
        "python_version": sys.version.split()[0],
        "total_runtime_sec": round(time.perf_counter() - t_start, 4),
        "overall_passed": overall_passed,
        "false_claim_count": false_claim_count,
        "gates": gates,
    }

    if not args.check_only:
        out_p = _resolve_path(args.output)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        tmp_p = out_p.with_suffix(".json.tmp")
        tmp_p.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        tmp_p.replace(out_p)

    print(
        f"E2E Audit complete: overall_passed={overall_passed}, "
        f"false_claim_count={false_claim_count}, runtime={payload['total_runtime_sec']:.2f}s"
    )
    for gname, gdata in gates.items():
        print(f"  - {gname}: passed={gdata['passed']} (errors={len(gdata.get('errors', []))})")
        for err in gdata.get("errors", []):
            print(f"      ERROR: {err}")

    return 0 if overall_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
