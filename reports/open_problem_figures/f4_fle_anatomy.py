#!/opt/homebrew/bin/python3.11
"""
Sub-milestone 2A Lab: Exact `F4-600` Refutation Anatomy, Backward-Cone Pruning,
5-Way Causal Ablation, Schaefer Structural Diagnosis, and Cross-Family Sweep.

Strictly read-only on `rust_layer2/`, `benchmarks/`, `src/`, `tests/`, `paper/`,
`lean4_layer3/`, and `module1_fle_cascade_lab.py`.
Writes structured results to:
  reports/open_problem_figures/f4_fle_anatomy_results.json
"""

from __future__ import annotations

from collections import Counter, defaultdict, deque
import glob
import itertools
import json
import os
import sys
import time
from typing import Any, Sequence

import z3

WORKSPACE = "/Users/miguegut/Documents/antigravity/gallant-rutherford/monotone_1in3_sat"
OPB_DIR = os.path.join(WORKSPACE, "benchmarks", "opb")
OUT_JSON = os.path.join(WORKSPACE, "reports", "open_problem_figures", "f4_fle_anatomy_results.json")

sys.path.insert(0, os.path.join(WORKSPACE, "src"))
sys.path.insert(0, os.path.join(WORKSPACE, "reports", "open_problem_figures"))

from module1_fle_cascade_lab import (  # noqa: E402
    AlgebraicStateReplica,
    LinEq,
    RustIncidence,
    compute_hypergraph_girth,
    generate_high_girth_instance,
    parse_opb,
    verify_module1_and_fle_steps,
)
from pc3_girth_and_support_lab import sample_exact_girth_unsat  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Tagged Configurable Closure (1:1 `verifier.rs` / `algebra.rs` Semantics)
# ---------------------------------------------------------------------------

def close_tagged(
    alg: AlgebraicStateReplica,
    clauses: Sequence[tuple[int, int, int]],
    inc: RustIncidence,
    s_poly_budget: int,
    *,
    fixed_zero_f2xor: bool = True,
    weight2_sig_by_rhs: bool = True,
    fixed_w_deg3: bool = True,
    max_rounds: int = 32,
) -> dict[str, Any]:
    """Run coupled F2 RREF + unit propagation + annihilator + Deg3 closure with
    configurable toggles and per-step origin tagging.

    When all flags are (True, True, True, 32), matches `close_verifier_adversarial`
    (and `verifier.rs` semantics) 1:1.
    When all flags are (False, False, False, 16), matches `rust_layer2/src/algebra.rs`.
    """
    if not hasattr(alg, "step_tags"):
        alg.step_tags = []  # type: ignore[attr-defined]
    while len(alg.step_tags) < len(alg.proof_steps):  # type: ignore[attr-defined]
        alg.step_tags.append(("init", -1))  # type: ignore[attr-defined]

    if alg.inconsistent:
        return {"consistent": False, "s_used": 0, "rounds_run": 0}

    n = alg.n
    n_words = alg.n_words
    mr = min(max_rounds, n + 2)
    s_used = 0
    rounds_run = 0

    def push_lin(step: dict[str, Any], tag: tuple[Any, ...]) -> int:
        lid = alg._push_lin_step(step)
        if alg.record_proof:
            alg.step_tags.append(tag)  # type: ignore[attr-defined]
        return lid

    def push_ann(step: dict[str, Any], tag: tuple[Any, ...]) -> None:
        alg._push_ann_step(step)
        if alg.record_proof:
            alg.step_tags.append(tag)  # type: ignore[attr-defined]

    def pad_tags(tag: tuple[Any, ...]) -> None:
        if alg.record_proof:
            while len(alg.step_tags) < len(alg.proof_steps):  # type: ignore[attr-defined]
                alg.step_tags.append(tag)  # type: ignore[attr-defined]

    for r_idx in range(mr):
        rounds_run = r_idx + 1
        progress = False

        # 1. Extract constants and weight-2 equations from RREF
        new_consts: list[tuple[int, int, int]] = []
        bin_eqs: list[tuple[int, int, int, int]] = []
        sig_by_rhs: dict[tuple[int, int], tuple[int, int]] = {}
        sig_map_gt2: dict[int, tuple[int, int, int]] = {}

        for pcol in alg.pivot_cols:
            prow = alg.pivots[pcol]
            tb = prow.mask.bit_count()
            if tb == 1:
                if alg.fixed[pcol] is None:
                    new_consts.append((pcol, prow.rhs, prow.lemma_id))
                elif alg.fixed[pcol] != prow.rhs:
                    if alg.record_proof and alg.const_lemma_id[pcol] is not None:
                        push_lin(
                            {
                                "kind": "F2Xor",
                                "lhs": alg.const_lemma_id[pcol],
                                "rhs": prow.lemma_id,
                            },
                            ("contradiction_const_mismatch", r_idx),
                        )
                    alg.inconsistent = True
                    return {"consistent": False, "s_used": s_used, "rounds_run": rounds_run}
            elif tb == 2:
                oc = (prow.mask ^ (1 << pcol)).bit_length() - 1
                bin_eqs.append((pcol, oc, prow.rhs, prow.lemma_id))

            sig = prow.mask ^ (1 << pcol)
            if (tb == 1 and fixed_zero_f2xor) or (tb >= 2 and weight2_sig_by_rhs):
                for other_rhs in (0, 1):
                    if (sig, other_rhs) in sig_by_rhs:
                        prev_pcol, prev_id = sig_by_rhs[(sig, other_rhs)]
                        eq_rhs = prow.rhs ^ other_rhs
                        if tb == 1 and prow.rhs == 0 and other_rhs == 0:
                            tkind = "fixed_zero_f2xor"
                        elif tb == 1:
                            tkind = "w1_sig_by_rhs"
                        elif tb == 2:
                            tkind = "weight2_sig_by_rhs"
                        else:
                            tkind = "wgt2_sig_by_rhs"
                        eid = push_lin(
                            {"kind": "F2Xor", "lhs": prev_id, "rhs": prow.lemma_id},
                            (tkind, r_idx, eq_rhs),
                        )
                        bin_eqs.append((prev_pcol, pcol, eq_rhs, eid))
                if (sig, prow.rhs) not in sig_by_rhs:
                    sig_by_rhs[(sig, prow.rhs)] = (pcol, prow.lemma_id)
            elif tb > 2:
                if sig in sig_map_gt2:
                    prev_pcol, prev_rhs, prev_id = sig_map_gt2[sig]
                    eq_rhs = prow.rhs ^ prev_rhs
                    eid = push_lin(
                        {"kind": "F2Xor", "lhs": prev_id, "rhs": prow.lemma_id},
                        ("wgt2_sig_map", r_idx, eq_rhs),
                    )
                    bin_eqs.append((prev_pcol, pcol, eq_rhs, eid))
                else:
                    sig_map_gt2[sig] = (pcol, prow.rhs, prow.lemma_id)

        for v, val, lid in new_consts:
            progress = True
            if not alg.add_const(v, val, lid):
                pad_tags(("rref_const_xor", r_idx))
                return {"consistent": False, "s_used": s_used, "rounds_run": rounds_run}
            pad_tags(("rref_const_xor", r_idx))

        # 2. Unit propagation
        ok, up_prog = alg.unit_propagate(clauses)
        pad_tags(("unit_prop", r_idx))
        if not ok:
            return {"consistent": False, "s_used": s_used, "rounds_run": rounds_run}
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
                        lid = push_lin(
                            {"kind": "ConstOneAnnihilator", "const_id": u_cid, "u": u, "v": v},
                            ("const_one_ann", r_idx),
                        )
                        progress = True
                        if not alg.add_const(v, 0, lid):
                            pad_tags(("const_one_ann_xor", r_idx))
                            return {"consistent": False, "s_used": s_used, "rounds_run": rounds_run}
                        pad_tags(("const_one_ann_xor", r_idx))

        # 4. Equiv coupling
        for u, v, eq_rhs, eq_id in bin_eqs:
            if eq_rhs == 0:
                if alg.has_ann(u, v) and alg.fixed[u] != 0:
                    lid = push_lin(
                        {"kind": "EquivAnnihilatorZero", "eq_id": eq_id, "u": u, "v": v},
                        ("equiv_ann_zero", r_idx),
                    )
                    s_used += 1
                    progress = True
                    if not alg.add_const(u, 0, lid):
                        pad_tags(("equiv_ann_zero_xor", r_idx))
                        return {"consistent": False, "s_used": s_used, "rounds_run": rounds_run}
                    pad_tags(("equiv_ann_zero_xor", r_idx))
                elif s_used < s_poly_budget:
                    uf = alg.fixed[u]
                    vf = alg.fixed[v]
                    bits = alg.ann[u] & ~alg.ann[v] & ~(1 << v)
                    while bits:
                        lsb = bits & -bits
                        z = lsb.bit_length() - 1
                        bits ^= lsb
                        if alg.set_ann_raw(v, z):
                            push_ann(
                                {"kind": "SubstAnnihilator", "eq_id": eq_id, "u": u, "v": v, "w": z},
                                ("subst", r_idx, uf, vf, alg.fixed[z]),
                            )
                            s_used += 1
                            progress = True
                    bits2 = alg.ann[v] & ~alg.ann[u] & ~(1 << u)
                    while bits2:
                        lsb = bits2 & -bits2
                        z = lsb.bit_length() - 1
                        bits2 ^= lsb
                        if alg.set_ann_raw(u, z):
                            push_ann(
                                {"kind": "SubstAnnihilator", "eq_id": eq_id, "u": v, "v": u, "w": z},
                                ("subst", r_idx, vf, uf, alg.fixed[z]),
                            )
                            s_used += 1
                            progress = True
            else:
                for c_idx, mult in inc.clauses_of(u):
                    if mult != 1:
                        continue
                    cl = clauses[c_idx]
                    if v in cl:
                        clit = next((lit for lit in cl if lit != u and lit != v), None)
                        if clit is not None and alg.fixed[clit] != 0:
                            lid = push_lin(
                                {
                                    "kind": "NegEquivClauseZero",
                                    "c_idx": c_idx,
                                    "eq_id": eq_id,
                                    "c_lit": clit,
                                },
                                ("neg_equiv_clause_zero", r_idx),
                            )
                            s_used += 1
                            progress = True
                            if not alg.add_const(clit, 0, lid):
                                pad_tags(("neg_equiv_xor", r_idx))
                                return {"consistent": False, "s_used": s_used, "rounds_run": rounds_run}
                            pad_tags(("neg_equiv_xor", r_idx))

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
                    lid = push_lin(
                        {"kind": "ClauseMulAllZero", "c_idx": c_idx, "w": w},
                        ("clause_mul_zero", r_idx),
                    )
                    progress = True
                    if not alg.add_const(w, 0, lid):
                        pad_tags(("clause_mul_xor", r_idx))
                        return {"consistent": False, "s_used": s_used, "rounds_run": rounds_run}
                    pad_tags(("clause_mul_xor", r_idx))

        # 6. Deg3TransitivityAnnihilator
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
                        w_fixed = alg.fixed[w]
                        if (not fixed_w_deg3) and w_fixed is not None:
                            continue
                        new_z = alg.ann[c_lit] & ~alg.ann[w] & ~(1 << w)
                        while new_z:
                            z_lsb = new_z & -new_z
                            z = z_lsb.bit_length() - 1
                            new_z ^= z_lsb
                            if alg.set_ann_raw(w, z):
                                push_ann(
                                    {
                                        "kind": "Deg3TransitivityAnnihilator",
                                        "c_idx": c_idx,
                                        "w": w,
                                        "c_lit": c_lit,
                                        "z": z,
                                    },
                                    ("deg3", r_idx, w_fixed, alg.fixed[z]),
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

    return {"consistent": not alg.inconsistent, "s_used": s_used, "rounds_run": rounds_run}


def run_fle_with_config(
    n: int,
    clauses: Sequence[tuple[int, int, int]],
    inc: RustIncidence,
    *,
    fixed_zero_f2xor: bool = True,
    weight2_sig_by_rhs: bool = True,
    fixed_w_deg3: bool = True,
    probe_budget: int | None = None,
    max_rounds: int = 32,
    max_passes: int = 4,
    record_proof: bool = True,
    wall_time_cap_sec: float | None = None,
) -> dict[str, Any]:
    """Run root closure + sequential degree-descending depth-1 FLE."""
    t0 = time.perf_counter()
    s_poly_budget = 16 * (len(clauses) + 1) * (n + 1)
    p_budget = s_poly_budget if probe_budget is None else probe_budget

    root = AlgebraicStateReplica(n, record_proof=record_proof)
    root.step_tags = []  # type: ignore[attr-defined]
    ok_init = root.init_from_instance(clauses)
    if record_proof:
        while len(root.step_tags) < len(root.proof_steps):  # type: ignore[attr-defined]
            root.step_tags.append(("init", -1))  # type: ignore[attr-defined]

    root_info = close_tagged(
        root,
        clauses,
        inc,
        s_poly_budget,
        fixed_zero_f2xor=fixed_zero_f2xor,
        weight2_sig_by_rhs=weight2_sig_by_rhs,
        fixed_w_deg3=fixed_w_deg3,
        max_rounds=max_rounds,
    ) if ok_init else {"consistent": False, "s_used": 0, "rounds_run": 0}

    var_order = sorted(range(n), key=lambda x: (-inc.degrees[x], x))
    elims: list[dict[str, Any]] = []
    sub_tags_by_root_sidx: dict[int, list[tuple[Any, ...]]] = {}
    probes_run = 0
    timed_out = False

    if not root.inconsistent:
        for pass_idx in range(max_passes):
            pass_progress = False
            base_probe = root.clone(record_proof=False)

            for v in var_order:
                if root.fixed[v] is not None:
                    continue
                if wall_time_cap_sec is not None and (time.perf_counter() - t0) > wall_time_cap_sec:
                    timed_out = True
                    break
                for tv in (1, 0):
                    if wall_time_cap_sec is not None and (time.perf_counter() - t0) > wall_time_cap_sec:
                        timed_out = True
                        break
                    probes_run += 1
                    probe = base_probe.clone(record_proof=False)
                    p_ok = probe.add_const(v, tv, 0)
                    p_info = close_tagged(
                        probe,
                        clauses,
                        inc,
                        p_budget,
                        fixed_zero_f2xor=fixed_zero_f2xor,
                        weight2_sig_by_rhs=weight2_sig_by_rhs,
                        fixed_w_deg3=fixed_w_deg3,
                        max_rounds=max_rounds,
                    ) if p_ok else {"consistent": False, "s_used": 0, "rounds_run": 0}
                    if p_info["consistent"] and not probe.inconsistent:
                        continue

                    # Reconstruct clean depth-1 subproof from raw clauses + root_const_refs
                    forced = tv ^ 1
                    rc_refs: list[tuple[int, int, int]] = []
                    sub_steps: list[dict[str, Any]] = []
                    sub_s_used = p_info["s_used"]
                    sub_rounds = p_info["rounds_run"]

                    if record_proof:
                        sub_alg = AlgebraicStateReplica(n, record_proof=True)
                        sub_alg.step_tags = []  # type: ignore[attr-defined]
                        aid = 0
                        sub_alg.add_const(v, tv, aid)
                        aid += 1
                        for rv in range(n):
                            if rv != v and root.fixed[rv] is not None and root.const_lemma_id[rv] is not None:
                                rval = root.fixed[rv]
                                rlid = root.const_lemma_id[rv]
                                assert rval is not None and rlid is not None
                                rc_refs.append((rv, rval, rlid))
                                sub_alg.add_const(rv, rval, aid)
                                aid += 1
                        sub_alg.next_lemma_id = aid
                        sub_alg.step_tags = [("assumed", -1)] * len(sub_alg.proof_steps)  # type: ignore[attr-defined]
                        s_init_ok = sub_alg.init_from_instance(clauses)
                        while len(sub_alg.step_tags) < len(sub_alg.proof_steps):  # type: ignore[attr-defined]
                            sub_alg.step_tags.append(("init", -1))  # type: ignore[attr-defined]
                        if s_init_ok:
                            s_info = close_tagged(
                                sub_alg,
                                clauses,
                                inc,
                                p_budget,
                                fixed_zero_f2xor=fixed_zero_f2xor,
                                weight2_sig_by_rhs=weight2_sig_by_rhs,
                                fixed_w_deg3=fixed_w_deg3,
                                max_rounds=max_rounds,
                            )
                            sub_s_used = s_info["s_used"]
                            sub_rounds = s_info["rounds_run"]
                        if not sub_alg.inconsistent:
                            # Subproof relied on non-constant root facts; skip safely
                            continue
                        sub_steps = sub_alg.proof_steps
                        sub_tags = list(sub_alg.step_tags)  # type: ignore[attr-defined]
                    else:
                        sub_tags = []

                    root_sidx = len(root.proof_steps)
                    lid = root._push_lin_step({
                        "kind": "FailedLiteralElim",
                        "v": v,
                        "forced_val": forced,
                        "root_const_refs": rc_refs,
                        "sub_steps": sub_steps,
                    })
                    if record_proof:
                        root.step_tags.append(("fle", pass_idx, v, tv, forced))  # type: ignore[attr-defined]
                        sub_tags_by_root_sidx[root_sidx] = sub_tags

                    elims.append({
                        "pass": pass_idx,
                        "v": v,
                        "tested_val": tv,
                        "forced_val": forced,
                        "root_sidx": root_sidx,
                        "num_root_const_refs": len(rc_refs),
                        "sub_s_used": sub_s_used,
                        "sub_rounds": sub_rounds,
                        "raw_sub_steps_count": len(sub_steps),
                    })
                    pass_progress = True

                    root.add_const(v, forced, lid)
                    if record_proof:
                        while len(root.step_tags) < len(root.proof_steps):  # type: ignore[attr-defined]
                            root.step_tags.append(("fle_add_const_xor", pass_idx))  # type: ignore[attr-defined]
                    if not root.inconsistent:
                        close_tagged(
                            root,
                            clauses,
                            inc,
                            s_poly_budget,
                            fixed_zero_f2xor=fixed_zero_f2xor,
                            weight2_sig_by_rhs=weight2_sig_by_rhs,
                            fixed_w_deg3=fixed_w_deg3,
                            max_rounds=max_rounds,
                        )
                    if root.inconsistent:
                        break
                    base_probe = root.clone(record_proof=False)
                    break

                if root.inconsistent or timed_out:
                    break
            if root.inconsistent or timed_out or not pass_progress:
                break

    dt = time.perf_counter() - t0
    return {
        "unsat": root.inconsistent,
        "elims": elims,
        "num_elims": len(elims),
        "probes_run": probes_run,
        "timed_out": timed_out,
        "root_s_used": root_info["s_used"],
        "final_fixed_count": sum(1 for x in root.fixed if x is not None),
        "raw_root_steps_count": len(root.proof_steps),
        "root_alg": root,
        "sub_tags_by_root_sidx": sub_tags_by_root_sidx,
        "runtime_sec": round(dt, 4),
    }


# ---------------------------------------------------------------------------
# 2. Genuine Backward-Cone Pruner (Linear Lemmas + Annihilator Pairs + FLE)
# ---------------------------------------------------------------------------

def prune_certificate(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    steps: Sequence[dict[str, Any]],
    assumed_consts: Sequence[tuple[int, int]] | None = None,
) -> dict[str, Any]:
    """Backward-cone prune an algebraic UNSAT trace (or depth-1 FLE subproof) over
    BOTH linear lemmas AND quadratic annihilator pairs `(u, v)`.

    Preserves 100% 1:1 validity under `rust_layer2/src/verifier.rs` and
    `verify_module1_and_fle_steps`, remapping all linear lemma IDs and pruning
    unused `root_const_refs` on kept `FailedLiteralElim` steps.
    """
    is_sub = assumed_consts is not None
    lin_lemmas: list[LinEq] = []
    lin_prod: list[int | None] = []
    lin_deps: list[tuple[tuple[int, ...], tuple[tuple[int, int], ...]]] = []

    if is_sub:
        for v, val in assumed_consts:
            lin_lemmas.append(LinEq(mask=(1 << v), rhs=(val & 1)))
            lin_prod.append(None)
            lin_deps.append(((), ()))

    ann_prod: dict[tuple[int, int], int] = {}
    ann_deps: dict[tuple[int, int], tuple[tuple[int, ...], tuple[tuple[int, int], ...]]] = {}
    step_out_lin: dict[int, int] = {}
    subproof_pruned: dict[int, tuple[dict[str, Any], list[tuple[tuple[int, int, int], int]]]] = {}

    contra_lid: int | None = None
    contra_sidx: int | None = None

    def canon(u: int, v: int) -> tuple[int, int]:
        return (u, v) if u <= v else (v, u)

    for sidx, step in enumerate(steps):
        k = step["kind"]
        if k == "ClauseF2Axiom":
            a, b, c = clauses[step["c_idx"]]
            eq = LinEq(mask=(1 << a) ^ (1 << b) ^ (1 << c), rhs=1)
            lid = len(lin_lemmas)
            lin_lemmas.append(eq)
            lin_prod.append(sidx)
            lin_deps.append(((), ()))
            step_out_lin[sidx] = lid
            if eq.is_contradiction() and contra_lid is None:
                contra_lid = lid
                contra_sidx = sidx
        elif k == "F2Xor":
            lhs, rhs = step["lhs"], step["rhs"]
            eq = LinEq(
                mask=lin_lemmas[lhs].mask ^ lin_lemmas[rhs].mask,
                rhs=lin_lemmas[lhs].rhs ^ lin_lemmas[rhs].rhs,
            )
            lid = len(lin_lemmas)
            lin_lemmas.append(eq)
            lin_prod.append(sidx)
            lin_deps.append(((lhs, rhs), ()))
            step_out_lin[sidx] = lid
            if eq.is_contradiction() and contra_lid is None:
                contra_lid = lid
                contra_sidx = sidx
        elif k == "ClauseAnnihilator":
            p = canon(step["u"], step["v"])
            if p not in ann_prod:
                ann_prod[p] = sidx
                ann_deps[p] = ((), ())
        elif k == "DupLiteralZero":
            lid = len(lin_lemmas)
            lin_lemmas.append(LinEq(mask=(1 << step["v"]), rhs=0))
            lin_prod.append(sidx)
            lin_deps.append(((), ()))
            step_out_lin[sidx] = lid
        elif k == "TripleLiteralContradiction":
            lid = len(lin_lemmas)
            lin_lemmas.append(LinEq(mask=0, rhs=1))
            lin_prod.append(sidx)
            lin_deps.append(((), ()))
            step_out_lin[sidx] = lid
            if contra_lid is None:
                contra_lid = lid
                contra_sidx = sidx
        elif k == "EquivAnnihilatorZero":
            lid = len(lin_lemmas)
            lin_lemmas.append(LinEq(mask=(1 << step["u"]), rhs=0))
            lin_prod.append(sidx)
            lin_deps.append(((step["eq_id"],), (canon(step["u"], step["v"]),)))
            step_out_lin[sidx] = lid
        elif k == "ConstOneAnnihilator":
            lid = len(lin_lemmas)
            lin_lemmas.append(LinEq(mask=(1 << step["v"]), rhs=0))
            lin_prod.append(sidx)
            lin_deps.append(((step["const_id"],), (canon(step["u"], step["v"]),)))
            step_out_lin[sidx] = lid
        elif k == "ConstZeroAnnihilator":
            assert not is_sub, "ConstZeroAnnihilator forbidden in subproof"
            p = canon(step["u"], step["v"])
            if p not in ann_prod:
                ann_prod[p] = sidx
                ann_deps[p] = ((step["const_id"],), ())
        elif k == "SubstAnnihilator":
            p = canon(step["v"], step["w"])
            if p not in ann_prod:
                ann_prod[p] = sidx
                ann_deps[p] = ((step["eq_id"],), (canon(step["u"], step["w"]),))
        elif k == "ClauseMulAllZero":
            a, b, c = clauses[step["c_idx"]]
            w = step["w"]
            lid = len(lin_lemmas)
            lin_lemmas.append(LinEq(mask=(1 << w), rhs=0))
            lin_prod.append(sidx)
            lin_deps.append(((), (canon(w, a), canon(w, b), canon(w, c))))
            step_out_lin[sidx] = lid
        elif k == "Deg3TransitivityAnnihilator":
            cl = clauses[step["c_idx"]]
            w, c_lit, z = step["w"], step["c_lit"], step["z"]
            p = canon(w, z)
            if p not in ann_prod:
                req = tuple(canon(w, lit) for lit in cl if lit != c_lit) + (canon(c_lit, z),)
                ann_prod[p] = sidx
                ann_deps[p] = ((), req)
        elif k == "NegEquivClauseZero":
            lid = len(lin_lemmas)
            lin_lemmas.append(LinEq(mask=(1 << step["c_lit"]), rhs=0))
            lin_prod.append(sidx)
            lin_deps.append(((step["eq_id"],), ()))
            step_out_lin[sidx] = lid
        elif k == "UnitOneForcesZero":
            lid = len(lin_lemmas)
            lin_lemmas.append(LinEq(mask=(1 << step["target"]), rhs=0))
            lin_prod.append(sidx)
            lin_deps.append(((step["const_id"],), ()))
            step_out_lin[sidx] = lid
        elif k == "UnitTwoZerosForceOne":
            lid = len(lin_lemmas)
            lin_lemmas.append(LinEq(mask=(1 << step["target"]), rhs=1))
            lin_prod.append(sidx)
            lin_deps.append(((step["z1_id"], step["z2_id"]), ()))
            step_out_lin[sidx] = lid
        elif k == "UnitAllZeroContradiction":
            lid = len(lin_lemmas)
            lin_lemmas.append(LinEq(mask=0, rhs=1))
            lin_prod.append(sidx)
            lin_deps.append(((step["z1_id"], step["z2_id"], step["z3_id"]), ()))
            step_out_lin[sidx] = lid
            if contra_lid is None:
                contra_lid = lid
                contra_sidx = sidx
        elif k == "UnitTwoOnesContradiction":
            lid = len(lin_lemmas)
            lin_lemmas.append(LinEq(mask=0, rhs=1))
            lin_prod.append(sidx)
            lin_deps.append(((step["o1_id"], step["o2_id"]), ()))
            step_out_lin[sidx] = lid
            if contra_lid is None:
                contra_lid = lid
                contra_sidx = sidx
        elif k == "LocalClusterF2Axiom":
            mask = 0
            for ev in step["eq_vars"]:
                mask ^= 1 << ev
            eq = LinEq(mask=mask, rhs=step["rhs"] & 1)
            lid = len(lin_lemmas)
            lin_lemmas.append(eq)
            lin_prod.append(sidx)
            lin_deps.append((tuple(cr[2] for cr in step["const_refs"]), ()))
            step_out_lin[sidx] = lid
            if eq.is_contradiction() and contra_lid is None:
                contra_lid = lid
                contra_sidx = sidx
        elif k == "FailedLiteralElim":
            assert not is_sub, "Nested FailedLiteralElim forbidden"
            v = step["v"]
            fval = step["forced_val"]
            rc_refs = step["root_const_refs"]
            sub_steps = step["sub_steps"]
            sub_assumed = [(v, 1 - fval)] + [(rv, rval) for rv, rval, _ in rc_refs]
            sub_res = prune_certificate(n_vars, clauses, sub_steps, assumed_consts=sub_assumed)
            kept_rc = [(rc_refs[ai - 1], ai) for ai in sorted(sub_res["used_assumed_indices"]) if ai >= 1]
            subproof_pruned[sidx] = (sub_res, kept_rc)
            lid = len(lin_lemmas)
            lin_lemmas.append(LinEq(mask=(1 << v), rhs=fval & 1))
            lin_prod.append(sidx)
            lin_deps.append((tuple(rc[2] for rc, _ in kept_rc), ()))
            step_out_lin[sidx] = lid
        else:
            raise ValueError(f"Unsupported step kind {k} at {sidx}")

    assert contra_lid is not None and contra_sidx is not None, "Trace did not derive contradiction"

    needed_steps: set[int] = set()
    needed_lin: set[int] = {contra_lid}
    needed_ann: set[tuple[int, int]] = set()
    used_assumed: set[int] = set()
    q_lin = [contra_lid]
    q_ann: list[tuple[int, int]] = []

    while q_lin or q_ann:
        while q_lin:
            lid = q_lin.pop()
            sidx = lin_prod[lid]
            if sidx is None:
                used_assumed.add(lid)
                continue
            if sidx in needed_steps:
                continue
            needed_steps.add(sidx)
            ld, ad = lin_deps[lid]
            for d_lid in ld:
                if d_lid not in needed_lin:
                    needed_lin.add(d_lid)
                    q_lin.append(d_lid)
            for d_ann in ad:
                if d_ann not in needed_ann:
                    needed_ann.add(d_ann)
                    q_ann.append(d_ann)
        while q_ann:
            p = q_ann.pop()
            sidx = ann_prod[p]
            if sidx in needed_steps:
                continue
            needed_steps.add(sidx)
            ld, ad = ann_deps[p]
            for d_lid in ld:
                if d_lid not in needed_lin:
                    needed_lin.add(d_lid)
                    q_lin.append(d_lid)
            for d_ann in ad:
                if d_ann not in needed_ann:
                    needed_ann.add(d_ann)
                    q_ann.append(d_ann)

    kept_sorted = sorted(needed_steps)

    # Remap linear lemma IDs
    old_to_new: dict[int, int] = {}
    next_lid = 0
    kept_assumed_consts: list[tuple[int, int]] = []
    if is_sub:
        assert assumed_consts is not None
        for ai, (av, aval) in enumerate(assumed_consts):
            if ai == 0 or ai in used_assumed:
                old_to_new[ai] = next_lid
                next_lid += 1
                kept_assumed_consts.append((av, aval))

    pruned_steps: list[dict[str, Any]] = []
    for sidx in kept_sorted:
        st = dict(steps[sidx])
        k = st["kind"]
        if k == "F2Xor":
            st["lhs"] = old_to_new[st["lhs"]]
            st["rhs"] = old_to_new[st["rhs"]]
        elif k in ("EquivAnnihilatorZero", "NegEquivClauseZero", "SubstAnnihilator"):
            st["eq_id"] = old_to_new[st["eq_id"]]
        elif k in ("ConstOneAnnihilator", "ConstZeroAnnihilator", "UnitOneForcesZero"):
            st["const_id"] = old_to_new[st["const_id"]]
        elif k == "UnitTwoZerosForceOne":
            st["z1_id"] = old_to_new[st["z1_id"]]
            st["z2_id"] = old_to_new[st["z2_id"]]
        elif k == "UnitAllZeroContradiction":
            st["z1_id"] = old_to_new[st["z1_id"]]
            st["z2_id"] = old_to_new[st["z2_id"]]
            st["z3_id"] = old_to_new[st["z3_id"]]
        elif k == "UnitTwoOnesContradiction":
            st["o1_id"] = old_to_new[st["o1_id"]]
            st["o2_id"] = old_to_new[st["o2_id"]]
        elif k == "LocalClusterF2Axiom":
            st["const_refs"] = [(rv, rval, old_to_new[rlid]) for rv, rval, rlid in st["const_refs"]]
        elif k == "FailedLiteralElim":
            sub_res, kept_rc = subproof_pruned[sidx]
            st["root_const_refs"] = [(rv, rval, old_to_new[rlid]) for (rv, rval, rlid), _ in kept_rc]
            st["sub_steps"] = sub_res["pruned_steps"]

        if sidx in step_out_lin:
            old_to_new[step_out_lin[sidx]] = next_lid
            next_lid += 1
        pruned_steps.append(st)

    # Verify pruned trace immediately via verify_module1_and_fle_steps (exact verifier.rs check)
    v_check = verify_module1_and_fle_steps(
        n_vars,
        clauses,
        pruned_steps,
        assumed_consts=kept_assumed_consts if is_sub else None,
    )
    assert v_check["derived_contradiction"], "Pruned certificate failed verification!"

    return {
        "pruned_steps": pruned_steps,
        "kept_orig_indices": kept_sorted,
        "used_assumed_indices": used_assumed,
        "kept_assumed_consts": kept_assumed_consts,
        "contra_orig_sidx": contra_sidx,
        "subproof_pruned": subproof_pruned,
        "verified_step_counts": v_check["step_counts"],
    }


def analyze_pruned_cone_mechanics(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    pruned_steps: Sequence[dict[str, Any]],
    raw_steps: Sequence[dict[str, Any]],
    kept_orig_indices: Sequence[int],
    raw_tags: Sequence[tuple[Any, ...]],
    assumed_consts: Sequence[tuple[int, int]] | None = None,
) -> dict[str, Any]:
    """Verify semantically on the pruned trace itself (and cross-check with raw_tags)
    whether `fixed_zero_f2xor`, `weight2_sig_by_rhs`, `fixed_w_deg3`, and
    `subst_on_fixed_vars` appear in the minimal pruned cone.
    """
    # Semantic replay of pruned trace tracking known constants up to each step
    lin_lemmas: list[LinEq] = []
    known_fixed: dict[int, int] = {}
    if assumed_consts is not None:
        for v, val in assumed_consts:
            lin_lemmas.append(LinEq(mask=(1 << v), rhs=(val & 1)))
            known_fixed[v] = val & 1

    sem_counts: Counter[str] = Counter()
    deg3_w_fixed_vals: Counter[str] = Counter()
    subst_fixed_breakdown: Counter[str] = Counter()
    leaf_info: dict[str, Any] = {}

    for idx, step in enumerate(pruned_steps):
        k = step["kind"]
        if k == "ClauseF2Axiom":
            a, b, c = clauses[step["c_idx"]]
            eq = LinEq(mask=(1 << a) ^ (1 << b) ^ (1 << c), rhs=1)
            lin_lemmas.append(eq)
            if eq.is_contradiction():
                leaf_info = {"kind": k, "c_idx": step["c_idx"], "clause": list(clauses[step["c_idx"]])}
        elif k == "F2Xor":
            eq_l = lin_lemmas[step["lhs"]]
            eq_r = lin_lemmas[step["rhs"]]
            wl, wr = eq_l.mask.bit_count(), eq_r.mask.bit_count()
            if wl == 1 and wr == 1:
                if eq_l.rhs == 0 and eq_r.rhs == 0:
                    sem_counts["fixed_zero_f2xor"] += 1
                elif eq_l.rhs == 1 and eq_r.rhs == 1:
                    sem_counts["fixed_one_f2xor"] += 1
                else:
                    sem_counts["fixed_mixed_f2xor"] += 1
            elif wl == 2 and wr == 2 and (eq_l.mask & eq_r.mask).bit_count() == 1 and eq_l.mask != eq_r.mask:
                sem_counts["weight2_sig_by_rhs"] += 1
            eq = LinEq(mask=eq_l.mask ^ eq_r.mask, rhs=eq_l.rhs ^ eq_r.rhs)
            lin_lemmas.append(eq)
            if eq.mask.bit_count() == 1:
                v = eq.mask.bit_length() - 1
                known_fixed.setdefault(v, eq.rhs)
            if eq.is_contradiction():
                v_l = eq_l.mask.bit_length() - 1 if eq_l.mask.bit_count() == 1 else None
                leaf_info = {
                    "kind": k,
                    "lhs_weight": wl,
                    "rhs_weight": wr,
                    "lhs_rhs": eq_l.rhs,
                    "rhs_rhs": eq_r.rhs,
                    "contradiction_var": v_l,
                }
        elif k == "DupLiteralZero":
            v = step["v"]
            lin_lemmas.append(LinEq(mask=(1 << v), rhs=0))
            known_fixed.setdefault(v, 0)
        elif k == "TripleLiteralContradiction":
            lin_lemmas.append(LinEq(mask=0, rhs=1))
            leaf_info = {"kind": k, "c_idx": step["c_idx"]}
        elif k == "EquivAnnihilatorZero":
            u = step["u"]
            lin_lemmas.append(LinEq(mask=(1 << u), rhs=0))
            known_fixed.setdefault(u, 0)
        elif k == "ConstOneAnnihilator":
            v = step["v"]
            lin_lemmas.append(LinEq(mask=(1 << v), rhs=0))
            known_fixed.setdefault(v, 0)
        elif k == "SubstAnnihilator":
            u, v, w = step["u"], step["v"], step["w"]
            uf = known_fixed.get(u)
            vf = known_fixed.get(v)
            wf = known_fixed.get(w)
            if uf is not None and vf is not None:
                sem_counts["subst_both_fixed"] += 1
            elif uf is not None or vf is not None:
                sem_counts["subst_one_fixed"] += 1
            else:
                sem_counts["subst_both_free"] += 1
            subst_fixed_breakdown[f"u={uf},v={vf},w={wf}"] += 1
        elif k == "ClauseMulAllZero":
            w = step["w"]
            lin_lemmas.append(LinEq(mask=(1 << w), rhs=0))
            known_fixed.setdefault(w, 0)
        elif k == "Deg3TransitivityAnnihilator":
            w = step["w"]
            wf = known_fixed.get(w)
            if wf is not None:
                sem_counts["fixed_w_deg3"] += 1
                deg3_w_fixed_vals[f"w={wf}"] += 1
            else:
                sem_counts["free_w_deg3"] += 1
                deg3_w_fixed_vals["w=free"] += 1
        elif k == "NegEquivClauseZero":
            c_lit = step["c_lit"]
            lin_lemmas.append(LinEq(mask=(1 << c_lit), rhs=0))
            known_fixed.setdefault(c_lit, 0)
        elif k == "UnitOneForcesZero":
            t = step["target"]
            lin_lemmas.append(LinEq(mask=(1 << t), rhs=0))
            known_fixed.setdefault(t, 0)
        elif k == "UnitTwoZerosForceOne":
            t = step["target"]
            lin_lemmas.append(LinEq(mask=(1 << t), rhs=1))
            known_fixed.setdefault(t, 1)
        elif k == "UnitAllZeroContradiction":
            lin_lemmas.append(LinEq(mask=0, rhs=1))
            leaf_info = {"kind": k, "c_idx": step["c_idx"], "clause": list(clauses[step["c_idx"]])}
        elif k == "UnitTwoOnesContradiction":
            lin_lemmas.append(LinEq(mask=0, rhs=1))
            leaf_info = {"kind": k, "c_idx": step["c_idx"], "clause": list(clauses[step["c_idx"]])}
        elif k == "FailedLiteralElim":
            v = step["v"]
            fval = step["forced_val"] & 1
            lin_lemmas.append(LinEq(mask=(1 << v), rhs=fval))
            known_fixed.setdefault(v, fval)

    # Cross-check with emission tags from close_tagged
    tag_counts = Counter(raw_tags[i][0] for i in kept_orig_indices)
    tag_deg3_w_fixed = Counter(
        f"w={raw_tags[i][2]}" for i in kept_orig_indices if raw_tags[i][0] == "deg3"
    )

    return {
        "emission_tag_counts": dict(tag_counts),
        "emission_deg3_w_fixed": dict(tag_deg3_w_fixed),
        "semantic_replay_counts": dict(sem_counts),
        "semantic_deg3_w_fixed": dict(deg3_w_fixed_vals),
        "semantic_subst_fixed_breakdown": dict(subst_fixed_breakdown),
        "fixed_zero_f2xor_in_pruned_cone": (
            tag_counts.get("fixed_zero_f2xor", 0) > 0 or sem_counts.get("fixed_zero_f2xor", 0) > 0
        ),
        "weight2_sig_by_rhs_in_pruned_cone": (
            tag_counts.get("weight2_sig_by_rhs", 0) > 0 or sem_counts.get("weight2_sig_by_rhs", 0) > 0
        ),
        "fixed_w_deg3_in_pruned_cone": (
            sum(v for k, v in tag_deg3_w_fixed.items() if k != "w=None") > 0
            or sem_counts.get("fixed_w_deg3", 0) > 0
        ),
        "contradiction_leaf": leaf_info,
        "contradiction_emission_tag": list(raw_tags[kept_orig_indices[-1]]) if kept_orig_indices else None,
    }


def section1_subproof_dissection() -> tuple[dict[str, Any], dict[str, dict[str, Any]]]:
    """Dissect & backward-cone prune F4-600 (s8727), F4-600 (s9736), and F1-600 (s0565)."""
    specs = [
        ("F4_600_s8727", "F4_3sat_high_girth_t600_s20328727.opb"),
        ("F4_600_s9736", "F4_3sat_high_girth_t600_s20329736.opb"),
        ("F1_600_s0565", "F1_random_crit_n600_s20310565.opb"),
    ]
    out: dict[str, Any] = {}
    pruned_artifacts: dict[str, dict[str, Any]] = {}

    for key, fname in specs:
        n, clauses = parse_opb(os.path.join(OPB_DIR, fname))
        inc = RustIncidence(n, clauses)
        run_res = run_fle_with_config(
            n,
            clauses,
            inc,
            fixed_zero_f2xor=True,
            weight2_sig_by_rhs=True,
            fixed_w_deg3=True,
            probe_budget=None,
            max_rounds=32,
            record_proof=True,
        )
        assert run_res["unsat"], f"{key} failed to refute"
        root_alg: AlgebraicStateReplica = run_res["root_alg"]
        raw_root_steps = root_alg.proof_steps
        raw_root_tags: list[tuple[Any, ...]] = root_alg.step_tags  # type: ignore[attr-defined]
        sub_tags_map: dict[int, list[tuple[Any, ...]]] = run_res["sub_tags_by_root_sidx"]

        # Verify raw certificate first
        raw_ver = verify_module1_and_fle_steps(n, clauses, raw_root_steps, assumed_consts=None)
        assert raw_ver["derived_contradiction"]

        # Backward-cone prune
        pruned_res = prune_certificate(n, clauses, raw_root_steps, assumed_consts=None)
        pruned_root_steps = pruned_res["pruned_steps"]
        kept_root_idx = pruned_res["kept_orig_indices"]

        # Analyze root pruned cone
        root_mech = analyze_pruned_cone_mechanics(
            n,
            clauses,
            pruned_root_steps,
            raw_root_steps,
            kept_root_idx,
            raw_root_tags,
            assumed_consts=None,
        )

        # Analyze each kept FLE subproof
        raw_sub_total = 0
        pruned_sub_total = 0
        fle_details: list[dict[str, Any]] = []
        for sidx in kept_root_idx:
            st = raw_root_steps[sidx]
            if st["kind"] != "FailedLiteralElim":
                continue
            raw_sub_steps = st["sub_steps"]
            raw_sub_total += len(raw_sub_steps)
            sub_res, kept_rc = pruned_res["subproof_pruned"][sidx]
            p_sub_steps = sub_res["pruned_steps"]
            pruned_sub_total += len(p_sub_steps)
            sub_mech = analyze_pruned_cone_mechanics(
                n,
                clauses,
                p_sub_steps,
                raw_sub_steps,
                sub_res["kept_orig_indices"],
                sub_tags_map[sidx],
                assumed_consts=sub_res["kept_assumed_consts"],
            )
            fle_details.append({
                "v": st["v"],
                "tested_val": 1 - st["forced_val"],
                "forced_val": st["forced_val"],
                "raw_root_const_refs_count": len(st["root_const_refs"]),
                "pruned_root_const_refs_count": len(kept_rc),
                "pruned_root_const_refs": [(rc[0], rc[1]) for rc, _ in kept_rc],
                "raw_sub_steps_count": len(raw_sub_steps),
                "pruned_sub_steps_count": len(p_sub_steps),
                "compression_ratio": round(len(raw_sub_steps) / max(1, len(p_sub_steps)), 2),
                "raw_sub_step_counts": dict(Counter(s["kind"] for s in raw_sub_steps)),
                "pruned_sub_step_counts": sub_res["verified_step_counts"],
                "mechanics": sub_mech,
            })

        total_raw_all = len(raw_root_steps) + raw_sub_total
        total_pruned_all = len(pruned_root_steps) + pruned_sub_total

        out[key] = {
            "file": fname,
            "n_vars": n,
            "m_clauses": len(clauses),
            "raw_root_steps_count": len(raw_root_steps),
            "pruned_root_steps_count": len(pruned_root_steps),
            "raw_sub_steps_total": raw_sub_total,
            "pruned_sub_steps_total": pruned_sub_total,
            "raw_combined_steps": total_raw_all,
            "pruned_combined_steps": total_pruned_all,
            "overall_compression_ratio": round(total_raw_all / max(1, total_pruned_all), 2),
            "raw_root_step_counts": raw_ver["step_counts"],
            "pruned_root_step_counts": pruned_res["verified_step_counts"],
            "verified_raw": True,
            "verified_pruned": True,
            "root_mechanics": root_mech,
            "fle_subproofs": fle_details,
            "any_cone_has_fixed_zero_f2xor": (
                root_mech["fixed_zero_f2xor_in_pruned_cone"]
                or any(d["mechanics"]["fixed_zero_f2xor_in_pruned_cone"] for d in fle_details)
            ),
            "any_cone_has_weight2_sig_by_rhs": (
                root_mech["weight2_sig_by_rhs_in_pruned_cone"]
                or any(d["mechanics"]["weight2_sig_by_rhs_in_pruned_cone"] for d in fle_details)
            ),
            "any_cone_has_fixed_w_deg3": (
                root_mech["fixed_w_deg3_in_pruned_cone"]
                or any(d["mechanics"]["fixed_w_deg3_in_pruned_cone"] for d in fle_details)
            ),
            "runtime_sec": run_res["runtime_sec"],
        }
        pruned_artifacts[key] = {
            "n_vars": n,
            "clauses": clauses,
            "pruned_root_steps": pruned_root_steps,
            "fle_details": fle_details,
        }

    return out, pruned_artifacts


# ---------------------------------------------------------------------------
# 3. 5-Way Causal Ablation + Z3 Ground Truth
# ---------------------------------------------------------------------------

def check_z3_sat_unsat(n: int, clauses: Sequence[tuple[int, int, int]], timeout_ms: int = 15000) -> dict[str, Any]:
    t0 = time.perf_counter()
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    xs = [z3.Bool(f"x{i}") for i in range(n)]
    for a, b, c in clauses:
        xa, xb, xc = xs[a], xs[b], xs[c]
        s.add(
            z3.Or(
                z3.And(xa, z3.Not(xb), z3.Not(xc)),
                z3.And(z3.Not(xa), xb, z3.Not(xc)),
                z3.And(z3.Not(xa), z3.Not(xb), xc),
            )
        )
    res = s.check()
    return {"status": str(res).upper(), "runtime_sec": round(time.perf_counter() - t0, 4)}


def section2_causal_ablation() -> dict[str, Any]:
    """Run 5-way causal ablation on F4-600 (s8727), F4-600 (s9736), and F1-600 (s0565)."""
    specs = [
        ("F4_600_s8727", "F4_3sat_high_girth_t600_s20328727.opb"),
        ("F4_600_s9736", "F4_3sat_high_girth_t600_s20329736.opb"),
        ("F1_600_s0565", "F1_random_crit_n600_s20310565.opb"),
    ]
    out: dict[str, Any] = {}

    for key, fname in specs:
        n, clauses = parse_opb(os.path.join(OPB_DIR, fname))
        inc = RustIncidence(n, clauses)
        full_budget = 16 * (len(clauses) + 1) * (n + 1)
        one_x = max(512, full_budget // (n + 1))

        z3_res = check_z3_sat_unsat(n, clauses)

        def eval_cfg(fz: bool, w2: bool, fwd: bool, bmode: str, mr: int) -> dict[str, Any]:
            bval = full_budget if bmode == "full" else one_x
            r = run_fle_with_config(
                n,
                clauses,
                inc,
                fixed_zero_f2xor=fz,
                weight2_sig_by_rhs=w2,
                fixed_w_deg3=fwd,
                probe_budget=bval,
                max_rounds=mr,
                record_proof=False,
            )
            return {
                "fixed_zero_f2xor": fz,
                "weight2_sig_by_rhs": w2,
                "fixed_w_deg3": fwd,
                "probe_budget_mode": bmode,
                "probe_budget_val": bval,
                "max_rounds": mr,
                "unsat": r["unsat"],
                "num_elims": r["num_elims"],
                "probes_run": r["probes_run"],
                "runtime_sec": r["runtime_sec"],
            }

        # 1. Baseline (algebra.rs) + single toggles
        baseline_plus = {
            "baseline_algebra_rs": eval_cfg(False, False, False, "1x", 16),
            "plus_fixed_zero_f2xor": eval_cfg(True, False, False, "1x", 16),
            "plus_weight2_sig_by_rhs": eval_cfg(False, True, False, "1x", 16),
            "plus_fixed_w_deg3": eval_cfg(False, False, True, "1x", 16),
            "plus_full_budget": eval_cfg(False, False, False, "full", 16),
            "plus_max_rounds_32": eval_cfg(False, False, False, "1x", 32),
        }

        # 2. Full (verifier.rs) - single toggles
        full_minus = {
            "full_verifier_rs": eval_cfg(True, True, True, "full", 32),
            "minus_fixed_zero_f2xor": eval_cfg(False, True, True, "full", 32),
            "minus_weight2_sig_by_rhs": eval_cfg(True, False, True, "full", 32),
            "minus_fixed_w_deg3": eval_cfg(True, True, False, "full", 32),
            "minus_full_budget_to_1x": eval_cfg(True, True, True, "1x", 32),
            "minus_max_rounds_to_16": eval_cfg(True, True, True, "full", 16),
        }

        # 3. Full 16 combinations at budget=full (plus check that ALL 16 at budget=1x fail, or sample + fast check)
        full_budget_lattice: list[dict[str, Any]] = []
        for fz, w2, fwd, mr in itertools.product([False, True], [False, True], [False, True], [16, 32]):
            full_budget_lattice.append(eval_cfg(fz, w2, fwd, "full", mr))

        # Check all 16 combinations at budget=1x too (each is very fast < 0.05s)
        one_x_budget_lattice: list[dict[str, Any]] = []
        for fz, w2, fwd, mr in itertools.product([False, True], [False, True], [False, True], [16, 32]):
            one_x_budget_lattice.append(eval_cfg(fz, w2, fwd, "1x", mr))

        # 4. Budget multiplier sweep (1x, 2x, 4x, 8x, 16x, 32x, 64x, 128x, full)
        budget_sweep: dict[str, list[dict[str, Any]]] = {"verifier_rs_rules": [], "algebra_rs_rules": []}
        for mode_label, (fz, w2, fwd, mr) in [
            ("verifier_rs_rules", (True, True, True, 32)),
            ("algebra_rs_rules", (False, False, False, 16)),
        ]:
            for mult in (1, 2, 4, 8, 16, 32, 64, 128, "full"):
                bval = full_budget if mult == "full" else one_x * int(mult)
                r = run_fle_with_config(
                    n,
                    clauses,
                    inc,
                    fixed_zero_f2xor=fz,
                    weight2_sig_by_rhs=w2,
                    fixed_w_deg3=fwd,
                    probe_budget=bval,
                    max_rounds=mr,
                    record_proof=False,
                )
                budget_sweep[mode_label].append({
                    "multiplier": str(mult),
                    "probe_budget": bval,
                    "unsat": r["unsat"],
                    "num_elims": r["num_elims"],
                    "probes_run": r["probes_run"],
                    "runtime_sec": r["runtime_sec"],
                })

        # Compute minimal sufficient subsets for:
        # (A) UNSAT at all, and (B) <= 2 FLE eliminations AND <= 2 probes
        all_32 = one_x_budget_lattice + full_budget_lattice
        unsat_subsets = [
            {
                "features": [
                    name
                    for flag, name in [
                        (c["fixed_zero_f2xor"], "fixed_zero_f2xor"),
                        (c["weight2_sig_by_rhs"], "weight2_sig_by_rhs"),
                        (c["fixed_w_deg3"], "fixed_w_deg3"),
                        (c["probe_budget_mode"] == "full", "full_budget"),
                        (c["max_rounds"] == 32, "max_rounds_32"),
                    ]
                    if flag
                ],
                "num_elims": c["num_elims"],
                "probes_run": c["probes_run"],
            }
            for c in all_32
            if c["unsat"]
        ]
        # Minimal-by-inclusion for UNSAT and for fast (<=2 elims, <=2 probes)
        def minimal_subsets(items: list[dict[str, Any]]) -> list[dict[str, Any]]:
            sets = [set(it["features"]) for it in items]
            out_m = []
            for it, s in zip(items, sets):
                if not any(s2 < s for s2 in sets):
                    out_m.append(it)
            return out_m

        fast_subsets = [it for it in unsat_subsets if it["num_elims"] <= 2 and it["probes_run"] <= 2]

        out[key] = {
            "file": fname,
            "z3_ground_truth": z3_res,
            "budget_1x": one_x,
            "budget_full": full_budget,
            "baseline_plus_single": baseline_plus,
            "full_minus_single": full_minus,
            "budget_multiplier_sweep": budget_sweep,
            "all_32_unsat_count": len(unsat_subsets),
            "minimal_sufficient_for_unsat": minimal_subsets(unsat_subsets),
            "minimal_sufficient_for_fast_2elim_2probe": minimal_subsets(fast_subsets),
            "full_budget_16_combos": full_budget_lattice,
        }

    return out


# ---------------------------------------------------------------------------
# 4. Structural Diagnosis of `F4-600` (Exact SplitMix64 Schaefer Replay)
# ---------------------------------------------------------------------------

MASK64 = (1 << 64) - 1


class _RustRng:
    def __init__(self, seed: int) -> None:
        self.state = seed & MASK64

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return z ^ (z >> 31)

    def gen_range(self, upper: int) -> int:
        return self.next_u64() % upper

    def shuffle(self, arr: list[Any]) -> None:
        for i in range(len(arr) - 1, 0, -1):
            j = self.gen_range(i + 1)
            arr[i], arr[j] = arr[j], arr[i]


def reconstruct_f4_schaefer_structure(
    target_n: int,
    seed: int,
    opb_clauses: Sequence[tuple[int, int, int]],
) -> dict[str, Any]:
    """Exact 1:1 replay of `rust_layer2/src/generators.rs::gen_f4_3sat_high_girth`."""
    rng = _RustRng(seed)
    n_base = max(6, round(target_n / 19.04))
    m_3sat = round(n_base * 4.26)
    n_vars = n_base + 2
    const_0, const_1 = n_base, n_base + 1
    clauses: list[list[int]] = [[const_0, const_0, const_1]]
    clause_meta: list[tuple[str, int]] = [("const_gadget", -1)]
    roles: dict[int, tuple[str, int]] = {
        const_0: ("const_0", -1),
        const_1: ("const_1", -1),
    }
    for i in range(n_base):
        roles[i] = ("base_var", i)

    neg_cache: list[int | None] = [None] * n_vars

    def alloc(role: str, meta: int) -> int:
        nonlocal n_vars
        vid = n_vars
        n_vars += 1
        neg_cache.append(None)
        roles[vid] = (role, meta)
        return vid

    def neg(v: int) -> int:
        if neg_cache[v] is not None:
            return neg_cache[v]  # type: ignore[return-value]
        nv = alloc("neg_var", v)
        neg_cache[v] = nv
        clauses.append([v, nv, const_0])
        clause_meta.append(("negation_gate", v))
        return nv

    pair_used: set[tuple[int, int]] = set()
    clauses_3sat: list[list[tuple[int, bool]]] = []
    attempts = 0
    while len(clauses_3sat) < m_3sat and attempts < m_3sat * 80:
        attempts += 1
        v1 = rng.gen_range(n_base)
        v2 = rng.gen_range(n_base)
        v3 = rng.gen_range(n_base)
        if v1 == v2 or v1 == v3 or v2 == v3:
            continue
        s = sorted((v1, v2, v3))
        pairs = ((s[0], s[1]), (s[0], s[2]), (s[1], s[2]))
        if attempts < m_3sat * 25 and any(p in pair_used for p in pairs):
            continue
        for p in pairs:
            pair_used.add(p)
        s1 = (rng.next_u64() & 1) == 1
        s2 = (rng.next_u64() & 1) == 1
        s3 = (rng.next_u64() & 1) == 1
        clauses_3sat.append([(v1, s1), (v2, s2), (v3, s3)])

    for ci, (l1, l2, l3) in enumerate(clauses_3sat):
        _v1 = neg(l1[0]) if l1[1] else l1[0]
        nv1 = l1[0] if l1[1] else neg(l1[0])
        v2 = neg(l2[0]) if l2[1] else l2[0]
        nv3 = l3[0] if l3[1] else neg(l3[0])
        a = alloc("aux_a", ci)
        b = alloc("aux_b", ci)
        c = alloc("aux_c", ci)
        d = alloc("aux_d", ci)
        clauses.append([nv1, a, b])
        clause_meta.append(("3or_seg1", ci))
        clauses.append([b, v2, c])
        clause_meta.append(("3or_seg2", ci))
        clauses.append([c, d, nv3])
        clause_meta.append(("3or_seg3", ci))

    perm = list(range(n_vars))
    rng.shuffle(perm)
    for cl in clauses:
        cl[0] = perm[cl[0]]
        cl[1] = perm[cl[1]]
        cl[2] = perm[cl[2]]
        rng.shuffle(cl)

    # Match OPB clauses by sorted literal signature
    sig_to_meta: dict[tuple[int, int, int], tuple[str, int]] = {}
    for cl, meta in zip(clauses, clause_meta):
        sig = tuple(sorted(cl))
        assert sig not in sig_to_meta, "Duplicate sorted clause signature"
        sig_to_meta[sig] = meta  # type: ignore[index]

    opb_sig_check = [tuple(sorted(c)) for c in opb_clauses]
    assert set(opb_sig_check) == set(sig_to_meta.keys()), "OPB clause set mismatch!"

    opb_var_role = {perm[ov]: r for ov, r in roles.items()}
    opb_clause_meta = [sig_to_meta[tuple(sorted(c))] for c in opb_clauses]  # type: ignore[index]

    return {
        "n_base": n_base,
        "m_3sat": len(clauses_3sat),
        "const_0_var": perm[const_0],
        "const_1_var": perm[const_1],
        "opb_var_role": opb_var_role,
        "opb_clause_meta": opb_clause_meta,
        "clauses_3sat": clauses_3sat,
    }


def section3_structural_diagnosis(pruned_artifacts: dict[str, dict[str, Any]]) -> dict[str, Any]:
    """Map pruned cones of F4-600 (s8727, s9736) back to Schaefer construction."""
    specs = [
        ("F4_600_s8727", 20328727),
        ("F4_600_s9736", 20329736),
    ]
    out: dict[str, Any] = {}

    for key, seed in specs:
        art = pruned_artifacts[key]
        n = art["n_vars"]
        clauses = art["clauses"]
        pruned_root = art["pruned_root_steps"]
        schaefer = reconstruct_f4_schaefer_structure(600, seed, clauses)
        vrole = schaefer["opb_var_role"]
        cmeta = schaefer["opb_clause_meta"]
        inc = RustIncidence(n, clauses)

        # Full instance degree & girth profile
        non_degen = [cl for cl in clauses if len(set(cl)) == 3]
        deg_dist = Counter(inc.degrees)

        def profile_trace(trace_steps: Sequence[dict[str, Any]], assumed: Sequence[tuple[int, int]] | None = None) -> dict[str, Any]:
            used_clauses: set[int] = set()
            used_vars: set[int] = set()
            if assumed:
                for av, _ in assumed:
                    used_vars.add(av)
            known_fixed: dict[int, int] = dict(assumed) if assumed else {}
            lin_lemmas: list[LinEq] = [LinEq(mask=1 << v, rhs=val & 1) for v, val in (assumed or [])]

            deg3_clause_types: Counter[str] = Counter()
            deg3_fixed_w_clause_types: Counter[str] = Counter()
            deg3_fixed_w_roles: Counter[str] = Counter()
            deg3_crossing_neg_gate_on_fixed_w0 = 0
            deg3_on_2clause_via_fixed_zero = 0

            for st in trace_steps:
                k = st["kind"]
                if "c_idx" in st:
                    used_clauses.add(st["c_idx"])
                    for lv in clauses[st["c_idx"]]:
                        used_vars.add(lv)
                for vf in ("u", "v", "w", "c_lit", "z", "target"):
                    if vf in st:
                        used_vars.add(st[vf])

                if k == "ClauseF2Axiom":
                    a, b, c = clauses[st["c_idx"]]
                    lin_lemmas.append(LinEq(mask=(1 << a) ^ (1 << b) ^ (1 << c), rhs=1))
                elif k == "F2Xor":
                    el, er = lin_lemmas[st["lhs"]], lin_lemmas[st["rhs"]]
                    eq = LinEq(mask=el.mask ^ er.mask, rhs=el.rhs ^ er.rhs)
                    lin_lemmas.append(eq)
                    if eq.mask.bit_count() == 1:
                        known_fixed.setdefault(eq.mask.bit_length() - 1, eq.rhs)
                elif k in ("DupLiteralZero", "EquivAnnihilatorZero", "ConstOneAnnihilator", "ClauseMulAllZero", "NegEquivClauseZero", "UnitOneForcesZero"):
                    v_out = st.get("v") if k == "DupLiteralZero" else (
                        st.get("u") if k == "EquivAnnihilatorZero" else (
                            st.get("v") if k == "ConstOneAnnihilator" else (
                                st.get("w") if k == "ClauseMulAllZero" else (
                                    st.get("c_lit") if k == "NegEquivClauseZero" else st.get("target")
                                )
                            )
                        )
                    )
                    assert v_out is not None
                    lin_lemmas.append(LinEq(mask=1 << v_out, rhs=0))
                    known_fixed.setdefault(v_out, 0)
                elif k == "UnitTwoZerosForceOne":
                    lin_lemmas.append(LinEq(mask=1 << st["target"], rhs=1))
                    known_fixed.setdefault(st["target"], 1)
                elif k in ("TripleLiteralContradiction", "UnitAllZeroContradiction", "UnitTwoOnesContradiction"):
                    lin_lemmas.append(LinEq(mask=0, rhs=1))
                elif k == "FailedLiteralElim":
                    lin_lemmas.append(LinEq(mask=1 << st["v"], rhs=st["forced_val"] & 1))
                    known_fixed.setdefault(st["v"], st["forced_val"] & 1)
                elif k == "Deg3TransitivityAnnihilator":
                    ci = st["c_idx"]
                    w = st["w"]
                    c_lit = st["c_lit"]
                    ctype = cmeta[ci][0]
                    deg3_clause_types[ctype] += 1
                    cl_vars = clauses[ci]
                    other_vars = [x for x in cl_vars if x != c_lit]
                    has_known_zero_in_others = any(known_fixed.get(x) == 0 for x in other_vars)
                    if has_known_zero_in_others:
                        deg3_on_2clause_via_fixed_zero += 1
                    wf = known_fixed.get(w)
                    if wf is not None:
                        deg3_fixed_w_clause_types[ctype] += 1
                        deg3_fixed_w_roles[vrole[w][0]] += 1
                    if ctype == "negation_gate" and wf == 0:
                        deg3_crossing_neg_gate_on_fixed_w0 += 1

            cone_clauses = [clauses[ci] for ci in sorted(used_clauses)]
            cone_non_degen = [cl for cl in cone_clauses if len(set(cl)) == 3]
            touched_3sat_indices = {
                cmeta[ci][1] for ci in used_clauses if cmeta[ci][0].startswith("3or_seg")
            }
            return {
                "cone_vars_count": len(used_vars),
                "cone_clauses_count": len(used_clauses),
                "cone_var_roles": dict(Counter(vrole[v][0] for v in used_vars)),
                "cone_clause_types": dict(Counter(cmeta[ci][0] for ci in used_clauses)),
                "touched_3sat_clauses_count": len(touched_3sat_indices),
                "total_3sat_clauses": schaefer["m_3sat"],
                "cone_g_hyp": compute_hypergraph_girth(n, cone_clauses) if cone_clauses else 999,
                "cone_g_hyp_non_degen": compute_hypergraph_girth(n, cone_non_degen) if cone_non_degen else 999,
                "deg3_clause_types": dict(deg3_clause_types),
                "deg3_fixed_w_clause_types": dict(deg3_fixed_w_clause_types),
                "deg3_fixed_w_roles": dict(deg3_fixed_w_roles),
                "deg3_on_2clause_with_fixed_zero": deg3_on_2clause_via_fixed_zero,
                "deg3_crossing_neg_gate_with_fixed_w0": deg3_crossing_neg_gate_on_fixed_w0,
            }

        root_prof = profile_trace(pruned_root, assumed=None)
        sub_profs = []
        for fd in art["fle_details"]:
            # Locate corresponding pruned subproof in pruned_root
            st = next(s for s in pruned_root if s["kind"] == "FailedLiteralElim" and s["v"] == fd["v"])
            assumed = [(st["v"], 1 - st["forced_val"])] + [(rv, rval) for rv, rval, _ in st["root_const_refs"]]
            sp = profile_trace(st["sub_steps"], assumed=assumed)
            sp["probed_var"] = fd["v"]
            sp["probed_var_role"] = list(vrole[fd["v"]])
            sp["probed_var_degree"] = inc.degrees[fd["v"]]
            sub_profs.append(sp)

        # Degree profile by Schaefer role
        role_degrees: dict[str, list[int]] = defaultdict(list)
        for v in range(n):
            role_degrees[vrole[v][0]].append(inc.degrees[v])
        role_deg_summary = {
            r: {"count": len(ds), "min_deg": min(ds), "max_deg": max(ds), "mean_deg": round(sum(ds) / len(ds), 2)}
            for r, ds in role_degrees.items()
        }

        out[key] = {
            "n_vars": n,
            "m_clauses": len(clauses),
            "n_base_3sat_vars": schaefer["n_base"],
            "m_base_3sat_clauses": schaefer["m_3sat"],
            "const_0_var": schaefer["const_0_var"],
            "const_1_var": schaefer["const_1_var"],
            "full_g_hyp": compute_hypergraph_girth(n, clauses),
            "full_g_hyp_non_degen": compute_hypergraph_girth(n, non_degen),
            "full_degree_histogram": {str(k): v for k, v in sorted(deg_dist.items())},
            "role_degree_summary": role_deg_summary,
            "pruned_root_profile": root_prof,
            "pruned_fle_subproof_profiles": sub_profs,
        }

    return out


# ---------------------------------------------------------------------------
# 5. Cross-Family Sweep (`F1`, `F2`, `F4`, `F6` trap, synthetic `g_hyp in {5, 6}`)
# ---------------------------------------------------------------------------

def sweep_single_instance(
    label: str,
    family: str,
    n: int,
    clauses: Sequence[tuple[int, int, int]],
    *,
    ground_truth: str,
    wall_time_cap_sec: float = 5.0,
) -> dict[str, Any]:
    inc = RustIncidence(n, clauses)
    res = run_fle_with_config(
        n,
        clauses,
        inc,
        fixed_zero_f2xor=True,
        weight2_sig_by_rhs=True,
        fixed_w_deg3=True,
        probe_budget=None,
        max_rounds=32,
        record_proof=True,
        wall_time_cap_sec=wall_time_cap_sec,
    )

    pruned_root_count = None
    pruned_combined_count = None
    verified_pruned = None
    pruned_root_step_counts = None

    if res["unsat"]:
        raw_steps = res["root_alg"].proof_steps
        raw_ver = verify_module1_and_fle_steps(n, clauses, raw_steps, assumed_consts=None)
        assert raw_ver["derived_contradiction"], f"{label}: raw cert failed verification!"
        pr = prune_certificate(n, clauses, raw_steps, assumed_consts=None)
        pruned_root_count = len(pr["pruned_steps"])
        sub_sum = sum(
            len(st["sub_steps"]) for st in pr["pruned_steps"] if st["kind"] == "FailedLiteralElim"
        )
        pruned_combined_count = pruned_root_count + sub_sum
        verified_pruned = True
        pruned_root_step_counts = pr["verified_step_counts"]

    if res["unsat"]:
        status = "REFUTED_ROOT" if res["num_elims"] == 0 else "REFUTED_FLE"
    elif res["timed_out"]:
        status = "TIMED_OUT_PROBE_SCAN"
    else:
        status = "UNRESOLVED_FULL_SCAN"

    return {
        "label": label,
        "family": family,
        "n_vars": n,
        "m_clauses": len(clauses),
        "ground_truth": ground_truth,
        "status": status,
        "unsat": res["unsat"],
        "num_elims": res["num_elims"],
        "probes_run": res["probes_run"],
        "timed_out": res["timed_out"],
        "raw_root_steps": res["raw_root_steps_count"],
        "pruned_root_steps": pruned_root_count,
        "pruned_combined_steps": pruned_combined_count,
        "verified_pruned": verified_pruned,
        "pruned_root_step_counts": pruned_root_step_counts,
        "runtime_sec": res["runtime_sec"],
    }


def section4_cross_family_sweep() -> dict[str, Any]:
    rows: list[dict[str, Any]] = []

    # 1. All 18 F1 instances
    for path in sorted(glob.glob(os.path.join(OPB_DIR, "F1_random_crit_*.opb"))):
        fname = os.path.basename(path)
        n, cl = parse_opb(path)
        gt = check_z3_sat_unsat(n, cl)["status"]
        rows.append(sweep_single_instance(fname, "F1_random_crit", n, cl, ground_truth=gt, wall_time_cap_sec=4.0))

    # 2. All 15 F2 instances (known SAT)
    for path in sorted(glob.glob(os.path.join(OPB_DIR, "F2_planted_hard_*.opb"))):
        fname = os.path.basename(path)
        n, cl = parse_opb(path)
        rows.append(sweep_single_instance(fname, "F2_planted_hard", n, cl, ground_truth="SAT", wall_time_cap_sec=4.0))

    # 3. All 15 F4 instances
    for path in sorted(glob.glob(os.path.join(OPB_DIR, "F4_3sat_high_girth_*.opb"))):
        fname = os.path.basename(path)
        n, cl = parse_opb(path)
        gt = check_z3_sat_unsat(n, cl)["status"]
        rows.append(sweep_single_instance(fname, "F4_3sat_high_girth", n, cl, ground_truth=gt, wall_time_cap_sec=4.0))

    # 4. F6 UNSAT traps across scales (t150, t300, t600)
    f6_traps = [
        "F6_hybrid_f2_z_unsat_trap_t150_s20262134.opb",
        "F6_hybrid_f2_z_unsat_trap_t300_s20270206.opb",
        "F6_hybrid_f2_z_unsat_trap_t600_s20274242.opb",
    ]
    for fname in f6_traps:
        n, cl = parse_opb(os.path.join(OPB_DIR, fname))
        rows.append(sweep_single_instance(fname, "F6_hybrid_f2_z_unsat", n, cl, ground_truth="UNSAT", wall_time_cap_sec=5.0))

    # 5. Synthetic g_hyp in {5, 6} critical & UNSAT instances
    synth_specs = [
        ("g5_crit_n160_m100", 160, 100, 5, False, 5001),
        ("g5_dense_n200_m130", 200, 130, 5, False, 5002),
        ("g5_unsat_n90_m59", 90, 59, 5, True, 5501),
        ("g6_crit_n220_m138", 220, 138, 6, False, 6001),
        ("g6_dense_n260_m165", 260, 165, 6, False, 6002),
    ]
    for label, n_val, m_val, mg, req_unsat, base_seed in synth_specs:
        gen_cl = None
        for s_off in range(150):
            gen = generate_high_girth_instance(
                n_val, m_val, mg, base_seed + s_off, require_unsat=req_unsat, require_clean_lf=True, max_attempts=80
            )
            if gen is not None:
                gen_cl = gen[0]
                break
        assert gen_cl is not None, f"Failed to generate {label}"
        gt = "UNSAT" if req_unsat else check_z3_sat_unsat(n_val, gen_cl)["status"]
        g_actual = compute_hypergraph_girth(n_val, gen_cl)
        r = sweep_single_instance(label, f"synthetic_g{g_actual}", n_val, gen_cl, ground_truth=gt, wall_time_cap_sec=5.0)
        r["g_hyp"] = g_actual
        rows.append(r)

    # Also sample one exact g_hyp=6 UNSAT instance using pc3_girth_and_support_lab.sample_exact_girth_unsat
    g6_unsat_inst = None
    for s_off in range(300):
        res_g6 = sample_exact_girth_unsat(110, 74, 6, 6600 + s_off, max_deg=8)
        if res_g6 is not None:
            g6_unsat_inst = res_g6[0]
            break
    if g6_unsat_inst is not None:
        r_g6u = sweep_single_instance(
            "g6_unsat_n110_m74",
            "synthetic_g6",
            g6_unsat_inst.n_vars,
            list(g6_unsat_inst.clauses),
            ground_truth="UNSAT",
            wall_time_cap_sec=5.0,
        )
        r_g6u["g_hyp"] = 6
        rows.append(r_g6u)

    # Family summary
    by_family: dict[str, dict[str, Any]] = {}
    for r in rows:
        fam = r["family"]
        ent = by_family.setdefault(
            fam,
            {
                "total": 0,
                "gt_unsat": 0,
                "gt_sat": 0,
                "refuted_root": 0,
                "refuted_fle": 0,
                "unresolved_full_scan": 0,
                "timed_out_probe_scan": 0,
            },
        )
        ent["total"] += 1
        if r["ground_truth"] == "UNSAT":
            ent["gt_unsat"] += 1
        elif r["ground_truth"] == "SAT":
            ent["gt_sat"] += 1
        if r["status"] == "REFUTED_ROOT":
            ent["refuted_root"] += 1
        elif r["status"] == "REFUTED_FLE":
            ent["refuted_fle"] += 1
        elif r["status"] == "UNRESOLVED_FULL_SCAN":
            ent["unresolved_full_scan"] += 1
        elif r["status"] == "TIMED_OUT_PROBE_SCAN":
            ent["timed_out_probe_scan"] += 1

    return {"summary_by_family": by_family, "instances": rows}


def main() -> None:
    t_start = time.perf_counter()
    print("=" * 96)
    print("SUB-MILESTONE 2A: F4-600 Refutation Anatomy, Causal Ablation, Schaefer Diagnosis & Sweep")
    print("=" * 96)

    print("\n[1/4] Section 1: Exact Subproof Dissection & Backward-Cone Pruning...")
    s1, pruned_artifacts = section1_subproof_dissection()
    for k, v in s1.items():
        print(
            f"  {k:16s} | raw={v['raw_combined_steps']:7d} -> pruned={v['pruned_combined_steps']:5d} "
            f"({v['overall_compression_ratio']}x) | root={v['pruned_root_steps_count']} "
            f"| fle={[ (d['v'], d['pruned_sub_steps_count']) for d in v['fle_subproofs'] ]} "
            f"| fz={v['any_cone_has_fixed_zero_f2xor']} w2={v['any_cone_has_weight2_sig_by_rhs']} "
            f"fwd={v['any_cone_has_fixed_w_deg3']} | verified={v['verified_pruned']} ({v['runtime_sec']}s)"
        )

    print("\n[2/4] Section 2: 5-Way Causal Ablation (F4-600 s8727, s9736, F1-600 s0565)...")
    s2 = section2_causal_ablation()
    for k, v in s2.items():
        print(
            f"  {k:16s} | z3={v['z3_ground_truth']['status']} "
            f"| all32_unsat={v['all_32_unsat_count']}/32 "
            f"| min_unsat={[m['features'] for m in v['minimal_sufficient_for_unsat']]} "
            f"| min_fast={[m['features'] for m in v['minimal_sufficient_for_fast_2elim_2probe']]}"
        )

    print("\n[3/4] Section 3: Schaefer Structural Diagnosis of F4-600...")
    s3 = section3_structural_diagnosis(pruned_artifacts)
    for k, v in s3.items():
        rp = v["pruned_root_profile"]
        print(
            f"  {k:16s} | cone_vars={rp['cone_vars_count']}/{v['n_vars']} "
            f"cone_clauses={rp['cone_clauses_count']}/{v['m_clauses']} "
            f"3sat_touched={rp['touched_3sat_clauses_count']}/{v['m_base_3sat_clauses']} "
            f"| deg3_neg_gate_w0={rp['deg3_crossing_neg_gate_with_fixed_w0']}"
        )

    print("\n[4/4] Section 4: Cross-Family Sweep (F1, F2, F4, F6, g_hyp in {5, 6})...")
    s4 = section4_cross_family_sweep()
    for fam, sm in s4["summary_by_family"].items():
        print(
            f"  {fam:22s} | total={sm['total']:2d} gt_U={sm['gt_unsat']:2d} gt_S={sm['gt_sat']:2d} "
            f"| ref_root={sm['refuted_root']:2d} ref_fle={sm['refuted_fle']:2d} "
            f"unres={sm['unresolved_full_scan']:2d} timeout={sm['timed_out_probe_scan']:2d}"
        )

    total_dt = round(time.perf_counter() - t_start, 3)
    payload = {
        "metadata": {
            "script": "reports/open_problem_figures/f4_fle_anatomy.py",
            "total_runtime_sec": total_dt,
            "verifier_fidelity": "1:1 with rust_layer2/src/verifier.rs::verify_unsat_certificate & verify_subproof_with_assumptions",
        },
        "section1_subproof_dissection": s1,
        "section2_causal_ablation": s2,
        "section3_structural_diagnosis": s3,
        "section4_cross_family_sweep": s4,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"\nWrote {OUT_JSON} in {total_dt}s")


if __name__ == "__main__":
    main()
