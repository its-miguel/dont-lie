#!/opt/homebrew/bin/python3.11
"""Milestone B.1 Lab: Controlled Girth Sweep (g in {4, 5, 6}), Schaefer F4 Sweep,
Exact Minimal Clause Support Dissection, and Sparse Quotient PC_3(F_2) on F4-600.

Pure Python stdlib (zero external dependencies beyond src/monotone_1in3 and existing
open_problem_figures helpers).
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from itertools import combinations
import json
import os
import random
import resource
import sys
import time
from typing import Any, Sequence

sys.path.insert(0, "src")
sys.path.insert(0, "reports/open_problem_figures")

from monotone_1in3.bitwidth import BitLedger
from monotone_1in3.generators import _build_schaefer_3sat_reduction, exact_dpll_solve
from monotone_1in3.instance import Monotone1in3Instance
from monotone_1in3.tracks.track_c_f2_groebner import _BooleanIdealClosure
from pc_degree_lab import QuotientPCEngine, compute_hypergraph_girth, solve_f2_rref
from pc_diagnose_and_scale import inspect_linear_relations
from pc_exterior_algebra_test import lambda2_rank
from pc_inspect_deg2_cancel import load_dimacs_1in3


OUT_JSON = "reports/open_problem_figures/pc3_girth_and_support_results.json"


# ---------------------------------------------------------------------------
# Shared Helpers: 2-Core, OPB Loader, Exact Primal-BFS Girth Sampler
# ---------------------------------------------------------------------------

def compute_hypergraph_2core(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
) -> dict[str, Any]:
    """Peel variables of degree < 2 (and incident clauses) to find the 2-core."""
    m = len(clauses)
    deg = [0] * n_vars
    var_to_clauses: list[list[int]] = [[] for _ in range(n_vars)]
    for ci, (a, b, c) in enumerate(clauses):
        for v in {a, b, c}:
            deg[v] += 1
            var_to_clauses[v].append(ci)

    alive_c = [True] * m
    q: deque[int] = deque(v for v in range(n_vars) if deg[v] == 1)

    while q:
        v = q.popleft()
        if deg[v] != 1:
            continue
        for ci in var_to_clauses[v]:
            if not alive_c[ci]:
                continue
            alive_c[ci] = False
            for u in set(clauses[ci]):
                deg[u] -= 1
                if deg[u] == 1:
                    q.append(u)

    core_clauses = [clauses[ci] for ci in range(m) if alive_c[ci]]
    core_vars = sorted({v for cl in core_clauses for v in cl})
    v_cnt = len(core_vars)
    e_cnt = len(core_clauses)
    return {
        "V_2core": v_cnt,
        "E_2core": e_cnt,
        "alpha_2core": round(e_cnt / v_cnt, 4) if v_cnt > 0 else 0.0,
        "core_clauses": core_clauses,
        "core_vars": core_vars,
    }


def parse_opb_clauses(path: str) -> tuple[int, list[tuple[int, int, int]]]:
    """Read-only OPB parser for Monotone 1-in-3 SAT (+1 xa +1 xb +1 xc = 1 ;)."""
    import re

    n_vars = 0
    m_clauses = 0
    clauses: list[tuple[int, int, int]] = []
    with open(path, "r") as f:
        for line in f:
            s = line.strip()
            if not s:
                continue
            if s.startswith("*"):
                mv = re.search(r"#variable=\s*(\d+)", s)
                mc = re.search(r"#constraint=\s*(\d+)", s)
                if mv:
                    n_vars = int(mv.group(1))
                if mc:
                    m_clauses = int(mc.group(1))
                continue
            terms = re.findall(r"([+-]?\d+)\s+x(\d+)", s)
            lits: list[int] = []
            for coeff_s, v_s in terms:
                coeff = int(coeff_s)
                v = int(v_s) - 1
                assert coeff >= 1
                lits.extend([v] * coeff)
            assert len(lits) == 3
            clauses.append((lits[0], lits[1], lits[2]))
    if m_clauses:
        assert len(clauses) == m_clauses
    return n_vars, clauses


def _primal_ball_contains(
    adj: list[list[int]],
    src: int,
    targets: tuple[int, ...],
    max_radius: int,
) -> bool:
    """Return True if any target in `targets` has dist_{G_excl}(src, target) <= max_radius."""
    if max_radius <= 0:
        return src in targets
    tset = set(targets)
    if src in tset:
        return True
    visited = {src}
    q: deque[tuple[int, int]] = deque([(src, 0)])
    while q:
        u, d = q.popleft()
        if d >= max_radius:
            continue
        nd = d + 1
        for w in adj[u]:
            if w in tset:
                return True
            if w not in visited:
                visited.add(w)
                q.append((w, nd))
    return False


def sample_exact_girth_unsat(
    n: int,
    m: int,
    target_g: int,
    seed: int,
    max_deg: int = 8,
) -> tuple[Monotone1in3Instance, dict[str, Any]] | None:
    """Sample a clean F2-consistent UNSAT instance with exact hypergraph girth == target_g.

    Enforces dist_{G_excl}(u, v) >= target_g - 1 for all pairs in each candidate clause,
    vertex degree <= max_deg, L(F) consistency, root_consts == 0, root_equiv_pairs == 0,
    exact_dpll_solve == UNSAT, and compute_hypergraph_girth(n, clauses) == target_g.
    """
    assert target_g >= 3
    rng = random.Random(seed)
    clauses: list[tuple[int, int, int]] = []
    pair_used: set[tuple[int, int]] = set()
    adj: list[list[int]] = [[] for _ in range(n)]
    deg = [0] * n
    max_radius = target_g - 2

    trials = 0
    max_trials = m * 300
    while len(clauses) < m and trials < max_trials:
        trials += 1
        a, b, c = sorted(rng.sample(range(n), 3))
        if deg[a] >= max_deg or deg[b] >= max_deg or deg[c] >= max_deg:
            continue
        if (a, b) in pair_used or (a, c) in pair_used or (b, c) in pair_used:
            continue
        if max_radius >= 1:
            if _primal_ball_contains(adj, a, (b, c), max_radius):
                continue
            if _primal_ball_contains(adj, b, (c,), max_radius):
                continue

        clauses.append((a, b, c))
        pair_used.add((a, b))
        pair_used.add((a, c))
        pair_used.add((b, c))
        adj[a].extend((b, c))
        adj[b].extend((a, c))
        adj[c].extend((a, b))
        deg[a] += 1
        deg[b] += 1
        deg[c] += 1

    if len(clauses) < m:
        return None

    li = inspect_linear_relations(n, clauses)
    if not li["consistent"] or li["root_consts"] > 0 or li["root_equiv_pairs"] > 0:
        return None

    inst = Monotone1in3Instance(n_vars=n, clauses=tuple(clauses))
    is_sat, _ = exact_dpll_solve(inst)
    if is_sat:
        return None

    g = compute_hypergraph_girth(n, clauses)
    if g != target_g:
        return None

    return inst, {
        "n": n,
        "m": m,
        "target_g": target_g,
        "g_hyp": g,
        "seed": seed,
        "k": li["nullity"],
        "f2_rank": li["rank"],
        "max_deg_actual": max(deg),
    }


def evaluate_pc_suite(
    n: int,
    clauses: Sequence[tuple[int, int, int]],
    restriction: dict[int, int] | None = None,
) -> dict[str, Any]:
    """Run Mod1, Lambda^2, PC_2, and PC_3 on (n, clauses, restriction)."""
    inst = Monotone1in3Instance(n_vars=n, clauses=tuple(clauses))
    if restriction is None:
        mod1 = _BooleanIdealClosure(inst, BitLedger())
        mod1_ref = not mod1.run_closure()
    else:
        mod1_ref = None

    li_ok, rank, fvs, _ = solve_f2_rref(n, clauses, restriction)
    if not li_ok:
        return {
            "f2_consistent": False,
            "k": 0,
            "L2_null": len(clauses),
            "Mod1_ref": True,
            "PC2_ref": True,
            "nL2": 0,
            "PC3_ref": True,
            "nL3": 0,
            "basis_size": 1,
            "total_mons": 1,
            "pc3_runtime_s": 0.0,
        }
    k = len(fvs)
    l2 = lambda2_rank(n, clauses, restriction)
    t0 = time.perf_counter()
    r2 = QuotientPCEngine(k, 2).run_pc_from_clauses(n, clauses, restriction)
    t2 = time.perf_counter() - t0

    t1 = time.perf_counter()
    r3 = QuotientPCEngine(k, 3).run_pc_from_clauses(n, clauses, restriction)
    t3 = time.perf_counter() - t1

    return {
        "f2_consistent": True,
        "k": k,
        "L2_null": l2["l2_nullity"],
        "zero_omegas": l2["zero_omegas"],
        "Mod1_ref": mod1_ref,
        "PC2_ref": r2["refuted"],
        "nL2": r2["new_lin_dim"],
        "pc2_basis": r2["basis_size"],
        "pc2_total_mons": r2["total_mons"],
        "pc2_runtime_s": round(t2, 4),
        "PC3_ref": r3["refuted"],
        "nL3": r3["new_lin_dim"],
        "basis_size": r3["basis_size"],
        "total_mons": r3["total_mons"],
        "pc3_runtime_s": round(t3, 4),
    }


# ---------------------------------------------------------------------------
# Step 1: Controlled g_hyp in {4, 5, 6} Girth Sweep
# ---------------------------------------------------------------------------

def run_step1_girth_sweep() -> dict[str, Any]:
    print("=" * 94)
    print("STEP 1: CONTROLLED g_hyp in {4, 5, 6} GIRTH SWEEP (MATCHED DENSITY & 2-CORE)")
    print("=" * 94)

    # (regime_label, n, m, girths, target_count, max_seeds)
    specs = [
        ("Regime_I", 90, 62, [4], 4, 250),
        ("Regime_I", 90, 62, [5], 3, 900),
        ("Regime_I", 105, 72, [4], 4, 250),
        ("Regime_I", 105, 72, [5], 3, 900),
        ("Regime_II", 120, 96, [4, 5, 6], 4, 150),
        ("Regime_II", 135, 104, [4, 5, 6], 3, 60),
        ("Regime_II", 150, 118, [4, 5, 6], 4, 150),
        # Additional matched-density / alpha sweep at n=120 for g=5 vs g=6 vs g=4
        ("Alpha_Sweep_120", 120, 84, [4, 5], 3, 250),
        ("Alpha_Sweep_120", 120, 90, [4, 5, 6], 3, 150),
        ("Alpha_Sweep_120", 120, 102, [5, 6], 3, 100),
    ]

    records: list[dict[str, Any]] = []
    summaries: list[dict[str, Any]] = []

    for regime, n, m, girths, target_cnt, max_seeds in specs:
        for g in girths:
            found: list[dict[str, Any]] = []
            seeds_tried = 0
            pack_ok = 0
            f2_clean = 0
            for s in range(1, max_seeds + 1):
                seeds_tried += 1
                seed = 100000 * g + 1000 * n + 10 * m + s
                res = sample_exact_girth_unsat(n, m, g, seed, max_deg=8)
                if res is None:
                    continue
                inst, meta = res
                core = compute_hypergraph_2core(n, inst.clauses)
                ev = evaluate_pc_suite(n, inst.clauses)
                rec = {
                    "regime": regime,
                    "n": n,
                    "m": m,
                    "alpha": round(m / n, 4),
                    "target_g": g,
                    "g_hyp": meta["g_hyp"],
                    "seed": seed,
                    "k": ev["k"],
                    "m_over_k": round(m / ev["k"], 4) if ev["k"] > 0 else None,
                    "L2_null": ev["L2_null"],
                    "V_2core": core["V_2core"],
                    "E_2core": core["E_2core"],
                    "alpha_2core": core["alpha_2core"],
                    "Mod1_ref": ev["Mod1_ref"],
                    "PC2_ref": ev["PC2_ref"],
                    "nL2": ev["nL2"],
                    "PC3_ref": ev["PC3_ref"],
                    "nL3": ev["nL3"],
                    "basis_size": ev["basis_size"],
                    "total_mons": ev["total_mons"],
                    "runtime_s": ev["pc3_runtime_s"],
                }
                found.append(rec)
                records.append(rec)
                print(
                    f"[{regime:15s}] n={n:3d} m={m:3d} g={g} k={ev['k']:2d} seed={seed} | "
                    f"2core=({core['V_2core']:3d},{core['E_2core']:3d},a2={core['alpha_2core']:.3f}) | "
                    f"L2_null={ev['L2_null']} Mod1={str(ev['Mod1_ref']):5s} "
                    f"PC2={str(ev['PC2_ref']):5s}(nL2={ev['nL2']:2d}) "
                    f"PC3={str(ev['PC3_ref']):5s}(nL3={ev['nL3']:2d}, {ev['basis_size']}/{ev['total_mons']}, {ev['pc3_runtime_s']:.3f}s)"
                )
                if len(found) >= target_cnt:
                    break

            summaries.append({
                "regime": regime,
                "n": n,
                "m": m,
                "alpha": round(m / n, 4),
                "target_g": g,
                "unsat_found": len(found),
                "seeds_tried": seeds_tried,
                "pc3_refuted_count": sum(1 for r in found if r["PC3_ref"]),
                "pc2_refuted_count": sum(1 for r in found if r["PC2_ref"]),
                "mod1_refuted_count": sum(1 for r in found if r["Mod1_ref"]),
                "avg_nL3": round(sum(r["nL3"] for r in found) / len(found), 2) if found else None,
                "avg_alpha_2core": round(sum(r["alpha_2core"] for r in found) / len(found), 4) if found else None,
            })
            if not found:
                print(f"[{regime:15s}] n={n:3d} m={m:3d} g={g}: 0 UNSAT found in {seeds_tried} seeds")

    return {"records": records, "summaries": summaries}


# ---------------------------------------------------------------------------
# Step 2: Schaefer-Reduced F4-Type Sweep (n in [60, 180])
# ---------------------------------------------------------------------------

class RustSplitMix64:
    """Exact bit-for-bit port of Rng from rust_layer2/src/generators.rs:14-45."""

    def __init__(self, seed: int) -> None:
        self.state = seed & 0xFFFFFFFFFFFFFFFF

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
        return (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF

    def gen_range(self, upper: int) -> int:
        return self.next_u64() % upper

    def shuffle(self, arr: list) -> None:
        for i in range(len(arr) - 1, 0, -1):
            j = self.gen_range(i + 1)
            arr[i], arr[j] = arr[j], arr[i]


def build_rust_style_f4(
    n_base: int,
    m_3sat: int,
    seed: int,
    use_rust_rng: bool = True,
) -> dict[str, Any]:
    """Port of GadgetBuilder + gen_f4_3sat_high_girth (rust_layer2/src/generators.rs:48-147, 346-391)."""
    rng = RustSplitMix64(seed)

    # Sample 3-SAT clauses with pair rejection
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
        s_tri = sorted((v1, v2, v3))
        pairs = ((s_tri[0], s_tri[1]), (s_tri[0], s_tri[2]), (s_tri[1], s_tri[2]))
        if attempts < m_3sat * 25 and any(p in pair_used for p in pairs):
            continue
        pair_used.update(pairs)
        s1 = (rng.next_u64() & 1) == 1
        s2 = (rng.next_u64() & 1) == 1
        s3 = (rng.next_u64() & 1) == 1
        clauses_3sat.append([(v1, s1), (v2, s2), (v3, s3)])

    return _compile_rust_gadget_builder(n_base, clauses_3sat, rng)


def _compile_rust_gadget_builder(
    n_base: int,
    clauses_3sat: Sequence[Sequence[tuple[int, bool]]],
    rng: RustSplitMix64,
) -> dict[str, Any]:
    n_vars = n_base
    clauses: list[list[int]] = []
    neg_cache: list[int | None] = [None] * n_base

    def alloc_var() -> int:
        nonlocal n_vars
        vid = n_vars
        n_vars += 1
        neg_cache.append(None)
        return vid

    c0 = alloc_var()
    c1 = alloc_var()
    clauses.append([c0, c0, c1])  # anchor index 0

    def neg(v: int) -> int:
        nv = neg_cache[v]
        if nv is not None:
            return nv
        nv = alloc_var()
        neg_cache[v] = nv
        clauses.append([v, nv, c0])
        return nv

    for l1, l2, l3 in clauses_3sat:
        _ = neg(l1[0]) if l1[1] else l1[0]
        nv1 = l1[0] if l1[1] else neg(l1[0])
        v2 = neg(l2[0]) if l2[1] else l2[0]
        nv3 = l3[0] if l3[1] else neg(l3[0])
        a, b, c, d = alloc_var(), alloc_var(), alloc_var(), alloc_var()
        clauses.append([nv1, a, b])
        clauses.append([b, v2, c])
        clauses.append([c, d, nv3])

    # Permute variables and shuffle clauses like GadgetBuilder::finish
    perm = list(range(n_vars))
    rng.shuffle(perm)
    mapped: list[tuple[int, int, int]] = []
    for cl in clauses:
        mcl = [perm[cl[0]], perm[cl[1]], perm[cl[2]]]
        rng.shuffle(mcl)
        mapped.append((mcl[0], mcl[1], mcl[2]))

    # Track mapped c0, c1 before shuffling clauses
    c0_perm = perm[c0]
    c1_perm = perm[c1]

    # Identify anchor clause and negation clauses before shuffling
    tagged = list(enumerate(mapped))
    rng.shuffle(tagged)
    final_clauses = [cl for _, cl in tagged]
    anchor_idx = next(i for i, (orig_i, _) in enumerate(tagged) if orig_i == 0)

    # Pure 3-OR clauses (excluding anchor [c0,c0,c1] and negation [v, nv, c0])
    # In GadgetBuilder, [v, nv, c0] are all clauses containing c0_perm besides anchor_idx
    non_anchor_clauses = [cl for i, cl in enumerate(final_clauses) if i != anchor_idx]
    pure_3or_clauses = [cl for cl in non_anchor_clauses if c0_perm not in cl]

    return {
        "n_vars": n_vars,
        "clauses": final_clauses,
        "non_anchor_clauses": non_anchor_clauses,
        "pure_3or_clauses": pure_3or_clauses,
        "c0": c0_perm,
        "c1": c1_perm,
        "anchor_idx": anchor_idx,
        "m_3sat": len(clauses_3sat),
    }


def is_3sat_unsat(n_base: int, clauses_3sat: Sequence[Sequence[tuple[int, bool]]]) -> bool:
    """Exact 2^n_base check for small n_base <= 12."""
    for mask in range(1 << n_base):
        sat = True
        for cl in clauses_3sat:
            ok = False
            for v, is_neg in cl:
                val = (mask >> v) & 1
                if is_neg:
                    val ^= 1
                if val == 1:
                    ok = True
                    break
            if not ok:
                sat = False
                break
        if sat:
            return False
    return True


def sample_high_girth_unsat_3sat_core(
    n_base: int,
    m_3sat_min: int,
    m_3sat_max: int,
    seed: int,
) -> list[tuple[tuple[int, bool], tuple[int, bool], tuple[int, bool]]] | None:
    """Sample a high-girth (pair-disjoint prefix) UNSAT 3-SAT core on n_base variables."""
    rng = random.Random(seed)
    seen: set[tuple[tuple[int, bool], ...]] = set()
    pair_used: set[tuple[int, int]] = set()
    clauses_3sat: list[tuple[tuple[int, bool], tuple[int, bool], tuple[int, bool]]] = []

    # First pack pair-disjoint 3-SAT clauses
    for _ in range(m_3sat_max * 30):
        if len(clauses_3sat) >= m_3sat_min:
            break
        vs = sorted(rng.sample(range(n_base), 3))
        pairs = ((vs[0], vs[1]), (vs[0], vs[2]), (vs[1], vs[2]))
        if any(p in pair_used for p in pairs):
            continue
        cl = tuple((v, bool(rng.randint(0, 1))) for v in vs)
        key = tuple(sorted(cl))
        if key in seen:
            continue
        seen.add(key)
        pair_used.update(pairs)
        clauses_3sat.append(cl)  # type: ignore[arg-type]

    # Add distinct random 3-SAT clauses up to m_3sat_max until UNSAT
    trials = 0
    while len(clauses_3sat) < m_3sat_max and trials < 2000:
        trials += 1
        vs = sorted(rng.sample(range(n_base), 3))
        cl = tuple((v, bool(rng.randint(0, 1))) for v in vs)
        key = tuple(sorted(cl))
        if key in seen:
            continue
        seen.add(key)
        clauses_3sat.append(cl)  # type: ignore[arg-type]
        if len(clauses_3sat) >= m_3sat_min and is_3sat_unsat(n_base, clauses_3sat):
            return clauses_3sat

    if is_3sat_unsat(n_base, clauses_3sat):
        return clauses_3sat
    return None


def analyze_f4_instance(
    label: str,
    n: int,
    raw_clauses: Sequence[tuple[int, int, int]],
    non_anchor_clauses: Sequence[tuple[int, int, int]],
    c0: int,
    c1: int,
    extra_meta: dict[str, Any],
) -> dict[str, Any]:
    inst_raw = Monotone1in3Instance(n_vars=n, clauses=tuple(raw_clauses))
    is_sat, _ = exact_dpll_solve(inst_raw)

    # Mode (a): Raw F4 with (c0, c0, c1) anchor
    ev_raw = evaluate_pc_suite(n, raw_clauses)
    g_raw = compute_hypergraph_girth(n, raw_clauses)

    # Mode (b): Anchor-substituted F4 (c0=0, c1=1 substituted into non_anchor_clauses;
    # (v, nv, 0) yields only linear relations x_v + x_{nv} = 1 in L(F) and q_C = 0,
    # leaving pure non-degenerate 1-in-3 clauses!)
    ev_sub = evaluate_pc_suite(n, non_anchor_clauses, restriction={c0: 0, c1: 1})
    g_non_anchor = compute_hypergraph_girth(n, non_anchor_clauses)

    # Also evaluate pure anchor-dropped (.cnf-style without restriction)
    ev_cnf = evaluate_pc_suite(n, non_anchor_clauses)

    rec = {
        "label": label,
        **extra_meta,
        "n": n,
        "m_raw": len(raw_clauses),
        "m_non_anchor": len(non_anchor_clauses),
        "sat": is_sat,
        "g_hyp_raw": g_raw,
        "g_hyp_non_anchor": g_non_anchor,
        "raw": {
            "k": ev_raw["k"],
            "L2_null": ev_raw["L2_null"],
            "Mod1_ref": ev_raw["Mod1_ref"],
            "PC2_ref": ev_raw["PC2_ref"],
            "nL2": ev_raw["nL2"],
            "PC3_ref": ev_raw["PC3_ref"],
            "nL3": ev_raw["nL3"],
            "basis_size": ev_raw["basis_size"],
            "total_mons": ev_raw["total_mons"],
            "runtime_s": ev_raw["pc3_runtime_s"],
        },
        "anchor_substituted": {
            "k": ev_sub["k"],
            "L2_null": ev_sub["L2_null"],
            "PC2_ref": ev_sub["PC2_ref"],
            "nL2": ev_sub["nL2"],
            "PC3_ref": ev_sub["PC3_ref"],
            "nL3": ev_sub["nL3"],
            "basis_size": ev_sub["basis_size"],
            "total_mons": ev_sub["total_mons"],
            "runtime_s": ev_sub["pc3_runtime_s"],
        },
        "anchor_dropped_cnf": {
            "k": ev_cnf["k"],
            "L2_null": ev_cnf["L2_null"],
            "PC2_ref": ev_cnf["PC2_ref"],
            "nL2": ev_cnf["nL2"],
            "PC3_ref": ev_cnf["PC3_ref"],
            "nL3": ev_cnf["nL3"],
        },
    }
    print(
        f"[{label:22s}] n={n:3d} m={len(raw_clauses):3d} SAT={str(is_sat):5s} g_na={g_non_anchor} | "
        f"RAW(k={ev_raw['k']:2d} L2={ev_raw['L2_null']:2d} PC2={int(ev_raw['PC2_ref'])}(nL={ev_raw['nL2']}) "
        f"PC3={int(ev_raw['PC3_ref'])}(nL={ev_raw['nL3']:2d})) | "
        f"SUB(k={ev_sub['k']:2d} L2={ev_sub['L2_null']:2d} PC2={int(ev_sub['PC2_ref'])}(nL={ev_sub['nL2']}) "
        f"PC3={int(ev_sub['PC3_ref'])}(nL={ev_sub['nL3']:2d}, {ev_sub['pc3_runtime_s']:.2f}s))"
    )
    return rec


def run_step2_f4_sweep() -> dict[str, Any]:
    print("\n" + "=" * 94)
    print("STEP 2: SCHAEFER-REDUCED F4-TYPE SWEEP (n in [60, 180], k <= 50)")
    print("=" * 94)

    records: list[dict[str, Any]] = []

    # 2A. Exact Rust-port gen_f4_3sat_high_girth across n_base in [4..9]
    for n_base in (4, 5, 6, 7, 8, 9):
        m_3sat = round(4.26 * n_base)
        sat_done = 0
        unsat_done = 0
        for s in range(1, 40):
            if sat_done >= 1 and unsat_done >= 1:
                break
            seed = 20000 + 100 * n_base + s
            f4 = build_rust_style_f4(n_base, m_3sat, seed)
            inst_raw = Monotone1in3Instance(n_vars=f4["n_vars"], clauses=tuple(f4["clauses"]))
            is_sat, _ = exact_dpll_solve(inst_raw)
            if is_sat and sat_done >= 1:
                continue
            if (not is_sat) and unsat_done >= 1:
                continue
            rec = analyze_f4_instance(
                label=f"RustF4_nb{n_base}",
                n=f4["n_vars"],
                raw_clauses=f4["clauses"],
                non_anchor_clauses=f4["non_anchor_clauses"],
                c0=f4["c0"],
                c1=f4["c1"],
                extra_meta={"variant": "rust_port", "n_base": n_base, "m_3sat": f4["m_3sat"], "seed": seed},
            )
            records.append(rec)
            if is_sat:
                sat_done += 1
            else:
                unsat_done += 1

    # 2B. UNSAT-guaranteed Schaefer reduction via _build_schaefer_3sat_reduction (src/monotone_1in3/generators.py)
    for n_base, m_min, m_max in [(4, 12, 15), (5, 13, 22), (6, 20, 28), (7, 24, 34), (8, 28, 38), (9, 32, 42)]:
        for s_off in range(1, 30):
            seed = 50000 + 100 * n_base + s_off
            core = sample_high_girth_unsat_3sat_core(n_base, m_min, m_max, seed)
            if core is None:
                continue
            bc = _build_schaefer_3sat_reduction(
                n_orig=n_base,
                clauses_3sat=core,
                odd_z0_pad=False,
                planted_orig=None,
                rng=random.Random(seed),
                family="F4_schaefer_unsat_core",
                seed=seed,
            )
            inst = bc.instance
            # Identify the 3 constant-gadget clauses (they share the two constant variables z0, z1)
            # Note: in add_const_gadget(odd_pad=False), z0, z1, z0p, z0pp form 3 clauses on 4 vars where
            # z0p, z0pp have degree 2 and appear together in (z1, z0p, z0pp)!
            deg = Counter(v for cl in inst.clauses for v in cl)
            const_clauses_idx = set()
            z0_cand = None
            z1_cand = None
            for ci, (a, b, c) in enumerate(inst.clauses):
                # Find the constant gadget: look for a variable of degree >= 2 whose clauses share 2 vars
                pass
            # Direct check: evaluate raw (with const gadget) AND also build Rust-style GadgetBuilder on same UNSAT core
            ev_raw = evaluate_pc_suite(inst.n_vars, inst.clauses)
            is_sat, _ = exact_dpll_solve(inst)
            assert not is_sat, "UNSAT core produced SAT instance!"
            g_raw = compute_hypergraph_girth(inst.n_vars, inst.clauses)

            # Also compile the exact same UNSAT core through GadgetBuilder for clean anchor-substituted comparison
            f4_core = _compile_rust_gadget_builder(n_base, core, RustSplitMix64(seed))
            rec_gb = analyze_f4_instance(
                label=f"SchaeferUNSAT_nb{n_base}",
                n=f4_core["n_vars"],
                raw_clauses=f4_core["clauses"],
                non_anchor_clauses=f4_core["non_anchor_clauses"],
                c0=f4_core["c0"],
                c1=f4_core["c1"],
                extra_meta={
                    "variant": "unsat_core_rust_gadget",
                    "n_base": n_base,
                    "m_3sat": len(core),
                    "seed": seed,
                    "src_schaefer_n": inst.n_vars,
                    "src_schaefer_m": inst.m_clauses,
                    "src_schaefer_k": ev_raw["k"],
                    "src_schaefer_g": g_raw,
                    "src_schaefer_PC2_ref": ev_raw["PC2_ref"],
                    "src_schaefer_nL2": ev_raw["nL2"],
                    "src_schaefer_PC3_ref": ev_raw["PC3_ref"],
                    "src_schaefer_nL3": ev_raw["nL3"],
                },
            )
            records.append(rec_gb)
            break

    return {"records": records}


# ---------------------------------------------------------------------------
# Step 3: Exact Minimal Clause Support Dissection (g=4, n in [40, 78])
# ---------------------------------------------------------------------------

def solve_f2_rref_with_prov(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    restriction: dict[int, int] | None = None,
) -> tuple[bool, int, list[int], list[int], list[int]]:
    """Full RREF of L(F|_rho) over F_2 with exact clause provenance bitmasks.

    Returns (consistent, rank, free_vars, expr_masks, expr_prov).
    `expr_prov[v]` is an m-bit mask whose XOR of clause parity equations equals x_v = expr_masks[v].
    """
    pivots: dict[int, tuple[int, int]] = {}  # pcol -> (row_mask, prov_mask)
    inconsistent = False

    def add_row(row: int, prov: int) -> None:
        nonlocal inconsistent
        cur = row
        cur_p = prov
        for pc, (prow, pprov) in pivots.items():
            if (cur >> pc) & 1:
                cur ^= prow
                cur_p ^= pprov
        var_part = cur & ((1 << n_vars) - 1)
        if var_part == 0:
            if (cur >> n_vars) & 1:
                inconsistent = True
            return
        lsb = var_part & -var_part
        pcol = lsb.bit_length() - 1
        for pc in list(pivots.keys()):
            old_row, old_p = pivots[pc]
            if (old_row >> pcol) & 1:
                pivots[pc] = (old_row ^ cur, old_p ^ cur_p)
        pivots[pcol] = (cur, cur_p)

    for ci, (a, b, c) in enumerate(clauses):
        add_row((1 << a) ^ (1 << b) ^ (1 << c) ^ (1 << n_vars), 1 << ci)
    if restriction:
        for v, val in restriction.items():
            add_row((1 << v) ^ ((val & 1) << n_vars), 0)

    if inconsistent:
        return False, len(pivots), [], [], []

    free_vars = [v for v in range(n_vars) if v not in pivots]
    k = len(free_vars)
    free_pos = {v: j for j, v in enumerate(free_vars)}

    expr_masks = [0] * n_vars
    expr_prov = [0] * n_vars
    for j, fv in enumerate(free_vars):
        expr_masks[fv] = 1 << j
        expr_prov[fv] = 0
    for pcol, (row, prov) in pivots.items():
        mask = 0
        for fv, j in free_pos.items():
            if (row >> fv) & 1:
                mask |= 1 << j
        if (row >> n_vars) & 1:
            mask |= 1 << k
        expr_masks[pcol] = mask
        expr_prov[pcol] = prov

    return True, len(pivots), free_vars, expr_masks, expr_prov


def run_pc_with_provenance(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    max_deg: int = 3,
) -> dict[str, Any]:
    """Run QuotientPCEngine with full clause provenance through RREF + Macaulay reduction."""
    ok, rank, free_vars, expr_masks, expr_prov = solve_f2_rref_with_prov(n_vars, clauses)
    assert ok
    k = len(free_vars)
    qeng = QuotientPCEngine(k, max_deg)

    basis: dict[int, tuple[int, int]] = {}  # lead -> (poly_mask, prov_mask)
    queue: deque[tuple[int, int]] = deque()
    refuted = False
    ref_prov: int | None = None
    first_lin_prov: int | None = None
    first_lin_lead: int | None = None

    def insert(poly: int, prov: int) -> None:
        nonlocal refuted, ref_prov, first_lin_prov, first_lin_lead
        cur = poly
        cur_p = prov
        while cur:
            lead = cur.bit_length() - 1
            piv = basis.get(lead)
            if piv is None:
                basis[lead] = (cur, cur_p)
                if lead == 0:
                    refuted = True
                    ref_prov = cur_p
                    if first_lin_prov is None:
                        first_lin_prov = cur_p
                        first_lin_lead = 0
                else:
                    if 1 <= lead < qeng.deg_end[1] and first_lin_prov is None:
                        first_lin_prov = cur_p
                        first_lin_lead = lead
                    if lead < qeng.n_low:
                        queue.append((cur, cur_p))
                return
            p_old, p_prov = piv
            cur ^= p_old
            cur_p |= p_prov

    for ci, (a, b, c) in enumerate(clauses):
        q = qeng.mul_linear_forms(expr_masks[a], expr_masks[b])
        prov = (1 << ci) | expr_prov[a] | expr_prov[b]
        if q:
            insert(q, prov)

    while queue and not refuted:
        p, p_prov = queue.popleft()
        for v in range(k):
            insert(qeng.mul_var(p, v), p_prov)
            if refuted:
                break

    m = len(clauses)
    s_prov_ref = [i for i in range(m) if ref_prov is not None and ((ref_prov >> i) & 1)]
    s_prov_lin1 = [i for i in range(m) if first_lin_prov is not None and ((first_lin_prov >> i) & 1)]
    new_lin_dim = sum(1 for lead in basis if 1 <= lead < qeng.deg_end[1])

    return {
        "k": k,
        "refuted": refuted,
        "new_lin_dim": new_lin_dim,
        "basis_size": len(basis),
        "S_prov_ref": s_prov_ref,
        "S_prov_lin1": s_prov_lin1,
        "first_lin_lead": first_lin_lead,
    }


def _compact_clauses(
    clauses: Sequence[tuple[int, int, int]],
) -> tuple[int, list[tuple[int, int, int]]]:
    """Remap active variables to 0..|V|-1 for fast exact QuotientPCEngine evaluation."""
    vs = sorted({v for cl in clauses for v in cl})
    vmap = {v: i for i, v in enumerate(vs)}
    return len(vs), [(vmap[a], vmap[b], vmap[c]) for a, b, c in clauses]


def _pc3_has_ref(clauses_sub: Sequence[tuple[int, int, int]]) -> bool:
    if not clauses_sub:
        return False
    nv, comp = _compact_clauses(clauses_sub)
    ok, _, fvs, _ = solve_f2_rref(nv, comp)
    if not ok:
        return True
    res = QuotientPCEngine(len(fvs), 3).run_pc_from_clauses(nv, comp)
    return bool(res["refuted"])


def _pc3_has_lin(clauses_sub: Sequence[tuple[int, int, int]]) -> bool:
    if not clauses_sub:
        return False
    nv, comp = _compact_clauses(clauses_sub)
    ok, _, fvs, _ = solve_f2_rref(nv, comp)
    if not ok:
        return True
    res = QuotientPCEngine(len(fvs), 3).run_pc_from_clauses(nv, comp)
    return bool(res["refuted"] or res["new_lin_dim"] > 0)


def _is_unsat_sub(clauses_sub: Sequence[tuple[int, int, int]]) -> bool:
    if not clauses_sub:
        return False
    nv, comp = _compact_clauses(clauses_sub)
    is_sat, _ = exact_dpll_solve(Monotone1in3Instance(n_vars=nv, clauses=tuple(comp)))
    return not is_sat


def minimize_subset(
    all_clauses: Sequence[tuple[int, int, int]],
    start_indices: Sequence[int],
    predicate,
    n_starts: int = 10,
    seed: int = 0,
) -> list[int]:
    """Multi-start greedy deletion to find an exact 1-minimal subset satisfying `predicate`."""
    assert predicate([all_clauses[i] for i in start_indices]), "Start set fails predicate!"
    best = list(start_indices)
    rng = random.Random(seed)

    for s_idx in range(n_starts):
        cur = set(start_indices)
        order = list(start_indices)
        rng.shuffle(order)
        for ci in order:
            if ci not in cur:
                continue
            cand = [all_clauses[i] for i in sorted(cur) if i != ci]
            if predicate(cand):
                cur.remove(ci)
        cur_sorted = sorted(cur)
        if len(cur_sorted) < len(best):
            best = cur_sorted

    # Verify exact 1-minimality of `best`
    for ci in best:
        cand = [all_clauses[i] for i in best if i != ci]
        assert not predicate(cand), f"Subset not 1-minimal: dropping {ci} still passes!"
    return best


def dissect_subset(
    name: str,
    all_clauses: Sequence[tuple[int, int, int]],
    indices: Sequence[int],
    muc_size: int,
) -> dict[str, Any]:
    sub = [all_clauses[i] for i in indices]
    nv, comp = _compact_clauses(sub)
    g = compute_hypergraph_girth(nv, comp)
    core = compute_hypergraph_2core(nv, comp)
    ok, rank, fvs, _ = solve_f2_rref(nv, comp)
    k_sub = len(fvs) if ok else 0
    l2 = lambda2_rank(nv, comp)
    r2 = QuotientPCEngine(k_sub, 2).run_pc_from_clauses(nv, comp) if ok else {"refuted": True, "new_lin_dim": 0}
    r3 = QuotientPCEngine(k_sub, 3).run_pc_from_clauses(nv, comp) if ok else {"refuted": True, "new_lin_dim": 0}
    m_sub = len(sub)
    return {
        "subset_type": name,
        "S_size": m_sub,
        "V_size": nv,
        "expansion_V_over_S": round(nv / m_sub, 4) if m_sub > 0 else 0.0,
        "fraction_of_F": round(m_sub / len(all_clauses), 4),
        "girth": g,
        "V_2core": core["V_2core"],
        "E_2core": core["E_2core"],
        "alpha_2core": core["alpha_2core"],
        "f2_consistent": ok,
        "k": k_sub,
        "m_over_k": round(m_sub / k_sub, 4) if k_sub > 0 else None,
        "L2_null": l2["l2_nullity"],
        "PC2_ref": bool(r2["refuted"]),
        "PC2_nL": r2["new_lin_dim"],
        "PC3_ref": bool(r3["refuted"]),
        "PC3_nL": r3["new_lin_dim"],
        "MUC_size": muc_size,
        "clause_indices": list(indices),
    }


def generate_pc_g4_seed(n: int, m: int, seed: int) -> Monotone1in3Instance | None:
    """Reproduce pc_unsat_g4_scale.py RNG convention: Random(1000 * n + seed)."""
    rng = random.Random(1000 * n + seed)
    clauses: list[tuple[int, int, int]] = []
    pair_used: set[tuple[int, int]] = set()
    adj: list[set[int]] = [set() for _ in range(n)]
    trials = 0
    while len(clauses) < m and trials < m * 200:
        trials += 1
        a, b, c = sorted(rng.sample(range(n), 3))
        if (a, b) in pair_used or (a, c) in pair_used or (b, c) in pair_used:
            continue
        if (adj[a] & adj[b]) or (adj[a] & adj[c]) or (adj[b] & adj[c]):
            continue
        clauses.append((a, b, c))
        pair_used.update(((a, b), (a, c), (b, c)))
        adj[a].update((b, c))
        adj[b].update((a, c))
        adj[c].update((a, b))
    if len(clauses) < m:
        return None
    li = inspect_linear_relations(n, clauses)
    if not li["consistent"] or li["root_consts"] > 0 or li["root_equiv_pairs"] > 0:
        return None
    inst = Monotone1in3Instance(n_vars=n, clauses=tuple(clauses))
    is_sat, _ = exact_dpll_solve(inst)
    if is_sat:
        return None
    return inst


def run_step3_support_dissection() -> dict[str, Any]:
    print("\n" + "=" * 94)
    print("STEP 3: EXACT MINIMAL CLAUSE SUPPORT DISSECTION (g=4, n in [40, 78])")
    print("=" * 94)

    targets: list[tuple[int, int, int]] = []
    # Also find one smaller pure PC3-refuted g=4 instance in n in [40, 48]
    for n_small, m_small in [(42, 28), (45, 30), (48, 32)]:
        found_small = False
        for s in range(1, 600):
            inst = generate_pc_g4_seed(n_small, m_small, s)
            if inst is None:
                continue
            if compute_hypergraph_girth(n_small, inst.clauses) != 4:
                continue
            ev = evaluate_pc_suite(n_small, inst.clauses)
            if (not ev["PC2_ref"]) and ev["nL2"] == 0 and ev["PC3_ref"]:
                targets.append((n_small, m_small, s))
                found_small = True
                break
        if found_small:
            break

    targets.extend([
        (54, 36, 384),
        (60, 40, 315),
        (72, 47, 305),
        (78, 51, 148),
    ])

    results: list[dict[str, Any]] = []
    for n, m, seed in targets:
        inst = generate_pc_g4_seed(n, m, seed)
        assert inst is not None, f"Failed to regenerate (n={n}, m={m}, seed={seed})"
        g = compute_hypergraph_girth(n, inst.clauses)
        ev = evaluate_pc_suite(n, inst.clauses)
        assert (not ev["PC2_ref"]) and ev["nL2"] == 0 and ev["PC3_ref"], (
            f"Target ({n},{m},{seed}) not pure PC3 separation: {ev}"
        )

        prov = run_pc_with_provenance(n, inst.clauses, max_deg=3)
        assert prov["refuted"] == ev["PC3_ref"]

        # Verify soundness of S_prov_ref and S_prov_lin1
        assert _pc3_has_ref([inst.clauses[i] for i in prov["S_prov_ref"]]), "S_prov_ref failed!"
        assert _pc3_has_lin([inst.clauses[i] for i in prov["S_prov_lin1"]]), "S_prov_lin1 failed!"

        # Multi-start minimization from BOTH S_prov and full F
        all_idx = list(range(m))
        s_min_ref_from_prov = minimize_subset(
            inst.clauses, prov["S_prov_ref"], _pc3_has_ref, n_starts=10, seed=100 + seed
        )
        s_min_ref_from_full = minimize_subset(
            inst.clauses, all_idx, _pc3_has_ref, n_starts=10, seed=200 + seed
        )
        s_min_ref = s_min_ref_from_prov if len(s_min_ref_from_prov) <= len(s_min_ref_from_full) else s_min_ref_from_full

        s_min_lin1_from_prov = minimize_subset(
            inst.clauses, prov["S_prov_lin1"], _pc3_has_lin, n_starts=10, seed=300 + seed
        )
        s_min_lin1_from_full = minimize_subset(
            inst.clauses, all_idx, _pc3_has_lin, n_starts=10, seed=400 + seed
        )
        s_min_lin1 = s_min_lin1_from_prov if len(s_min_lin1_from_prov) <= len(s_min_lin1_from_full) else s_min_lin1_from_full

        muc = minimize_subset(
            inst.clauses, all_idx, _is_unsat_sub, n_starts=10, seed=500 + seed
        )

        d_ref = dissect_subset("S_min_ref", inst.clauses, s_min_ref, len(muc))
        d_lin1 = dissect_subset("S_min_lin1", inst.clauses, s_min_lin1, len(muc))

        rec = {
            "n": n,
            "m": m,
            "k": ev["k"],
            "g_hyp": g,
            "seed": seed,
            "S_prov_ref_size": len(prov["S_prov_ref"]),
            "S_prov_lin1_size": len(prov["S_prov_lin1"]),
            "MUC_size": len(muc),
            "S_min_ref": d_ref,
            "S_min_lin1": d_lin1,
        }
        results.append(rec)

        print(
            f"Target n={n} m={m} k={ev['k']} g={g} seed={seed} | "
            f"S_prov_ref={len(prov['S_prov_ref'])}, S_prov_lin1={len(prov['S_prov_lin1'])}, MUC={len(muc)}"
        )
        for d in (d_ref, d_lin1):
            print(
                f"  {d['subset_type']:10s}: |S|={d['S_size']:2d}/{m} ({d['fraction_of_F']:.2f}), "
                f"|V|={d['V_size']:2d}, |V|/|S|={d['expansion_V_over_S']:.3f}, g={d['girth']}, "
                f"2core=({d['V_2core']},{d['E_2core']},a2={d['alpha_2core']:.3f}), "
                f"k={d['k']:2d}, m/k={d['m_over_k']}, L2_null={d['L2_null']}, PC2_ref={d['PC2_ref']}"
            )

    return {"records": results}


# ---------------------------------------------------------------------------
# Step 4: Sparse Quotient PC_3(F_2) with Markowitz RREF on F4-300 & F4-600
# ---------------------------------------------------------------------------

def solve_f2_rref_markowitz(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    restriction: dict[int, int] | None = None,
) -> tuple[bool, int, list[int], list[int]]:
    """Markowitz / min-degree pivot RREF of L(F|_rho) to minimize expr_masks weight."""
    rows: list[int] = []
    for a, b, c in clauses:
        rows.append((1 << a) ^ (1 << b) ^ (1 << c) ^ (1 << n_vars))
    if restriction:
        for v, val in restriction.items():
            rows.append((1 << v) ^ ((val & 1) << n_vars))

    var_mask = (1 << n_vars) - 1
    pivots: dict[int, int] = {}
    rem = [r for r in rows if r != 0]

    while rem:
        # Remove zero rows and detect 1 = 0
        next_rem: list[int] = []
        for r in rem:
            vp = r & var_mask
            if vp == 0:
                if (r >> n_vars) & 1:
                    return False, len(pivots), [], []
            else:
                next_rem.append(r)
        rem = next_rem
        if not rem:
            break

        # Compute column occurrences across remaining rows
        col_cnt = [0] * n_vars
        for r in rem:
            vp = r & var_mask
            while vp:
                lsb = vp & -vp
                col_cnt[lsb.bit_length() - 1] += 1
                vp ^= lsb

        # Pick row with smallest weight, then pivot column with smallest col_cnt (Markowitz)
        best_ri = 0
        best_rwt = 10**9
        for ri, r in enumerate(rem):
            wt = (r & var_mask).bit_count()
            if wt < best_rwt:
                best_rwt = wt
                best_ri = ri
                if wt == 1:
                    break

        prow = rem[best_ri]
        vp = prow & var_mask
        pcol = -1
        best_c = 10**9
        while vp:
            lsb = vp & -vp
            c = lsb.bit_length() - 1
            if col_cnt[c] < best_c:
                best_c = col_cnt[c]
                pcol = c
            vp ^= lsb

        # Remove pivot row from rem and eliminate pcol from all other remaining rows
        rem[best_ri] = rem[-1]
        rem.pop()
        for i in range(len(rem)):
            if (rem[i] >> pcol) & 1:
                rem[i] ^= prow

        # Also back-eliminate pcol from already-chosen pivots
        for pc in list(pivots.keys()):
            if (pivots[pc] >> pcol) & 1:
                pivots[pc] ^= prow
        pivots[pcol] = prow

    free_vars = [v for v in range(n_vars) if v not in pivots]
    k = len(free_vars)
    free_pos = {v: j for j, v in enumerate(free_vars)}

    expr_masks = [0] * n_vars
    for j, fv in enumerate(free_vars):
        expr_masks[fv] = 1 << j
    for pcol, row in pivots.items():
        mask = 0
        for fv, j in free_pos.items():
            if (row >> fv) & 1:
                mask |= 1 << j
        if (row >> n_vars) & 1:
            mask |= 1 << k
        expr_masks[pcol] = mask

    const_bit = 1 << k
    for a, b, c in clauses:
        assert (expr_masks[a] ^ expr_masks[b] ^ expr_masks[c]) == const_bit
    if restriction:
        for v, val in restriction.items():
            assert expr_masks[v] == ((val & 1) << k)

    return True, len(pivots), free_vars, expr_masks


def _pack_mon(mon: tuple[int, ...]) -> int:
    """Pack a degree <= 3 monomial into a single int preserving graded lex order."""
    d = len(mon)
    if d == 0:
        return 0
    if d == 1:
        return (1 << 30) | mon[0]
    if d == 2:
        return (2 << 30) | (mon[0] << 20) | (mon[1] << 10)
    return (3 << 30) | (mon[0] << 20) | (mon[1] << 10) | mon[2]


def _mon_deg(pm: int) -> int:
    return pm >> 30


def _mul_packed_mon(pm: int, v: int) -> int:
    d = pm >> 30
    if d == 0:
        return (1 << 30) | v
    if d == 1:
        a = pm & 0x3FF
        if v == a:
            return pm
        return (2 << 30) | ((a, v)[0] << 20 if a < v else (v << 20)) | (v << 10 if a < v else a << 10)
    if d == 2:
        a = (pm >> 20) & 0x3FF
        b = (pm >> 10) & 0x3FF
        if v == a or v == b:
            return pm
        if v < a:
            return (3 << 30) | (v << 20) | (a << 10) | b
        if v < b:
            return (3 << 30) | (a << 20) | (v << 10) | b
        return (3 << 30) | (a << 20) | (b << 10) | v
    raise ValueError("Cannot multiply degree-3 monomial in PC_3")


def _xor_sorted_polys(p1: tuple[int, ...], p2: tuple[int, ...]) -> tuple[int, ...]:
    """Symmetric difference of two strictly increasing tuples of packed monomials."""
    out: list[int] = []
    i = 0
    j = 0
    n1 = len(p1)
    n2 = len(p2)
    while i < n1 and j < n2:
        a = p1[i]
        b = p2[j]
        if a < b:
            out.append(a)
            i += 1
        elif b < a:
            out.append(b)
            j += 1
        else:
            i += 1
            j += 1
    if i < n1:
        out.extend(p1[i:])
    elif j < n2:
        out.extend(p2[j:])
    return tuple(out)


class SparseQuotientPCEngine:
    """Sparse sorted-tuple PC_d(F_2) engine over F_2[z_0..z_{k-1}] / <z_j^2 - z_j>."""

    def __init__(self, k_vars: int, max_deg: int = 3) -> None:
        assert max_deg == 3 and k_vars < 1024
        self.k = k_vars
        self.d = max_deg

    def mul_linear_forms_sparse(self, mask1: int, mask2: int) -> tuple[int, ...]:
        terms1 = [j for j in range(self.k) if (mask1 >> j) & 1]
        c1 = (mask1 >> self.k) & 1
        terms2 = [j for j in range(self.k) if (mask2 >> j) & 1]
        c2 = (mask2 >> self.k) & 1

        active: set[int] = set()

        def toggle(pm: int) -> None:
            if pm in active:
                active.remove(pm)
            else:
                active.add(pm)

        if c1 and c2:
            toggle(0)
        if c1:
            for j in terms2:
                toggle((1 << 30) | j)
        if c2:
            for j in terms1:
                toggle((1 << 30) | j)
        for i in terms1:
            for j in terms2:
                if i == j:
                    toggle((1 << 30) | i)
                else:
                    a, b = (i, j) if i < j else (j, i)
                    toggle((2 << 30) | (a << 20) | (b << 10))
        return tuple(sorted(active))

    def mul_var_sparse(self, poly: tuple[int, ...], v: int) -> tuple[int, ...]:
        """Multiply sparse deg <= 2 polynomial by z_v."""
        seen: set[int] = set()
        for pm in poly:
            npm = _mul_packed_mon(pm, v)
            if npm in seen:
                seen.remove(npm)
            else:
                seen.add(npm)
        return tuple(sorted(seen))

    def run_pc_from_clauses(
        self,
        n_vars: int,
        clauses: Sequence[tuple[int, int, int]],
        restriction: dict[int, int] | None = None,
        use_markowitz: bool = True,
        max_steps: int = 100_000,
        max_time_s: float = 45.0,
        max_rss_mb: float = 2048.0,
    ) -> dict[str, Any]:
        t0 = time.perf_counter()
        if use_markowitz:
            ok, rank, free_vars, expr_masks = solve_f2_rref_markowitz(n_vars, clauses, restriction)
        else:
            ok, rank, free_vars, expr_masks = solve_f2_rref(n_vars, clauses, restriction)
        if not ok:
            return {
                "refuted": True,
                "f2_linear_unsat": True,
                "new_lin_dim": 0,
                "basis_size": 1,
                "completed": True,
                "stop_reason": "f2_linear_unsat",
                "steps": 0,
                "runtime_s": round(time.perf_counter() - t0, 4),
            }

        assert len(free_vars) == self.k
        expr_wts = [m.bit_count() for m in expr_masks]

        basis: dict[int, tuple[int, ...]] = {}
        queue: deque[tuple[int, ...]] = deque()
        refuted = False
        steps = 0
        xor_ops = 0
        max_poly_wt = 0
        total_poly_wt = 0
        stop_reason = "completed"
        q_wts: list[int] = []

        def insert(poly: tuple[int, ...]) -> None:
            nonlocal refuted, xor_ops, max_poly_wt, total_poly_wt
            cur = poly
            while cur:
                lead = cur[-1]
                piv = basis.get(lead)
                if piv is None:
                    basis[lead] = cur
                    w = len(cur)
                    total_poly_wt += w
                    if w > max_poly_wt:
                        max_poly_wt = w
                    if lead == 0:
                        refuted = True
                    elif _mon_deg(lead) < self.d:
                        queue.append(cur)
                    return
                cur = _xor_sorted_polys(cur, piv)
                xor_ops += 1

        for a, b, c in clauses:
            q = self.mul_linear_forms_sparse(expr_masks[a], expr_masks[b])
            q_wts.append(len(q))
            if q:
                insert(q)

        deg2_basis_init = len(basis)
        queue_init = len(queue)

        while queue and not refuted:
            p = queue.popleft()
            for v in range(self.k):
                steps += 1
                if steps > max_steps:
                    stop_reason = "max_steps"
                    break
                if (steps & 255) == 0:
                    if time.perf_counter() - t0 > max_time_s:
                        stop_reason = "max_time"
                        break
                    rss_mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024.0 * 1024.0)
                    if rss_mb > max_rss_mb:
                        stop_reason = "max_rss"
                        break
                insert(self.mul_var_sparse(p, v))
                if refuted:
                    break
            if stop_reason != "completed":
                break

        dt = time.perf_counter() - t0
        rss_mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024.0 * 1024.0)
        new_lin_dim = sum(1 for lead in basis if 1 <= _mon_deg(lead) <= 1)
        return {
            "refuted": refuted,
            "f2_linear_unsat": False,
            "new_lin_dim": new_lin_dim,
            "basis_size": len(basis),
            "deg2_basis_init": deg2_basis_init,
            "queue_init": queue_init,
            "queue_remaining": len(queue),
            "completed": stop_reason == "completed" or refuted,
            "stop_reason": "refuted" if refuted else stop_reason,
            "steps": steps,
            "xor_ops": xor_ops,
            "expr_wt_avg": round(sum(expr_wts) / len(expr_wts), 2),
            "expr_wt_max": max(expr_wts),
            "q_wt_avg": round(sum(q_wts) / len(q_wts), 2) if q_wts else 0.0,
            "q_wt_max": max(q_wts) if q_wts else 0,
            "basis_wt_avg": round(total_poly_wt / len(basis), 2) if basis else 0.0,
            "basis_wt_max": max_poly_wt,
            "peak_rss_mb": round(rss_mb, 2),
            "runtime_s": round(dt, 4),
        }


def run_step4_sparse_f4_600() -> dict[str, Any]:
    print("\n" + "=" * 94)
    print("STEP 4: SPARSE QUOTIENT PC_3(F_2) VALIDATION (F4-150/300) & FEASIBILITY ON F4-600")
    print("=" * 94)

    # 4A. Validate 100% agreement against dense QuotientPCEngine on F4-150 and F4-300
    f4_150_cnf = "benchmarks/dimacs/F4_3sat_high_girth_t150_s20279286.cnf"
    f4_300_cnf = "benchmarks/dimacs/F4_3sat_high_girth_t300_s20304511.cnf"
    f4_300_opb = "benchmarks/opb/F4_3sat_high_girth_t300_s20304511.opb"

    validations: list[dict[str, Any]] = []
    for kind, loader, path, run_lsb in [
        ("F4-150.cnf", load_dimacs_1in3, f4_150_cnf, True),
        ("F4-300.cnf", load_dimacs_1in3, f4_300_cnf, False),
        ("F4-300.opb", parse_opb_clauses, f4_300_opb, False),
    ]:
        n, clauses = loader(path)
        ok, _, fvs, _ = solve_f2_rref(n, clauses)
        k = len(fvs)
        t0 = time.perf_counter()
        dense_res = QuotientPCEngine(k, 3).run_pc_from_clauses(n, clauses)
        t_dense = time.perf_counter() - t0

        sparse_lsb = None
        if run_lsb:
            sparse_lsb = SparseQuotientPCEngine(k, 3).run_pc_from_clauses(
                n, clauses, use_markowitz=False, max_steps=300_000, max_time_s=60.0
            )
            assert sparse_lsb["refuted"] == dense_res["refuted"]
            assert sparse_lsb["new_lin_dim"] == dense_res["new_lin_dim"]
            assert sparse_lsb["basis_size"] == dense_res["basis_size"]

        sparse_mkw = SparseQuotientPCEngine(k, 3).run_pc_from_clauses(
            n, clauses, use_markowitz=True, max_steps=300_000, max_time_s=60.0
        )
        assert sparse_mkw["completed"], f"Sparse Markowitz did not complete on {kind}"
        assert sparse_mkw["refuted"] == dense_res["refuted"]
        if not dense_res["refuted"]:
            assert sparse_mkw["new_lin_dim"] == dense_res["new_lin_dim"]
            assert sparse_mkw["basis_size"] == dense_res["basis_size"]

        val_rec = {
            "target": kind,
            "n": n,
            "m": len(clauses),
            "k": k,
            "dense": {
                "refuted": dense_res["refuted"],
                "new_lin_dim": dense_res["new_lin_dim"],
                "basis_size": dense_res["basis_size"],
                "total_mons": dense_res["total_mons"],
                "runtime_s": round(t_dense, 4),
            },
            "sparse_lsb": sparse_lsb,
            "sparse_markowitz": sparse_mkw,
            "agreement_100pct": True,
        }
        validations.append(val_rec)
        lsb_str = f" | SparseLSB({sparse_lsb['runtime_s']:.2f}s, basis={sparse_lsb['basis_size']})" if sparse_lsb else ""
        print(
            f"[VALIDATE {kind:10s}] n={n} m={len(clauses)} k={k} | "
            f"Dense(ref={dense_res['refuted']}, nL={dense_res['new_lin_dim']}, basis={dense_res['basis_size']}, {t_dense:.2f}s) == "
            f"SparseMkw(ref={sparse_mkw['refuted']}, nL={sparse_mkw['new_lin_dim']}, basis={sparse_mkw['basis_size']}, "
            f"{sparse_mkw['runtime_s']:.2f}s, q_avg={sparse_mkw['q_wt_avg']}){lsb_str}"
        )

    # 4B. Feasibility check on F4-600 (.cnf k=170 and .opb k=169)
    f4_600_cnf = "benchmarks/dimacs/F4_3sat_high_girth_t600_s20328727.cnf"
    f4_600_opb = "benchmarks/opb/F4_3sat_high_girth_t600_s20328727.opb"
    f4_600_opb2 = "benchmarks/opb/F4_3sat_high_girth_t600_s20329736.opb"

    feasibility: list[dict[str, Any]] = []
    for kind, loader, path in [
        ("F4-600.cnf (s8727)", load_dimacs_1in3, f4_600_cnf),
        ("F4-600.opb (s8727)", parse_opb_clauses, f4_600_opb),
        ("F4-600.opb (s9736)", parse_opb_clauses, f4_600_opb2),
    ]:
        n, clauses = loader(path)
        ok, _, fvs, _ = solve_f2_rref_markowitz(n, clauses)
        k = len(fvs)

        # Also log default LSB expr/q weights for comparison
        _, _, _, masks_lsb = solve_f2_rref(n, clauses)
        eng_tmp = SparseQuotientPCEngine(k, 3)
        lsb_expr_avg = round(sum(m.bit_count() for m in masks_lsb) / len(masks_lsb), 2)
        lsb_q_avg = round(
            sum(len(eng_tmp.mul_linear_forms_sparse(masks_lsb[a], masks_lsb[b])) for a, b, _ in clauses)
            / len(clauses),
            2,
        )

        res = eng_tmp.run_pc_from_clauses(
            n, clauses, use_markowitz=True, max_steps=600_000, max_time_s=60.0, max_rss_mb=2048.0
        )
        rec = {
            "target": kind,
            "n": n,
            "m": len(clauses),
            "k": k,
            "total_mons_deg3": 1 + k + k * (k - 1) // 2 + k * (k - 1) * (k - 2) // 6,
            "lsb_expr_wt_avg": lsb_expr_avg,
            "lsb_q_wt_avg": lsb_q_avg,
            **res,
        }
        feasibility.append(rec)
        print(
            f"[FEASIBILITY {kind:18s}] n={n} m={len(clauses)} k={k} | "
            f"LSB(expr={lsb_expr_avg}, q={lsb_q_avg}) -> Mkw(expr={res['expr_wt_avg']}, q={res['q_wt_avg']}) | "
            f"stop={res['stop_reason']} steps={res['steps']} "
            f"basis={res['basis_size']} (wt_avg={res['basis_wt_avg']}, wt_max={res['basis_wt_max']}) "
            f"nL3={res['new_lin_dim']} RSS={res['peak_rss_mb']}MB ({res['runtime_s']}s)"
        )

    return {"validations": validations, "f4_600_feasibility": feasibility}


# ---------------------------------------------------------------------------
# Main CLI
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(description="Milestone B.1 PC_3 Girth & Support Lab")
    parser.add_argument("--step", choices=["1", "2", "3", "4", "all"], default="all")
    parser.add_argument("--out", default=OUT_JSON)
    args = parser.parse_args()

    out: dict[str, Any] = {}
    if os.path.exists(args.out) and args.step != "all":
        with open(args.out, "r") as f:
            out = json.load(f)

    if args.step in ("1", "all"):
        out["step1_girth_sweep"] = run_step1_girth_sweep()
    if args.step in ("2", "all"):
        out["step2_f4_sweep"] = run_step2_f4_sweep()
    if args.step in ("3", "all"):
        out["step3_support_dissection"] = run_step3_support_dissection()
    if args.step in ("4", "all"):
        # Trigger Step 4 if Step 1 shows PC_3 refutes g >= 5 via global density, or if explicitly requested
        step1_recs = out.get("step1_girth_sweep", {}).get("records", [])
        g5_plus_refuted = any(r["g_hyp"] >= 5 and r["PC3_ref"] for r in step1_recs)
        if args.step == "4" or g5_plus_refuted or not step1_recs:
            out["step4_sparse_f4_600"] = run_step4_sparse_f4_600()
        else:
            out["step4_sparse_f4_600"] = {"skipped": True, "reason": "PC_3 did not refute g >= 5 in Step 1"}

    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    with open(args.out, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved results to {args.out}")


if __name__ == "__main__":
    main()
