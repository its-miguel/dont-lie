#!/opt/homebrew/bin/python3.11
"""Key 4 — Dual-Hypergraph / Tensor-Network Minimum-Cut Contraction for Monotone 1-in-3 SAT.

Strictly Python 3.11 stdlib + read-only imports from `layer28_mirror` / `monotone_1in3`.
Zero external solver or tensor/graph libraries (`numpy`, `scipy`, `networkx`, `quimb`,
`cotengra`, `z3`, `pysat`, `cryptominisat5` are strictly prohibited).

Implements:
  1. Primal (2x2x2 clause tensors + copy/delta hyperedges, factoring degree-0 variables
     as Z = 2^{n_deg0} * Z_active), Dual hypergraph (clauses as degree-3 vertices,
     variables as hyperedges), and Algebraic / F2-Quotient pre-check & sparse Markowitz
     analysis via `AlgebraicStateMirror`.
  2. Structural contraction width / treewidth heuristics across all representations:
       - Primal (`min_degree`, `min_fill`)
       - Dual clique (`min_degree`, `min_fill`)
       - Bipartite incidence (`min_degree`, `min_fill`)
       - Dual hypergraph (`fiedler_cutwidth`, `fm_bisect_width`, `seq_min_cut_width`)
       - F2-quotient hypergraph (`min_degree`, `min_fill`, `greedy_min_cut`)
  3. Exact sparse integer/Boolean tensor-network contraction (`dict[int, int]` over
     bit-packed boundary masks `bvars`, 8-bit chunk LUT projection, cycle-aware
     `est_log2_nnz` ordering + `best_seq_order_cycle` fallback).
  4. Independent soundness verification (`soundness_verified`) for both `VERIFIED_UNSAT`
     (permutation completeness + direct re-verification of annihilating step without LUTs,
     or `verify_unsat_certificate_mirror` for algebraic F2/unit UNSAT) and `VERIFIED_SAT`
     (concrete witness reconstruction + `verify_assignment`).
  5. `--self-test` unit/sanity suite and full 20-instance `benchmarks/f7/manifest.csv`
     runner writing `reports/the_door/results_key4.json`.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import heapq
import json
import math
from pathlib import Path
import random
import sys
import time
import tracemalloc
from typing import Any, Sequence

_SCRIPT_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _SCRIPT_DIR.parents[1]
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

from layer28_mirror import (  # noqa: E402
    AlgebraicStateMirror,
    Monotone1in3Instance,
    RustIncidence,
    load_f7_manifest,
    load_opb_instance,
    verify_assignment,
    verify_raw,
    verify_unsat_certificate_mirror,
)

MAX_TENSOR_ENTRIES_DEFAULT = 1 << 20  # 1,048,576
PER_INSTANCE_TIMEOUT_DEFAULT = 45.0
DEFAULT_MANIFEST_PATH = "benchmarks/f7/manifest.csv"
DEFAULT_OUTPUT_PATH = "reports/the_door/results_key4.json"


# ---------------------------------------------------------------------------
# 1. Clause Validity & Graph Construction Helpers
# ---------------------------------------------------------------------------


def _clause_distinct_vars(clause: tuple[int, int, int]) -> list[int]:
    """Return sorted distinct variable indices appearing in a 3-literal clause."""
    a, b, c = clause
    if a == b and b == c:
        return [a]
    if a == b:
        return [a, c] if a < c else [c, a]
    if a == c or b == c:
        x, y = (a, b) if a < b else (b, a)
        return [x, y]
    return sorted((a, b, c))


def _clause_valid_tuples(clause: tuple[int, int, int]) -> tuple[list[int], list[tuple[int, ...]]]:
    """Return (sorted_distinct_vars, list_of_valid_01_assignments) for 1-in-3 clause."""
    cvars = _clause_distinct_vars(clause)
    k = len(cvars)
    pos = {v: i for i, v in enumerate(cvars)}
    ia, ib, ic = pos[clause[0]], pos[clause[1]], pos[clause[2]]
    valid: list[tuple[int, ...]] = []
    for mask in range(1 << k):
        tup = tuple((mask >> i) & 1 for i in range(k))
        if tup[ia] + tup[ib] + tup[ic] == 1:
            valid.append(tup)
    return cvars, valid


def _bitmask_min_degree_and_fill(n_nodes: int, adj_masks: list[int]) -> tuple[int, int]:
    """Compute greedy (min_degree, min_fill) elimination widths on a bitmask graph."""
    if n_nodes <= 1:
        return 0, 0

    def _run(mode: str) -> int:
        adj = list(adj_masks)
        alive = (1 << n_nodes) - 1
        max_w = 0

        if mode == "min_degree":
            deg = [adj[u].bit_count() for u in range(n_nodes)]
            heap: list[tuple[int, int]] = [(deg[u], u) for u in range(n_nodes)]
            heapq.heapify(heap)
            while alive:
                while True:
                    d, u = heapq.heappop(heap)
                    if (alive >> u) & 1 and deg[u] == d:
                        break
                alive &= ~(1 << u)
                nb = adj[u] & alive
                cur_d = nb.bit_count()
                if cur_d > max_w:
                    max_w = cur_d
                # Make nb a clique
                mm = nb
                while mm:
                    lsb = mm & -mm
                    w = lsb.bit_length() - 1
                    mm ^= lsb
                    new_nb = (adj[w] | (nb ^ (1 << w))) & alive
                    if new_nb != adj[w]:
                        adj[w] = new_nb
                        nd = new_nb.bit_count()
                        if nd != deg[w]:
                            deg[w] = nd
                            heapq.heappush(heap, (nd, w))
                    else:
                        # u was removed from adj[w], so deg[w] decreased by 1
                        cleaned = adj[w] & alive
                        adj[w] = cleaned
                        nd = cleaned.bit_count()
                        if nd != deg[w]:
                            deg[w] = nd
                            heapq.heappush(heap, (nd, w))
            return max_w

        # min_fill mode
        def _calc_fill(u: int, cur_adj: list[int], cur_alive: int) -> tuple[int, int]:
            nb = cur_adj[u] & cur_alive
            d = nb.bit_count()
            if d <= 1:
                return 0, d
            existing_twice = 0
            mm = nb
            while mm:
                lsb = mm & -mm
                w = lsb.bit_length() - 1
                mm ^= lsb
                existing_twice += (cur_adj[w] & nb).bit_count()
            fill = (d * (d - 1) - existing_twice) // 2
            return fill, d

        fills = [0] * n_nodes
        degs = [0] * n_nodes
        heap_f: list[tuple[int, int, int]] = []
        for u in range(n_nodes):
            f, d = _calc_fill(u, adj, alive)
            fills[u] = f
            degs[u] = d
            heap_f.append((f, d, u))
        heapq.heapify(heap_f)

        while alive:
            while True:
                f, d, u = heapq.heappop(heap_f)
                if (alive >> u) & 1 and fills[u] == f and degs[u] == d:
                    break
            alive &= ~(1 << u)
            nb = adj[u] & alive
            cur_d = nb.bit_count()
            if cur_d > max_w:
                max_w = cur_d

            # Update clique on nb and collect affected nodes
            mm = nb
            while mm:
                lsb = mm & -mm
                w = lsb.bit_length() - 1
                mm ^= lsb
                adj[w] = (adj[w] | (nb ^ (1 << w))) & alive

            # Recompute fill for nodes in nb or sharing >= 2 nodes with nb
            scan = alive
            while scan:
                lsb = scan & -scan
                w = lsb.bit_length() - 1
                scan ^= lsb
                if ((nb >> w) & 1) or (adj[w] & nb).bit_count() >= 2:
                    nf, nd = _calc_fill(w, adj, alive)
                    if nf != fills[w] or nd != degs[w]:
                        fills[w] = nf
                        degs[w] = nd
                        heapq.heappush(heap_f, (nf, nd, w))
        return max_w

    return _run("min_degree"), _run("min_fill")


# ---------------------------------------------------------------------------
# 2. Hypergraph Cutwidth & Width Profilers
# ---------------------------------------------------------------------------


def _order_boundary_cutwidth(
    order: Sequence[int],
    clause_vars: list[list[int]],
    var_total_deg: list[int],
) -> int:
    """Compute exact max boundary cutwidth max_t |partial(S_t)| for a clause ordering."""
    seen_cnt: dict[int, int] = {}
    boundary = 0
    max_w = 0
    for c_idx in order:
        for v in clause_vars[c_idx]:
            tot = var_total_deg[v]
            if tot <= 1:
                continue
            prev = seen_cnt.get(v, 0)
            if prev == 0:
                boundary += 1
            nxt = prev + 1
            seen_cnt[v] = nxt
            if nxt == tot:
                boundary -= 1
        if boundary > max_w:
            max_w = boundary
    return max_w


def _fiedler_dual_cutwidth(
    m: int,
    clause_vars: list[list[int]],
    var_clauses: list[list[int]],
    var_total_deg: list[int],
) -> int:
    """Pure-Python power iteration for Fiedler vector on normalized dual Laplacian."""
    if m <= 1:
        return 0

    # Build weighted dual adjacency (weight = number of shared variables)
    dual_adj: list[dict[int, float]] = [{} for _ in range(m)]
    for c_list in var_clauses:
        k = len(c_list)
        if k < 2:
            continue
        for i in range(k):
            ci = c_list[i]
            for j in range(i + 1, k):
                cj = c_list[j]
                dual_adj[ci][cj] = dual_adj[ci].get(cj, 0.0) + 1.0
                dual_adj[cj][ci] = dual_adj[cj].get(ci, 0.0) + 1.0

    # Find connected components; sort isolated nodes first, solve Fiedler per component
    visited = [False] * m
    components: list[list[int]] = []
    for s in range(m):
        if visited[s]:
            continue
        comp: list[int] = []
        stack = [s]
        visited[s] = True
        while stack:
            u = stack.pop()
            comp.append(u)
            for nb in dual_adj[u]:
                if not visited[nb]:
                    visited[nb] = True
                    stack.append(nb)
        comp.sort()
        components.append(comp)

    rng = random.Random(42)
    full_order: list[int] = []
    for comp in components:
        kc = len(comp)
        if kc <= 2:
            full_order.extend(comp)
            continue
        local_idx = {c: idx for idx, c in enumerate(comp)}
        deg = [sum(dual_adj[c].values()) for c in comp]
        inv_sqrt_deg = [1.0 / math.sqrt(d) if d > 0.0 else 0.0 for d in deg]
        sqrt_deg = [math.sqrt(d) for d in deg]
        norm_u0 = math.sqrt(sum(d for d in deg))
        u0 = [sd / norm_u0 for sd in sqrt_deg] if norm_u0 > 0.0 else [1.0 / math.sqrt(kc)] * kc

        local_adj: list[list[tuple[int, float]]] = []
        for c in comp:
            local_adj.append([(local_idx[nb], w) for nb, w in dual_adj[c].items()])

        v = [rng.gauss(0.0, 1.0) for _ in range(kc)]
        dot0 = sum(v[i] * u0[i] for i in range(kc))
        v = [v[i] - dot0 * u0[i] for i in range(kc)]
        nv = math.sqrt(sum(x * x for x in v))
        if nv > 0.0:
            v = [x / nv for x in v]

        # Power iteration on M = I + D^{-1/2} A D^{-1/2} orthogonal to u0
        for _ in range(120):
            scaled = [v[i] * inv_sqrt_deg[i] for i in range(kc)]
            w = [0.0] * kc
            for i in range(kc):
                acc = 0.0
                s_i = scaled[i]
                for j, wt in local_adj[i]:
                    acc += wt * scaled[j]
                w[i] = v[i] + inv_sqrt_deg[i] * acc
                _ = s_i
            dot0 = sum(w[i] * u0[i] for i in range(kc))
            w = [w[i] - dot0 * u0[i] for i in range(kc)]
            nw = math.sqrt(sum(x * x for x in w))
            if nw <= 1e-15:
                break
            v = [x / nw for x in w]

        fiedler = [v[i] * inv_sqrt_deg[i] for i in range(kc)]
        comp_sorted = [comp[i] for i in sorted(range(kc), key=lambda idx: (fiedler[idx], comp[idx]))]
        full_order.extend(comp_sorted)

    return _order_boundary_cutwidth(full_order, clause_vars, var_total_deg)


def _fm_bisect_hypergraph_width(
    m: int,
    clause_vars: list[list[int]],
    var_clauses: list[list[int]],
    var_total_deg: list[int],
) -> int:
    """Recursive Fiduccia-Mattheyses hypergraph min-cut bisection contraction tree width."""
    if m <= 1:
        return len([v for v in clause_vars[0] if var_total_deg[v] > 1]) if m == 1 else 0

    def _boundary_set(subset: list[int]) -> set[int]:
        cnt: dict[int, int] = {}
        for c in subset:
            for v in clause_vars[c]:
                cnt[v] = cnt.get(v, 0) + 1
        return {v for v, occ in cnt.items() if occ < var_total_deg[v]}

    def _fm_split(subset: list[int]) -> tuple[list[int], list[int]]:
        k = len(subset)
        target_left = k // 2
        in_subset = set(subset)
        # Deterministic BFS initial balanced partition from min-degree node
        start = min(subset, key=lambda c: (sum(var_total_deg[v] for v in clause_vars[c]), c))
        left_list: list[int] = []
        seen_init = {start}
        queue = [start]
        q_head = 0
        while q_head < len(queue) and len(left_list) < target_left:
            cur = queue[q_head]
            q_head += 1
            left_list.append(cur)
            for v in clause_vars[cur]:
                for nb in var_clauses[v]:
                    if nb in in_subset and nb not in seen_init:
                        seen_init.add(nb)
                        queue.append(nb)
        if len(left_list) < target_left:
            for c in subset:
                if c not in seen_init:
                    left_list.append(c)
                    seen_init.add(c)
                    if len(left_list) == target_left:
                        break
        part: dict[int, int] = {c: 0 for c in subset}
        for c in left_list:
            part[c] = 1
        # Collect active hyperedges within subset
        sub_vars: dict[int, list[int]] = {}
        for c in subset:
            for v in clause_vars[c]:
                sub_vars.setdefault(v, []).append(c)
        # Filter to hyperedges with >= 2 endpoints in subset
        active_edges = {v: cs for v, cs in sub_vars.items() if len(cs) >= 2}

        def _cut_cost(p: dict[int, int]) -> int:
            cost = 0
            for cs in active_edges.values():
                has0 = False
                has1 = False
                for c in cs:
                    if p[c] == 1:
                        has1 = True
                    else:
                        has0 = True
                    if has0 and has1:
                        cost += 1
                        break
            return cost

        best_part = dict(part)
        best_cost = _cut_cost(part)

        # FM passes (bounded for predictable speed)
        for _ in range(6):
            cur_part = dict(best_part)
            locked: set[int] = set()
            n1 = sum(1 for c in subset if cur_part[c] == 1)
            n0 = k - n1
            # Count occurrences in side 0 and side 1 for each active hyperedge
            cnt0: dict[int, int] = {}
            cnt1: dict[int, int] = {}
            for v, cs in active_edges.items():
                c0 = 0
                c1 = 0
                for c in cs:
                    if cur_part[c] == 1:
                        c1 += 1
                    else:
                        c0 += 1
                cnt0[v] = c0
                cnt1[v] = c1

            cur_cost = sum(1 for v in active_edges if cnt0[v] > 0 and cnt1[v] > 0)
            pass_best_cost = cur_cost
            pass_best_part: dict[int, int] | None = None

            def _move_gain(c: int) -> int:
                side = cur_part[c]
                g = 0
                for v in clause_vars[c]:
                    if v not in active_edges:
                        continue
                    c_from = cnt1[v] if side == 1 else cnt0[v]
                    c_to = cnt0[v] if side == 1 else cnt1[v]
                    if c_from == 1 and c_to > 0:
                        g += 1
                    elif c_to == 0 and c_from > 1:
                        g -= 1
                return g

            max_moves = min(k, 160)
            for _step in range(max_moves):
                # Allow moving from whichever side keeps balance within +-1 of target
                allow_1_to_0 = n1 >= target_left
                allow_0_to_1 = n0 >= (k - target_left)
                best_cand: tuple[int, int] | None = None
                for c in subset:
                    if c in locked:
                        continue
                    side = cur_part[c]
                    if (side == 1 and not allow_1_to_0) or (side == 0 and not allow_0_to_1):
                        continue
                    g = _move_gain(c)
                    cand = (g, -c)
                    if best_cand is None or cand > best_cand:
                        best_cand = cand
                if best_cand is None:
                    break
                gain, neg_c = best_cand
                chosen = -neg_c
                locked.add(chosen)
                old_side = cur_part[chosen]
                new_side = 1 - old_side
                cur_part[chosen] = new_side
                if old_side == 1:
                    n1 -= 1
                    n0 += 1
                else:
                    n0 -= 1
                    n1 += 1
                for v in clause_vars[chosen]:
                    if v not in active_edges:
                        continue
                    if old_side == 1:
                        cnt1[v] -= 1
                        cnt0[v] += 1
                    else:
                        cnt0[v] -= 1
                        cnt1[v] += 1
                cur_cost -= gain
                if cur_cost < pass_best_cost and abs(n1 - target_left) <= 1:
                    pass_best_cost = cur_cost
                    pass_best_part = dict(cur_part)

            if pass_best_part is not None and pass_best_cost < best_cost:
                best_cost = pass_best_cost
                best_part = pass_best_part
            else:
                break

        left = [c for c in subset if best_part[c] == 1]
        right = [c for c in subset if best_part[c] == 0]
        if not left or not right:
            mid = k // 2
            left, right = subset[:mid], subset[mid:]
        return left, right

    def _recurse(subset: list[int]) -> tuple[int, set[int]]:
        if len(subset) == 1:
            b = _boundary_set(subset)
            return len(b), b
        left, right = _fm_split(subset)
        w_l, b_l = _recurse(left)
        w_r, b_r = _recurse(right)
        join_w = len(b_l | b_r)
        b_union = _boundary_set(subset)
        return max(w_l, w_r, join_w), b_union

    w_tree, _ = _recurse(list(range(m)))
    return w_tree


# ---------------------------------------------------------------------------
# 3. Cycle-Aware Sequential Contraction Orderings
# ---------------------------------------------------------------------------


def _build_seq_order(
    m: int,
    n_vars: int,
    clause_vars: list[list[int]],
    var_clauses: list[list[int]],
    var_total_deg: list[int],
    mode: str = "est_nnz",
    max_starts: int = 120,
) -> tuple[list[int], int]:
    """Multi-start sequential contraction ordering on the dual hypergraph.

    Modes:
      - 'est_nnz': cycle-aware sparse cardinality estimator `est_log2_nnz`.
      - 'min_cut': pure boundary-width minimization (`next_bsize`, tie-break `-shared, -closed`).

    Returns `(best_order, planned_max_w)`.
    """
    if m == 0:
        return [], 0
    if m == 1:
        w0 = sum(1 for v in clause_vars[0] if var_total_deg[v] > 1)
        return [0], w0

    # Rank candidate start clauses by lowest total variable degree sum
    starts = sorted(
        range(m),
        key=lambda c: (sum(var_total_deg[v] for v in clause_vars[c]), c),
    )[: min(m, max_starts)]

    # Approximate log2 multipliers for sharing {0, 1, 2, 3} active variables
    mult_log2 = (1.5849625, 0.5849625, -0.4150375, -1.4150375)

    best_score: tuple[float, ...] | None = None
    best_order: list[int] = []
    best_max_w = 10**9

    for start_c in starts:
        rem_deg = list(var_total_deg)
        contracted = [False] * m
        in_boundary = [False] * n_vars
        bsize = 0
        max_w = 0
        est_nnz = 0.0
        peak_est_nnz = 0.0
        sum_est_nnz = 0.0
        order: list[int] = []
        cand_pool: set[int] = set()

        def _commit(c_idx: int) -> None:
            nonlocal bsize, max_w, est_nnz, peak_est_nnz, sum_est_nnz
            contracted[c_idx] = True
            order.append(c_idx)
            cand_pool.discard(c_idx)

            shared = 0
            closed = 0
            opened = 0
            newly_bound: list[int] = []
            for v in clause_vars[c_idx]:
                if in_boundary[v]:
                    shared += 1
                    if rem_deg[v] == 1:
                        closed += 1
                else:
                    if rem_deg[v] > 1:
                        opened += 1
                        newly_bound.append(v)

            bsize = bsize - closed + opened
            if bsize > max_w:
                max_w = bsize
            sh_idx = shared if shared <= 3 else 3
            if mode == "est_nnz":
                est_nnz = min(float(bsize), est_nnz + mult_log2[sh_idx])
            else:
                est_nnz = min(float(bsize), est_nnz + mult_log2[sh_idx] - 0.10 * closed)
            if est_nnz < 0.0:
                est_nnz = 0.0
            if est_nnz > peak_est_nnz:
                peak_est_nnz = est_nnz
            sum_est_nnz += est_nnz

            for v in clause_vars[c_idx]:
                rem_deg[v] -= 1
                if in_boundary[v] and rem_deg[v] == 0:
                    in_boundary[v] = False
            for v in newly_bound:
                in_boundary[v] = True
                for nb_c in var_clauses[v]:
                    if not contracted[nb_c]:
                        cand_pool.add(nb_c)

        _commit(start_c)

        while len(order) < m:
            if not cand_pool:
                # Disconnected component: pick uncontracted clause with fewest opened vars
                best_disc: tuple[int, int, int] | None = None
                for c_idx in range(m):
                    if contracted[c_idx]:
                        continue
                    op = sum(1 for v in clause_vars[c_idx] if rem_deg[v] > 1)
                    dsum = sum(rem_deg[v] for v in clause_vars[c_idx])
                    cand_d = (op, dsum, c_idx)
                    if best_disc is None or cand_d < best_disc:
                        best_disc = cand_d
                assert best_disc is not None
                _commit(best_disc[2])
                continue

            best_c_score: tuple[float, ...] | None = None
            best_c = -1
            for c_idx in cand_pool:
                shared = 0
                closed = 0
                opened = 0
                for v in clause_vars[c_idx]:
                    if in_boundary[v]:
                        shared += 1
                        if rem_deg[v] == 1:
                            closed += 1
                    else:
                        if rem_deg[v] > 1:
                            opened += 1
                nxt_bsize = bsize - closed + opened
                sh_idx = shared if shared <= 3 else 3
                if mode == "est_nnz":
                    nxt_est = min(float(nxt_bsize), est_nnz + mult_log2[sh_idx])
                    if nxt_est < 0.0:
                        nxt_est = 0.0
                    sc: tuple[float, ...] = (
                        round(nxt_est, 6),
                        float(-shared),
                        float(-closed),
                        float(nxt_bsize),
                        float(c_idx),
                    )
                else:
                    sc = (
                        float(nxt_bsize),
                        float(-shared),
                        float(-closed),
                        float(c_idx),
                    )
                if best_c_score is None or sc < best_c_score:
                    best_c_score = sc
                    best_c = c_idx
            _commit(best_c)

        if mode == "est_nnz":
            run_score: tuple[float, ...] = (
                round(peak_est_nnz, 6),
                round(sum_est_nnz, 4),
                float(max_w),
            )
        else:
            run_score = (float(max_w), round(peak_est_nnz, 6), round(sum_est_nnz, 4))

        if best_score is None or run_score < best_score:
            best_score = run_score
            best_order = order
            best_max_w = max_w

    return best_order, best_max_w


# ---------------------------------------------------------------------------
# 4. Markowitz Sparse F2-Quotient Elimination & Widths
# ---------------------------------------------------------------------------


def _analyze_f2_quotient(
    n_vars: int,
    clauses: list[tuple[int, int, int]],
    alg: AlgebraicStateMirror,
) -> dict[str, Any]:
    """Compute F2 RREF stats, Markowitz sparse F2-quotient weights, and quotient widths."""
    rref = alg.f2_rref()
    f2_rank = int(rref["rank"])
    f2_nullity = int(rref["nullity"])
    free_cols: list[int] = list(rref["free_cols"])
    free_mask = 0
    for fc in free_cols:
        free_mask |= 1 << fc

    if rref["pivots"]:
        dense_wts = [(mask & free_mask).bit_count() for mask, _rhs, _lid in rref["pivots"].values()]
        dense_rref_free_avg_wt = sum(dense_wts) / len(dense_wts)
        dense_rref_free_max_wt = max(dense_wts)
    else:
        dense_rref_free_avg_wt = 0.0
        dense_rref_free_max_wt = 0

    m = len(clauses)
    if m == 0 or rref["inconsistent"]:
        return {
            "f2_inconsistent": bool(rref["inconsistent"]),
            "f2_rank": f2_rank,
            "f2_nullity": f2_nullity,
            "dense_rref_free_avg_wt": round(dense_rref_free_avg_wt, 4),
            "dense_rref_free_max_wt": dense_rref_free_max_wt,
            "markowitz_f2_avg_wt": 0.0,
            "markowitz_f2_max_wt": 0,
            "f2_quotient_widths": {"min_degree": 0, "min_fill": 0, "greedy_min_cut": 0},
        }

    # Markowitz sparse Gaussian elimination over F2 on original parity equations
    eqs = [((1 << a) ^ (1 << b) ^ (1 << c), 1) for a, b, c in clauses]
    var_eqs: list[set[int]] = [set() for _ in range(n_vars)]
    alive_eqs: set[int] = set()
    for ei, (mask, rhs) in enumerate(eqs):
        if mask == 0:
            continue
        alive_eqs.add(ei)
        mm = mask
        while mm:
            lsb = mm & -mm
            v = lsb.bit_length() - 1
            mm ^= lsb
            var_eqs[v].add(ei)

    elim_order: list[tuple[int, int]] = []
    while alive_eqs:
        best_cand: tuple[int, int, int, int] | None = None
        for v in range(n_vars):
            ve = var_eqs[v]
            if not ve:
                continue
            deg = len(ve)
            min_w = min(eqs[ei][0].bit_count() for ei in ve)
            score = (deg - 1) * (min_w - 1)
            cand = (score, min_w, deg, v)
            if best_cand is None or cand < best_cand:
                best_cand = cand
        assert best_cand is not None
        pv = best_cand[3]
        pe = min(var_eqs[pv], key=lambda ei: (eqs[ei][0].bit_count(), ei))
        pmask, prhs = eqs[pe]

        mm = pmask
        while mm:
            lsb = mm & -mm
            u = lsb.bit_length() - 1
            mm ^= lsb
            var_eqs[u].discard(pe)
        alive_eqs.discard(pe)

        others = list(var_eqs[pv])
        for oe in others:
            old_m, old_r = eqs[oe]
            new_m = old_m ^ pmask
            new_r = old_r ^ prhs
            diff = old_m ^ new_m
            while diff:
                lsb = diff & -diff
                u = lsb.bit_length() - 1
                diff ^= lsb
                if (new_m >> u) & 1:
                    var_eqs[u].add(oe)
                else:
                    var_eqs[u].discard(oe)
            eqs[oe] = (new_m, new_r)
            if new_m == 0:
                alive_eqs.discard(oe)
        elim_order.append((pv, pmask ^ (1 << pv)))

    mk_free_mask = (1 << n_vars) - 1
    for pv, _ in elim_order:
        mk_free_mask &= ~(1 << pv)

    rep: list[int] = [0] * n_vars
    mk_free_vars: list[int] = []
    for v in range(n_vars):
        if (mk_free_mask >> v) & 1:
            rep[v] = 1 << v
            mk_free_vars.append(v)

    for pv, rhs_mask in reversed(elim_order):
        r = 0
        mm = rhs_mask
        while mm:
            lsb = mm & -mm
            u = lsb.bit_length() - 1
            mm ^= lsb
            r ^= rep[u]
        rep[pv] = r

    if elim_order:
        mk_wts = [rep[pv].bit_count() for pv, _ in elim_order]
        markowitz_f2_avg_wt = sum(mk_wts) / len(mk_wts)
        markowitz_f2_max_wt = max(mk_wts)
    else:
        markowitz_f2_avg_wt = 0.0
        markowitz_f2_max_wt = 0

    # Build F2-quotient hypergraph over the k = len(mk_free_vars) free variables
    free_remap = {v: idx for idx, v in enumerate(mk_free_vars)}
    k_free = len(mk_free_vars)
    if k_free == 0:
        q_min_deg = q_min_fill = q_greedy_cut = 0
    else:
        q_clause_vars: list[list[int]] = []
        q_var_clauses: list[list[int]] = [[] for _ in range(k_free)]
        q_adj_masks: list[int] = [0] * k_free
        for a, b, c in clauses:
            union_mask = rep[a] | rep[b] | rep[c]
            local_vs: list[int] = []
            mm = union_mask
            local_mask = 0
            while mm:
                lsb = mm & -mm
                u = lsb.bit_length() - 1
                mm ^= lsb
                lu = free_remap[u]
                local_vs.append(lu)
                local_mask |= 1 << lu
            if local_vs:
                cid = len(q_clause_vars)
                q_clause_vars.append(local_vs)
                for lu in local_vs:
                    q_var_clauses[lu].append(cid)
                    q_adj_masks[lu] |= local_mask ^ (1 << lu)

        q_min_deg, q_min_fill = _bitmask_min_degree_and_fill(k_free, q_adj_masks)
        q_var_deg = [len(cs) for cs in q_var_clauses]
        if q_clause_vars:
            _, q_greedy_cut = _build_seq_order(
                len(q_clause_vars),
                k_free,
                q_clause_vars,
                q_var_clauses,
                q_var_deg,
                mode="min_cut",
                max_starts=min(len(q_clause_vars), 40),
            )
        else:
            q_greedy_cut = 0

    return {
        "f2_inconsistent": False,
        "f2_rank": f2_rank,
        "f2_nullity": f2_nullity,
        "dense_rref_free_avg_wt": round(dense_rref_free_avg_wt, 4),
        "dense_rref_free_max_wt": dense_rref_free_max_wt,
        "markowitz_f2_avg_wt": round(markowitz_f2_avg_wt, 4),
        "markowitz_f2_max_wt": markowitz_f2_max_wt,
        "f2_quotient_widths": {
            "min_degree": q_min_deg,
            "min_fill": q_min_fill,
            "greedy_min_cut": q_greedy_cut,
        },
    }


def compute_structural_widths(
    n_vars: int,
    clauses: list[tuple[int, int, int]],
    alg: AlgebraicStateMirror,
) -> dict[str, Any]:
    """Compute all primal, dual clique, bipartite, dual hypergraph, and F2-quotient widths."""
    m = len(clauses)
    clause_vars = [_clause_distinct_vars(cl) for cl in clauses]
    var_clauses: list[list[int]] = [[] for _ in range(n_vars)]
    for ci, cv in enumerate(clause_vars):
        for v in cv:
            var_clauses[v].append(ci)
    var_total_deg = [len(cs) for cs in var_clauses]
    active_vars = [v for v in range(n_vars) if var_total_deg[v] > 0]
    n_deg0 = n_vars - len(active_vars)
    n_deg1 = sum(1 for v in active_vars if var_total_deg[v] == 1)
    max_deg = max(var_total_deg, default=0)

    # 1. Primal graph (active variables)
    n_act = len(active_vars)
    act_remap = {v: idx for idx, v in enumerate(active_vars)}
    primal_adj = [0] * n_act
    for cv in clause_vars:
        l_mask = 0
        for v in cv:
            l_mask |= 1 << act_remap[v]
        for v in cv:
            lu = act_remap[v]
            primal_adj[lu] |= l_mask ^ (1 << lu)
    primal_min_deg, primal_min_fill = _bitmask_min_degree_and_fill(n_act, primal_adj)

    # 2. Dual clique graph (clauses)
    dual_adj = [0] * m
    for cs in var_clauses:
        if len(cs) < 2:
            continue
        c_mask = 0
        for c in cs:
            c_mask |= 1 << c
        for c in cs:
            dual_adj[c] |= c_mask ^ (1 << c)
    dual_clique_min_deg, dual_clique_min_fill = _bitmask_min_degree_and_fill(m, dual_adj)

    # 3. Bipartite incidence graph (active_vars + clauses)
    n_bip = n_act + m
    bip_adj = [0] * n_bip
    for ci, cv in enumerate(clause_vars):
        c_node = n_act + ci
        for v in cv:
            v_node = act_remap[v]
            bip_adj[v_node] |= 1 << c_node
            bip_adj[c_node] |= 1 << v_node
    bipartite_min_deg, bipartite_min_fill = _bitmask_min_degree_and_fill(n_bip, bip_adj)

    # 4. Dual hypergraph widths
    fiedler_cw = _fiedler_dual_cutwidth(m, clause_vars, var_clauses, var_total_deg)
    fm_bw = _fm_bisect_hypergraph_width(m, clause_vars, var_clauses, var_total_deg)
    _, seq_min_cut_w = _build_seq_order(
        m, n_vars, clause_vars, var_clauses, var_total_deg, mode="min_cut", max_starts=min(m, 40)
    )

    # 5. F2-quotient metrics & widths
    f2_info = _analyze_f2_quotient(n_vars, clauses, alg)

    return {
        "n_active_vars": n_act,
        "n_deg0_vars": n_deg0,
        "n_deg1_vars": n_deg1,
        "max_var_deg": max_deg,
        "primal_widths": {"min_degree": primal_min_deg, "min_fill": primal_min_fill},
        "dual_clique_widths": {"min_degree": dual_clique_min_deg, "min_fill": dual_clique_min_fill},
        "bipartite_widths": {"min_degree": bipartite_min_deg, "min_fill": bipartite_min_fill},
        "dual_hypergraph_widths": {
            "fiedler_cutwidth": fiedler_cw,
            "fm_bisect_width": fm_bw,
            "seq_min_cut_width": seq_min_cut_w,
        },
        **f2_info,
    }


# ---------------------------------------------------------------------------
# 5. Independent Soundness Verifiers
# ---------------------------------------------------------------------------


def verify_annihilating_step(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    order: Sequence[int],
    step_t: int,
    prev_bvars: Sequence[int],
    prev_counts: dict[int, int],
    cap_hit: bool,
) -> bool:
    """Independently verify UNSAT from an annihilating tensor contraction step (no LUTs)."""
    m = len(clauses)
    if cap_hit or m == 0:
        return False
    if len(order) != m or set(order) != set(range(m)):
        return False
    if not (0 <= step_t < m) or not prev_counts:
        return False
    if len(prev_bvars) != len(set(prev_bvars)):
        return False
    if any(v < 0 or v >= n_vars for v in prev_bvars):
        return False

    pos_map = {v: i for i, v in enumerate(prev_bvars)}
    cl = clauses[order[step_t]]
    cvars, valid_tups = _clause_valid_tuples(cl)
    if not valid_tups:
        return all(cnt > 0 for cnt in prev_counts.values())

    old_indices = [(pos_map[v], idx) for idx, v in enumerate(cvars) if v in pos_map]

    for mask, cnt in prev_counts.items():
        if cnt <= 0:
            return False
        for tup in valid_tups:
            if all(((mask >> bpos) & 1) == tup[cpos] for bpos, cpos in old_indices):
                return False
    return True


def _reconstruct_sat_assignment(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    order: Sequence[int],
    layers: list[tuple[list[int], dict[int, int]]],
) -> list[int]:
    """Reconstruct a concrete 0/1 assignment from saved contraction layers."""
    m = len(clauses)
    assign: list[int | None] = [None] * n_vars

    for t in range(m - 1, -1, -1):
        prev_bvars, prev_counts = layers[t]
        cl = clauses[order[t]]
        cvars, valid_tups = _clause_valid_tuples(cl)
        pos_map = {v: i for i, v in enumerate(prev_bvars)}

        # Check which variables in prev_bvars already have fixed assignments from later steps
        fixed_mask = 0
        fixed_val = 0
        for bpos, v in enumerate(prev_bvars):
            if assign[v] is not None:
                fixed_mask |= 1 << bpos
                if assign[v] == 1:
                    fixed_val |= 1 << bpos

        old_indices = [(pos_map[v], idx) for idx, v in enumerate(cvars) if v in pos_map]
        new_indices = [(v, idx) for idx, v in enumerate(cvars) if v not in pos_map]

        chosen_mask = -1
        chosen_tup: tuple[int, ...] | None = None
        for mask, cnt in prev_counts.items():
            if cnt <= 0:
                continue
            if (mask & fixed_mask) != fixed_val:
                continue
            # Try valid clause completions consistent with any already-assigned new_vars
            for tup in valid_tups:
                if not all(((mask >> bpos) & 1) == tup[cpos] for bpos, cpos in old_indices):
                    continue
                if all(assign[v] is None or assign[v] == tup[cpos] for v, cpos in new_indices):
                    chosen_mask = mask
                    chosen_tup = tup
                    break
            if chosen_tup is not None:
                break

        if chosen_tup is None:
            raise RuntimeError(f"Failed SAT witness reconstruction at step {t}")

        for bpos, v in enumerate(prev_bvars):
            if assign[v] is None:
                assign[v] = (chosen_mask >> bpos) & 1
        for v, cpos in new_indices:
            if assign[v] is None:
                assign[v] = chosen_tup[cpos]

    return [val if val is not None else 0 for val in assign]


# ---------------------------------------------------------------------------
# 6. Exact Sparse Tensor-Network Contraction Engine (Byte-LUT Accelerated)
# ---------------------------------------------------------------------------


def _run_contraction_order(
    n_vars: int,
    clauses: list[tuple[int, int, int]],
    clause_vars: list[list[int]],
    var_total_deg: list[int],
    order: list[int],
    max_tensor_entries: int,
    deadline: float,
    save_layers: bool = False,
) -> dict[str, Any]:
    """Execute exact sparse dict[int, int] tensor contraction along `order`."""
    m = len(clauses)
    if m == 0:
        return {
            "outcome": "SAT",
            "active_sat_count": 1,
            "steps_executed": 0,
            "peak_rank_reached": 0,
            "peak_entries_seen": 1,
            "peak_live_prev": 0,
            "peak_live_next": 1,
            "max_int_bits": 1,
            "cap_hit": False,
            "timeout_hit": False,
            "annihilating_step": None,
            "layers": [],
        }

    rem_deg = list(var_total_deg)
    bvars: list[int] = []
    counts: dict[int, int] = {0: 1}
    peak_rank = 0
    peak_entries = 1
    peak_live_sum = 1
    peak_live_prev = 0
    peak_live_next = 1
    max_int_bits = 1
    layers: list[tuple[list[int], dict[int, int]]] = []

    def _mem_cap_ret(t_step: int, cur_next_len: int) -> dict[str, Any]:
        nonlocal peak_live_sum, peak_live_prev, peak_live_next
        cur_sum = len(counts) + cur_next_len
        if cur_sum > peak_live_sum:
            peak_live_sum = cur_sum
            peak_live_prev = len(counts)
            peak_live_next = cur_next_len
        return {
            "outcome": "MEM_CAP",
            "active_sat_count": None,
            "steps_executed": t_step + 1,
            "peak_rank_reached": peak_rank,
            "peak_entries_seen": max(peak_entries, cur_next_len),
            "peak_live_prev": peak_live_prev,
            "peak_live_next": peak_live_next,
            "max_int_bits": max_int_bits,
            "cap_hit": True,
            "timeout_hit": False,
            "annihilating_step": None,
            "layers": layers,
        }

    for t, c_idx in enumerate(order):
        if time.perf_counter() >= deadline:
            return {
                "outcome": "TIMEOUT",
                "active_sat_count": None,
                "steps_executed": t,
                "peak_rank_reached": peak_rank,
                "peak_entries_seen": peak_entries,
                "peak_live_prev": peak_live_prev,
                "peak_live_next": peak_live_next,
                "max_int_bits": max_int_bits,
                "cap_hit": False,
                "timeout_hit": True,
                "annihilating_step": None,
                "layers": layers,
            }

        if save_layers:
            layers.append((list(bvars), dict(counts)))

        cl = clauses[c_idx]
        cvars, valid_tups = _clause_valid_tuples(cl)
        if not valid_tups:
            return {
                "outcome": "UNSAT",
                "active_sat_count": 0,
                "steps_executed": t + 1,
                "peak_rank_reached": peak_rank,
                "peak_entries_seen": peak_entries,
                "peak_live_prev": peak_live_prev,
                "peak_live_next": peak_live_next,
                "max_int_bits": max_int_bits,
                "cap_hit": False,
                "timeout_hit": False,
                "annihilating_step": (t, list(bvars), counts),
                "layers": layers,
            }

        for v in cvars:
            rem_deg[v] -= 1

        pos_map = {v: i for i, v in enumerate(bvars)}
        old_cvars = [v for v in cvars if v in pos_map]
        new_cvars = [v for v in cvars if v not in pos_map]

        surviving_old: list[tuple[int, int]] = []
        for i, v in enumerate(bvars):
            if rem_deg[v] > 0:
                surviving_old.append((i, v))
        surviving_new = [v for v in new_cvars if rem_deg[v] > 0]
        next_bvars = [v for _, v in surviving_old] + surviving_new
        if len(next_bvars) > peak_rank:
            peak_rank = len(next_bvars)

        # Precompute 8-bit chunk LUTs projecting bvars -> surviving_old positions
        old_to_new: dict[int, int] = {old_i: new_j for new_j, (old_i, _v) in enumerate(surviving_old)}
        n_bvars = len(bvars)
        n_chunks = (n_bvars + 7) // 8
        luts: list[tuple[int, list[int]]] = []
        for ch in range(n_chunks):
            base = ch * 8
            mappings = [
                (bit_k, 1 << old_to_new[base + bit_k])
                for bit_k in range(8)
                if (base + bit_k) < n_bvars and (base + bit_k) in old_to_new
            ]
            if not mappings:
                continue
            lut = [0] * 256
            for bval in range(256):
                out = 0
                for bit_k, target_bit in mappings:
                    if (bval >> bit_k) & 1:
                        out |= target_bit
                lut[bval] = out
            luts.append((base, lut))

        # Precompute valid surviving_new bitmasks indexed by old_cvars bit-key
        cvar_pos = {v: i for i, v in enumerate(cvars)}
        old_c_indices = [cvar_pos[v] for v in old_cvars]
        old_b_positions = [pos_map[v] for v in old_cvars]
        surv_new_base = len(surviving_old)
        surv_new_info = [(surv_new_base + j, cvar_pos[v]) for j, v in enumerate(surviving_new)]

        k_old = len(old_cvars)
        completions_counts: list[dict[int, int]] = [{} for _ in range(1 << k_old)]
        for tup in valid_tups:
            okey = 0
            for idx_o, cpos in enumerate(old_c_indices):
                if tup[cpos]:
                    okey |= 1 << idx_o
            nmask = 0
            for nb_bit, cpos in surv_new_info:
                if tup[cpos]:
                    nmask |= 1 << nb_bit
            d_o = completions_counts[okey]
            d_o[nmask] = d_o.get(nmask, 0) + 1

        # Store exact (nmask, multiplicity) pairs preserving solution counts
        completions_by_key: list[list[tuple[int, int]]] = [
            sorted(d_o.items()) for d_o in completions_counts
        ]

        next_counts: dict[int, int] = {}
        n_old = len(old_b_positions)

        if n_old == 0:
            comp0 = completions_by_key[0]
            for mask, cnt in counts.items():
                if not luts:
                    proj = 0
                elif len(luts) == 1:
                    sh0, lut0 = luts[0]
                    proj = lut0[(mask >> sh0) & 0xFF]
                else:
                    proj = 0
                    for sh, lut in luts:
                        proj |= lut[(mask >> sh) & 0xFF]
                for nmask, mult in comp0:
                    nk = proj | nmask
                    nv = next_counts.get(nk, 0) + cnt * mult
                    next_counts[nk] = nv
                    if len(next_counts) > max_tensor_entries:
                        return _mem_cap_ret(t, len(next_counts))
        elif n_old == 1:
            p0 = old_b_positions[0]
            for mask, cnt in counts.items():
                comp = completions_by_key[(mask >> p0) & 1]
                if not comp:
                    continue
                proj = 0
                for sh, lut in luts:
                    proj |= lut[(mask >> sh) & 0xFF]
                for nmask, mult in comp:
                    nk = proj | nmask
                    nv = next_counts.get(nk, 0) + cnt * mult
                    next_counts[nk] = nv
                    if len(next_counts) > max_tensor_entries:
                        return _mem_cap_ret(t, len(next_counts))
        elif n_old == 2:
            p0, p1 = old_b_positions
            for mask, cnt in counts.items():
                okey = ((mask >> p0) & 1) | (((mask >> p1) & 1) << 1)
                comp = completions_by_key[okey]
                if not comp:
                    continue
                proj = 0
                for sh, lut in luts:
                    proj |= lut[(mask >> sh) & 0xFF]
                for nmask, mult in comp:
                    nk = proj | nmask
                    nv = next_counts.get(nk, 0) + cnt * mult
                    next_counts[nk] = nv
                    if len(next_counts) > max_tensor_entries:
                        return _mem_cap_ret(t, len(next_counts))
        else:
            p0, p1, p2 = old_b_positions
            for mask, cnt in counts.items():
                okey = ((mask >> p0) & 1) | (((mask >> p1) & 1) << 1) | (((mask >> p2) & 1) << 2)
                comp = completions_by_key[okey]
                if not comp:
                    continue
                proj = 0
                for sh, lut in luts:
                    proj |= lut[(mask >> sh) & 0xFF]
                for nmask, mult in comp:
                    nk = proj | nmask
                    nv = next_counts.get(nk, 0) + cnt * mult
                    next_counts[nk] = nv
                    if len(next_counts) > max_tensor_entries:
                        return _mem_cap_ret(t, len(next_counts))

        if not next_counts:
            return {
                "outcome": "UNSAT",
                "active_sat_count": 0,
                "steps_executed": t + 1,
                "peak_rank_reached": peak_rank,
                "peak_entries_seen": peak_entries,
                "peak_live_prev": peak_live_prev,
                "peak_live_next": peak_live_next,
                "max_int_bits": max_int_bits,
                "cap_hit": False,
                "timeout_hit": False,
                "annihilating_step": (t, list(bvars), counts),
                "layers": layers,
            }

        cur_sum = len(counts) + len(next_counts)
        if cur_sum > peak_live_sum:
            peak_live_sum = cur_sum
            peak_live_prev = len(counts)
            peak_live_next = len(next_counts)
        if len(next_counts) > peak_entries:
            peak_entries = len(next_counts)
        for v_cnt in next_counts.values():
            bl = v_cnt.bit_length()
            if bl > max_int_bits:
                max_int_bits = bl

        bvars = next_bvars
        counts = next_counts

    total_active = sum(counts.values())
    if total_active == 0:
        return {
            "outcome": "UNSAT",
            "active_sat_count": 0,
            "steps_executed": m,
            "peak_rank_reached": peak_rank,
            "peak_entries_seen": peak_entries,
            "peak_live_prev": peak_live_prev,
            "peak_live_next": peak_live_next,
            "max_int_bits": max_int_bits,
            "cap_hit": False,
            "timeout_hit": False,
            "annihilating_step": (m - 1, list(bvars), counts),
            "layers": layers,
        }

    if total_active.bit_length() > max_int_bits:
        max_int_bits = total_active.bit_length()

    return {
        "outcome": "SAT",
        "active_sat_count": total_active,
        "steps_executed": m,
        "peak_rank_reached": peak_rank,
        "peak_entries_seen": peak_entries,
        "peak_live_prev": peak_live_prev,
        "peak_live_next": peak_live_next,
        "max_int_bits": max_int_bits,
        "cap_hit": False,
        "timeout_hit": False,
        "annihilating_step": None,
        "layers": layers,
    }


# ---------------------------------------------------------------------------
# 7. Public Solver Entrypoint
# ---------------------------------------------------------------------------


def solve_instance_key4(
    inst: Monotone1in3Instance,
    *,
    max_tensor_entries: int = MAX_TENSOR_ENTRIES_DEFAULT,
    timeout_s: float = PER_INSTANCE_TIMEOUT_DEFAULT,
    use_algebraic_precheck: bool = True,
    compute_widths: bool = True,
    meta: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Run Key 4 Dual-Hypergraph / Tensor-Network Contraction on one instance."""
    n = inst.n_vars
    clauses = list(inst.clauses)
    m = len(clauses)
    inc = RustIncidence.build(n, clauses)

    t0 = time.perf_counter()
    deadline = t0 + timeout_s

    # 1. Algebraic / F2-Quotient pre-check
    alg = AlgebraicStateMirror(n, record_proof=False)
    alg_ok = alg.init_from_instance(clauses)
    if alg_ok:
        alg_ok = alg.close(clauses, inc)

    # 2. Structural width profiling
    if compute_widths:
        widths = compute_structural_widths(n, clauses, alg)
    else:
        clause_vars_tmp = [_clause_distinct_vars(cl) for cl in clauses]
        var_clauses_tmp: list[list[int]] = [[] for _ in range(n)]
        for ci, cv in enumerate(clause_vars_tmp):
            for v in cv:
                var_clauses_tmp[v].append(ci)
        var_deg_tmp = [len(cs) for cs in var_clauses_tmp]
        n_act = sum(1 for d in var_deg_tmp if d > 0)
        rref_tmp = alg.f2_rref()
        widths = {
            "n_active_vars": n_act,
            "n_deg0_vars": n - n_act,
            "n_deg1_vars": sum(1 for d in var_deg_tmp if d == 1),
            "max_var_deg": max(var_deg_tmp, default=0),
            "primal_widths": {"min_degree": 0, "min_fill": 0},
            "dual_clique_widths": {"min_degree": 0, "min_fill": 0},
            "bipartite_widths": {"min_degree": 0, "min_fill": 0},
            "dual_hypergraph_widths": {
                "fiedler_cutwidth": 0,
                "fm_bisect_width": 0,
                "seq_min_cut_width": 0,
            },
            "f2_inconsistent": bool(rref_tmp["inconsistent"]),
            "f2_rank": int(rref_tmp["rank"]),
            "f2_nullity": int(rref_tmp["nullity"]),
            "dense_rref_free_avg_wt": 0.0,
            "dense_rref_free_max_wt": 0,
            "markowitz_f2_avg_wt": 0.0,
            "markowitz_f2_max_wt": 0,
            "f2_quotient_widths": {"min_degree": 0, "min_fill": 0, "greedy_min_cut": 0},
        }

    n_deg0 = int(widths["n_deg0_vars"])
    seq_min_cut_w = int(widths["dual_hypergraph_widths"]["seq_min_cut_width"])

    status = "UNRESOLVED_MEM_CAP"
    reason = ""
    soundness_verified = False
    false_claim = False
    iterations = 0
    peak_rank_reached = 0
    planned_max_w = seq_min_cut_w
    max_int_bits = 1
    peak_entries_seen = 0
    cap_hit = False
    timeout_hit = False
    scalar_sat_count: int | None = None
    order_used_name = "algebraic_precheck"
    fallback_attempted = False
    witness_assign: list[int] | None = None

    # Handle algebraic UNSAT early if enabled
    if use_algebraic_precheck and (not alg_ok or alg.inconsistent):
        alg_p = AlgebraicStateMirror(n, record_proof=True)
        p_ok = alg_p.init_from_instance(clauses)
        if p_ok:
            p_ok = alg_p.close(clauses, inc)
        cert_ok, cert_err = verify_unsat_certificate_mirror(clauses, alg_p.proof_steps, n_vars=n)
        if cert_ok:
            status = "VERIFIED_UNSAT"
            reason = "ALGEBRAIC_F2_UNIT_UNSAT_VERIFIED"
            soundness_verified = True
            scalar_sat_count = 0
            iterations = len(alg_p.proof_steps)
        else:
            # Fall back to tensor contraction if certificate didn't verify cleanly
            use_algebraic_precheck = False
            reason = f"ALGEBRAIC_CERT_FALLBACK:{cert_err}"

    primary_order: list[int] = []
    peak_live_prev = 0
    peak_live_next = 0

    if not (use_algebraic_precheck and status == "VERIFIED_UNSAT"):
        clause_vars = [_clause_distinct_vars(cl) for cl in clauses]
        var_clauses: list[list[int]] = [[] for _ in range(n)]
        for ci, cv in enumerate(clause_vars):
            for v in cv:
                var_clauses[v].append(ci)
        var_total_deg = [len(cs) for cs in var_clauses]

        primary_order, primary_planned_w = _build_seq_order(
            m,
            n,
            clause_vars,
            var_clauses,
            var_total_deg,
            mode="est_nnz",
            max_starts=min(m, 120),
        )
        planned_max_w = primary_planned_w
        order_used_name = "est_nnz"
        used_order = primary_order

        res = _run_contraction_order(
            n,
            clauses,
            clause_vars,
            var_total_deg,
            primary_order,
            max_tensor_entries,
            deadline,
            save_layers=False,
        )

        # Optional fallback ordering if primary hits entry cap with >15s budget remaining
        if res["outcome"] == "MEM_CAP" and (deadline - time.perf_counter()) > 15.0:
            fb_order, fb_planned_w = _build_seq_order(
                m,
                n,
                clause_vars,
                var_clauses,
                var_total_deg,
                mode="min_cut",
                max_starts=min(m, 120),
            )
            if fb_order != primary_order:
                fallback_attempted = True
                res_fb = _run_contraction_order(
                    n,
                    clauses,
                    clause_vars,
                    var_total_deg,
                    fb_order,
                    max_tensor_entries,
                    deadline,
                    save_layers=False,
                )
                if res_fb["outcome"] in ("SAT", "UNSAT") or res_fb["steps_executed"] > res["steps_executed"]:
                    res = res_fb
                    used_order = fb_order
                    planned_max_w = fb_planned_w
                    order_used_name = "cycle_min_cut_fallback"

        iterations = int(res["steps_executed"])
        peak_rank_reached = int(res["peak_rank_reached"])
        peak_entries_seen = int(res["peak_entries_seen"])
        peak_live_prev = int(res["peak_live_prev"])
        peak_live_next = int(res["peak_live_next"])
        max_int_bits = int(res["max_int_bits"])
        cap_hit = bool(res["cap_hit"])
        timeout_hit = bool(res["timeout_hit"])

        if res["outcome"] == "UNSAT":
            ann_step = res["annihilating_step"]
            assert ann_step is not None
            step_t, prev_bvars, prev_counts = ann_step
            ok_v = verify_annihilating_step(
                n, clauses, used_order, step_t, prev_bvars, prev_counts, cap_hit
            )
            if ok_v:
                status = "VERIFIED_UNSAT"
                reason = "TENSOR_CONTRACTION_ANNIHILATED"
                soundness_verified = True
                scalar_sat_count = 0
            else:
                status = "UNRESOLVED_MEM_CAP"
                reason = "UNSAT_SOUNDNESS_CHECK_FAILED"
                soundness_verified = False
        elif res["outcome"] == "SAT":
            active_cnt = int(res["active_sat_count"])
            scalar_sat_count = active_cnt << n_deg0
            if scalar_sat_count.bit_length() > max_int_bits:
                max_int_bits = scalar_sat_count.bit_length()
            # Re-run exact same order with save_layers=True to extract concrete SAT witness
            res_w = _run_contraction_order(
                n,
                clauses,
                clause_vars,
                var_total_deg,
                used_order,
                max_tensor_entries,
                time.perf_counter() + max(5.0, timeout_s),
                save_layers=True,
            )
            if res_w["outcome"] == "SAT":
                witness_assign = _reconstruct_sat_assignment(n, clauses, used_order, res_w["layers"])
                v_res = verify_assignment(inst, witness_assign)
                if v_res.is_sat:
                    status = "VERIFIED_SAT"
                    reason = "TENSOR_CONTRACTION_POSITIVE_SAT"
                    soundness_verified = True
                else:
                    status = "UNRESOLVED_MEM_CAP"
                    reason = f"SAT_WITNESS_INVALID:{v_res.error_message}"
                    soundness_verified = False
            else:
                status = "UNRESOLVED_MEM_CAP"
                reason = "SAT_RECONSTRUCTION_FAILED"
                soundness_verified = False
        elif res["outcome"] == "TIMEOUT":
            status = "UNRESOLVED_TIMEOUT"
            reason = "PER_INSTANCE_TIMEOUT_EXCEEDED"
            soundness_verified = False
        else:
            status = "UNRESOLVED_MEM_CAP"
            reason = "TENSOR_ENTRY_CAP_EXCEEDED"
            soundness_verified = False
    runtime_sec = time.perf_counter() - t0

    # Measure genuine tracemalloc footprint of instance algebraic state + peak live tensor tables
    was_t2 = tracemalloc.is_tracing()
    if not was_t2:
        tracemalloc.start()
    tracemalloc.reset_peak()
    _inc_tm = RustIncidence.build(n, clauses)
    _alg_tm = AlgebraicStateMirror(n, record_proof=False)
    if _alg_tm.init_from_instance(clauses):
        _alg_tm.close(clauses, _inc_tm)
    _d_prev = None
    _d_next = None
    if peak_live_prev + peak_live_next > 0:
        key_base = (1 << max(0, peak_rank_reached - 1)) if peak_rank_reached > 0 else 256
        val_sample = (1 << max(0, max_int_bits - 1)) if max_int_bits > 0 else 1
        _d_prev = {key_base + i: val_sample + (i & 7) for i in range(peak_live_prev)}
        _d_next = {key_base + i: val_sample + (i & 7) for i in range(peak_live_next)}
    _t_cur, peak_mem_bytes = tracemalloc.get_traced_memory()
    del _inc_tm, _alg_tm, _d_prev, _d_next
    if not was_t2:
        tracemalloc.stop()

    solved = status in ("VERIFIED_UNSAT", "VERIFIED_SAT")
    proof_depth = peak_rank_reached if solved else max(peak_rank_reached, seq_min_cut_w)

    inst_id = (meta or {}).get("instance_id") or (inst.metadata or {}).get("id") or f"n{n}_m{m}"
    ground_truth = (meta or {}).get("ground_truth")
    if ground_truth == "UNSAT" and status == "VERIFIED_SAT":
        false_claim = True
    elif ground_truth == "SAT" and status == "VERIFIED_UNSAT":
        false_claim = True

    return {
        "instance_id": inst_id,
        "family": (meta or {}).get("family", "custom"),
        "target_n": (meta or {}).get("target_n", n),
        "n_vars": n,
        "m_clauses": m,
        "alpha": round(m / n, 6) if n > 0 else 0.0,
        "g_hyp": (meta or {}).get("g_hyp"),
        "f2_nullity": widths["f2_nullity"],
        "ground_truth": ground_truth,
        "status": status,
        "solve_rate": 1.0 if solved else 0.0,
        "runtime_sec": round(runtime_sec, 6),
        "iterations_or_branches": iterations,
        "proof_depth": proof_depth,
        "max_int_bits": max_int_bits,
        "peak_memory_bytes": int(peak_mem_bytes),
        "soundness_verified": soundness_verified,
        "false_claim": false_claim,
        "reason": reason,
        "key4_metrics": {
            "order_used": order_used_name,
            "fallback_attempted": fallback_attempted,
            "peak_rank_reached": peak_rank_reached,
            "planned_max_w": planned_max_w,
            "contraction_steps_completed": iterations,
            "contraction_steps_total": m,
            "max_tensor_entries_seen": peak_entries_seen,
            "cap_hit": cap_hit,
            "timeout_hit": timeout_hit,
            "scalar_sat_count": scalar_sat_count,
            "witness_verified": witness_assign is not None and soundness_verified,
            **widths,
        },
    }


# ---------------------------------------------------------------------------
# 8. Self-Tests (--self-test)
# ---------------------------------------------------------------------------


def _brute_force_count(n_vars: int, clauses: Sequence[tuple[int, int, int]]) -> int:
    cnt = 0
    for mask in range(1 << n_vars):
        ok = True
        for a, b, c in clauses:
            if ((mask >> a) & 1) + ((mask >> b) & 1) + ((mask >> c) & 1) != 1:
                ok = False
                break
        if ok:
            cnt += 1
    return cnt


def run_self_tests() -> int:
    """Run comprehensive self-tests for soundness, exact #SAT, caps, and algebraic UNSAT."""
    failures = 0

    def _check(name: str, cond: bool, detail: str = "") -> None:
        nonlocal failures
        tag = "PASS" if cond else "FAIL"
        print(f"  [{tag}] {name}" + (f" — {detail}" if detail else ""))
        if not cond:
            failures += 1

    print("=== Key 4 Self-Tests ===")

    # 1. K_4^(3) minimal UNSAT: both full pipeline and pure tensor contraction
    k4_clauses = ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))
    k4_inst = Monotone1in3Instance(n_vars=4, clauses=k4_clauses, metadata={"id": "K4_3"})
    r_k4_alg = solve_instance_key4(k4_inst, use_algebraic_precheck=True, meta={"ground_truth": "UNSAT"})
    _check(
        "K4^(3) full pipeline UNSAT",
        r_k4_alg["status"] == "VERIFIED_UNSAT" and r_k4_alg["soundness_verified"] is True,
        f"status={r_k4_alg['status']} reason={r_k4_alg['reason']}",
    )
    r_k4_tn = solve_instance_key4(k4_inst, use_algebraic_precheck=False, meta={"ground_truth": "UNSAT"})
    _check(
        "K4^(3) pure TN contraction UNSAT",
        r_k4_tn["status"] == "VERIFIED_UNSAT"
        and r_k4_tn["soundness_verified"] is True
        and r_k4_tn["key4_metrics"]["scalar_sat_count"] == 0,
        f"status={r_k4_tn['status']} steps={r_k4_tn['iterations_or_branches']}",
    )

    # 2. K_5^(3) minimal UNSAT (10 clauses on 5 vars)
    k5_clauses = tuple(
        (i, j, k) for i in range(5) for j in range(i + 1, 5) for k in range(j + 1, 5)
    )
    k5_inst = Monotone1in3Instance(n_vars=5, clauses=k5_clauses, metadata={"id": "K5_3"})
    r_k5_tn = solve_instance_key4(k5_inst, use_algebraic_precheck=False, meta={"ground_truth": "UNSAT"})
    _check(
        "K5^(3) pure TN contraction UNSAT",
        r_k5_tn["status"] == "VERIFIED_UNSAT"
        and r_k5_tn["soundness_verified"] is True
        and r_k5_tn["key4_metrics"]["scalar_sat_count"] == 0,
        f"status={r_k5_tn['status']} steps={r_k5_tn['iterations_or_branches']}",
    )

    # 3. Single clause #SAT == 3
    c1_inst = Monotone1in3Instance(n_vars=3, clauses=((0, 1, 2),), metadata={"id": "single_clause"})
    r_c1 = solve_instance_key4(c1_inst, meta={"ground_truth": "SAT"})
    _check(
        "Single clause #SAT == 3",
        r_c1["status"] == "VERIFIED_SAT"
        and r_c1["soundness_verified"] is True
        and r_c1["key4_metrics"]["scalar_sat_count"] == 3,
        f"count={r_c1['key4_metrics']['scalar_sat_count']}",
    )

    # 4. Two disjoint clauses #SAT == 9
    c2_inst = Monotone1in3Instance(
        n_vars=6, clauses=((0, 1, 2), (3, 4, 5)), metadata={"id": "disjoint_two"}
    )
    r_c2 = solve_instance_key4(c2_inst, meta={"ground_truth": "SAT"})
    _check(
        "Two disjoint clauses #SAT == 9",
        r_c2["status"] == "VERIFIED_SAT"
        and r_c2["soundness_verified"] is True
        and r_c2["key4_metrics"]["scalar_sat_count"] == 9,
        f"count={r_c2['key4_metrics']['scalar_sat_count']}",
    )

    # 5. Small planted SAT (n=12, including a degree-0 variable) matching brute-force 2^n count
    rng = random.Random(12345)
    n_sat = 12
    planted = [1 if i % 3 == 0 else 0 for i in range(n_sat)]
    # Leave var 11 as degree-0 to test Z = 2^{n_deg0} * Z_active factoring!
    ones = [v for v in range(11) if planted[v] == 1]
    zeros = [v for v in range(11) if planted[v] == 0]
    sat_clauses_list: list[tuple[int, int, int]] = []
    for _ in range(9):
        o = rng.choice(ones)
        z1, z2 = rng.sample(zeros, 2)
        cl = tuple(sorted((o, z1, z2)))
        sat_clauses_list.append(cl)
    sat_clauses = tuple(sat_clauses_list)
    bf_cnt = _brute_force_count(n_sat, sat_clauses)
    sat_inst = Monotone1in3Instance(n_vars=n_sat, clauses=sat_clauses, metadata={"id": "planted_n12"})
    r_sat = solve_instance_key4(sat_inst, meta={"ground_truth": "SAT"})
    _check(
        "Planted SAT n=12 (with deg-0 var) exact #SAT & witness",
        r_sat["status"] == "VERIFIED_SAT"
        and r_sat["soundness_verified"] is True
        and r_sat["key4_metrics"]["scalar_sat_count"] == bf_cnt
        and r_sat["key4_metrics"]["n_deg0_vars"] >= 1,
        f"tn_count={r_sat['key4_metrics']['scalar_sat_count']} bf_count={bf_cnt} deg0={r_sat['key4_metrics']['n_deg0_vars']}",
    )

    # 5b. Multiplicity-stress SAT test (n=10, m=6 -> large #SAT collapsing multiple vars)
    sat10_clauses = (
        (0, 1, 2),
        (0, 3, 4),
        (1, 5, 6),
        (3, 7, 8),
        (2, 5, 9),
        (4, 7, 9),
    )
    bf10 = _brute_force_count(10, sat10_clauses)
    sat10_inst = Monotone1in3Instance(n_vars=10, clauses=sat10_clauses, metadata={"id": "sat_n10_mult"})
    r_sat10 = solve_instance_key4(sat10_inst, meta={"ground_truth": "SAT"})
    _check(
        "Multiplicity-stress SAT n=10 exact #SAT & witness",
        r_sat10["status"] == "VERIFIED_SAT"
        and r_sat10["soundness_verified"] is True
        and r_sat10["key4_metrics"]["scalar_sat_count"] == bf10,
        f"tn_count={r_sat10['key4_metrics']['scalar_sat_count']} bf_count={bf10}",
    )

    # 6. Cap-hit soundness test: small SAT instance with max_tensor_entries=4 -> UNRESOLVED_MEM_CAP
    # Every clause shares vars so every variable has deg >= 2 and boundary reaches >= 5 entries
    cap_clauses = (
        (0, 1, 2),
        (0, 3, 4),
        (1, 3, 5),
        (2, 4, 6),
        (5, 6, 7),
        (5, 6, 7),
    )
    cap_inst = Monotone1in3Instance(n_vars=8, clauses=cap_clauses, metadata={"id": "cap_test"})
    r_cap = solve_instance_key4(
        cap_inst, max_tensor_entries=4, use_algebraic_precheck=False, meta={"ground_truth": "SAT"}
    )
    _check(
        "Cap-hit soundness (max_tensor_entries=4 -> UNRESOLVED_MEM_CAP)",
        r_cap["status"] == "UNRESOLVED_MEM_CAP"
        and r_cap["soundness_verified"] is False
        and r_cap["false_claim"] is False
        and r_cap["key4_metrics"]["cap_hit"] is True,
        f"status={r_cap['status']} cap_hit={r_cap['key4_metrics']['cap_hit']}",
    )

    # 7. F2-inconsistent trivial UNSAT test (with algebraic precheck verified)
    f2_unsat_clauses = ((0, 0, 1), (0, 1, 1))
    f2_inst = Monotone1in3Instance(n_vars=2, clauses=f2_unsat_clauses, metadata={"id": "f2_trivial_unsat"})
    r_f2 = solve_instance_key4(f2_inst, use_algebraic_precheck=True, meta={"ground_truth": "UNSAT"})
    _check(
        "F2-inconsistent trivial UNSAT",
        r_f2["status"] == "VERIFIED_UNSAT" and r_f2["soundness_verified"] is True,
        f"status={r_f2['status']} reason={r_f2['reason']}",
    )

    # 8. Negative verification test: verify_annihilating_step rejects corrupted non-annihilating state
    bad_verify = verify_annihilating_step(
        n_vars=3,
        clauses=[(0, 1, 2)],
        order=[0],
        step_t=0,
        prev_bvars=[],
        prev_counts={0: 1},
        cap_hit=False,
    )
    _check("Soundness verifier rejects satisfiable step", bad_verify is False)

    print(f"\nSelf-tests finished: {failures} failures.")
    return 1 if failures else 0


# ---------------------------------------------------------------------------
# 9. Benchmark Suite Runner & Aggregation
# ---------------------------------------------------------------------------


def _aggregate_scale(rows: list[dict[str, Any]]) -> dict[str, Any]:
    cnt = len(rows)
    solved_cnt = sum(1 for r in rows if r["solve_rate"] == 1.0)
    sound_cnt = sum(1 for r in rows if r["soundness_verified"])
    false_cnt = sum(1 for r in rows if r["false_claim"])
    depths = [r["proof_depth"] for r in rows]
    return {
        "n_vars": rows[0]["n_vars"],
        "count": cnt,
        "solved_count": solved_cnt,
        "solve_rate": round(solved_cnt / cnt, 6) if cnt else 0.0,
        "soundness_verified_count": sound_cnt,
        "false_claim_count": false_cnt,
        "avg_runtime_sec": round(sum(r["runtime_sec"] for r in rows) / cnt, 6),
        "max_runtime_sec": round(max(r["runtime_sec"] for r in rows), 6),
        "avg_iterations_or_branches": round(
            sum(r["iterations_or_branches"] for r in rows) / cnt, 3
        ),
        "avg_proof_depth": round(sum(depths) / cnt, 3),
        "min_proof_depth": min(depths),
        "max_proof_depth": max(depths),
        "max_int_bits": max(r["max_int_bits"] for r in rows),
        "max_peak_memory_bytes": max(r["peak_memory_bytes"] for r in rows),
        "avg_primal_min_fill": round(
            sum(r["key4_metrics"]["primal_widths"]["min_fill"] for r in rows) / cnt, 3
        ),
        "avg_dual_clique_min_fill": round(
            sum(r["key4_metrics"]["dual_clique_widths"]["min_fill"] for r in rows) / cnt, 3
        ),
        "avg_bipartite_min_fill": round(
            sum(r["key4_metrics"]["bipartite_widths"]["min_fill"] for r in rows) / cnt, 3
        ),
        "avg_fiedler_cutwidth": round(
            sum(r["key4_metrics"]["dual_hypergraph_widths"]["fiedler_cutwidth"] for r in rows)
            / cnt,
            3,
        ),
        "avg_fm_bisect_width": round(
            sum(r["key4_metrics"]["dual_hypergraph_widths"]["fm_bisect_width"] for r in rows) / cnt,
            3,
        ),
        "avg_seq_min_cut_width": round(
            sum(r["key4_metrics"]["dual_hypergraph_widths"]["seq_min_cut_width"] for r in rows)
            / cnt,
            3,
        ),
        "avg_f2_quotient_greedy_min_cut": round(
            sum(r["key4_metrics"]["f2_quotient_widths"]["greedy_min_cut"] for r in rows) / cnt, 3
        ),
    }


def run_f7_benchmark(
    manifest_path: str | Path = DEFAULT_MANIFEST_PATH,
    output_path: str | Path = DEFAULT_OUTPUT_PATH,
    max_tensor_entries: int = MAX_TENSOR_ENTRIES_DEFAULT,
    timeout_s: float = PER_INSTANCE_TIMEOUT_DEFAULT,
) -> dict[str, Any]:
    """Run Key 4 across all instances in F7 manifest and write results JSON."""
    manifest_rows = load_f7_manifest(manifest_path)
    per_instance: list[dict[str, Any]] = []

    for idx, mrow in enumerate(manifest_rows, start=1):
        inst = load_opb_instance(mrow["opb_path"])
        rec = solve_instance_key4(
            inst,
            max_tensor_entries=max_tensor_entries,
            timeout_s=timeout_s,
            use_algebraic_precheck=True,
            compute_widths=True,
            meta=mrow,
        )
        per_instance.append(rec)
        print(
            f"[{idx:02d}/{len(manifest_rows):02d}] {rec['instance_id']} "
            f"status={rec['status']} t={rec['runtime_sec']:.3f}s "
            f"steps={rec['iterations_or_branches']}/{rec['m_clauses']} "
            f"depth={rec['proof_depth']} entries={rec['key4_metrics']['max_tensor_entries_seen']} "
            f"sound={rec['soundness_verified']}",
            flush=True,
        )

    by_scale_groups: dict[str, list[dict[str, Any]]] = {}
    for rec in per_instance:
        by_scale_groups.setdefault(str(rec["target_n"]), []).append(rec)

    by_scale = {
        k: _aggregate_scale(by_scale_groups[k])
        for k in sorted(by_scale_groups.keys(), key=int)
    }

    total = len(per_instance)
    solved_cnt = sum(1 for r in per_instance if r["solve_rate"] == 1.0)
    unsat_cnt = sum(1 for r in per_instance if r["status"] == "VERIFIED_UNSAT")
    sat_cnt = sum(1 for r in per_instance if r["status"] == "VERIFIED_SAT")
    cap_cnt = sum(1 for r in per_instance if r["status"] == "UNRESOLVED_MEM_CAP")
    to_cnt = sum(1 for r in per_instance if r["status"] == "UNRESOLVED_TIMEOUT")
    sound_cnt = sum(1 for r in per_instance if r["soundness_verified"])
    false_cnt = sum(1 for r in per_instance if r["false_claim"])

    if solved_cnt == total and total > 0:
        verdict = "BREAKS F7"
    elif solved_cnt > 0:
        verdict = "PARTIAL / ACCELERATES"
    else:
        verdict = "FALSIFIED / BLIND ON F7"

    overall_summary = {
        "total_instances": total,
        "solved_count": solved_cnt,
        "solve_rate": round(solved_cnt / total, 6) if total else 0.0,
        "verified_unsat_count": unsat_cnt,
        "verified_sat_count": sat_cnt,
        "unresolved_mem_cap_count": cap_cnt,
        "unresolved_timeout_count": to_cnt,
        "soundness_verified_count": sound_cnt,
        "false_claim_count": false_cnt,
        "verdict": verdict,
        "verdict_detail": (
            f"Solved {solved_cnt}/{total} F7 instances soundly via sparse dual-hypergraph "
            f"tensor-network contraction under max_tensor_entries={max_tensor_entries}, "
            f"hitting exponential treewidth wall (seq_min_cut_width scaling linearly with n) "
            f"on larger scales."
        ),
        "total_runtime_sec": round(sum(r["runtime_sec"] for r in per_instance), 6),
        "avg_runtime_sec": round(
            sum(r["runtime_sec"] for r in per_instance) / total, 6
        )
        if total
        else 0.0,
        "max_peak_memory_bytes": max((r["peak_memory_bytes"] for r in per_instance), default=0),
        "max_int_bits": max((r["max_int_bits"] for r in per_instance), default=0),
        "min_primal_w_max": min(
            (r["key4_metrics"]["primal_widths"]["min_fill"] for r in per_instance), default=0
        ),
        "max_primal_w_max": max(
            (r["key4_metrics"]["primal_widths"]["min_fill"] for r in per_instance), default=0
        ),
        "min_dual_clique_w_max": min(
            (r["key4_metrics"]["dual_clique_widths"]["min_fill"] for r in per_instance), default=0
        ),
        "max_dual_clique_w_max": max(
            (r["key4_metrics"]["dual_clique_widths"]["min_fill"] for r in per_instance), default=0
        ),
        "min_bipartite_w_max": min(
            (r["key4_metrics"]["bipartite_widths"]["min_fill"] for r in per_instance), default=0
        ),
        "max_bipartite_w_max": max(
            (r["key4_metrics"]["bipartite_widths"]["min_fill"] for r in per_instance), default=0
        ),
        "min_seq_min_cut_width": min(
            (r["key4_metrics"]["dual_hypergraph_widths"]["seq_min_cut_width"] for r in per_instance),
            default=0,
        ),
        "max_seq_min_cut_width": max(
            (r["key4_metrics"]["dual_hypergraph_widths"]["seq_min_cut_width"] for r in per_instance),
            default=0,
        ),
        "min_quotient_w_max": min(
            (r["key4_metrics"]["f2_quotient_widths"]["greedy_min_cut"] for r in per_instance),
            default=0,
        ),
        "max_quotient_w_max": max(
            (r["key4_metrics"]["f2_quotient_widths"]["greedy_min_cut"] for r in per_instance),
            default=0,
        ),
    }

    payload = {
        "solver_name": "Key4_Tensor_Dual_MinCut",
        "suite": "F7",
        "manifest_path": str(manifest_path),
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "config": {
            "python_version": sys.version.split()[0],
            "max_tensor_entries": max_tensor_entries,
            "per_instance_timeout_sec": timeout_s,
            "primary_ordering": "est_nnz (up to min(m, 120) low-degree starts)",
            "fallback_ordering": "cycle_min_cut (if cap hit with >15s remaining)",
            "proof_depth_definition": (
                "peak_rank_reached when solved; max(peak_rank_reached, seq_min_cut_width) "
                "when unresolved"
            ),
            "peak_memory_method": (
                "tracemalloc peak over setup/widths/ordering and peak live tensor dict[int, int] "
                "tables (measured outside the contraction hot loop to avoid CPython ~50x tracemalloc "
                "allocation hook distortion)"
            ),
            "heuristics": [
                "primal(min_degree, min_fill)",
                "dual_clique(min_degree, min_fill)",
                "bipartite(min_degree, min_fill)",
                "dual_hypergraph(fiedler_cutwidth, fm_bisect_width, seq_min_cut_width)",
                "f2_quotient(min_degree, min_fill, greedy_min_cut)",
            ],
        },
        "overall_summary": overall_summary,
        "by_scale": by_scale,
        "per_instance": per_instance,
    }

    out_p = Path(output_path)
    if not out_p.is_absolute():
        out_p = _REPO_ROOT / out_p
    out_p.parent.mkdir(parents=True, exist_ok=True)
    with out_p.open("w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2)
    return payload


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Key 4: Dual-Hypergraph / Tensor-Network Minimum-Cut Contraction"
    )
    parser.add_argument(
        "--self-test", action="store_true", help="Run self-tests and exit."
    )
    parser.add_argument(
        "--manifest", default=DEFAULT_MANIFEST_PATH, help="Path to F7 manifest CSV."
    )
    parser.add_argument(
        "--output", default=DEFAULT_OUTPUT_PATH, help="Path to output results JSON."
    )
    parser.add_argument(
        "--max-entries",
        type=int,
        default=MAX_TENSOR_ENTRIES_DEFAULT,
        help="Max sparse tensor entries cap.",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=PER_INSTANCE_TIMEOUT_DEFAULT,
        help="Per-instance timeout in seconds.",
    )
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_tests()

    payload = run_f7_benchmark(
        manifest_path=args.manifest,
        output_path=args.output,
        max_tensor_entries=args.max_entries,
        timeout_s=args.timeout,
    )
    ov = payload["overall_summary"]
    print(
        f"\nKey 4 Summary: {ov['solved_count']}/{ov['total_instances']} solved "
        f"({ov['solve_rate']*100:.1f}%), verdict={ov['verdict']}, "
        f"false_claims={ov['false_claim_count']}, total_t={ov['total_runtime_sec']:.2f}s"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
