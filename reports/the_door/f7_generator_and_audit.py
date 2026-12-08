#!/opt/homebrew/bin/python3.11
"""Milestone 1 (`F7` Locked Vault Generator & Complete Audit) for Paper III (*The Door*).

Generates the `F7-rand` benchmark suite in `benchmarks/f7/`:
  - `benchmarks/f7/opb/<instance_id>.opb`
  - `benchmarks/f7/dimacs/<instance_id>.cnf`
  - `benchmarks/f7/manifest.csv`

And certifies every instance in `reports/the_door/f7_audit.json`:
  - Pure 1-in-3 hygiene (3 distinct vars/clause, 0 duplicate clauses, 0 Schaefer anchors)
  - High hypergraph girth `g_hyp >= 6` (`g_bip >= 12`), `omega(G_excl) == 3`, `k4_cliques_count == 0`
  - Consistent F2 linear system `L(F)` (`rank == m`, `nullity == n - m > 0`, `root_consts == 0`, `root_equiv_pairs == 0`)
  - Odd-Boundary Non-Isotropy (`L2_null == 0`)
  - Three-oracle UNSAT certification (`Cadical195`, `/opt/homebrew/bin/cryptominisat5`, `z3.Solver` `PbEq`)
  - Dense Quotient `PC_2(F2)` & `PC_3(F2)` blindness (`PC2_ref == False, nL2 == 0, PC3_ref == False, nL3 == 0`)
  - Full Layer 2.8 Mirror blindness (`run_layer28_mirror` -> `UNRESOLVED`, `flp_elims == 0`, `steps == 0`, `cp_forced_units == 0`)
  - 2-core, exact Hall subset expansion (Farey binary search), small-subset connected expansion, and `fle_max_cascade`

Pure Python 3.11 stdlib + `pysat` (`Cadical195`) + `z3` + `/opt/homebrew/bin/cryptominisat5`.
"""

from __future__ import annotations

from collections import deque
import csv
from fractions import Fraction
from itertools import combinations
import json
from math import comb
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import threading
import time
from typing import Any, Sequence

from pysat.formula import CNF
from pysat.solvers import Cadical195
import z3

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
_SRC_DIR = _REPO_ROOT / "src"
if str(_SRC_DIR) not in sys.path:
    sys.path.insert(0, str(_SRC_DIR))
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from monotone_1in3.instance import Monotone1in3Instance  # noqa: E402
from layer28_mirror import (  # noqa: E402
    AlgebraicStateMirror,
    RustIncidence,
    load_f7_manifest,
    load_opb_instance,
    run_cutting_planes_dual,
    run_layer28_mirror,
)

BENCH_F7_DIR = _REPO_ROOT / "benchmarks" / "f7"
OPB_DIR = BENCH_F7_DIR / "opb"
CNF_DIR = BENCH_F7_DIR / "dimacs"
MANIFEST_PATH = BENCH_F7_DIR / "manifest.csv"
AUDIT_JSON_PATH = _THIS_DIR / "f7_audit.json"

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

# Scales & blueprint parameters: (target_n, m_candidates, max_deg, count, base_seed)
SCALE_SPECS: list[tuple[int, list[int], int, int, int]] = [
    (120, [94], 10, 4, 120000),
    (180, [144, 143, 142, 141], 8, 4, 180000),
    (250, [198, 199, 197, 196, 195], 8, 4, 250000),
    (350, [276, 277, 278, 275, 274, 273], 8, 4, 350000),
    (500, [400, 399, 398], 8, 4, 500000),
]

ORACLE_TIMEOUT_S = 90.0
LAYER28_TIMEOUT_S = 120.0


# ---------------------------------------------------------------------------
# 1. Hypergraph Girth, Packing Sampler, and 2-Core
# ---------------------------------------------------------------------------


def compute_hypergraph_girth_and_bip(
    n_vars: int, clauses: Sequence[tuple[int, int, int]]
) -> tuple[int, int]:
    """Return exact `(g_hyp, g_bip)` via BFS on the clause-variable bipartite incidence graph."""
    m = len(clauses)
    for a, b, c in clauses:
        if a == b or b == c or a == c:
            return 1, 2
    n_nodes = n_vars + m
    adj: list[list[int]] = [[] for _ in range(n_nodes)]
    for ci, (a, b, c) in enumerate(clauses):
        cn = n_vars + ci
        adj[cn].extend((a, b, c))
        adj[a].append(cn)
        adj[b].append(cn)
        adj[c].append(cn)

    best_bip = 10**9
    for start in range(n_vars, n_nodes):
        dist = [-1] * n_nodes
        parent = [-1] * n_nodes
        dist[start] = 0
        q = deque([start])
        while q:
            u = q.popleft()
            if 2 * dist[u] + 1 >= best_bip:
                continue
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cyc = dist[u] + dist[v] + 1
                    if cyc < best_bip:
                        best_bip = cyc
    if best_bip >= 10**9:
        return 999, 1998
    return best_bip // 2, best_bip


def _primal_ball_contains(
    adj: list[list[int]],
    src: int,
    targets: tuple[int, ...],
    max_radius: int,
) -> bool:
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


def sample_high_girth_clauses(
    n: int,
    m: int,
    target_g: int,
    seed: int,
    max_deg: int,
    trial_factor: int = 300,
) -> list[tuple[int, int, int]] | None:
    """Sample `m` distinct 3-clauses over `n` vars with `deg <= max_deg` and girth >= `target_g`."""
    rng = random.Random(seed)
    clauses: list[tuple[int, int, int]] = []
    pair_used: set[tuple[int, int]] = set()
    adj: list[list[int]] = [[] for _ in range(n)]
    deg = [0] * n
    max_radius = target_g - 2

    trials = 0
    max_trials = m * trial_factor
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
    return clauses


def compute_hypergraph_2core(
    n_vars: int, clauses: Sequence[tuple[int, int, int]]
) -> dict[str, Any]:
    """Iteratively peel degree <= 1 variables and incident clauses."""
    m = len(clauses)
    deg = [0] * n_vars
    var_to_clauses: list[list[int]] = [[] for _ in range(n_vars)]
    for ci, (a, b, c) in enumerate(clauses):
        for v in {a, b, c}:
            deg[v] += 1
            var_to_clauses[v].append(ci)

    alive_c = [True] * m
    q: deque[int] = deque(v for v in range(n_vars) if deg[v] <= 1 and deg[v] > 0)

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
        "alpha_2core": round(e_cnt / v_cnt, 6) if v_cnt > 0 else 0.0,
    }


# ---------------------------------------------------------------------------
# 2. Exact F2 RREF, Exterior Algebra Lambda^2, and Dense Quotient PC_d(F2)
# ---------------------------------------------------------------------------


def solve_f2_rref(
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
    restriction: dict[int, int] | None = None,
) -> tuple[bool, int, list[int], list[int], int, int]:
    """Compute exact RREF of L(F|_rho) over F2.

    Returns `(consistent, rank, free_vars, expr_masks, root_consts, root_equiv_pairs)`.
    """
    pivots: dict[int, int] = {}
    inconsistent = False

    def add_row(row: int) -> None:
        nonlocal inconsistent
        cur = row
        for pc, prow in pivots.items():
            if (cur >> pc) & 1:
                cur ^= prow
        var_part = cur & ((1 << n_vars) - 1)
        if var_part == 0:
            if (cur >> n_vars) & 1:
                inconsistent = True
            return
        lsb = var_part & -var_part
        pcol = lsb.bit_length() - 1
        for pc in list(pivots.keys()):
            if (pivots[pc] >> pcol) & 1:
                pivots[pc] ^= cur
        pivots[pcol] = cur

    for a, b, c in clauses:
        add_row((1 << a) ^ (1 << b) ^ (1 << c) ^ (1 << n_vars))
    if restriction:
        for v, val in restriction.items():
            add_row((1 << v) ^ ((val & 1) << n_vars))

    if inconsistent:
        return False, len(pivots), [], [], 0, 0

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

    var_mask = (1 << k) - 1
    root_consts = sum(1 for v in range(n_vars) if (expr_masks[v] & var_mask) == 0)
    buckets: dict[int, int] = {}
    for v in range(n_vars):
        hm = expr_masks[v] & var_mask
        if hm != 0:
            buckets[hm] = buckets.get(hm, 0) + 1
    root_equiv_pairs = sum(cnt * (cnt - 1) // 2 for cnt in buckets.values() if cnt >= 2)

    return True, len(pivots), free_vars, expr_masks, root_consts, root_equiv_pairs


def omega_bivector_mask(k: int, mask_a: int, mask_b: int) -> int:
    """Compute bitmask of l_a_hom ^ l_b_hom in Lambda^2(F2^k)."""
    var_mask = (1 << k) - 1
    a = mask_a & var_mask
    b = mask_b & var_mask
    ta = [i for i in range(k) if (a >> i) & 1]
    tb = [j for j in range(k) if (b >> j) & 1]
    res = 0
    for i in ta:
        for j in tb:
            if i == j:
                continue
            u, v = (i, j) if i < j else (j, i)
            idx = u * k - (u * (u + 1)) // 2 + (v - u - 1)
            res ^= 1 << idx
    return res


def compute_lambda2_rank(
    k: int, expr_masks: Sequence[int], clauses: Sequence[tuple[int, int, int]]
) -> dict[str, int]:
    """Compute exact rank of {omega_C} in Lambda^2(F2^k)."""
    pivots: dict[int, int] = {}
    zero_omegas = 0
    for a, b, _c in clauses:
        w = omega_bivector_mask(k, expr_masks[a], expr_masks[b])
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
        "zero_omegas": zero_omegas,
    }


class QuotientPCEngine:
    """Exact Dense Quotient PC_d(F2) over F2[z_0..z_{k-1}] / <z_j^2 - z_j>."""

    def __init__(self, k_vars: int, max_deg: int) -> None:
        self.k = k_vars
        self.d = max_deg
        self.monomials: list[tuple[int, ...]] = []
        self.mon_to_idx: dict[tuple[int, ...], int] = {}
        self.deg_end: list[int] = []

        for deg in range(max_deg + 1):
            for mon in combinations(range(k_vars), deg):
                idx = len(self.monomials)
                self.monomials.append(mon)
                self.mon_to_idx[mon] = idx
            self.deg_end.append(len(self.monomials))

        self.num_mons = len(self.monomials)
        self.n_low = self.deg_end[max_deg - 1] if max_deg >= 1 else 0
        self.mul_table: list[list[int]] = [[0] * self.n_low for _ in range(k_vars)]
        for idx in range(self.n_low):
            mon = self.monomials[idx]
            for v in range(k_vars):
                if v in mon:
                    self.mul_table[v][idx] = idx
                else:
                    nm = tuple(sorted(mon + (v,)))
                    self.mul_table[v][idx] = self.mon_to_idx[nm]

    def mul_linear_forms(self, mask1: int, mask2: int) -> int:
        terms1 = [j for j in range(self.k) if (mask1 >> j) & 1]
        c1 = (mask1 >> self.k) & 1
        terms2 = [j for j in range(self.k) if (mask2 >> j) & 1]
        c2 = (mask2 >> self.k) & 1

        res = 0
        if c1 and c2:
            res ^= 1
        if c1:
            for j in terms2:
                res ^= 1 << (1 + j)
        if c2:
            for j in terms1:
                res ^= 1 << (1 + j)
        for i in terms1:
            for j in terms2:
                if i == j:
                    res ^= 1 << (1 + i)
                else:
                    a, b = (i, j) if i < j else (j, i)
                    res ^= 1 << self.mon_to_idx[(a, b)]
        return res

    def mul_var(self, poly: int, v: int) -> int:
        res = 0
        row = self.mul_table[v]
        p = poly
        while p:
            lsb = p & -p
            idx = lsb.bit_length() - 1
            res ^= 1 << row[idx]
            p ^= lsb
        return res

    def run_from_expr_masks(
        self, expr_masks: Sequence[int], clauses: Sequence[tuple[int, int, int]]
    ) -> dict[str, Any]:
        basis: dict[int, int] = {}
        queue: deque[int] = deque()
        refuted = False

        def insert(poly: int) -> None:
            nonlocal refuted
            cur = poly
            while cur:
                lead = cur.bit_length() - 1
                piv = basis.get(lead)
                if piv is None:
                    basis[lead] = cur
                    if lead == 0:
                        refuted = True
                    elif lead < self.n_low:
                        queue.append(cur)
                    return
                cur ^= piv

        for a, b, _c in clauses:
            q = self.mul_linear_forms(expr_masks[a], expr_masks[b])
            if q:
                insert(q)

        while queue and not refuted:
            p = queue.popleft()
            for v in range(self.k):
                insert(self.mul_var(p, v))
                if refuted:
                    break

        new_lin_dim = sum(1 for lead in basis if 1 <= lead < self.deg_end[1])
        return {
            "refuted": refuted,
            "new_lin_dim": new_lin_dim,
            "basis_size": len(basis),
            "total_mons": self.num_mons,
        }


_PC_ENGINE_CACHE: dict[tuple[int, int], QuotientPCEngine] = {}


def get_pc_engine(k: int, deg: int) -> QuotientPCEngine:
    key = (k, deg)
    eng = _PC_ENGINE_CACHE.get(key)
    if eng is None:
        eng = QuotientPCEngine(k, deg)
        _PC_ENGINE_CACHE[key] = eng
    return eng


# ---------------------------------------------------------------------------
# 3. Exclusion Graph Cliques, Hall Expansion, and Connected Expansion
# ---------------------------------------------------------------------------


def analyze_g_excl_cliques(
    n: int, clauses: Sequence[tuple[int, int, int]]
) -> dict[str, int]:
    """Compute exact `omega(G_excl)` and `k4_cliques_count` via Bron-Kerbosch with pivoting."""
    adj = [set() for _ in range(n)]
    for a, b, c in clauses:
        uniq = sorted({a, b, c})
        for i in range(len(uniq)):
            for j in range(i + 1, len(uniq)):
                u, v = uniq[i], uniq[j]
                adj[u].add(v)
                adj[v].add(u)

    k4_count = 0
    for u in range(n):
        nu = {v for v in adj[u] if v > u}
        for v in nu:
            common_uv = nu & adj[v]
            for w in common_uv:
                if w > v:
                    k4_count += sum(1 for z in (common_uv & adj[w]) if z > w)

    max_clique = 0

    def bk(r_sz: int, p_set: set[int], x_set: set[int]) -> None:
        nonlocal max_clique
        if not p_set and not x_set:
            if r_sz > max_clique:
                max_clique = r_sz
            return
        if r_sz + len(p_set) <= max_clique:
            return
        px = p_set | x_set
        pivot = max(px, key=lambda v: len(p_set & adj[v]))
        for v in list(p_set - adj[pivot]):
            bk(r_sz + 1, p_set & adj[v], x_set & adj[v])
            p_set.remove(v)
            x_set.add(v)

    bk(0, set(range(n)), set())
    return {"omega_G_excl": max_clique, "k4_cliques_count": k4_count}


def has_expansion_hall(
    clauses: Sequence[tuple[int, int, int]], beta_num: int, beta_den: int
) -> bool:
    """Exact polynomial-time Dinic check of `|V(S')| >= (beta_num / beta_den) * |S'|`."""
    m = len(clauses)
    if m == 0:
        return True
    vars_set = sorted({v for cl in clauses for v in cl})
    vmap = {v: i for i, v in enumerate(vars_set)}
    nv = len(vars_set)
    src = 0
    snk = 1 + m + nv
    n_nodes = snk + 1
    adj: list[list[list[int]]] = [[] for _ in range(n_nodes)]

    def add_edge(u: int, v: int, cap: int) -> None:
        adj[u].append([v, cap, len(adj[v])])
        adj[v].append([u, 0, len(adj[u]) - 1])

    for ci, cl in enumerate(clauses):
        add_edge(src, 1 + ci, beta_num)
        for v in set(cl):
            add_edge(1 + ci, 1 + m + vmap[v], beta_num)
    for vi in range(nv):
        add_edge(1 + m + vi, snk, beta_den)

    flow = 0
    target = m * beta_num
    while True:
        level = [-1] * n_nodes
        level[src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] == -1:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[snk] == -1:
            break
        it = [0] * n_nodes

        def dfs(u: int, pushed: int) -> int:
            if pushed == 0 or u == snk:
                return pushed
            while it[u] < len(adj[u]):
                edge = adj[u][it[u]]
                v, cap, rev = edge
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, min(pushed, cap))
                    if tr > 0:
                        edge[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            tr = dfs(src, 10**9)
            if tr == 0:
                break
            flow += tr
    return flow == target


def exact_min_subset_expansion_fast(
    clauses: Sequence[tuple[int, int, int]]
) -> Fraction:
    """Exact minimum `|V(S')| / |S'|` over nonempty `S' <= clauses` via accelerated Farey Hall search."""
    m = len(clauses)
    if m == 0:
        return Fraction(0, 1)
    if has_expansion_hall(clauses, 3, 1):
        return Fraction(3, 1)

    if has_expansion_hall(clauses, 2, 1):
        lo_n, hi_n = 2, 3
    elif has_expansion_hall(clauses, 1, 1):
        lo_n, hi_n = 1, 2
    else:
        lo_n, hi_n = 0, 1
    lo_d = 1
    hi_d = 1

    while lo_d + hi_d <= m:
        mn = lo_n + hi_n
        md = lo_d + hi_d
        if has_expansion_hall(clauses, mn, md):
            k_max = (m - lo_d) // hi_d
            l_k, r_k = 1, k_max
            best_k = 1
            while l_k <= r_k:
                mid_k = (l_k + r_k) // 2
                if mid_k == 1 or has_expansion_hall(
                    clauses, lo_n + mid_k * hi_n, lo_d + mid_k * hi_d
                ):
                    best_k = mid_k
                    l_k = mid_k + 1
                else:
                    r_k = mid_k - 1
            lo_n += best_k * hi_n
            lo_d += best_k * hi_d
        else:
            k_max = (m - hi_d) // lo_d
            l_k, r_k = 1, k_max
            best_k = 1
            while l_k <= r_k:
                mid_k = (l_k + r_k) // 2
                if mid_k == 1 or not has_expansion_hall(
                    clauses, mid_k * lo_n + hi_n, mid_k * lo_d + hi_d
                ):
                    best_k = mid_k
                    l_k = mid_k + 1
                else:
                    r_k = mid_k - 1
            hi_n += best_k * lo_n
            hi_d += best_k * lo_d

    return Fraction(lo_n, lo_d)


def min_connected_expansion(
    clauses: Sequence[tuple[int, int, int]], max_s: int
) -> dict[str, Any]:
    """Exact minimum `|V(S)| / |S|` over all connected clause subsets `S` with `1 <= |S| <= max_s`."""
    m = len(clauses)
    cap = min(m, max_s)
    var_to_c: dict[int, list[int]] = {}
    for ci, cl in enumerate(clauses):
        for v in cl:
            var_to_c.setdefault(v, []).append(ci)
    adj: list[list[int]] = [[] for _ in range(m)]
    adj_sets: list[set[int]] = [set() for _ in range(m)]
    for cl_list in var_to_c.values():
        for i in range(len(cl_list)):
            for j in range(i + 1, len(cl_list)):
                adj_sets[cl_list[i]].add(cl_list[j])
                adj_sets[cl_list[j]].add(cl_list[i])
    for ci in range(m):
        adj[ci] = sorted(adj_sets[ci])

    min_ratio = 999.0
    min_wit: list[int] | None = None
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
                    min_wit = [len(subset), len(vs)]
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
        "min_expansion_ratio": round(min_ratio, 6),
        "witness_size_vars": min_wit,
    }


def local_connected_expansion_sample(
    clauses: Sequence[tuple[int, int, int]],
    s_min: int = 8,
    s_max: int = 12,
    trials_per_s: int = 500,
    seed: int = 0,
) -> dict[str, Any]:
    """Sample connected clause subsets of size `s in [s_min..s_max]` via randomized BFS."""
    rng = random.Random(seed)
    m = len(clauses)
    var_to_c: dict[int, list[int]] = {}
    for ci, cl in enumerate(clauses):
        for v in cl:
            var_to_c.setdefault(v, []).append(ci)
    adj: list[list[int]] = [[] for _ in range(m)]
    adj_sets: list[set[int]] = [set() for _ in range(m)]
    for cl_list in var_to_c.values():
        for i in range(len(cl_list)):
            for j in range(i + 1, len(cl_list)):
                adj_sets[cl_list[i]].add(cl_list[j])
                adj_sets[cl_list[j]].add(cl_list[i])
    for ci in range(m):
        adj[ci] = sorted(adj_sets[ci])

    overall_min = 999.0
    overall_wit: list[int] | None = None
    by_s: dict[str, dict[str, Any]] = {}
    for s in range(s_min, s_max + 1):
        s_min_ratio = 999.0
        s_wit: list[int] | None = None
        for _ in range(trials_per_s):
            start = rng.randrange(m)
            subset_list = [start]
            subset_set = {start}
            frontier_set = set(adj[start])
            while len(subset_list) < s and frontier_set:
                nxt = rng.choice(tuple(frontier_set))
                frontier_set.remove(nxt)
                subset_list.append(nxt)
                subset_set.add(nxt)
                for nb in adj[nxt]:
                    if nb not in subset_set:
                        frontier_set.add(nb)
            vs = {v for ci in subset_list for v in clauses[ci]}
            rat = len(vs) / len(subset_list)
            if rat < s_min_ratio:
                s_min_ratio = rat
                s_wit = [len(subset_list), len(vs)]
            if rat < overall_min:
                overall_min = rat
                overall_wit = [len(subset_list), len(vs)]
        by_s[str(s)] = {
            "min_expansion_ratio": round(s_min_ratio, 6),
            "witness_size_vars": s_wit,
        }
    return {
        "s_range": [s_min, s_max],
        "trials_per_s": trials_per_s,
        "min_expansion_ratio": round(overall_min, 6),
        "witness_size_vars": overall_wit,
        "by_s": by_s,
    }


# ---------------------------------------------------------------------------
# 4. Three-Oracle UNSAT Certification + CaDiCaL UNSAT Core + FLE Probes
# ---------------------------------------------------------------------------


def clauses_to_cnf_list(clauses: Sequence[tuple[int, int, int]]) -> list[list[int]]:
    cnf_clauses: list[list[int]] = []
    for a, b, c in clauses:
        aa, bb, cc = a + 1, b + 1, c + 1
        cnf_clauses.append([aa, bb, cc])
        cnf_clauses.append([-aa, -bb])
        cnf_clauses.append([-aa, -cc])
        cnf_clauses.append([-bb, -cc])
    return cnf_clauses


def run_cadical_clauses(
    clauses: Sequence[tuple[int, int, int]], timeout: float = ORACLE_TIMEOUT_S
) -> tuple[str, float]:
    cnf_clauses = clauses_to_cnf_list(clauses)
    with Cadical195(bootstrap_with=cnf_clauses) as solver:
        timed_out = [False]

        def interrupt() -> None:
            timed_out[0] = True
            solver.interrupt()

        timer = threading.Timer(timeout, interrupt)
        timer.start()
        t0 = time.perf_counter()
        sat = solver.solve_limited(expect_interrupt=True)
        dt = time.perf_counter() - t0
        timer.cancel()
        if timed_out[0] or sat is None:
            return "TIMEOUT", round(timeout, 6)
        return ("SAT" if sat else "UNSAT"), round(dt, 6)


def compute_cadical_unsat_core_size(
    n_vars: int, clauses: Sequence[tuple[int, int, int]]
) -> int:
    """Compute exact 1-in-3 clause UNSAT core size via assumption-tagged CaDiCaL195."""
    m = len(clauses)
    assumps: list[int] = []
    with Cadical195() as solver:
        for ci, (a, b, c) in enumerate(clauses):
            s_lit = n_vars + 1 + ci
            assumps.append(s_lit)
            aa, bb, cc = a + 1, b + 1, c + 1
            solver.add_clause([-s_lit, aa, bb, cc])
            solver.add_clause([-s_lit, -aa, -bb])
            solver.add_clause([-s_lit, -aa, -cc])
            solver.add_clause([-s_lit, -bb, -cc])
        sat = solver.solve(assumptions=assumps)
        if sat:
            return -1
        core = solver.get_core() or []
        core_indices = [lit - (n_vars + 1) for lit in core]
        # Independently check that the extracted core subformula is UNSAT
        core_clauses = [clauses[i] for i in core_indices]
        st, _ = run_cadical_clauses(core_clauses, timeout=30.0)
        assert st == "UNSAT", f"Extracted UNSAT core did not verify UNSAT: {st}"
        return len(core_indices)


def run_cryptominisat_cnf_file(
    cnf_path: Path, timeout: float = ORACLE_TIMEOUT_S
) -> tuple[str, float]:
    cms_bin = shutil.which("cryptominisat5") or "/opt/homebrew/bin/cryptominisat5"
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            [cms_bin, "--verb=0", str(cnf_path)],
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        dt = time.perf_counter() - t0
        if proc.returncode == 10:
            return "SAT", round(dt, 6)
        if proc.returncode == 20:
            return "UNSAT", round(dt, 6)
        return "ERROR", round(dt, 6)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", round(timeout, 6)


def run_z3_pbeq_clauses(
    n_vars: int, clauses: Sequence[tuple[int, int, int]], timeout: float = ORACLE_TIMEOUT_S
) -> tuple[str, float]:
    solver = z3.Solver()
    solver.set("timeout", int(timeout * 1000))
    bvars = [z3.Bool(f"x{i + 1}") for i in range(n_vars)]
    for a, b, c in clauses:
        solver.add(z3.PbEq([(bvars[a], 1), (bvars[b], 1), (bvars[c], 1)], 1))
    t0 = time.perf_counter()
    res = solver.check()
    dt = time.perf_counter() - t0
    if res == z3.sat:
        return "SAT", round(dt, 6)
    if res == z3.unsat:
        return "UNSAT", round(dt, 6)
    return "TIMEOUT", round(min(dt, timeout), 6)


def compute_fle_max_cascade(
    n: int, clauses: Sequence[tuple[int, int, int]]
) -> tuple[int, bool]:
    """Run depth-1 AlgebraicStateMirror probes on x_v=0 and x_v=1 for all v in 0..n-1."""
    inc = RustIncidence.build(n, clauses)
    s_poly_budget = 16 * (len(clauses) + 1) * (n + 1)
    base = AlgebraicStateMirror(n, record_proof=False)
    ok = base.init_from_instance(clauses) and base.close(clauses, inc, s_poly_budget)
    if not ok:
        return n, True
    max_casc = 0
    any_contra = False
    for v in range(n):
        for val in (0, 1):
            probe = base.clone(record_proof=False)
            p_ok = probe.add_const(v, val, 0) and probe.close(clauses, inc, s_poly_budget)
            if not p_ok:
                any_contra = True
            n_fixed = sum(1 for x in probe.fixed if x is not None)
            if n_fixed > max_casc:
                max_casc = n_fixed
    return max_casc, any_contra


# ---------------------------------------------------------------------------
# 5. Benchmark File Writers
# ---------------------------------------------------------------------------


def write_opb_file(opb_path: Path, n_vars: int, clauses: Sequence[tuple[int, int, int]]) -> None:
    lines = [f"* #variable= {n_vars} #constraint= {len(clauses)}"]
    for a, b, c in clauses:
        lines.append(f"+1 x{a + 1} +1 x{b + 1} +1 x{c + 1} = 1 ;")
    opb_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def write_cnf_file(
    cnf_path: Path,
    instance_id: str,
    n_vars: int,
    clauses: Sequence[tuple[int, int, int]],
) -> None:
    lines = [
        f"c Monotone 1-in-3 SAT exact CNF: {instance_id}",
        f"p cnf {n_vars} {4 * len(clauses)}",
    ]
    for a, b, c in clauses:
        aa, bb, cc = a + 1, b + 1, c + 1
        lines.append(f"{aa} {bb} {cc} 0")
        lines.append(f"-{aa} -{bb} 0")
        lines.append(f"-{aa} -{cc} 0")
        lines.append(f"-{bb} -{cc} 0")
    cnf_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


# ---------------------------------------------------------------------------
# 6. Full Candidate Audit & Design Notes Probes
# ---------------------------------------------------------------------------


def audit_single_candidate(
    n: int,
    clauses: list[tuple[int, int, int]],
    instance_id: str,
    family: str,
    target_n: int,
    seed: int,
    max_deg: int,
    cnf_path: Path | None = None,
    run_pc3: bool = True,
    run_expansion: bool = True,
    run_all_oracles: bool = True,
    precomputed_l28: tuple[dict[str, Any], float] | None = None,
    precomputed_pc2: dict[str, Any] | None = None,
    precomputed_pc3: tuple[dict[str, Any], float] | None = None,
) -> dict[str, Any]:
    """Run full hygiene, girth, F2, Lambda^2, Layer 2.8, PC2/PC3, expansion, and oracle audit."""
    m = len(clauses)
    inst = Monotone1in3Instance(n_vars=n, clauses=tuple(clauses))
    hyg_ok, hyg_errs = inst.validate_hygiene()
    deg_clauses = sum(1 for a, b, c in clauses if len({a, b, c}) < 3)
    seen_cl: set[tuple[int, int, int]] = set()
    dup_clauses = 0
    for a, b, c in clauses:
        k3 = tuple(sorted((a, b, c)))
        if k3 in seen_cl:
            dup_clauses += 1
        seen_cl.add(k3)  # type: ignore[arg-type]

    g_hyp, g_bip = compute_hypergraph_girth_and_bip(n, clauses)
    clq = analyze_g_excl_cliques(n, clauses)
    f2_ok, f2_rank, free_vars, expr_masks, root_consts, root_equiv = solve_f2_rref(n, clauses)
    k = len(free_vars)

    if f2_ok:
        l2 = compute_lambda2_rank(k, expr_masks, clauses)
        l2_null = l2["l2_nullity"]
    else:
        l2_null = m

    # Fast CaDiCaL check first
    cad_status, cad_time = run_cadical_clauses(clauses, ORACLE_TIMEOUT_S)

    # Layer 2.8 Mirror
    if precomputed_l28 is not None:
        l28_res, l28_dt = precomputed_l28
    else:
        t_l28 = time.perf_counter()
        l28_res = run_layer28_mirror(inst, time_limit_s=LAYER28_TIMEOUT_S)
        l28_dt = round(time.perf_counter() - t_l28, 6)

    # Check CP unit forcing / contradiction cleanly
    inc = RustIncidence.build(n, clauses)
    cp_alg = AlgebraicStateMirror(n, record_proof=False)
    cp_root_ok = cp_alg.init_from_instance(clauses) and cp_alg.close(
        clauses, inc, 16 * (m + 1) * (n + 1) // 2
    )
    if cp_root_ok:
        cp_ok, cp_forced, _ = run_cutting_planes_dual(clauses, cp_alg)
    else:
        cp_ok, cp_forced = False, []

    fle_max_casc, fle_contra = compute_fle_max_cascade(n, clauses)

    # PC_2 & PC_3
    if f2_ok:
        r2 = (
            precomputed_pc2
            if precomputed_pc2 is not None
            else get_pc_engine(k, 2).run_from_expr_masks(expr_masks, clauses)
        )
        pc2_ref, nl2 = bool(r2["refuted"]), int(r2["new_lin_dim"])
        if run_pc3:
            if precomputed_pc3 is not None:
                r3, pc3_dt = precomputed_pc3
            else:
                t_pc3 = time.perf_counter()
                r3 = get_pc_engine(k, 3).run_from_expr_masks(expr_masks, clauses)
                pc3_dt = round(time.perf_counter() - t_pc3, 6)
            pc3_ref = bool(r3["refuted"])
            nl3 = int(r3["new_lin_dim"])
            pc3_basis = int(r3["basis_size"])
            pc3_total = int(r3["total_mons"])
        else:
            pc3_dt, pc3_ref, nl3, pc3_basis, pc3_total = 0.0, False, 0, 0, comb(k, 0) + comb(k, 1) + comb(k, 2) + comb(k, 3)
    else:
        pc2_ref, nl2 = True, 0
        pc3_ref, nl3, pc3_basis, pc3_total, pc3_dt = True, 0, 1, 1, 0.0

    two_core = compute_hypergraph_2core(n, clauses)

    beta_info: dict[str, Any] = {}
    if run_expansion:
        hall_frac = exact_min_subset_expansion_fast(clauses)
        max_s = 8 if n <= 180 else 6
        conn_exp = min_connected_expansion(clauses, max_s=max_s)
        sample_exp = local_connected_expansion_sample(
            clauses, s_min=8, s_max=12, trials_per_s=500, seed=seed
        )
        beta_info = {
            "exact_min_subset_expansion": round(float(hall_frac), 6),
            "exact_min_subset_expansion_frac": f"{hall_frac.numerator}/{hall_frac.denominator}",
            "min_connected_expansion": conn_exp,
            "local_connected_expansion_sample": sample_exp,
        }

    oracles: dict[str, dict[str, Any]] = {
        "cadical195": {"status": cad_status, "time_s": cad_time}
    }
    if run_all_oracles:
        assert cnf_path is not None
        cms_status, cms_time = run_cryptominisat_cnf_file(cnf_path, ORACLE_TIMEOUT_S)
        z3_status, z3_time = run_z3_pbeq_clauses(n, clauses, ORACLE_TIMEOUT_S)
        oracles["cryptominisat5"] = {"status": cms_status, "time_s": cms_time}
        oracles["z3_pbeq"] = {"status": z3_status, "time_s": z3_time}
        core_sz = compute_cadical_unsat_core_size(n, clauses) if cad_status == "UNSAT" else -1
    else:
        core_sz = compute_cadical_unsat_core_size(n, clauses) if cad_status == "UNSAT" else -1

    actual_degs = [0] * n
    for a, b, c in clauses:
        actual_degs[a] += 1
        actual_degs[b] += 1
        actual_degs[c] += 1

    return {
        "instance_id": instance_id,
        "family": family,
        "target_n": target_n,
        "n_vars": n,
        "m_clauses": m,
        "alpha": round(m / n, 6),
        "hygiene_ok": hyg_ok and len(hyg_errs) == 0,
        "degenerate_clauses": deg_clauses,
        "duplicate_clauses": dup_clauses,
        "g_hyp": g_hyp,
        "g_bip": g_bip,
        "f2_consistent": f2_ok,
        "f2_rank": f2_rank,
        "f2_nullity": k,
        "root_consts": root_consts,
        "root_equiv_pairs": root_equiv,
        "L2_null": l2_null,
        "PC2_ref": pc2_ref,
        "nL2": nl2,
        "PC3_ref": pc3_ref,
        "nL3": nl3,
        "pc3_basis_size": pc3_basis,
        "pc3_total_mons": pc3_total,
        "pc3_runtime_s": pc3_dt,
        "2core": two_core,
        "beta": beta_info,
        "omega_G_excl": clq["omega_G_excl"],
        "k4_cliques_count": clq["k4_cliques_count"],
        "fle_max_cascade": fle_max_casc,
        "fle_depth1_any_contradiction": fle_contra,
        "layer28_status": l28_res["status"],
        "layer28_steps": int(l28_res["steps"]),
        "layer28_flp_elims": int(l28_res["flp_elims"]),
        "layer28_cp_cuts": int(l28_res["cp_cuts"]),
        "layer28_cp_forced_units": len(cp_forced),
        "layer28_cp_clique_cuts": 0 if clq["omega_G_excl"] <= 3 else -1,
        "layer28_cp_consistent": cp_ok,
        "layer28_sp_restarts": int(l28_res["sp_restarts"]),
        "layer28_reason": str(l28_res["reason"]),
        "layer28_runtime_s": l28_dt,
        "oracles": oracles,
        "cadical_unsat_core_size": core_sz,
        "seed": seed,
        "max_deg_cap": max_deg,
        "max_deg_actual": max(actual_degs) if actual_degs else 0,
    }


def _passes_fast_vault_filters(
    n: int, clauses: list[tuple[int, int, int]]
) -> tuple[bool, int, int, list[int]]:
    """Fast pre-filter before running expensive Layer 2.8 / PC_3 / CMS5 / Z3."""
    inst = Monotone1in3Instance(n_vars=n, clauses=tuple(clauses))
    hyg_ok, _ = inst.validate_hygiene()
    if not hyg_ok:
        return False, 0, 0, []

    g_hyp, _g_bip = compute_hypergraph_girth_and_bip(n, clauses)
    if g_hyp < 6:
        return False, 0, 0, []

    f2_ok, rank, free_vars, expr_masks, root_consts, root_equiv = solve_f2_rref(n, clauses)
    m = len(clauses)
    if not f2_ok or rank != m or len(free_vars) != n - m or len(free_vars) <= 0:
        return False, 0, 0, []
    if root_consts != 0 or root_equiv != 0:
        return False, 0, 0, []

    k = len(free_vars)
    l2 = compute_lambda2_rank(k, expr_masks, clauses)
    if l2["l2_nullity"] != 0:
        return False, 0, 0, []

    clq = analyze_g_excl_cliques(n, clauses)
    if clq["omega_G_excl"] != 3 or clq["k4_cliques_count"] != 0:
        return False, 0, 0, []

    cad_status, _ = run_cadical_clauses(clauses, ORACLE_TIMEOUT_S)
    if cad_status != "UNSAT":
        return False, 0, 0, []

    return True, g_hyp, k, expr_masks


def build_design_notes_and_girth_comparison(
    vault_records: list[dict[str, Any]]
) -> dict[str, Any]:
    """Run deterministic probes for n=80 PC_3 collapse and g=5 vs g=6 vs g=7 comparison."""
    # (a) n=80 PC_3 blindness floor probes
    n80_probes_spec = [
        ("n80_m62_g5_probe", 80, 62, 5, 10, 511201),
        ("n80_m63_g6_probe", 80, 63, 6, 10, 526448),
    ]
    n80_probes: list[dict[str, Any]] = []
    for label, n, m, g_t, max_d, seed in n80_probes_spec:
        cl = sample_high_girth_clauses(n, m, g_t, seed, max_d, trial_factor=300)
        assert cl is not None, f"Failed to reproduce n=80 probe {label}"
        g_hyp, g_bip = compute_hypergraph_girth_and_bip(n, cl)
        f2_ok, f2_rank, free_vars, expr_masks, rc, re_p = solve_f2_rref(n, cl)
        k = len(free_vars)
        l2 = compute_lambda2_rank(k, expr_masks, cl)
        cad_st, cad_dt = run_cadical_clauses(cl, 30.0)
        r3 = get_pc_engine(k, 3).run_from_expr_masks(expr_masks, cl)
        n80_probes.append(
            {
                "label": label,
                "n_vars": n,
                "m_clauses": m,
                "g_hyp": g_hyp,
                "g_bip": g_bip,
                "seed": seed,
                "f2_consistent": f2_ok,
                "f2_rank": f2_rank,
                "k": k,
                "binom_k_le_3": comb(k, 0) + comb(k, 1) + comb(k, 2) + comb(k, 3),
                "m_times_k": m * k,
                "L2_null": l2["l2_nullity"],
                "cadical_status": cad_st,
                "cadical_time_s": cad_dt,
                "PC3_ref": bool(r3["refuted"]),
                "nL3": int(r3["new_lin_dim"]),
                "pc3_basis_size": int(r3["basis_size"]),
                "pc3_total_mons": int(r3["total_mons"]),
            }
        )

    # (b) Girth comparison probes: g=5 (n=120, m=94), g=6 (vault n=120 & n=500), g=7 (n=500, m=400)
    girth_probes: list[dict[str, Any]] = []

    # g=5 at n=120, m=94
    cl_g5 = sample_high_girth_clauses(120, 94, 5, 600001, 10, trial_factor=300)
    assert cl_g5 is not None
    rec_g5 = audit_single_candidate(
        120,
        cl_g5,
        "probe_g5_n120_m94_s600001",
        "probe_g5",
        120,
        600001,
        10,
        cnf_path=None,
        run_pc3=True,
        run_expansion=True,
        run_all_oracles=False,
    )
    girth_probes.append(
        {
            "label": "g5_n120_m94_probe",
            "g_hyp": rec_g5["g_hyp"],
            "g_bip": rec_g5["g_bip"],
            "n_vars": 120,
            "m_clauses": 94,
            "k": rec_g5["f2_nullity"],
            "L2_null": rec_g5["L2_null"],
            "omega_G_excl": rec_g5["omega_G_excl"],
            "2core": rec_g5["2core"],
            "PC2_ref": rec_g5["PC2_ref"],
            "nL2": rec_g5["nL2"],
            "PC3_ref": rec_g5["PC3_ref"],
            "nL3": rec_g5["nL3"],
            "layer28_status": rec_g5["layer28_status"],
            "layer28_flp_elims": rec_g5["layer28_flp_elims"],
            "layer28_steps": rec_g5["layer28_steps"],
            "min_connected_expansion": rec_g5["beta"]["min_connected_expansion"],
            "cadical195": rec_g5["oracles"]["cadical195"],
        }
    )

    # Reference g=6 from vault at n=120 and n=500
    v120 = next(r for r in vault_records if r["n_vars"] == 120)
    v500 = next(r for r in vault_records if r["n_vars"] == 500)
    for tag, rec in [("g6_n120_vault_ref", v120), ("g6_n500_vault_ref", v500)]:
        girth_probes.append(
            {
                "label": tag,
                "g_hyp": rec["g_hyp"],
                "g_bip": rec["g_bip"],
                "n_vars": rec["n_vars"],
                "m_clauses": rec["m_clauses"],
                "k": rec["f2_nullity"],
                "L2_null": rec["L2_null"],
                "omega_G_excl": rec["omega_G_excl"],
                "2core": rec["2core"],
                "PC2_ref": rec["PC2_ref"],
                "nL2": rec["nL2"],
                "PC3_ref": rec["PC3_ref"],
                "nL3": rec["nL3"],
                "layer28_status": rec["layer28_status"],
                "layer28_flp_elims": rec["layer28_flp_elims"],
                "layer28_steps": rec["layer28_steps"],
                "min_connected_expansion": rec["beta"]["min_connected_expansion"],
                "cadical195": rec["oracles"]["cadical195"],
            }
        )

    # g=7 at n=500, m=400
    cl_g7 = sample_high_girth_clauses(500, 400, 7, 774001, 8, trial_factor=300)
    assert cl_g7 is not None
    rec_g7 = audit_single_candidate(
        500,
        cl_g7,
        "probe_g7_n500_m400_s774001",
        "probe_g7",
        500,
        774001,
        8,
        cnf_path=None,
        run_pc3=True,
        run_expansion=True,
        run_all_oracles=False,
    )
    girth_probes.append(
        {
            "label": "g7_n500_m400_probe",
            "g_hyp": rec_g7["g_hyp"],
            "g_bip": rec_g7["g_bip"],
            "n_vars": 500,
            "m_clauses": 400,
            "k": rec_g7["f2_nullity"],
            "L2_null": rec_g7["L2_null"],
            "omega_G_excl": rec_g7["omega_G_excl"],
            "2core": rec_g7["2core"],
            "PC2_ref": rec_g7["PC2_ref"],
            "nL2": rec_g7["nL2"],
            "PC3_ref": rec_g7["PC3_ref"],
            "nL3": rec_g7["nL3"],
            "layer28_status": rec_g7["layer28_status"],
            "layer28_flp_elims": rec_g7["layer28_flp_elims"],
            "layer28_steps": rec_g7["layer28_steps"],
            "min_connected_expansion": rec_g7["beta"]["min_connected_expansion"],
            "cadical195": rec_g7["oracles"]["cadical195"],
        }
    )

    return {
        "n80_pc3_blindness_floor": {
            "explanation": (
                "By the Alternating-Form Identity, L2_null == 0 forces full row rank of L(F), "
                "hence k = n - m. For n = 80 and g_hyp >= 5 or 6, UNSAT random instances require "
                "m >= 62 (alpha >= 0.775), forcing k <= 18. Consequently dim F2[Z]_{<=3} = "
                "binom(k, <=3) <= 988 < m*k = 1116, causing Quotient PC_3(F2) to collapse to "
                "refutation or heavy linear leakage."
            ),
            "probes": n80_probes,
        },
        "girth_comparison": {
            "note": "Representative g=5, g=6, g=7 comparison probes (g=5 is excluded from benchmarks/f7/manifest.csv).",
            "probes": girth_probes,
        },
        "layer28_cp_cuts_note": (
            "In layer28_mirror.py (matching rust_layer2/src/cutting_planes.rs::CutEngine::apply_cut), "
            "`cp_cuts` counts all internal IntegerCut invocations, including trivial divisor=1 pairwise "
            "conflict-edge projections (3*m) and degree-2 Z-equality chain eliminations. Because g_hyp >= 6 "
            "forces omega(G_excl) == 3 with zero non-clause triangles (k4_cliques_count == 0), zero "
            "divisor-2 clique cuts, zero forced unit bounds, and zero proof steps (steps == 0) are kept; "
            "run_layer28_mirror rolls back all temporary CP rows and terminates UNRESOLVED."
        ),
    }


# ---------------------------------------------------------------------------
# 7. Main Vault Generation, Audit, and Round-Trip Verification
# ---------------------------------------------------------------------------


def main() -> int:
    t_start = time.perf_counter()
    OPB_DIR.mkdir(parents=True, exist_ok=True)
    CNF_DIR.mkdir(parents=True, exist_ok=True)

    # Clean stale files in benchmarks/f7/{opb,dimacs} so vault matches manifest 1-to-1
    for p in OPB_DIR.glob("*.opb"):
        p.unlink()
    for p in CNF_DIR.glob("*.cnf"):
        p.unlink()

    vault_records: list[dict[str, Any]] = []
    manifest_rows: list[dict[str, Any]] = []
    clauses_by_id: dict[str, tuple[tuple[int, int, int], ...]] = {}

    for target_n, m_cands, max_deg, need_cnt, base_seed in SCALE_SPECS:
        accepted_at_scale = 0
        print(f"\n=== Generating F7-rand scale n={target_n} (need {need_cnt}, max_deg={max_deg}) ===", flush=True)
        for m in m_cands:
            if accepted_at_scale >= need_cnt:
                break
            for s_idx in range(1, 300):
                if accepted_at_scale >= need_cnt:
                    break
                seed = base_seed + 10 * m + s_idx
                clauses = sample_high_girth_clauses(
                    target_n, m, target_g=6, seed=seed, max_deg=max_deg, trial_factor=300
                )
                if clauses is None:
                    continue

                ok_fast, g_hyp, k, expr_masks = _passes_fast_vault_filters(target_n, clauses)
                if not ok_fast:
                    continue

                inst = Monotone1in3Instance(n_vars=target_n, clauses=tuple(clauses))
                # Quick Layer 2.8 check before running expensive PC_3
                t_l28 = time.perf_counter()
                l28_pre = run_layer28_mirror(inst, time_limit_s=LAYER28_TIMEOUT_S)
                dt_l28 = round(time.perf_counter() - t_l28, 6)
                if l28_pre["status"] != "UNRESOLVED" or l28_pre["flp_elims"] != 0 or l28_pre["steps"] != 0:
                    print(
                        f"  [skip] n={target_n} m={m} seed={seed}: L28 resolved/leaked "
                        f"({l28_pre['status']}, flp={l28_pre['flp_elims']}, steps={l28_pre['steps']})",
                        flush=True,
                    )
                    continue

                # Quick PC_2 check before PC_3
                r2_pre = get_pc_engine(k, 2).run_from_expr_masks(expr_masks, clauses)
                if r2_pre["refuted"] or r2_pre["new_lin_dim"] != 0:
                    continue

                # Run Dense PC_3 check
                t_pc3 = time.perf_counter()
                r3_pre = get_pc_engine(k, 3).run_from_expr_masks(expr_masks, clauses)
                dt_pc3 = round(time.perf_counter() - t_pc3, 6)
                if r3_pre["refuted"] or r3_pre["new_lin_dim"] != 0:
                    print(
                        f"  [skip] n={target_n} m={m} seed={seed}: PC3 leaked "
                        f"(ref={r3_pre['refuted']}, nL3={r3_pre['new_lin_dim']})",
                        flush=True,
                    )
                    continue

                # Candidate accepted -> materialize OPB & CNF and run full audit!
                instance_id = f"F7_rand_g{g_hyp}_n{target_n}_m{m}_s{seed}"
                opb_path = OPB_DIR / f"{instance_id}.opb"
                cnf_path = CNF_DIR / f"{instance_id}.cnf"
                write_opb_file(opb_path, target_n, clauses)
                write_cnf_file(cnf_path, instance_id, target_n, clauses)

                rec = audit_single_candidate(
                    n=target_n,
                    clauses=clauses,
                    instance_id=instance_id,
                    family="F7-rand",
                    target_n=target_n,
                    seed=seed,
                    max_deg=max_deg,
                    cnf_path=cnf_path,
                    run_pc3=True,
                    run_expansion=True,
                    run_all_oracles=True,
                    precomputed_l28=(l28_pre, dt_l28),
                    precomputed_pc2=r2_pre,
                    precomputed_pc3=(r3_pre, dt_pc3),
                )
                # Enforce ALL acceptance invariants strictly
                assert rec["hygiene_ok"] is True
                assert rec["degenerate_clauses"] == 0
                assert rec["duplicate_clauses"] == 0
                assert rec["g_hyp"] >= 6 and rec["g_bip"] >= 12
                assert rec["omega_G_excl"] == 3 and rec["k4_cliques_count"] == 0
                assert rec["f2_consistent"] is True
                assert rec["f2_rank"] == m and rec["f2_nullity"] == target_n - m > 0
                assert rec["root_consts"] == 0 and rec["root_equiv_pairs"] == 0
                assert rec["L2_null"] == 0
                assert rec["PC2_ref"] is False and rec["nL2"] == 0
                assert rec["PC3_ref"] is False and rec["nL3"] == 0
                assert rec["layer28_status"] == "UNRESOLVED"
                assert rec["layer28_flp_elims"] == 0
                assert rec["layer28_steps"] == 0
                assert rec["layer28_cp_forced_units"] == 0
                assert rec["fle_depth1_any_contradiction"] is False
                for oname, oinfo in rec["oracles"].items():
                    assert oinfo["status"] == "UNSAT", f"Oracle {oname} returned {oinfo}"

                vault_records.append(rec)
                clauses_by_id[instance_id] = tuple(clauses)
                manifest_rows.append(
                    {
                        "suite": "f7_vault",
                        "instance_id": instance_id,
                        "family": "F7-rand",
                        "target_n": target_n,
                        "n_vars": target_n,
                        "m_clauses": m,
                        "ground_truth": "UNSAT",
                        "cnf_path": f"benchmarks/f7/dimacs/{instance_id}.cnf",
                        "opb_path": f"benchmarks/f7/opb/{instance_id}.opb",
                        "cert_method": "cadical195+cms5+z3",
                        "g_hyp": g_hyp,
                    }
                )
                accepted_at_scale += 1
                print(
                    f"  [ACCEPT {accepted_at_scale}/{need_cnt}] {instance_id} "
                    f"g={g_hyp} k={k} pc3={rec['pc3_runtime_s']:.2f}s "
                    f"L28={rec['layer28_runtime_s']:.2f}s({rec['layer28_reason']}) "
                    f"core={rec['cadical_unsat_core_size']}/{m} "
                    f"hall={rec['beta']['exact_min_subset_expansion_frac']}",
                    flush=True,
                )

        if accepted_at_scale < need_cnt:
            raise RuntimeError(
                f"Failed to generate {need_cnt} instances for n={target_n} (got {accepted_at_scale})"
            )

    # Write manifest.csv
    with MANIFEST_PATH.open("w", encoding="utf-8", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=MANIFEST_HEADER)
        writer.writeheader()
        for row in manifest_rows:
            writer.writerow(row)

    # Round-trip verification via layer28_mirror APIs
    rt_rows = load_f7_manifest(str(MANIFEST_PATH))
    assert len(rt_rows) == len(vault_records) == 20, f"Expected 20 rows, got {len(rt_rows)}"
    for row in rt_rows:
        inst_rt = load_opb_instance(row["opb_path"])
        assert inst_rt.n_vars == row["n_vars"]
        assert inst_rt.m_clauses == row["m_clauses"]
        assert inst_rt.clauses == clauses_by_id[row["instance_id"]]
        ok_rt, errs_rt = inst_rt.validate_hygiene()
        assert ok_rt, f"Round-trip hygiene failed for {row['instance_id']}: {errs_rt}"

    # Design notes & girth comparison probes
    print("\n=== Running Design Notes & Girth Comparison Probes (n=80, g=5/6/7) ===", flush=True)
    design_notes = build_design_notes_and_girth_comparison(vault_records)

    by_scale: dict[str, Any] = {}
    for target_n, _, _, _, _ in SCALE_SPECS:
        sub = [r for r in vault_records if r["target_n"] == target_n]
        by_scale[str(target_n)] = {
            "count": len(sub),
            "m_clauses": sorted({r["m_clauses"] for r in sub}),
            "k_values": sorted({r["f2_nullity"] for r in sub}),
            "min_g_hyp": min(r["g_hyp"] for r in sub),
            "layer28_solved_count": sum(1 for r in sub if r["layer28_status"] != "UNRESOLVED"),
            "pc2_refuted_count": sum(1 for r in sub if r["PC2_ref"]),
            "pc3_refuted_count": sum(1 for r in sub if r["PC3_ref"]),
            "all_oracles_unsat_count": sum(
                1
                for r in sub
                if all(o["status"] == "UNSAT" for o in r["oracles"].values())
            ),
            "avg_pc3_runtime_s": round(sum(r["pc3_runtime_s"] for r in sub) / len(sub), 4),
            "avg_layer28_runtime_s": round(sum(r["layer28_runtime_s"] for r in sub) / len(sub), 4),
        }

    audit_doc = {
        "suite": "F7",
        "manifest_path": "benchmarks/f7/manifest.csv",
        "generated_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_runtime_s": round(time.perf_counter() - t_start, 3),
        "summary": {
            "total_instances": len(vault_records),
            "scales": [spec[0] for spec in SCALE_SPECS],
            "layer28_solved_count": sum(
                1 for r in vault_records if r["layer28_status"] != "UNRESOLVED"
            ),
            "layer28_flp_elims_total": sum(r["layer28_flp_elims"] for r in vault_records),
            "layer28_steps_total": sum(r["layer28_steps"] for r in vault_records),
            "layer28_cp_forced_units_total": sum(
                r["layer28_cp_forced_units"] for r in vault_records
            ),
            "layer28_cp_clique_cuts_total": sum(
                r["layer28_cp_clique_cuts"] for r in vault_records
            ),
            "pc2_refuted_count": sum(1 for r in vault_records if r["PC2_ref"]),
            "pc3_refuted_count": sum(1 for r in vault_records if r["PC3_ref"]),
            "all_oracles_unsat_count": sum(
                1
                for r in vault_records
                if all(o["status"] == "UNSAT" for o in r["oracles"].values())
            ),
            "min_g_hyp": min(r["g_hyp"] for r in vault_records),
            "max_L2_null": max(r["L2_null"] for r in vault_records),
            "round_trip_verified": True,
            "by_scale": by_scale,
        },
        "instances": vault_records,
        "design_notes_and_girth_comparison": design_notes,
    }

    AUDIT_JSON_PATH.write_text(json.dumps(audit_doc, indent=2) + "\n", encoding="utf-8")
    print(f"\nCompleted F7 Vault ({len(vault_records)} instances) -> {MANIFEST_PATH}")
    print(f"Saved complete audit -> {AUDIT_JSON_PATH} (total {audit_doc['total_runtime_s']}s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
