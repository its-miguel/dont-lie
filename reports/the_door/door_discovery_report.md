# Paper III (*The Door*): Empirical Synthesis, Mechanisms, & Proof-Certificate Specification

**Status:** All Milestones (`M1`–`M3`) complete and independently verified (`reports/the_door/e2e_audit.json`: `overall_passed = true`, `false_claim_count = 0`).  
**Benchmark Vault:** `F7` (`20/20` verified UNSAT pure Monotone 1-in-3 SAT instances across $n \in \{120, 180, 250, 350, 500\}$, $g_{\mathrm{hyp}} = 6$, consistent $L(F)$, `L2_null = 0`).  
**Consolidated Machine-Readable Artifacts:** `reports/the_door/door_metrics.json`, `reports/the_door/e2e_audit.json`, `reports/the_door/f7_audit.json`.

---

## 1. Executive Summary

Paper II (*Its Map*) established structural blindness barriers explaining why unidirectional algebraic-plus-cutting-planes deduction ($\Pi_{\mathrm{DL}}$ / Rust Layer 2.8) stalls when a Monotone 1-in-3 SAT instance has a consistent $\mathbb{F}_2$ parity system $L(F)$, zero odd-boundary nullity (`L2_null = 0`), no $K_4$ exclusion cliques ($\omega(G_{\mathrm{excl}}) = 3$), and high hypergraph girth ($g_{\mathrm{hyp}} \ge 6$). In Paper III (*The Door*), we construct the locked `F7` benchmark vault (`20/20` UNSAT) that realizes all of those conditions simultaneously, confirm that both Layer 2.8 and dense Quotient Polynomial Calculus ($\mathrm{PC}_2, \mathrm{PC}_3$) are **100% blind** (`0/20`), and then test **one Control Baseline** and **four new algorithmic mechanisms (Keys 1–4)** head-to-head under strict machine-checked soundness.

### Headline Verdicts on `F7`

| Mechanism | Solved (`n<=500`) | Verdict | Core Scientific Takeaway |
|---|---:|---|---|
| **Layer 2.8 Mirror** | `0/20` (`0%`) | **`[BLIND ON F7]`** | Zero proof steps (`0`), zero FLE eliminations (`0`), zero forced CP units (`0`); confirms sharpness of Paper II's blindness theorem at $g_{\mathrm{hyp}} \ge 6$. |
| **Control Baseline** (`MaxDeg + FLE`, `45s` cap) | `14/20` (`70%`) | **`[PARTIAL / EXPONENTIAL WALL]`** | Exhausts `45s` budget at $n \ge 350$ (`2/4` at `350`, `0/4` at `500`) due to $O(n^2 m)$ 4-pass FLE per search node. |
| **Key 1** (`Bidirectional Z <-> F2 + SP`, `50s` cap) | `19/20` (`95%`) *(20/20 at `65s`)* | **`[BREAKS F7]`** | `251` exact Farkas-certified $\mathbb{Z} \to \mathbb{F}_2$ lifts + `214` shallow Stabbing Planes splits (depth `2..11`) shatter `F7` without a treewidth wall; `s504003` closes genuinely in `59.199s` under a `65s` cap. |
| **Key 2** (`SP Tides + F2[Z] Quotient + Top-4 FLE`, `60s` cap) | `20/20` (`100%`) | **`[PARTIAL / ACCELERATES]`** *(ablation-split)* | **Stage A / pure SP+quotient ordering is `[FALSIFIED / NO SPEEDUP OVER MAXDEG]`** (`1.0318x` splits: `292` vs `283`); **Stage B quotient ranking + bounded top-4 FLE lookahead `[BREAKS F7 RUNTIME]`** (`0.5901x` 2-way splits, `6.62s` median at `n=500`). |
| **Key 3** (`Degree-2 SoS/SDP`, standalone vs feedback) | `0/20` root / `20/20` feedback | **`[FALSIFIED / BLIND AT ROOT ON F7]`** *(standalone)* / **`[PARTIAL / ACCELERATES]`** *(feedback)* | Standalone Degree-2 SoS + RLT + Padberg (`115..6850` cuts) cannot refute `F7` at root (`4/4` `n=120` strictly primal-feasible around $\mathbf{1}/3$); nullspace spectral/leverage + FLE branching solves `20/20` (`47.24s` median at `n=500`). |
| **Key 4** (`Dual-Hypergraph Tensor Min-Cut`, `2^20` cap) | `12/20` (`60%`) | **`[PARTIAL / ACCELERATES]`** | Breaks `F7` completely through `n=250` (`12/12`) without Markowitz $\mathbb{F}_2$ densification, then hits an intrinsic linear treewidth wall (`seq_min_cut_width` $\approx 0.18 n$, `62..91.25` at `n=350..500`), triggering `UNRESOLVED_MEM_CAP` (`0/8` for `n >= 350`). |

---

## 2. `F7` Construction & Sharp Blindness Validation

### 2.1 Suite Invariants (`benchmarks/f7/manifest.csv`, `reports/the_door/f7_audit.json`)
All `20/20` instances (`family="F7-rand"`, `suite="f7_vault"`, 4 seeds per scale $n \in \{120, 180, 250, 350, 500\}$) satisfy every structural and blindness condition simultaneously:
- **Pure 1-in-3 Hygiene:** `hygiene_ok = true`, `degenerate_clauses = 0`, `duplicate_clauses = 0` (`3` distinct variables per clause, `0` repeated triples).
- **Consistent $\mathbb{F}_2$ System $L(F)$ & Zero Anchors:** `f2_consistent = true`, `f2_rank = m_clauses`, nullity $k = n - m \in \{26, 36, 52, 74, 100\}$, `root_consts = 0`, `root_equiv_pairs = 0`.
- **Alternating-Form Non-Isotropy & Clique Exclusion:** `L2_null = 0` (`l2_rank = m`), `2core = {V_2core: 0, E_2core: 0, alpha_2core: 0.0}`, $\omega(G_{\mathrm{excl}}) = 3$, `k4_cliques_count = 0`.
- **High Hypergraph Girth:** $g_{\mathrm{hyp}} = 6$ ($g_{\mathrm{bip}} = 12$) on `20/20`, with `fle_depth1_any_contradiction = false` and `round_trip_verified = true`.
- **Three-Oracle UNSAT Certification:** `20/20` independently certified UNSAT by `CaDiCaL 1.9.5`, `CryptoMiniSat 5`, and `Z3 PbEq` (and re-verified live on `20/20` from raw OPB + DIMACS CNF files in `e2e_soundness_audit.py`).

### 2.2 Per-Scale `F7` Blindness & Oracle Telemetry (`f7_audit.json`, `door_metrics.json`)

| $n$ | $m$ | $k$ | $\alpha$ | `L2.8` Solved | `L2.8` Avg (s) | `fle_max_cascade` | `L2.8 cp_cuts` *(rolled back)* | $\mathrm{PC}_2$ Ref | $\mathrm{PC}_3$ Ref | $\mathrm{PC}_3$ Avg (s) | CaDiCaL Avg / Max (s) | CMS5 Avg / Max (s) | Z3 `PbEq` Avg / Max (s) | CaDiCaL Core | `min_conn` $\beta$ (`max_s`) | `loc_conn` $\beta$ (`s=8..12`) | `exact_min` $\beta$ |
|---:|---:|---:|---:|---:|---:|---|---|---:|---:|---:|---|---|---|---|---|---|---|
| `120` | `94` | `26` | `0.783333` | `0/4` | `0.5025` | `9..11` | `372..406` | `0/4` | `0/4` | `0.0529` | `0.000504 / 0.000671` | `0.028925 / 0.034589` | `0.003153 / 0.003748` | `89..92` | `1.875` (`8`) | `1.833333..1.909091` | `1.268817..1.271739` |
| `180` | `144` | `36` | `0.800000` | `0/4` | `1.0405` | `11..15` | `546..588` | `0/4` | `0/4` | `0.3827` | `0.001080 / 0.001424` | `0.033336 / 0.034559` | `0.004151 / 0.004537` | `143` | `1.875` (`8`) | `1.909091..1.916667` | `1.236111..1.237762` |
| `250` | `198` | `52` | `0.792000` | `0/4` | `2.4464` | `11..15` | `742..762` | `0/4` | `0/4` | `1.3749` | `0.001984 / 0.002243` | `0.037309 / 0.038182` | `0.006073 / 0.006786` | `190..193` | `2.000` (`6`) | `1.916667..2.000000` | `1.227513..1.244792` |
| `350` | `276` | `74` | `0.788571` | `0/4` | `5.9839` | `13` | `1008..1042` | `0/4` | `0/4` | `10.7465` | `0.005232 / 0.007740` | `0.047851 / 0.049804` | `0.009963 / 0.011113` | `256..270` | `2.000` (`6`) | `1.900000..2.000000` | `1.210728..1.235741` |
| `500` | `400` | `100` | `0.800000` | `0/4` | `8.8570` | `13..15` | `1440..1480` | `0/4` | `0/4` | `94.4051` | `0.007197 / 0.011454` | `0.069972 / 0.072915` | `0.014303 / 0.017657` | `370..392` | `2.000` (`6`) | `1.916667..2.000000` | `1.181818..1.206633` |
| **All** | — | — | `0.7833..0.80` | `0/20` | `3.7661` | `9..15` | `372..1480` | `0/20` | `0/20` | `21.3924` | `0.000402..0.011454` | `0.025929..0.072915` | `0.002576..0.017657` | `89..392` | `1.875..2.0` | `1.833333..2.0` | `1.181818..1.271739` |

**Layer 2.8 Rollback Invariant:** Across all `20/20` instances, `layer28_steps_total = 0`, `layer28_flp_elims_total = 0`, `layer28_cp_forced_units_total = 0`, `layer28_cp_clique_cuts_total = 0`, `layer28_cp_consistent = true`, and `layer28_sp_restarts = 24` (`MAX_SP_RESTARTS_EXHAUSTED`). Although `layer28_cp_cuts` logs `372..1480` internal `IntegerCut` invocations (trivial divisor-1 conflict edges and degree-2 equality chain steps), zero divisor-2 clique cuts or unit bounds are derived, and every temporary CP row is rolled back (`f7_audit.json:2802`).

### 2.3 Sharpness Proofs: `n=80` $\mathrm{PC}_3$ Impossibility, $g \in \{5, 6, 7\}$ Transition, and $\beta$ Expansion Note
1. **Why $n = 80$ Is Mathematically Excluded (`n80_pc3_blindness_floor`):** By the Alternating-Form Identity, `L2_null = 0` enforces full row rank of $L(F)$, so $k = n - m$. At $n = 80$ with $g_{\mathrm{hyp}} \ge 5$, random UNSAT instances require $m \ge 62$ ($\alpha \ge 0.775$), capping $k \le 18$. Hence the degree-$\le 3$ quotient space dimension falls strictly below the $m \cdot k$ quadratic-to-cubic constraint budget:
   - `n80_m62_g5_probe` ($g_{\mathrm{hyp}} = 5, k = 18$, `L2_null = 0`, CaDiCaL UNSAT `0.000282s`): $\binom{18}{\le 3} = 988 < 62 \times 18 = 1116 \implies \mathrm{PC}_3$ refutes (`PC3_ref = true`, `nL3 = 16`, `pc3_basis_size = 859`).
   - `n80_m63_g6_probe` ($g_{\mathrm{hyp}} = 6, k = 17$, `L2_null = 0`, CaDiCaL UNSAT `0.000238s`): $\binom{17}{\le 3} = 834 < 63 \times 17 = 1071 \implies \mathrm{PC}_3$ refutes (`PC3_ref = true`, `nL3 = 15`, `pc3_basis_size = 828`).
2. **Sharp Transition at $g_{\mathrm{hyp}} = 6$ (`girth_comparison`):**
   - `g5_n120_m94_probe` ($g_{\mathrm{hyp}} = 5$, `L2_null = 0`, `min_conn = 1.857143`): collapses immediately under $\mathrm{PC}_3$ (`PC3_ref = true, nL3 = 15`) and Layer 2.8 (`VERIFIED_UNSAT`, `flp_elims = 3`, `steps = 5780`).
   - `g6_n120_vault_ref` ($g_{\mathrm{hyp}} = 6$, `min_conn = 1.875`) and `g6_n500_vault_ref` ($g_{\mathrm{hyp}} = 6$, `min_conn = 2.0`): completely lock $\mathrm{PC}_3$ (`nL3 = 0`) and Layer 2.8 (`UNRESOLVED`, `flp_elims = 0, steps = 0`).
   - `g7_n500_m400_probe` ($g_{\mathrm{hyp}} = 7$, `min_conn = 2.166667`, CaDiCaL `0.129019s`): likewise locks $\mathrm{PC}_3$ and Layer 2.8 (`UNRESOLVED`, `flp_elims = 0, steps = 0`).
3. **Exact $\beta$-Expansion Caveat (`s504004`):** `exact_min_subset_expansion = 13/11` (`1.181818`) on `s504004` arises from a **global** `385`-clause / `455`-variable subset ($455/385 = 13/11$), whereas **local connected subsets** ($s \le 12$) maintain high expansion $\beta \ge 1.916667$ on `s504004` (and $\ge 1.833333$ across all `20/20` `F7` instances), preserving local tree-like 3-colorability.

---

## 3. Head-to-Head Comparison on `F7`

### 3.1 Overall Solver Summary & Telemetry Scope Tags

| Solver | Solve Rate (`20` inst) | Total / Med / Mean RT (s) | Depth Range | `max_int_bits` *(scope)* | Peak Memory *(scope — not uniform across solvers)* | `soundness_verified` | Verdict |
|---|---:|---|---|---:|---|---|---|
| **Layer 2.8 Mirror** | `0/20` (`0%`) | `75.32s` / — / `3.77s` | `0` | — | — | `20/20` (`UNRESOLVED`, 0 false claims) | **`[BLIND ON F7]`** |
| **Control Baseline** (`45s` cap) | `14/20` (`70%`) | `439.02s` / `15.48s` / `21.95s` | `4..10` | `1` *(scalar $\mathbb{F}_2$; `bitmask=n`)* | `2.96–27.66 MB` solved (`2.96 MB` min solved instance, `3.61 MB` `n=120` scale max; `0.32–0.54 MB` `TIMEOUT` omits leaf replay) | `20/20` *(all closed leaves verified)* | **`[PARTIAL / EXPONENTIAL WALL]`** |
| **Key 1 (`Z <-> F2 + SP`, `50s` cap)** | `19/20` (`95%`) *(20/20 at `65s`)* | `244.24s` / `4.98s` / `12.21s` | `2..11` | `1..2` *(SP/Farkas scalar; Farkas bits separate)* | `9.16–52.07 MB` solve RSS delta (`25.69–434.80 MB` solve+build+verify RSS; `1.20–84.11 MB` JSON cert) | `19/19` solved (`false` on `s504003` `TIMEOUT`, `0` false claims) | **`[BREAKS F7]`** |
| **Key 2 (`SP + F2[Z] + FLE4`, `60s` cap)** | `20/20` (`100%`) | `48.39s` / `0.72s` / `2.42s` | `3..12` | `325..4950` *($\binom{k}{2}$ bivector mask; scalar `12..15`)* | `1.48–19.78 MB` *(isolated `tracemalloc` + 1 leaf replay)* | `20/20` | **`[PARTIAL / ACCELERATES]`** *(Stage A `[FALSIFIED]`; Stage B `[BREAKS F7 RUNTIME]`)* |
| **Key 3 (`Standalone Root SoS`)** | `0/20` (`0%`) | `9s` SDP + `4.5s` Padberg cap | `0` | `154` *(on $K_4$ dual witness)* | Included in Stage 1–4 `tracemalloc` | `0` root refutations (`0` false claims) | **`[FALSIFIED / BLIND AT ROOT ON F7]`** |
| **Key 3 (`SpectralFeedbackBrancher`)** | `20/20` (`100%`) | `488.41s` / `19.66s` / `24.42s` | `3..8` | `120..500` *(`BitLedger` bitmask width)* | `2.61–32.38 MB` *(bounded-DFS `tracemalloc`, ~45% below uncapped `s121001` `4.86 MB`)* | `20/20` | **`[PARTIAL / ACCELERATES]`** |
| **Key 4 (`Tensor Dual Min-Cut`, `2^20` cap)** | `12/20` (`60%`) | `240.14s` / `10.29s` / `12.01s` *(overall; `2.18s` solved-only median)* | `28..94` *(rank / `seq_min_cut`)* | `1..5` *(sparse `#SAT` count bits)* | `0.37–160.52 MB` *(peak-table `tracemalloc`, within `0.26%–5.7%` of live)* | `12/12` solved (`false` on `8/8` `MEM_CAP`, `0` false claims) | **`[PARTIAL / ACCELERATES]`** |

### 3.2 Per-Scale Scaling Across $n \in \{120, 180, 250, 350, 500\}$

| $n$ | Metric | Control Baseline | Key 1 (`50s` cap) | Key 2 (`60s` cap) | Key 3 (`Feedback`) | Key 4 (`2^20` cap) |
|---:|---|---|---|---|---|---|
| **`120`** | Solved / RT | `4/4`, med `1.143s` | `4/4`, avg `0.499s` (med `0.525s`) | `4/4`, med `0.126s` | `4/4`, med `6.357s` | `4/4`, avg `0.610s` (med `0.617s`) |
| | Branches / Depth | med `4.5` / `4..5` | avg `7.5` (`3.5` med SP) / `<=5` | med `7.0` (`6.0` 2-way) / `3..5` | med `9.0` / `3..4` | avg `91.0` steps / `28..31` |
| | Peak Mem | `3.61 MB` | `15.22 MB` RSS delta (`2.28–3.15 MB` tm) | `2.44 MB` | `4.25 MB` *(bounded)* | `1.17 MB` |
| **`180`** | Solved / RT | `4/4`, med `6.735s` | `4/4`, avg `2.565s` (med `2.776s`) | `4/4`, med `0.425s` | `4/4`, med `13.972s` | `4/4`, avg `2.375s` (med `2.181s`) |
| | Branches / Depth | med `8.0` / `5..6` | avg `14.75` (`4.5` med SP) / `<=5` | med `9.0` (`9.0` 2-way) / `4..6` | med `13.0` / `5` | avg `137.25` steps / `37..44` |
| | Peak Mem | `6.63 MB` | `19.42 MB` RSS delta | `4.27 MB` | `6.28 MB` *(bounded)* | `20.86 MB` |
| **`250`** | Solved / RT | `4/4`, med `15.484s` | `4/4`, avg `5.034s` (med `4.981s`) | `4/4`, med `0.721s` | `4/4`, med `19.658s` | `4/4`, avg `12.560s` (med `10.290s`) |
| | Branches / Depth | med `11.0` / `6..7` | avg `14.25` (`7.0` med SP) / `<=7` | med `11.0` (`10.0` 2-way) / `4..6` | med `16.0` / `4..6` | avg `177.75` steps / `48..51` |
| | Peak Mem | `11.74 MB` | `29.64 MB` RSS delta | `6.89 MB` | `8.60 MB` *(bounded)* | `58.27 MB` |
| **`350`** | Solved / RT | `2/4`, med `41.630s` | `4/4`, avg `17.417s` (med `17.874s`) | `4/4`, med `3.554s` | `4/4`, med `30.760s` | `0/4` (`MEM_CAP`), avg `24.010s` |
| | Branches / Depth | med `25.0` / `7..10` | avg `30.75` (`22.0` med SP) / `<=11` | med `36.5` (`26.5` 2-way) / `7..10` | med `31.0` / `5..8` | avg `65.0` steps / `61..63` |
| | Peak Mem | `27.66 MB` *(solved; TIMEOUT `0.32–0.33 MB`)* | `35.95 MB` RSS delta | `15.98 MB` | `16.36 MB` *(bounded)* | `160.52 MB` |
| **`500`** | Solved / RT | `0/4`, med `45.002s` | `3/4` (`20/20` at `65s`), avg `35.545s` | `4/4`, med `6.621s` | `4/4`, med `47.244s` | `0/4` (`MEM_CAP`), avg `20.480s` |
| | Branches / Depth | med `15.5` *(censored)* / `6..8` | avg `27.25` (`15.0` med SP) / `<=8` | med `40.5` (`29.0` 2-way) / `7..12` | med `29.0` / `5..7` | avg `45.25` steps / `89..94` |
| | Peak Mem | `0.54 MB` *(TIMEOUT omits leaf replay)* | `52.07 MB` RSS delta (`434.80 MB` verify RSS) | `19.78 MB` | `32.38 MB` *(bounded)* | `159.43 MB` |

---

## 4. Deep Honest Mechanistic Analyses

### 4.1 Control Baseline (`MaxDeg + FLE`): Why Unassisted Branching Hits the `45s` Wall
The Control Baseline pairs static/active max-degree variable branching (`x=1 -> x=0`) with Layer 2.8's $\mathbb{F}_2$ RREF + annihilator/Deg3 closure + 4-pass Failed Literal Elimination (`FLE`) at each node. At $n \le 250$, branching `4..16` times suffices to break the girth-6 local symmetry and trigger FLE cascades (`1.14s -> 6.74s -> 15.48s` median). By $n = 350$, `fle_passes = 4` performs $O(n^2 m)$ probes per DFS node, causing `s352762` and `s352763` to time out (`45.00s`) and all `4/4` instances at $n = 500$ to time out with `12..19` splits still open on the stack. Note the critical telemetry caveat: `peak_memory_bytes` in `results_baseline.json` drops from `27.66 MB` (`n=350`) to `0.54 MB` (`n=500`) solely because `_measure_peak_memory_isolated` replays a representative leaf with `record_proof=True` only when `status == "VERIFIED_UNSAT"`.

### 4.2 Key 1 (`[BREAKS F7]`): Bidirectional $\mathbb{Z} \leftrightarrow \mathbb{F}_2$ Coupling & Shallow Stabbing Planes
Key 1 establishes the cleanest proof-complexity breakthrough on `F7`. Instead of branching on single variables (`x_v = 0/1`) or letting $\mathbb{F}_2$ act only as a one-way preprocessor, Key 1 solves an exact bounded dual simplex LP over the current $\mathbb{Z}$-system (clauses + lifted $\mathbb{F}_2$ equalities/annihilators/cliques + SP halfspaces) and extracts **both**:
1. **Farkas-certified $\mathbb{Z} \to \mathbb{F}_2$ lifts (`251` total across `F7`):** `ZImpliedConstToF2`, `ZImpliedEquivToF2`, `ZImpliedAnnToF2`, and `ZImpliedEqualityToF2` (`a^T x = k \implies \bigoplus_{c_i \text{ odd}} x_i \equiv k \pmod 2`) feed newly forced integer equalities/annihilators directly back into `AlgebraicStateMirror`, collapsing $\mathbb{F}_2$/FLE leaves (`232` `F2_FLE_UNSAT` leaves vs `1` `Z_FARKAS_UNSAT` leaf on `s251987`).
2. **Shallow Stabbing Planes (`214` SP splits total, max depth `11`):** When $x^* = \mathbf{1}/3$ or a fractional LP point survives root cuts, Key 1 branches on a low-bit-width integer hyperplane $a^T x \le b \lor a^T x \ge b + 1$ (`max_int_bits <= 2`).

Key 1 solves `19/20` within `50.0s` (`avg = 12.21s`, `s504003` times out at `50.124s` — and in an isolated M2.1 CLI probe under `--timeout 65.0`, `s504003` closes genuinely as `VERIFIED_UNSAT` in `59.199s` with `29` SP branches, `59` nodes, depth `8`). Its primary bottleneck is pure-Python engineering rather than proof depth: exact `Fraction` simplex + full `key1_sp_certificate_v1` JSON serialization reaches `42.6–84.1 MB` per certificate at $n = 350..500$ (`solve_build_verify_peak_rss_bytes = 434.80 MB`).

### 4.3 Key 2 (`[PARTIAL / ACCELERATES]`): Honest Ablation Decomposition of SP Tides vs Bounded FLE Lookahead
Key 2 achieves `20/20` (`100%`) at `6.62s` median at $n = 500$ (`48.39s` total across all 20 instances), **but its built-in Stage A diagnostics and 7-instance ablation falsify the naive hypothesis that Survey Propagation "tides" alone break `F7`**:
- **Stage A Failure Beyond $n=120$:** Non-backtracking SP converges on `6/20` instances (`4/4` at `n=120` to the uninformative paramagnetic fixed point $p^* \approx 0.9998..0.9999$; `2/4` at `n=180`; `0/12` at $n \ge 250$, oscillating/polarizing around $p^* \approx 0.018..0.076$). Tempered BP (`T = 0.8`) converges on `6/20`. Root `L2_null = 0` and `root_fle_elims_total = 0`. Non-backtracking greedy decimation collapses `20/20` only when greedy guesses happen to enter an UNSAT subtree (`l2_null_after_probe_median = 198.0`), without eliminating backtracking.
- **Controlled 7-Instance Ablation (`comparison_vs_maxdeg`, identical `s_bud`):**
  - `pure_maxdeg` (no lookahead): `283` splits (`26.91s`) — `[8, 10, 19, 39, 39, 95, 73]`.
  - `pure_sp_quotient_no_lookahead`: **`292` splits (`35.92s`, `1.0318x`)** — `[8, 8, 11, 62, 58, 90, 55]` $\implies$ **pure SP+BP+$\mathbb{F}_2[Z]$ quotient ordering gives zero split reduction over `maxdeg`**.
  - `key2_sp_quotient_lookahead4`: **`167` two-way splits (`0.5901x`)** and **`230` total tree splits (`0.8127x`)** in `32.82s` — `[7, 8, 9, 47, 39, 78, 42]` tree (`[6, 8, 8, 34, 28, 53, 30]` 2-way).
- **Mechanistic Verdict:** The dramatic runtime gain (`20/20` under `12.1s`, `6.62s` median at `n=500` vs Control `45s` wall) comes from replacing blind $O(n^2 m)$ full-instance FLE with **quotient-ranked top-4 candidate selection + bounded-budget `probe_bud` FLE lookahead** that prunes forced branches inline. *(Minor counter note: `fle_both_unsat_prunes` omits two sequential lookahead branches at `key2_sp_quotient.py:1859, 1884`, though `inline_fle_prunes`, `iterations_or_branches`, and all verified proof trees are exact.)*

### 4.4 Key 3 (`[FALSIFIED / BLIND AT ROOT]` vs `[PARTIAL / ACCELERATES]`): Why Root Degree-2 SoS/SDP Is Feasible & How Spectral Feedback Helps
Key 3 tests two distinct questions:
1. **Standalone Root Degree-2 SoS + RLT + Padberg Cuts (`[FALSIFIED / BLIND AT ROOT ON F7]`):** Every `F7` instance has $g_{\mathrm{hyp}} = 6$, meaning every radius-2 neighborhood is a hypertree that locally admits valid 1-in-3 colorings matching the uniform moment vector $\mu_i = 1/3$. Consequently, `standalone_root_sdp` proves UNSAT on `0/20` instances at root:
   - At $n = 120$ ($d = 26$), `4/4` converge **strictly primal-feasible** (`feasible = true`, `min_eig in [0.00358206, 0.02218720]`, `max_viol <= 0.00027326`, `primal_psd_gershgorin_verified = true`, margin $2.813 \times 10^{14}$). At $n = 180$, `s181441` likewise converges `feasible = true` in `400` iters (`17.68s`).
   - Even adding `115..6850` violated Padberg triangle inequalities (`[115..332]` at `120`, `[614..690]` at `180`, `[1117..1191]` at `250`, `[1460..1902]` at `350`, `[5734..6850]` at `500`) closes `0/20` at root (`padberg_cuts_closed_root = false` on `20/20`).
   - *(Note: On small low-girth cliques like $K_4^{(3)}$, `DualWitnessExtractor` + `StrictSoundnessGate` still certifies exact integer $\mathbb{Z}[x]$ SoS UNSAT witnesses in `self-test`.)*
2. **`SpectralFeedbackBrancher` (`[PARTIAL / ACCELERATES]`):** Feeding nullspace Douglas–Rachford leverage scores and spectral directions into $\mathbb{F}_2$ + FLE branching solves `20/20` (`6.36s -> 13.97s -> 19.66s -> 30.76s -> 47.24s` median), though `pair_forced_eqs = 0` across all `20/20` instances (`12` pair probes each) confirms the speedup comes from leverage-guided branching rather than root pair equalities. *(Caveat: `peak_memory_bytes` `2.61–32.38 MB` is measured under bounded `rlt_iters=2/1, pad_iters=1, max_dfs_nodes=6/4/2`, ~45% below uncapped `s121001` `4.86 MB`.)*

### 4.5 Key 4 (`[PARTIAL / ACCELERATES]`): Dual-Hypergraph Contraction Until the Linear Treewidth Wall
Key 4 avoids $\mathbb{F}_2$ substitution densification entirely (where Markowitz RREF weight grows to `46..50` per row at $n = 500$) by contracting sparse `dict[int, int]` $2\times 2\times 2$ 1-in-3 clause tensors directly over the dual hypergraph. Because each clause tensor enforces both parity and pairwise NAND simultaneously, Key 4 solves `12/12` instances for $n \le 250$ (`0.61s -> 2.37s -> 12.56s` average, `max_int_bits = 1..5`). However, random high-girth 3-uniform hypergraphs at $\alpha \approx 0.79$ are linear expanders whose cutwidth/treewidth scales linearly with $n$:

| Scale $n$ | `seq_min_cut_width` | `primal_min_fill` | `dual_clique_min_fill` | `bip_min_fill` | `fiedler_cw` | `fm_bisect` | `f2_quotient_cut` | Key 4 Status (`2^20` cap) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `120` | `25.25` | `25.50` | `28.75` | `26.75` | `31.75` | `33.50` | `24.25` | `4/4` `VERIFIED_UNSAT` (`max_entries <= 6,844`) |
| `180` | `36.50` | `40.00` | `46.25` | `39.75` | `48.75` | `49.75` | `33.25` | `4/4` `VERIFIED_UNSAT` (`max_entries <= 126,518`) |
| `250` | `48.50` | `51.25` | `63.25` | `51.75` | `59.50` | `62.75` | `42.75` | `4/4` `VERIFIED_UNSAT` (`max_entries <= 396,352`) |
| `350` | `62.00` | `67.50` | `85.25` | `68.00` | `81.75` | `80.75` | `58.25` | `0/4` (`UNRESOLVED_MEM_CAP` at `1,048,577`) |
| `500` | `91.25` | `101.25` | `132.25` | `102.00` | `115.75` | `117.50` | `72.25` | `0/4` (`UNRESOLVED_MEM_CAP` at `1,048,577`) |

Once `seq_min_cut_width` reaches `62..91.25` ($\approx 0.18 n$), active boundary rank exceeds `38..44` before annihilation and dense frontier growth hits the `1,048,577`-entry cap on `8/8` instances at $n \ge 350$.

---

## 5. Exact Proof-Certificate Specification for Future Rust Layer 3.0 + Lean 4 Verifier

To upgrade Paper III's Python prototypes into a zero-trust **Rust Layer 3.0 + Lean 4** verifier, every UNSAT refutation must emit an explicit, deterministic, replayable certificate. Below are the exact four schemas and mandatory security hardening invariants.

### 5.1 `key1_sp_certificate_v1` (Recursive Stabbing Planes + Exact `Fraction` Farkas + $\mathbb{F}_2$ Bridges)
- **Envelope:** `{"format": "key1_sp_certificate_v1", "n_vars": nat, "m_clauses": nat, "max_int_bits": 1..4096, "max_farkas_int_bits": nat, "root": Node}`
- **Node Union (`kind`):**
  1. `"SP_BRANCH"`: `{"kind": "SP_BRANCH", "phases": [...], "a": [[var, coeff], ...], "b": int, "left": Node, "right": Node}` — `left` appends $a^T x \le b$ to `ineq_rows`; `right` appends $(-a)^T x \le -(b+1)$ to `ineq_rows`. Both branches must refute.
  2. `"F2_FLE_UNSAT"`: `{"kind": "F2_FLE_UNSAT", "phases": [...]}` — final `phases` execution derives $0 = 1$ in $\mathbb{F}_2$ (`derived == true`).
  3. `"Z_FARKAS_UNSAT"`: `{"kind": "Z_FARKAS_UNSAT", "phases": [...], "farkas": FarkasCert}` — certifies exact rational $\Delta(u, y) < 0$ over `(eq_rows, ineq_rows, x in [0,1]^n)`.
- **`FarkasCert`:** `{"u": [[eid, num, den], ...], "y": [[iid, num, den], ...]}` with `den > 0`, `y >= 0`, `eid`/`iid` strictly unique and `0 <= id < len(rows)`.
- **Phase Ordering (`phases[p]`):** `{"f2_steps": [...], "f2_to_z_lifts": [...]}`:
  - **`Z -> F2` Farkas Bridge steps** (permitted in outer `f2_steps`, **disallowed** inside `FailedLiteralElim.sub_steps`):
    - `ZImpliedConstToF2` (`v, val, farkas`): exact $\Delta < 1$ on $x_v$ (`val=0`) or $-x_v$ (`val=1`, $\Delta < 0$).
    - `ZImpliedEquivToF2` (`u, v, rhs, farkas_up, farkas_lo`): two-sided Farkas proof of $x_u - x_v = 0$ (`rhs=0`) or $x_u + x_v = 1$ (`rhs=1`).
    - `ZImpliedAnnToF2` (`u, v, farkas`): exact $\Delta < 2$ on $x_u + x_v$, setting `ann[u][v] = ann[v][u] = 1`.
    - `ZImpliedEqualityToF2` (`a: [[v, c], ...], k, farkas_up, farkas_lo`): exact bounds $< k+1$ on $a^T x$ and $< -k+1$ on $-a^T x$, forcing $\bigoplus_{c_i \text{ odd}} x_i \equiv k \pmod 2$.
  - **`F2 -> Z` Lifts (`f2_to_z_lifts`):** `F2ConstToZ` (`lemma_id, v, val`), `F2EquivToZ` (`eq_id, u, v, rhs`), `F2AnnToZ` (`u, v`), `F2CliqueToZ` (`vars`, len $\ge 3$, pairwise `ann` verified).

### 5.2 Binary Branch-and-Refute Envelope & 17-Step `AlgebraicStateMirror` Leaf Trace
Used by Control Baseline, Key 2, Key 3 (`SpectralFeedbackBrancher`), and Key 1's `f2_steps`:
- **Tree Envelope:** `BranchNode(var, child_1, child_0)` (requiring `0 <= var < n_vars` and no duplicate `var` along any root-to-leaf path) with `LeafNode(assumptions, f2_steps)` where `assumptions == path`.
- **Core 17 Step Kinds (`AlgebraicStateMirror`):**
  1. `ClauseF2Axiom` (`c_idx`)
  2. `F2Xor` (`lhs, rhs`)
  3. `ClauseAnnihilator` (`c_idx, u, v`)
  4. `DupLiteralZero` (`c_idx, v`)
  5. `TripleLiteralContradiction` (`c_idx`)
  6. `EquivAnnihilatorZero` (`eq_id, u, v`)
  7. `ConstOneAnnihilator` (`const_id, u, v`)
  8. `ConstZeroAnnihilator` (`const_id, u, v`)
  9. `SubstAnnihilator` (`eq_id, u, v, w`)
  10. `ClauseMulAllZero` (`c_idx, w`)
  11. `Deg3TransitivityAnnihilator` (`c_idx, w, c_lit, z`)
  12. `NegEquivClauseZero` (`c_idx, eq_id, c_lit`)
  13. `UnitOneForcesZero` (`c_idx, const_id, u, target`)
  14. `UnitTwoZerosForceOne` (`c_idx, z1_id, z2_id, target`)
  15. `UnitAllZeroContradiction` (`c_idx, z1_id, z2_id, z3_id`)
  16. `UnitTwoOnesContradiction` (`c_idx, o1_id, o2_id`)
  17. `FailedLiteralElim` (`v, forced_val, [root_const_refs], sub_steps`) — **Dialect note:** Key 1 passes outer `lin_lemmas`/`ann` with `allow_bridge_steps=False` (no `root_const_refs`), whereas Baseline/Key 2/Key 3/Layer 2.8 restrict `sub_steps` to explicitly authorized `root_const_refs` `[(v, val, lemma_id), ...]`.
- **Verifier Step-Kind Dialect Note:** Key 1's `_verify_f2_step_sequence` supports 16 of the 17 listed `AlgebraicStateMirror` step kinds (omitting `ConstZeroAnnihilator`) plus `LocalClusterF2Axiom` and the 4 `ZImplied*ToF2` bridge steps, whereas `layer28_mirror.py` and `key3_sos_sdp.py` (as well as `baseline_deg_branch_fle.py` and `key2_sp_quotient.py`) support all 17 (including `ConstZeroAnnihilator`).
- **Key 3 Leaf Extensions:** `BranchAssumeConst` (`v, val` authorized against `branch_consts`) and `ExternalF2Eq` (`eq_vars, rhs` authorized against `branch_eqs + extra_eqs`).

### 5.3 `DualWitnessCertificate` (Degree-2 SoS/SDP Exact Integer Witness)
- **Fields:** `n_vars`, `clauses`, `fixed_vars: dict[int, int]`, `c0_int > 0`, `beta_int: int[n]`, `lam_int: int[m]`, `Lam_int: int[m][n]`, `alpha_fixed_int: dict[int, int]`, `mu_terms: [(kind in 1..4, i, j, mu_int >= 0)]`, `S_int: int[n+1][n+1]` (symmetric).
- **Two-Stage Gate (`StrictSoundnessGate`):**
  1. **Exact $\mathbb{Z}[x]$ Identity:** $v(x)^T S_{\mathrm{int}} v(x) + 2\sum \text{multipliers}\cdot\text{axioms}(x) \equiv -2 c_{0,\mathrm{int}} < 0$ ($v(x) = [1, x_0, \dots, x_{n-1}]^T$), matched term-by-term over exact integers.
  2. **Exact PSD Margin:** Prove $S_{\mathrm{int}} - \epsilon_{\mathrm{int}} I \succ 0$ ($\epsilon_{\mathrm{int}} \ge 1$) via scaled integer Cholesky + Gershgorin strict row-diagonal dominance ($R_{\mathrm{int}} = 2^{2p}(S_{\mathrm{int}} - \epsilon_{\mathrm{int}} I) - L_{\mathrm{int}} L_{\mathrm{int}}^T$, $p=24$), optionally cross-checked by Bareiss integer pivots and exact `Fraction` $LDL^T$.

### 5.4 Key 4 Step-by-Step Tensor Projection Certificate (Future Layer 3.0 Upgrade)
Currently `key4_tensor_dual.py:957-994` (`verify_annihilating_step`) verifies only the **final** annihilating contraction `(step_t, prev_bvars, prev_counts)` against `clauses[order[step_t]]`. For Layer 3.0 + Lean 4 machine certification, Key 4 must emit the complete forward projection chain:
- `{"format": "key4_tensor_chain_v1", "n_vars": nat, "order": [c_0, ..., c_{m-1}], "step_t": nat, "layers": [{"bvars": [...], "counts": [[mask, cnt], ...]}]}`
- Invariants from $t = 0$ to `step_t + 1`: `layers[0] = ([], [(0, 1)])`; each transition $t \to t+1$ enforces `cnt > 0`, valid 1-in-3 compatibility on `clauses[order[t]]`, exact marginal summation over eliminated variables, and `layers[step_t + 1].counts == []`.

### 5.5 Mandatory Security Hardening Requirements
1. **`layer28_mirror.py:2396` (`_verify_subproof_with_assumptions`) & `verify_unsat_certificate_mirror` (`:2572-2898`) `< 0` Index Hardening:** As confirmed by live probe in `e2e_audit.json` (`layer28_mirror_neg_index_gap_present: true`), `layer28_mirror.py` checks only `idx >= len(...)` without `idx < 0`, allowing Python negative indexing (`lhs = -1`) to alias from the end of `lin_lemmas` or `clauses`. In Rust Layer 3.0 (`usize`) and Lean 4 (`Fin n` / `Fin m` / `Fin len`), every `c_idx`, lemma ID, row ID, and variable ID **must** enforce `0 <= id < len`. *(Live `F7` spot-checks in `e2e_audit.json` verified `live_solver_neg_indices_found == 0` across Key 1, Baseline, Key 2, and Key 3.)*
2. **Strict Integer Type Guard:** Enforce `type(x) is int` (rejecting Python `bool` as `int` subclass) on all dimensions, variables, coefficients, and IDs.
3. **Rule-Specific Soundness Guards:** Enforce `u != target` in `UnitOneForcesZero` and distinct-literal clause check `len(set(clauses[c_idx])) == 3` in `UnitTwoOnesContradiction` so duplicate literals cannot double-count a single `x_v = 1` lemma.

---

## 6. End-to-End Soundness Audit Summary (`reports/the_door/e2e_audit.json`)

Running `/opt/homebrew/bin/python3.11 reports/the_door/e2e_soundness_audit.py` and `--self-test` verified all six audit gates with **`overall_passed = true`** and **`false_claim_count = 0`**:
1. **`f7_vault_and_blindness` (`passed = true`):** `20/20` OPB/DIMACS-CNF 4-clause bijection verified, `validate_hygiene()` `20/20`, $g_{\mathrm{hyp}} = 6$ ($g_{\mathrm{bip}} = 12$), $\omega(G_{\mathrm{excl}}) = 3$, `k4_cliques_count = 0`, `f2_rank = m`, `L2_null = 0`, `20/20` UNSAT under live `CaDiCaL 1.9.5` and `Z3 PbEq`, exact cross-check with `f7_audit.json`, plus `8/8` live `run_layer28_mirror` re-checks (`n in {120, 180}`) returning `UNRESOLVED` with `0` steps and `0` eliminations.
2. **`solver_json_schemas_and_math` (`passed = true`):** All 5 `results_*.json` files verified across all 3 JSON dialects, `0` false claims, exact `by_scale` and `overall_summary` arithmetic (including all `key1`/`key2`/`key4` scale/overall aggregates and width curves).
3. **`door_metrics_consistency` (`passed = true`):** `reports/the_door/door_metrics.json` reconciled across every `f7_by_scale`, `Layer28_Mirror`, `Control_MaxDeg_FLE`, `Key1`, `Key2` (+ ablation), `Key3` (`standalone_root_sos.proved_unsat_at_root == 0` top-level and across every scale, plus `spectral_feedback_fle` `20/20`), and `Key4` (+ all 7 width scaling curves) field against `f7_audit.json` and `results_*.json`.
4. **`ast_and_import_hygiene` (`passed = true`):** `ast.parse` scan of `layer28_mirror.py`, `baseline_deg_branch_fle.py`, `key1_bidirectional_sp.py`, `key2_sp_quotient.py`, `key3_sos_sdp.py`, and `key4_tensor_dual.py` confirmed zero external SAT/LP/SDP/numpy/scipy/cvxpy/subprocess/eval/exec/importlib/getattr/globals imports, name references, dynamic calls, or aliased dangerous `os` calls.
5. **`live_selftests_and_spot_checks` (`passed = true`):** Subprocess `--self-test` (`key1`, `key3`, `key4`) and `--dry-run` (`baseline` `n=120`, `key2` `n=120,250`) passed; live Python API certificate/witness spot-checks (`n=120` & `n=250`) passed with `0` negative indices; `--self-test` negative-injection suite verified rejection of forged `VERIFIED_SAT`, malformed schema/aggregate math (`baseline`, `key1`, `key2`, `key4`), `door_metrics.json` `proved_unsat_at_root` tampering, forbidden AST/bypass injections (`getattr(__builtins__, "eval")`, `importlib`, aliased/from-imported `os.system`), OPB/CNF literal flips, and synthetic `-1` substeps.
6. **`workspace_boundary_compliance` (`passed = true`):** Zero `.agents/` in workspace root, exact `benchmarks/f7/` bijection (`manifest.csv` + `20` OPB + `20` CNF), exact `reports/the_door/` inventory, and `0` unexpected git paths outside Session B/A boundaries.
