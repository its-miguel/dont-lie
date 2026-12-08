# The Door
*Breaking Algebraic–Integer Blindness via Bidirectional $\mathbb{Z} \leftrightarrow \mathbb{F}_2$ Lifting and Shallow Stabbing Planes*  
*Paper III of the Trilogy: The Wall $\longrightarrow$ Its Map $\longrightarrow$ The Door*

**Miguel Gutierrez** — Independent Researcher (`miguelgutierrezbarcelo@gmail.com`)  
**Code & Lean 4 Artifacts:** https://github.com/its-miguel/dont-lie  
*November 2026*

---

**Abstract.** Across Papers I (*The Wall*, `69/72` high-scale) and II (*Its Map*, `72/72` high-scale plus `22,568` lines of pure Lean `4.36.0`), we established that unidirectional $\mathbb{F}_2 \to \mathbb{Z}$ reasoning combined with depth-1 Failed-Literal Elimination ($\Pi_{\mathrm{DL}}(d, R)$ / Rust Layer 2.8) stalls completely once a Monotone 1-in-3 SAT formula exhibits consistent $\mathbb{F}_2$ parities, zero $\Lambda^2$ odd-boundary nullity (`L2_null = 0`), no $K_4$ exclusion cliques, and hypergraph girth $g_{\mathrm{hyp}} \ge 6$. In this capstone (**Paper III: *The Door***), we construct and certify a `20`-instance `F7` ($n \in \{120, 180, 250, 350, 500\}$, $g_{\mathrm{hyp}} = 6$) locked vault on which Layer 2.8, $\mathrm{PC}_2(\mathbb{F}_2)$, $\mathrm{PC}_3(\mathbb{F}_2)$, and standalone root degree-2 Sum-of-Squares all score **`0/20` (`0%`)**. We then design, falsify, and verify four candidate escape mechanisms (**Keys 1–4**) head-to-head. Our positive synthesis—combining **Key 1** (Farkas-certified bidirectional $\mathbb{Z} \leftrightarrow \mathbb{F}_2$ lifts and shallow Stabbing Planes with integer hyperplane bit-width `max_int_bits = 2`) and **Key 2**'s quotient-ranked top-4 bounded FLE lookahead—yields **Rust Layer 3.0**, which breaks `F7` at **`20/20` (`100%`)** in `19.998s` total (`224` SP branches, max depth `9`, `744` pre-pruning / `734` post-pruning Farkas lifts) while maintaining zero regressions across `140/140` parity, `72/72` `F1`–`F5`, and `18/18` `F6` (**`92/92` combined `F1`–`F5`+`F7`; `110/110` including `F6`**). Equally centrally, controlled ablations *falsify* three tempting shortcuts: pure SP+quotient ordering without lookahead (`1.0318x` splits vs. `MaxDeg`), standalone root degree-2 SoS/SDP + Padberg cuts (`0/20` closed), and dual-hypergraph tensor contraction beyond $n \ge 350$ due to an intrinsic linear treewidth wall ($w \approx 0.18n$). Finally, we extend pure Lean `4.36.0` (`0` Mathlib, `0` `sorry`, `0` custom axioms) from `22,568` to **`26,815` lines** across `16` files with a `32`-rule `UnifiedProofStep` and recursive `ProofTree` soundness theorem (`proof_tree_sound`), exporting and compressing the real $g_{\mathrm{hyp}} = 6$ certificate `F7120s121001Cert` (`19,671 -> 3,264` pruned Rust steps `-> 3,268` Lean steps, depth `3`) and proving it UNSAT via pure-kernel `by decide` (`lake build`: **`34/34` jobs**, `0` errors, `0` warnings, `#print axioms`: `[propext, Classical.choice, Quot.sound]` only).

---

## 1. Introduction and Trilogy Synthesis: *The Wall* $\to$ *Its Map* $\to$ *The Door*

### 1.1 Completing the Monotone 1-in-3 SAT Trilogy

Paper I (*Don't Lie / The Wall* [8]) introduced a zero-backtracking, proof-carrying Rust solver for Monotone 1-in-3 SAT ($x_a + x_b + x_c = 1$), demonstrating that an adversarial falsification loop over $\mathbb{F}_2$ parity algebra, gadget peeling, $\mathbb{Z}$ cutting planes, and depth-1 Failed-Literal Elimination (FLE) could resolve `140/140` parity instances and `69/72` (`95.8%`) high-scale benchmarks in `328.8 KB` of RAM while checking refutations up to `783` variables inside Lean 4's kernel. Paper II (*Its Map* [9]) diagnosed the exact algebraic and geometric barriers of that unified unidirectional system $\Pi_{\mathrm{DL}}(d, R)$: it proved the Hypertree Affine Hull Theorem (Lemma A), characterized $\mathrm{PC}_2(\mathbb{F}_2)$ via Odd-Boundary Non-Isotropy (`Lambda2Obstruction.lean`), proved Constructive Rainbow 3-Coloring Local Rank-$\infty$ Cutting Planes Immunity (`expansion18_rank_inf_immunity` in `DualPhiImmunity.lean`), upgraded `verifier.rs` depth-1 FLE to lift Rust Layer 2.8 to `72/72` (`100.0%`) on `F1`–`F6` in `7.898s`, and sealed a `22,568`-line pure Lean 4 codebase (`32/32` `lake build` jobs).

Yet *Its Map* also revealed exactly where $\Pi_{\mathrm{DL}}(d, R)$ hits a structural wall. Recall Paper II's "Two Ghosts" picture:
- **The $\mathbb{F}_2$ Ghost:** When $m < n$ and $L(F)$ has full row rank $m$, the parity subspace has dimension $k = n - m > 0$ ($2^k$ parity solutions). At $g_{\mathrm{hyp}} \ge 6$ and `L2_null = 0`, neither local gadget peeling nor $\mathrm{PC}_2(\mathbb{F}_2)$ nor matched-density $\mathrm{PC}_3(\mathbb{F}_2)$ nor depth-1 FLE extracts a single root constant or contradiction.
- **The $\mathbb{Z}$ Ghost:** The uniform fractional point $x^* = \mathbf{1}/3$ satisfies every clause equality ($1/3+1/3+1/3=1$), box bound ($0 \le 1/3 \le 1$), exclusion edge, and triangle clique cut ($K_4$-free by Lemma D1). As long as the $\mathbb{F}_2 \to \mathbb{Z}$ bridge is unidirectional and empty, integer cutting planes never move.

**Paper III (*The Door*)** asks: *what is the minimal, machine-certifiable extension $\Pi_{\mathrm{Door}}$ beyond $\Pi_{\mathrm{DL}}(d, R)$ that shatters the $g_{\mathrm{hyp}} = 6$ wall without losing exact low-bit-width integer verification?* Table 1 summarizes the complete progression across all three papers.

| Dimension | Paper I (*The Wall*) | Paper II (*Its Map*) | Paper III (*The Door*) |
| :--- | :--- | :--- | :--- |
| **Core Objective** | Zero-backtracking 4-lens solver & pure-kernel `by decide` bridge | Formalize $\Pi_{\mathrm{DL}}(d, R)$ algebraic & geometric blindness barriers | Break $g_{\mathrm{hyp}}=6$ blindness via bidirectional $\mathbb{Z} \leftrightarrow \mathbb{F}_2$ + shallow SP |
| **Rust Solver Layer** | Layer 2.8 pre-upgrade (`46/72` L2 $\to$ `69/72` L2.8) | Layer 2.8 upgraded (`47/72` L2 $\to$ `72/72` L2.8 in `7.898s`) | **Layer 3.0**: Key 1 Farkas+SP + Key 2 Top-4 FLE + cone pruning |
| **140-Parity / `F1`–`F5` / `F6`** | `140/140` / `69/72` (`95.8%`) / `17/18` | `140/140` / `72/72` (`100%`) / `18/18` | `140/140` / `72/72` (`100%`) / `18/18` |
| **`F7` Vault (`20` inst., $g_{\mathrm{hyp}}=6$)** | — | `0/20` (`0%` — L2.8, $\mathrm{PC}_2$, $\mathrm{PC}_3$ all blind) | **`20/20` (`100%`)** in `19.998s` (`224` SP branches, depth $\le 9$) |
| **Combined High-Scale** | `69/72` (`95.8%`) | `72/72` (`100.0%`) | **`92/92` (`100.0%`)** (`72/72` `F1`–`F5` + `20/20` `F7`; `110/110` w/ `F6`) |
| **Integer Bit-Width** | $\le 4$ bits / `328.8 KB` RAM | $\le 4$ bits / `328.8 KB` RAM | `max_int_bits = 2` (`max_farkas_int_bits` $\in [6, 30]$) |
| **Pure Lean 4.36.0 Codebase** | Phase 1 kernel checker (`22` `lake` jobs; `by decide` to `n=783`) | `22,568` lines across `15` `.lean` files (`32/32` `lake` jobs) | **`26,815` lines** across `16` `.lean` files (`34/34` `lake` jobs; `32` rules + `ProofTree`) |
| **Flagship Lean 4 Artifacts** | `unified_certificate_sound` (`tseitin_610`, `php_637`, `hybrid_783`) | `hypertree_affine_hull`, `odd_boundary_...`, `expansion18_rank_inf_immunity`, `f4_300_s4511_unsat` | `proof_tree_sound`, `layer3_*` (`3` pos + `4` neg tests), `f7_120_s121001_unsat` (`3,268` steps) |
| **Falsified Hypotheses** | Pairwise flows; naive `Fraction` Cholesky (`3,566` bits) | Naive BO06, $L_\infty$, global $|S|>r$, $g=6$ $[A\mid A^\top]$, `verifier.rs` FLE blindness | Pure SP+quotient ordering (`1.0318x`); standalone root SoS (`0/20`); Tensor Min-Cut ($w \approx 0.18n$) |

*Table 1: Trilogy Synthesis across The Wall (Paper I), Its Map (Paper II), and The Door (Paper III). High-scale counts reflect the `72`-instance `F1`–`F5` suite ($n \in \{150, 300, 600\}$) and the `20`-instance `F7` ($g_{\mathrm{hyp}} = 6$, $n \in \{120\text{--}500\}$) vault; the coupled `F6` suite adds `18` instances (`9S/9U`), bringing Paper III's full regression total to `110/110` (plus `140/140` parity).*

### 1.2 Architecture of *The Door*: Bidirectional $\mathbb{Z} \leftrightarrow \mathbb{F}_2$ and `ProofTree`

The architectural diagram below contrasts Paper III's bidirectional $\Pi_{\mathrm{Door}}$ loop against Paper II's unidirectional $\Pi_{\mathrm{DL}}(d, R)$. Rather than introducing an untrusted external solver or blowing up integer bit-widths, `Layer30Solver` couples sparse $\mathbb{F}_2$ Markowitz elimination and depth-1 FLE directly with a sparse bounded dual simplex solver via exact Farkas-certified lifts, while isolating recursive integer branching ($a^\top x \le b_{\mathrm{le}} \lor a^\top x \ge b_{\mathrm{ge}}$, $b_{\mathrm{ge}} \le b_{\mathrm{le}} + 1$) inside a clean inductive `ProofTree` checked by both `rust_layer2/src/verifier.rs` and Lean 4's `Certificate.lean`.

```mermaid
flowchart TD
    L1["Lens 1: F2 Parity + Annihilators + Top-4 FLE<br/>Sparse Markowitz RREF, Deg3, Quotient-Ranked Lookahead"]
    L2["Lens 2: Z Polytope + Bounded Dual Simplex<br/>Clauses, Box Bounds, CG Cuts, Exact Rational Duals"]
    F2Z["F2 -> Z Lifts:<br/>IntegerConstLift, EquivLift, AntiEquivLift, AnnLift, CliqueLift"]
    Z2F["Z -> F2 Farkas Lifts (Root/Prefix Only):<br/>ZImpliedConst, Ann, Equiv, EqualityToF2"]
    SP["Shallow Stabbing Planes ProofTree (geRhs <= leRhs + 1)<br/>Split(prefix, a, b_le, b_ge, T_le, T_ge) | Leaf(steps) -> Cone Pruner -> verify_proof_tree / Lean 4 proof_tree_sound"]

    L1 --> F2Z
    F2Z --> L2
    L2 --> Z2F
    Z2F --> L1
    L1 -.-> SP
    L2 -.-> SP
```

### 1.3 Contributions and Honesty Discipline

Every empirical claim in this manuscript is bound to verified artifacts in `reports/the_door/`, `rust_layer2/`, and `lean4_layer3/`, independently audited by `e2e_soundness_audit.py` (`overall_passed = true`, `false_claim_count = 0`). Following Paper I and Paper II's "Don't Lie" standard, we explicitly distinguish:
1. **Certified successes:** Rust Layer 3.0 resolves `92/92` high-scale instances (`72/72` `F1`–`F5` + `20/20` `F7`) plus `18/18` `F6` (`110/110`) and `140/140` parity with `22/22` `cargo test` passing (including `6` negative malformed-certificate tests) and `71/71` Python unit tests passing.
2. **Falsified mechanisms:** Pure SP+quotient branching without lookahead (`1.0318x`), standalone root SoS/SDP (`0/20`), and tensor contraction at $n \ge 350$ ($w \approx 0.18n$) are reported with exact failure telemetry.
3. **End-to-end pure Lean 4.36.0 kernel verification:** All `16` modules (`26,815` lines, including `ProofTree`, `proof_tree_sound`, `3` positive + `4` negative `by decide` tests, and the real $g_{\mathrm{hyp}}=6$ `F7120s121001Cert.lean` proved UNSAT via pure-kernel `by decide`) pass live `lake build` (`34/34` jobs, `0` errors, `0` warnings, `0` forbidden constructs, and `#print axioms` = `[propext, Classical.choice, Quot.sound]` only).

---

## 2. The Locked `F7` Vault and Sharpness Validation

### 2.1 Constructive Invariants of `F7`

Paper II established that algebraic and geometric blindness in $\Pi_{\mathrm{DL}}(d, R)$ require four simultaneous properties on NP-complete Monotone 1-in-3 SAT [16] (whose random satisfiability threshold sits at $\alpha_c \approx 0.6263$ [14], distinct from signed 1-in-3 SAT [1]): (i) pure ternary hygiene (`3` distinct variables per clause, no duplicate clauses), (ii) a full-rank consistent $\mathbb{F}_2$ linear parity system $L(F)$ with zero root constants or binary equivalences, (iii) non-isotropic $\Lambda^2$ odd boundaries (`L2_null = 0`) and $K_4$-free exclusion graph ($\omega(G_{\mathrm{excl}}) = 3$), and (iv) hypergraph girth $g_{\mathrm{hyp}} \ge 6$ ($g_{\mathrm{bip}} \ge 12$) with high local expansion. To test mechanisms on formulas where $\Pi_{\mathrm{DL}}(d, R)$ fails completely, we constructed the `F7` vault (`benchmarks/f7/`): `20` random unsatisfiable Monotone 1-in-3 SAT instances across five scales $n \in \{120, 180, 250, 350, 500\}$ (`4` seeds per scale, $\alpha = m/n \in [0.783333, 0.800000]$, parity nullity $k = n - m \in [26, 100]$).

Across all `20/20` instances (`reports/the_door/f7_audit.json` and `door_metrics.json`):
- **Hygiene and Round-Trip Equivalence:** `hygiene_ok = true`, `degenerate_clauses = 0`, `duplicate_clauses = 0`, `round_trip_verified = true`, and `opb_cnf_eq = true` across all DIMACS CNF and OPB encodings.
- **Algebraic & Girth Invariants:** $g_{\mathrm{hyp}} = 6$ ($g_{\mathrm{bip}} = 12$), `f2_consistent = true`, `f2_rank = m`, `root_consts = 0`, `root_equiv_pairs = 0`, `L2_null = 0`, empty 2-core (`V_2core = 0, E_2core = 0, alpha_2core = 0.0`), $\omega(G_{\mathrm{excl}}) = 3$ (`k4_cliques_count = 0`), and `fle_depth1_any_contradiction = false` (with maximum single-probe cascade lengths in `[9, 15]`).
- **Three-Oracle Ground Truth:** All `20/20` instances are independently certified UNSAT by `CaDiCaL 1.9.5` [3] (`0.000402–0.011454s`, UNSAT core sizes `89–392`), `CryptoMiniSat 5` [17] (`0.025929–0.072915s`), and `Z3 PbEq` [5] (`0.002576–0.017657s`).

| $n$ | $m$ | $k$ | $\alpha$ | `L2.8` | `L2.8` Avg (s) | `L2.8 cp_cuts`* | `fle_casc` | $\mathrm{PC}_2$ / $\mathrm{PC}_3$ | $\mathrm{PC}_3$ Avg (s) | CaDiCaL Avg (s) | `min_conn` $\beta$ | `loc_conn` $\beta$ ($s\le 12$) | `exact_min` $\beta$ |
| ---: | ---: | ---: | ---: | :---: | ---: | :--- | :---: | :---: | ---: | ---: | :--- | :--- | :--- |
| 120 | 94 | 26 | 0.7833 | 0/4 | 0.5025 | 372–406 | 9–11 | 0/4 / 0/4 | 0.0529 | 0.000504 | 1.875 ($s=8$) | 1.8333–1.9091 | 1.2688–1.2717 |
| 180 | 144 | 36 | 0.8000 | 0/4 | 1.0405 | 546–588 | 11–15 | 0/4 / 0/4 | 0.3827 | 0.001080 | 1.875 ($s=8$) | 1.9091–1.9167 | 1.2361–1.2378 |
| 250 | 198 | 52 | 0.7920 | 0/4 | 2.4464 | 742–762 | 11–15 | 0/4 / 0/4 | 1.3749 | 0.001984 | 2.000 ($s=6$) | 1.9167–2.0000 | 1.2275–1.2448 |
| 350 | 276 | 74 | 0.7886 | 0/4 | 5.9839 | 1008–1042 | 13–13 | 0/4 / 0/4 | 10.7465 | 0.005232 | 2.000 ($s=6$) | 1.9000–2.0000 | 1.2107–1.2357 |
| 500 | 400 | 100 | 0.8000 | 0/4 | 8.8570 | 1440–1480 | 13–15 | 0/4 / 0/4 | 94.4051 | 0.007197 | 2.000 ($s=6$) | 1.9167–2.0000 | 1.1818–1.2066 |
| **All** | — | — | 0.783–0.80 | **0/20** | **3.7661** | 372–1480 | 9–15 | **0/20** / **0/20** | **21.3924** | 0.0004–0.0115 | 1.875–2.000 | 1.8333–2.0000 | 1.1818–1.2717 |

*Table 2: Per-scale structural invariants, total $\Pi_{\mathrm{DL}}$ blindness (`Layer28_Mirror`, $\mathrm{PC}_2$, $\mathrm{PC}_3$), and three-oracle ground truth across the `20`-instance `F7` vault. \*All `372–1,480` internal `L2.8 cp_cuts` on `F7` are trivial divisor-1 steps rolled back with `steps_total = 0`, `flp_elims_total = 0`, `cp_forced_units_total = 0`, and `cp_clique_cuts_total = 0`.*

### 2.2 Complete $\Pi_{\mathrm{DL}}$ Blindness and Sharpness Probes

Table 2 and Figure 1 confirm that `F7` locks every unidirectional baseline completely:
- **Layer 2.8 Mirror Rollback Invariant:** Across all `20/20` instances, `Layer28_Mirror` exhausts all `24` Survey Propagation restarts in `75.3210s` total (`3.7661s` mean) while keeping `0` proof steps, `0` FLE eliminations, `0` forced CP units, and `0` clique cuts (`cp_consistent = true` on `20/20`).
- **Quotient $\mathrm{PC}_2(\mathbb{F}_2)$ and $\mathrm{PC}_3(\mathbb{F}_2)$ Blindness:** Neither $\mathrm{PC}_2(\mathbb{F}_2)$ (`0/20`) nor $\mathrm{PC}_3(\mathbb{F}_2)$ (`0/20`) refutes a single `F7` instance, despite $\mathrm{PC}_3$ runtime exploding from `0.0529s` (`n=120`) to `94.4051s` (`n=500`, `21.3924s` overall mean), consistent with classical Polynomial Calculus degree barriers [15].
- **Why $n=80$ Is Excluded (`n80_pc3_blindness_floor`):** Full $\mathbb{F}_2$ rank with `L2_null = 0` forces $k = n - m$. At $n=80$ with $g_{\mathrm{hyp}} \ge 5$, random UNSAT instances require $m \ge 62$, capping $k \le 18$ so that the degree-$\le 3$ quotient monomial budget $\binom{k}{\le 3}$ drops below $m \cdot k$: `n80_m62_g5_probe` gives $\binom{18}{\le 3} = 988 < 62 \times 18 = 1,116$ (`PC3_ref = true`, `nL3 = 16`, basis `859`), and `n80_m63_g6_probe` gives $\binom{17}{\le 3} = 834 < 63 \times 17 = 1,071$ (`PC3_ref = true`, `nL3 = 15`, basis `828`).
- **Sharp Girth Transition at $g_{\mathrm{hyp}} = 6$ & Expansion Caveat:** At $n=120, m=94$, lowering girth by one step to $g_{\mathrm{hyp}} = 5$ (`g5_n120_m94_probe`, `min_conn = 1.857143`) causes immediate collapse under both $\mathrm{PC}_3$ (`nL3 = 15`) and Layer 2.8 (`VERIFIED_UNSAT`, `3` FLE eliminations, `5,780` steps). At $g_{\mathrm{hyp}} = 6$ (`g6_n120_vault_ref`, `g6_n500_vault_ref`) and $g_{\mathrm{hyp}} = 7$ (`g7_n500_m400_probe`, `min_conn = 2.166667`), both $\mathrm{PC}_3$ and Layer 2.8 lock at `0` steps. Finally, `s504004`'s global minimum subset expansion `13/11 = 1.181818` (`455` variables over `385` clauses) reflects a large global subgraph, whereas every local connected subset ($s \le 12$) across all `20` `F7` instances maintains $\beta \ge 1.833333$ ($\ge 1.916667$ on `s504004`), preserving local 3-colorability.

![The F7 Locked Vault and Unidirectional Blindness Wall](../reports/the_door/paper3_fig1_f7_locked_vault.png)
*Figure 1: The `F7` Locked Vault ($g_{\mathrm{hyp}} = 6$) and Unidirectional Blindness Wall: (A) Paper II suites (`72/72` on `F1`–`F5`, `18/18` on `F6`) vs. `0/20` across Layer 2.8, $\mathrm{PC}_2$, $\mathrm{PC}_3$, and standalone root SoS on `F7` (against `20/20` three-oracle UNSAT ground truth); (B) $n=80$ $\mathrm{PC}_3$ impossibility floor, sharp $g_{\mathrm{hyp}} = 5 \to 6 \to 7$ transition, $\mathrm{PC}_3$ vs. Layer 2.8 blind scaling, and local ($\beta \ge 1.833$) vs. global (`13/11`) expansion profiles.*

---

## 3. Theory of Bidirectional $\mathbb{Z} \leftrightarrow \mathbb{F}_2$ Lifting and Shallow `ProofTree`s

Why does $\Pi_{\mathrm{DL}}(d, R)$ fail on `F7` while `Key 1` succeeds with `max_int_bits = 2` and shallow splits? Because breaking the Two Ghosts requires *bidirectional* communication across the $\mathbb{Z}$ Gomory–Chvátal Cutting Planes lens [4] and the $\mathbb{F}_2$ parity lens coupled with exact integer hyperplane dichotomy (Stabbing Planes [2]), extending proof systems that mix linear equations and inequalities [10] into a minimal kernel-checkable schema.

### 3.1 Bidirectional Farkas-Certified $\mathbb{Z} \leftrightarrow \mathbb{F}_2$ Lifting

We extend Paper II's `25`-constructor `UnifiedProofStep` (`Certificate.lean:533–578`) with `7` exact bidirectional bridge rules (`32` total constructors, matching all `31` `ProofStep` variants in `rust_layer2/src/verifier.rs` plus `.f2Contradiction`):

**Definition 3.1 (Bidirectional Bridge Rules in $\Pi_{\mathrm{Door}}$).** *Given a verifier state $\sigma = (\mathcal{L}_{\mathbb{F}_2}, \mathcal{I}_{\mathbb{Z}}, \mathcal{A})$ storing verified $\mathbb{F}_2$ linear equations $\mathcal{L}_{\mathbb{F}_2}$, verified integer linear inequalities $\mathcal{I}_{\mathbb{Z}}$ of the form $\sum_i c_i x_i \le b$, and verified quadratic annihilators $\mathcal{A}$ ($x_u x_v = 0$):*
1. **Expanded $\mathbb{F}_2 \to \mathbb{Z}$ Lifts (`3` rules):**
   - `IntegerAntiEquivLift(eq_id, u, v, isUpper)`: from $x_u \oplus x_v = 1$ in $\mathcal{L}_{\mathbb{F}_2}$, emit $x_u + x_v \le 1$ (`isUpper=true`) or $-x_u - x_v \le -1$ (`isUpper=false`).
   - `IntegerAnnLift(u, v)`: from $u \neq v$ and $(u, v) \in \mathcal{A}$, emit $x_u + x_v \le 1$.
   - `IntegerCliqueLift(S)`: from nonempty $S \subseteq V$ pairwise in $\mathcal{A}$, emit $\sum_{v \in S} x_v \le 1$.
2. **Farkas-Certified $\mathbb{Z} \to \mathbb{F}_2$ Lifts (`4` rules):** *For nonnegative integer parent combinations $\mathrm{linComb}(P) := \sum_{(r, \lambda) \in P} \lambda \cdot \mathcal{I}_{\mathbb{Z}}[r]$ with $\lambda \ge 0$ (via `resolveParents`):*
   - `ZImpliedConstToF2(P, v, val)`: if $\mathrm{linComb}(P)$ simplifies to $c\, x_v \le \beta$ with $0 < c \land \beta < c$ (for `val=0`), or $c < 0 \land \beta < 0$ (for `val=1`), emit $x_v = \mathrm{val}$ into $\mathcal{L}_{\mathbb{F}_2}$.
   - `ZImpliedAnnToF2(P, u, v)`: if $u \neq v$ and $\mathrm{linComb}(P)$ simplifies to $c_1 x_u + c_2 x_v \le \beta$ with $c_1, c_2 > 0$ and $\beta < c_1 + c_2$, emit $x_u x_v = 0$ into $\mathcal{A}$.
   - `ZImpliedEquivToF2(P_up, P_lo, u, v, rhs, d_up, d_lo)`: with $u \neq v$ and $d_{\uparrow}, d_{\downarrow} > 0$, verify two-sided strict integer gaps—either $d_{\uparrow}(x_u + x_v) < 2 d_{\uparrow}$ and $-d_{\downarrow}(x_u + x_v) < 0$ (for `rhs=1`), or $d_{\uparrow}(x_u - x_v) < d_{\uparrow}$ and $d_{\downarrow}(-x_u + x_v) < d_{\downarrow}$ (for `rhs=0`)—to emit $x_u \oplus x_v = \mathrm{rhs}$ into $\mathcal{L}_{\mathbb{F}_2}$.
   - `ZImpliedEqualityToF2(P_up, P_lo, c, k, d_up, d_lo)`: with $d_{\uparrow}, d_{\downarrow} > 0$, verify $d_{\uparrow}(\mathbf{c}^\top x) \le \beta_{\uparrow} < d_{\uparrow}(k+1)$ and $-d_{\downarrow}(\mathbf{c}^\top x) \le \beta_{\downarrow} < d_{\downarrow}(-k+1)$ over $x \in \{0,1\}^n$ (forcing $\mathbf{c}^\top x = k$), and emit $\bigoplus_{c_i \text{ odd}} x_i \equiv k \pmod 2$ into $\mathcal{L}_{\mathbb{F}_2}$.

**Theorem 3.2 (Soundness of Bidirectional Lifts & Root/Prefix-Only Invariant `[PROVED]` + `[STATIC + PYTHON REPLAY VERIFIED]`).** *Let $x : V \to \{0,1\}$ satisfy every Monotone 1-in-3 clause of $F$ and every invariant in $\sigma$. Then:*
1. *Every step in Definition 3.1 preserves `StateSound x sigma`: integer inequalities from `ZImplied*` enforce the exact $\mathbb{F}_2$ or annihilator conclusion over $\{0,1\}^n$, and `ZImpliedEqualityToF2` holds because integer strict inequalities $d_{\uparrow}(\mathbf{c}^\top x) < d_{\uparrow}(k+1)$ and $-d_{\downarrow}(\mathbf{c}^\top x) < d_{\downarrow}(-k+1)$ with $d_{\uparrow}, d_{\downarrow} > 0$ imply $\mathbf{c}^\top x = k$ in $\mathbb{Z}$, hence $\sum_i (c_i \bmod 2)\, x_i \equiv k \pmod 2$.*
2. ***Root/Prefix-Only Invariant:*** *Disallowing all `integer*` and `zImplied*` rules inside depth-1 `FailedLiteralElim.subSteps` (`checkSubStep` in `Certificate.lean:844–962` and `verify_subproof_with_assumptions` in `verifier.rs:1575`) prevents speculative branch inequalities from leaking across FLE assumptions and keeps `checkSubStep` strictly non-recursive.*

### 3.2 Shallow Stabbing Planes `ProofTree` & Dichotomy Soundness

Unlike depth-1 FLE, Stabbing Planes [2] on `F7` branches recursively on integer linear inequalities up to depth `9–11`. Encoding recursive trees inside flat `UnifiedProofStep` lists would force nested well-founded list induction in Lean 4. Instead, both `rust_layer2/src/verifier.rs` and `Certificate.lean:2025–2112` isolate branching in an inductive `ProofTree`:
$$\mathtt{ProofTree} ::= \mathtt{leaf}(\mathrm{steps}) \;\mid\; \mathtt{split}(\mathrm{prefixSteps},\, \mathbf{a},\, b_{\mathrm{le}},\, b_{\mathrm{ge}},\, T_{\le},\, T_{\ge}).$$
At every `split` node, the checker verifies that $\mathbf{a}$ is nonempty, checks the explicit integer dichotomy guard
$$b_{\mathrm{ge}} \le b_{\mathrm{le}} + 1,$$
runs `prefixSteps` once via `checkSteps` to yield $\sigma_{\mathrm{pre}}$ (sharing pre-split Farkas lifts and FLE deductions across both children without duplication), and recurses on $(\sigma_{\mathrm{pre}} + \{\mathbf{a}^\top x \le b_{\mathrm{le}}\},\, T_{\le})$ and $(\sigma_{\mathrm{pre}} + \{-\mathbf{a}^\top x \le -b_{\mathrm{ge}}\},\, T_{\ge})$.

**Theorem 3.3 (Shallow Stabbing Planes `ProofTree` Soundness `[PROVED]` + `[STATIC + PYTHON REPLAY VERIFIED]`).** *If `verifyProofTree F tree = true`, then $\neg \exists x : \mathbb{N} \to \mathrm{Bool},\ \mathtt{SatisfiesFormula}\ F\ x$.*

*Proof Sketch (`proof_tree_sound_aux`, `Certificate.lean:2056–2112`).* By structural induction on `tree` generalizing the verifier state $\sigma$ satisfying `StateSound x sigma`:
- **Base case (`.leaf steps`):** `checkSteps` terminates in $\sigma'$ with $\sigma'.\mathtt{refuted} = \mathtt{true}$; by `checkSteps_sound`, $\sigma'.\mathtt{refuted} = \mathtt{true} \to \mathrm{False}$.
- **Inductive case (`.split prefixSteps a b_le b_ge T_le T_ge`):** First `checkSteps_sound` preserves `StateSound x sigma_pre`. Since $x_v \in \{0,1\} \subseteq \mathbb{Z}$, $\mathbf{a}^\top x$ is an integer. Either $\mathbf{a}^\top x \le b_{\mathrm{le}}$, in which case pushing $\langle \mathbf{a}, b_{\mathrm{le}} \rangle$ preserves `StateSound` and the left induction hypothesis yields `False`; or $\mathbf{a}^\top x > b_{\mathrm{le}}$, which combined with $b_{\mathrm{ge}} \le b_{\mathrm{le}} + 1$ yields $(-\mathbf{a})^\top x \le -b_{\mathrm{ge}}$ by integer arithmetic (`omega`), and the right induction hypothesis yields `False`.

Because $b_{\mathrm{ge}}$ is stored explicitly and checked via `decide (geRhs <= leRhs + 1)`, invalid gap certificates such as $b_{\mathrm{ge}} = b_{\mathrm{le}} + 2$ are rejected immediately. $\blacksquare$

> **Pocket Example — How One Integer Split Collapses the $\mathbb{F}_2$ Ghost:**  
> In a formula where $x^* = \mathbf{1}/3$ survives all clause and clique cuts, consider a sparse hyperplane cut $x_0 + x_1 \le 0$ vs. $x_0 + x_1 \ge 1$ (`max_int_bits = 1`, or coefficients in $\{-2,-1,0,1,2\}$ for `max_int_bits = 2`). On the left branch ($x_0 + x_1 \le 0$), `ZImpliedConstToF2` uses $x_0 + x_1 \le 0$ and box bounds $-x_1 \le 0$ (resp. $-x_0 \le 0$) to push $x_0 = 0, x_1 = 0$ into $\mathcal{L}_{\mathbb{F}_2}$; on the right branch ($-x_0 - x_1 \le -1$), `ZImpliedEqualityToF2` combined with a clause $x_0 + x_1 + x_2 = 1$ forces $x_2 = 0$ and feeds $x_0 \oplus x_1 = 1$ directly into $\mathbb{F}_2$ RREF and FLE, collapsing the remaining parity kernel.

---

## 4. Head-to-Head Evaluation of Keys 1–4 and Falsified Hypotheses

We implemented and benchmarked a Control Baseline and four distinct algorithmic keys across all `20` `F7` instances under strict certificate verification (`results_{baseline,key1,key2,key3,key4}.json`, `door_metrics.json`). Tables 3 and 4 report exact solver metrics alongside explicit telemetry scope tags (since peak memory and `max_int_bits` measure solver-specific structures across Python prototypes).

| Solver | Budget Cap | Solved | Total / Med RT (s) | Branches / Depth | `max_int_bits` / Peak Mem (Scope) | Verdict |
| :--- | :--- | ---: | ---: | :--- | :--- | :--- |
| **Layer 2.8 Mirror** | `24` SP restarts | `0/20` (`0%`) | `75.32` / — | `0` steps / `0` | — / — | `[OPEN OBSTRUCTION]` (`BLIND`) |
| **Control Baseline** | `45s`, 4-pass FLE | `14/20` (`70%`) | `439.02` / `15.48` | `4–28` splits / `4–10` | `1` (scalar) / `2.96–27.66 MB`$^a$ | Exponential FLE wall |
| **Key 1** ($\mathbb{Z}\leftrightarrow\mathbb{F}_2$ + SP) | `50s` (`20/20` @ `65s`) | `19/20` (`95%`) | `244.24` / `4.98` | `214` SP (`448` nodes) / `2–11` | `1–2` (SP scalar) / `9.16–52.07 MB`$^b$ | `[PROVED]` (**Breaks `F7`**) |
| **Key 2** (SP + $\mathbb{F}_2[Z]$ + FLE4) | `60s` Stage B | `20/20` (`100%`) | `48.39` / `0.72` | `5–78` splits / `3–12` | `325–4,950`$^c$ / `1.48–19.78 MB` | Stage A `[FALSIFIED]`; Top-4 FLE breaks RT |
| **Key 3** (Root Deg-2 SoS) | `9s` SDP + `4.5s` Padberg | `0/20` (`0%`) | — / — | `0` / `0` | `154` ($K_4$ witness) / Stages 1–4 | `[FALSIFIED]` (Feasible at root) |
| **Key 3** (Spectral Feedback) | Bounded DFS | `20/20` (`100%`) | `488.41` / `19.66` | `9–39` nodes / `3–8` | `120–500` (bitmask) / `2.61–32.38 MB`$^d$ | Accelerates branching |
| **Key 4** (Tensor Min-Cut) | `2^20` entries, `45s` | `12/20` (`60%`) | `240.14` / `10.29`$^e$ | `45.25–177.75` / `28–94` | `1–5` ($\#\mathrm{SAT}$ bits) / `0.37–160.52 MB` | Linear treewidth wall ($n \ge 350$) |

*Table 3: Head-to-head Python prototype comparison across all `20` `F7` instances (`door_metrics.json`, `results_*.json`). Scope notes: $^a$Control `TIMEOUT` runs (`n=500`: `0.32–0.54 MB`) omit post-solve leaf replay. $^b$Solve-only `os.fork` RSS delta (`25.69–434.80 MB` total solve+build+verify RSS). $^c$Bivector $k(k-1)/2$ bitmask; scalar bits `12–15`. $^d$Bounded DFS (`rlt=2/1, dfs=6/4/2`). $^e$Overall median; solved-only median `2.18s`.*

| $n$ | Metric | Control Baseline | Key 1 (`50s` cap) | Key 2 (`60s` cap) | Key 3 (Feedback) | Key 4 (`2^20` cap) |
| ---: | :--- | :--- | :--- | :--- | :--- | :--- |
| 120 | Solved / Med RT | `4/4`, `1.143s` | `4/4`, `0.525s` (avg `0.499s`) | `4/4`, `0.126s` | `4/4`, `6.357s` | `4/4`, `0.617s` (avg `0.610s`) |
| | Med Branches / Depth | `4.5` / `4–5` | `3.5` SP (`7.5` iters) / $\le 5$ | `7.0` (`6.0` 2-way) / `3–5` | `9.0` / `3–4` | `92.0` steps / `28–31` |
| 180 | Solved / Med RT | `4/4`, `6.735s` | `4/4`, `2.776s` (avg `2.565s`) | `4/4`, `0.425s` | `4/4`, `13.973s` | `4/4`, `2.181s` (avg `2.375s`) |
| | Med Branches / Depth | `8.0` / `5–6` | `4.5` SP (`15.0` iters) / $\le 5$ | `9.0` (`9.0` 2-way) / `4–6` | `13.0` / `5` | `137.5` steps / `37–44` |
| 250 | Solved / Med RT | `4/4`, `15.484s` | `4/4`, `4.981s` (avg `5.034s`) | `4/4`, `0.721s` | `4/4`, `19.658s` | `4/4`, `10.290s` (avg `12.560s`) |
| | Med Branches / Depth | `11.0` / `6–7` | `7.0` SP (`14.0` iters) / $\le 7$ | `11.0` (`10.0` 2-way) / `4–6` | `16.0` / `4–6` | `176.5` steps / `48–51` |
| 350 | Solved / Med RT | `2/4`, `41.630s` | `4/4`, `17.874s` (avg `17.417s`) | `4/4`, `3.554s` | `4/4`, `30.760s` | `0/4` (`MEM_CAP`), `24.260s` |
| | Med Branches / Depth | `25.0` / `7–10` | `22.0` SP (`30.5` iters) / $\le 11$ | `36.5` (`26.5` 2-way) / `7–10` | `31.0` / `5–8` | `66.5` steps / `61–63` |
| 500 | Solved / Med RT | `0/4`, `45.002s` | `3/4`*, `33.711s` (avg `35.545s`) | `4/4`, `6.621s` | `4/4`, `47.244s` | `0/4` (`MEM_CAP`), `19.998s` |
| | Med Branches / Depth | `15.5` (censored) / `6–8` | `15.0` SP (`23.5` iters) / $\le 8$ | `40.5` (`29.0` 2-way) / `7–12` | `29.0` / `5–7` | `45.5` steps / `89–94` |

*Table 4: Per-scale breakdown (`4` instances per scale $n$) across Python Control Baseline and Keys 1–4. \*Under an isolated `--timeout 65.0` run, Key 1 closes `s504003` as `VERIFIED_UNSAT` in `59.199s` (`29` SP branches, `59` nodes, depth `8`), achieving `20/20`.*

![Head-to-Head Evaluation of Keys 1–4 on F7 and Falsified Hypotheses](../reports/the_door/paper3_fig2_keys_head_to_head.png)
*Figure 2: Head-to-head mechanism evaluation on `F7` and falsified hypotheses: (A) Median runtime scaling (`n=120–500`) showing Control (`45s` cap) and Key 4 (`MEM_CAP` at $n \ge 350$) stalling while Key 1 and Key 2 scale cleanly; (B) Key 2 controlled `7`-instance ablation falsifying pure SP+quotient ordering (`292` vs. `283` splits `= 1.0318x`) and Stage A SP convergence decay (`6/20` overall, `0/12` for $n \ge 250$); (C) Key 4 linear treewidth wall ($w \approx 0.18n$ across `7` width estimators) and Root SoS falsification summary.*

### 4.1 Key 1: Bidirectional $\mathbb{Z} \leftrightarrow \mathbb{F}_2$ + Shallow Stabbing Planes

The Control Baseline fails at $n \ge 350$ because running `4`-pass full-formula FLE ($O(n^2 m)$ probes) at every branching node exhausts the `45s` wall (`2/4` at `n=350`, `0/4` at `n=500`). By contrast, Key 1 solves an exact bounded dual simplex LP at each tree node and extracts `251` Farkas-certified $\mathbb{Z} \to \mathbb{F}_2$ lifts (`29 + 76 + 42 + 48 + 56` across scales) plus `214` shallow Stabbing Planes splits (`448` SP nodes, depth `2–11`, `max_int_bits <= 2`), collapsing `232` leaves via $\mathbb{F}_2$/FLE and `1` leaf directly via Farkas (`s251987`). Key 1 closes `19/20` within `50s` (`4.98s` median) and `20/20` at `65s` (`s504003` in `59.199s`). Its only limitation in Python is engineering overhead: exact `Fraction` simplex plus JSON certificate materialization drives verify RSS up to `434.80 MB`—which native Rust Layer 3.0 eliminates.

### 4.2 Key 2: Quotient-Ranked Top-4 FLE Lookahead vs. Falsification of Pure SP/Quotient

Key 2 achieves the fastest Python runtime (`20/20` in `48.3945s`, `0.7214s` overall median, `6.6211s` median at `n=500`), yet its internal ablation proves that this speedup does *not* come from Survey Propagation [12] or $\mathbb{F}_2[Z]$ quotient ordering alone:

> **Falsified Hypothesis 1 — Pure SP + $\mathbb{F}_2[Z]$ Quotient Ordering Breaks `F7` Alone `[FALSIFIED]`:**  
> In `results_key2.json` (`door_metrics.json:1084–1435`), Stage A non-backtracking SP converges on only `6/20` instances (`4/4` at `n=120` to paramagnetic $p^* \approx 0.9999$, `2/4` at `n=180`, and **`0/12` at $n \ge 250$**), tempered BP converges on `6/20`, and root FLE eliminations equal `0/20` (non-backtracking greedy decimation collapses only by guessing into an UNSAT subtree, `l2_null_after_probe_median = 198.0`). More decisively, a controlled `7`-instance ablation with identical quotient budget $s_{\mathrm{bud}} = \max(4096, 128(m+1))$ yields:
> - `pure_maxdeg` (no lookahead): `283` splits in `26.9074s`.
> - `pure_sp_quotient_no_lookahead`: **`292` splits (`1.0318x`)** in `35.9233s` `[FALSIFIED]` (zero split reduction).
> - `key2_sp_quotient_lookahead4`: **`167` two-way splits (`0.5901x`)** and `230` tree splits (`0.8127x`) in `32.8202s` (Figure 2B).
>
> Thus Key 2's runtime breakthrough stems specifically from **quotient-ranked top-4 bounded FLE lookahead**, pruning dead branches inline without $O(n^2 m)$ full-instance probing.

### 4.3 Key 3: Falsification of Standalone Root Degree-2 SoS/SDP vs. Spectral Feedback

> **Falsified Hypothesis 2 — Standalone Root Degree-2 SoS/SDP + Padberg Cuts Refute `F7` `[FALSIFIED]`:**  
> Because $g_{\mathrm{hyp}} = 6$, every radius-2 neighborhood of `F7` is an acyclic hypertree supporting valid 1-in-3 assignments with uniform marginal $1/3$ [11, 13]. In `results_key3.json`, standalone root Degree-2 SoS + RLT + Padberg triangle separation closes **`0/20`** instances at root despite adding `115–6,850` violated Padberg cuts per instance (`115–332` at `120`; `614–690` at `180`; `1,117–1,191` at `250`; `1,460–1,902` at `350`; `5,734–6,850` at `500`). At `n=120`, `4/4` instances converge **strictly primal-feasible** (`min_eig` $\in [0.00358206, 0.02218720]$, `max_viol` $\in [0.00010828, 0.00027326]$, Gershgorin-verified PSD margin $\sim 2.813 \times 10^{14}$), and `s181441` converges primal-feasible at `n=180`.

When repurposed as a branching heuristic (`SpectralFeedbackBrancher`), Douglas–Rachford nullspace leverage scores solve `20/20` instances (`488.41s` total, `19.66s` median, `47.24s` at `n=500`). However, `pair_forced_eqs_total = 0` across all `240` pair probes (`12`/instance) confirms that spectral feedback acts purely as a branching guide rather than a root algebraic deduction engine.

### 4.4 Key 4: Dual-Hypergraph Tensor Contraction and the $w \approx 0.18n$ Treewidth Wall

Key 4 contracts sparse $2\times 2\times 2$ 1-in-3 clause tensors directly over the dual hypergraph, avoiding $\mathbb{F}_2$ Markowitz RREF fill-in (`46–50` nonzeros per row at `n=500`) and solving `12/12` instances cleanly for $n \le 250$ (`0.61s -> 2.37s -> 12.56s` mean, `max_int_bits <= 5`, peak table $\le 396,352$ entries). Yet random $g_{\mathrm{hyp}} = 6$ formulas at $\alpha \approx 0.79$ are linear expanders whose sequential cutwidth and fill-in scale linearly across all `7` measured graph orderings (Figure 2C):
- `seq_min_cut_width`: `25.25` (`n=120`) $\to$ `36.50` (`180`) $\to$ `48.50` (`250`) $\to$ `62.00` (`350`, `0.1771n`) $\to$ `91.25` (`500`, `0.1825n`).
- `f2_quotient_greedy_min_cut`: `24.25 -> 33.25 -> 42.75 -> 58.25 -> 72.25`; `primal_min_fill`: `25.50 -> 101.25`; `dual_clique_min_fill`: `28.75 -> 132.25`; `bipartite_min_fill`: `26.75 -> 102.00`; `fiedler_cutwidth`: `31.75 -> 115.75`; `fm_bisect_width`: `33.50 -> 117.50`.

Once active boundary rank crosses `38–44`, sparse tensor tables hit the $2^{20} = 1,048,577$ entry cap on `8/8` instances at $n \ge 350$ (`UNRESOLVED_MEM_CAP`, peak memory $\sim 160\,\text{MB}$). Thus, unlike Key 4, only Key 1 + Key 2's shallow Stabbing Planes + Top-4 FLE escapes both Markowitz blowup and the $w \approx 0.18n$ treewidth wall.

---

## 5. Native Rust Layer 3.0 (`92/92`) and SOTA Comparison

### 5.1 Architecture of `solver_v30.rs` and `verifier.rs`

`Layer30Solver` (`rust_layer2/src/solver_v30.rs`, `2,264` lines) unites Paper II's Layer 2.8 fast path with the winning Paper III synthesis:
1. **Zero-Regression Fast Path:** Layer 2.8 Phases 0–2 + escalated depth-1 FLE resolve `140/140` parity, `72/72` `F1`–`F5`, and `18/18` `F6` directly without invoking the branching engine, emitting flat proofs wrapped as `ProofTree::Leaf`.
2. **Bidirectional $\mathbb{Z} \leftrightarrow \mathbb{F}_2$ + Top-4 Lookahead `ProofTree` Engine:** On unresolved high-girth instances (`F7`), `Layer30Solver` couples sparse Markowitz $\mathbb{F}_2$ RREF with a sparse bounded dual simplex (`lp_simplex.rs`) using exact `i128` integer Farkas extraction (`ZImpliedConstToF2`, `Ann`, `Equiv`, `EqualityToF2`) and Key 2's quotient-ranked top-4 bounded FLE lookahead (`lookahead_k = 4`), branching on low-bit-width hyperplanes (`max_int_bits = 2`) with explicit `ge_rhs <= le_rhs + 1` dichotomies.
3. **Tree-Wide Backward-Cone Pruning & CLI:** `prune_proof_tree` (`verifier.rs`) traces exact dependencies back from every leaf contradiction across split prefixes and nested `FailedLiteralElim.sub_steps`, re-verifying every pruned tree via `verify_proof_tree` and serializing `layer3_proof_tree_v1` JSON certificates via `--solve-file <path.cnf|.opb>`, `--export-cert <out.json>`, `--bench-f7`, and `--bench-layer30-regression`.

### 5.2 Regression, Negative Tests, and Full `F7` Performance `[VERIFIED IN RUST]`

Per `lean4_layer3/VERIFICATION_SUMMARY.md` and `reports/the_door/rust_layer30_f7_results.json`:
- **Build & Unit/Negative Tests:** `cargo check --all-targets` passes with `0` errors and `0` warnings; `cargo test` passes **`22/22`** (`6` in `generators.rs`, `5` in `solver_v25.rs`, `2` in `solver_v30.rs`, and `9` in `verifier.rs`, including **`6` explicit negative malformed-certificate tests** verifying rejection of bad Farkas multipliers, invalid $b_{\mathrm{ge}} = b_{\mathrm{le}} + 2$ split gaps, unclosed branches, and nested $\mathbb{Z} \to \mathbb{F}_2$ steps inside FLE).
- **Trilogy Regression (`140/140` + `72/72` + `18/18` + `20/20`):** Zero regressions on `140/140` parity (`101S/39U/0?`), `72/72` high-scale `F1`–`F5` (`49S/23U/0?`), and `18/18` `F6` (`9S/9U/0?`), plus **`20/20` (`100%`)** `VERIFIED_UNSAT` on `F7` with `verify_proof_tree == Ok(())` on both raw and pruned trees (`92/92` combined `F1`–`F5`+`F7`; `110/110` including `F6`).

| Instance / Scale | $n$ | Rust 3.0 (s) | SP Nodes / Br. | Depth | Farkas Pre/Post | Bits *(res/cert / Farkas)* | Raw $\to$ Pruned Steps | Comp. | CaDiCaL (s) | CMS5 / Z3 5.4.1 (s) |
| :--- | ---: | ---: | ---: | ---: | :---: | :---: | ---: | ---: | ---: | ---: |
| `s121001` | 120 | 0.106372 | 7 / 3 | 3 | 19 / 18 | 2/2 / 6 | 19,671 $\to$ 3,264 | 6.03x | 0.000590 | 0.0451 / 0.0114 |
| `s121064` | 120 | 0.101277 | 7 / 3 | 3 | 11 / 11 | 2/1 / 6 | 24,511 $\to$ 3,823* | 6.41x | 0.001041 | 0.0522 / 0.0034 |
| `s121111` | 120 | 0.107862 | 15 / 7 | 6 | 21 / 21 | 2/2 / 6 | 30,541 $\to$ 4,358 | 7.01x | 0.001146 | 0.0550 / 0.0036 |
| `s121140` | 120 | 0.108587 | 11 / 5 | 5 | 19 / 19 | 2/2 / 7 | 27,690 $\to$ 3,922 | 7.06x | 0.001215 | 0.0514 / 0.0059 |
| `s181441` | 180 | 0.205764 | 11 / 5 | 5 | 15 / 15 | 2/1 / 8 | 70,365 $\to$ 6,916 | 10.17x | 0.002403 | 0.0646 / 0.0125 |
| `s181446` | 180 | 0.305122 | 11 / 5 | 5 | 35 / 32 | 2/2 / 11 | 72,100 $\to$ 7,895 | 9.13x | 0.002756 | 0.0453 / 0.0100 |
| `s181447` | 180 | 0.241482 | 11 / 5 | 5 | 21 / 21 | 2/2 / 11 | 42,135 $\to$ 6,368 | 6.62x | 0.003721 | 0.0573 / 0.0091 |
| `s181448` | 180 | 0.273489 | 11 / 5 | 5 | 31 / 31 | 2/2 / 12 | 78,976 $\to$ 7,793 | 10.13x | 0.002453 | 0.0600 / 0.0080 |
| `s251985` | 250 | 0.721193 | 21 / 10 | 6 | 54 / 54 | 2/1 / 14 | 252,114 $\to$ 17,317 | 14.56x | 0.004293 | 0.0616 / 0.0117 |
| `s251987` | 250 | 0.532060 | 19 / 9 | 6 | 34 / 32 | 2/2 / 10 | 197,682 $\to$ 11,583 | 17.07x | 0.003877 | 0.0637 / 0.0110 |
| `s251989` | 250 | 0.367469 | 13 / 6 | 5 | 14 / 14 | 2/1 / 11 | 154,618 $\to$ 10,144 | 15.24x | 0.003706 | 0.0623 / 0.0101 |
| `s251990` | 250 | 0.398432 | 13 / 6 | 5 | 24 / 24 | 2/1 / 10 | 140,711 $\to$ 10,947 | 12.85x | 0.004193 | 0.0612 / 0.0112 |
| `s352761` | 350 | 1.376375 | 47 / 23 | 9 | 64 / 63 | 2/2 / 12 | 722,370 $\to$ 37,733 | 19.14x | 0.012639 | 0.0678 / 0.0181 |
| `s352762` | 350 | 1.354721 | 49 / 24 | 9 | 58 / 58 | 2/2 / 17 | 777,357 $\to$ 41,789 | 18.60x | 0.021464 | 0.0630 / 0.0190 |
| `s352763` | 350 | 1.115714 | 35 / 17 | 9 | 50 / 50 | 2/2 / 17 | 517,818 $\to$ 28,001 | 18.49x | 0.008339 | 0.0682 / 0.0143 |
| `s352764` | 350 | 1.300948 | 31 / 15 | 6 | 50 / 49 | 2/2 / 20 | 515,684 $\to$ 26,540 | 19.43x | 0.007590 | 0.0672 / 0.0154 |
| `s504001` | 500 | 2.394896 | 31 / 15 | 6 | 49 / 49 | 2/2 / 24 | 1,159,601 $\to$ 44,878* | 25.84x | 0.015387 | 0.0718 / 0.0208 |
| `s504002` | 500 | 2.346735 | 27 / 13 | 7 | 36 / 34 | 2/2 / 22 | 1,107,111 $\to$ 29,985 | 36.92x | 0.011982 | 0.0811 / 0.0163 |
| `s504003` | 500 | 4.282135 | 63 / 31 | 9 | 94 / 94 | 2/2 / 26 | 2,106,860 $\to$ 78,180 | 26.95x | 0.022289 | 0.0755 / 0.0241 |
| `s504004` | 500 | 2.357277 | 35 / 17 | 7 | 45 / 45 | 2/1 / 30 | 1,216,457 $\to$ 46,053 | 26.41x | 0.015422 | 0.0781 / 0.0226 |
| **Total / Mean** | — | **19.9979** / 0.9999 | 468 / **224** | $\le 9$ | **744 / 734** | 2 / $\le 2$ / $\le 30$ | **9,234,372 $\to$ 427,489*** | **21.60x** | **0.1465** | **1.2524 / 0.2584** |

*Table 5: Native Rust Layer 3.0 per-instance and per-scale telemetry on `F7` (`rust_layer30_f7_results.json` and `f7_certs/*.json`) vs. uncertified SOTA baselines (`CaDiCaL 1.9.5`, `CryptoMiniSat 5.18.0`, `Z3 5.4.1 OPB`). \*Pruned metadata counts include nested `FailedLiteralElim.sub_steps` on the `2` instances with `fle_inline_prunes = 1` (`s121064`: `3,520 + 303 = 3,823`; `s504001`: `42,463 + 2,415 = 44,878`), totaling `424,771` top-level + `2,718` nested = `427,489` steps.*

![Native Rust Layer 3.0 Performance and Bidirectional Farkas Profile](../reports/the_door/paper3_fig3_rust_layer30_performance.png)
*Figure 3: Native Rust Layer 3.0 performance and mechanistic profile on `F7`: (A) Mean runtime vs. Python Key 1/Key 2 and uncertified SOTA baselines (`CaDiCaL 1.9.5`, `Z3 5.4.1 OPB`, `CryptoMiniSat 5.18.0`), noting the `12.2x` speedup over Python Key 1 (`2.4x` over Key 2) and `92/92` (`110/110` w/ `F6`) regression scoreboard; (B) Per-scale retained Farkas lifts (`734` post-pruning vs. `744` pre-pruning), SP splits (`224`, depth $\le 9$), and constant `max_int_bits = 2` vs. `max_farkas_int_bits` (`6–30`).*

Table 5 and Figure 3 clarify two essential quantitative distinctions:
1. **Pre-Pruning vs. Post-Pruning Farkas Telemetry:** Solver-side counters log `744` Farkas lifts (`total_farkas_lifts`), while traversing all `20` pruned `f7_certs/*.json` trees yields exactly **`734`** retained lifts (`601` `ZImpliedConstToF2`, `129` `ZImpliedAnnToF2`, `4` `ZImpliedEqualityToF2`, `0` `ZImpliedEquivToF2`) alongside `244` `F2_FLE_UNSAT` leaves, `0` `Z_FARKAS` leaves, and `2` inline FLE prunes. Similarly, solver-side hyperplane bit-width is uniformly `max_int_bits = 2` across all `20/20` runs (dropping to `1` on `6` pruned JSON trees), while exact `i128` Farkas multipliers stay within `6–30` bits.
2. **TCB Trade-off vs. Uncertified SOTA Solvers:** `CaDiCaL 1.9.5` (`0.1465s`), `Z3 5.4.1 OPB` (`0.2584s`), and `CryptoMiniSat 5.18.0` (`1.2524s`) run faster than Layer 3.0 (`19.9979s`) on `F7`, because they run uncertified CDCL/PB search without constructing, cone-pruning, and self-checking an explicit hybrid $\mathbb{Z} \leftrightarrow \mathbb{F}_2$ proof tree (external proof-checking tools [6, 7] add separate checker pipelines). Layer 3.0 is `12.2x` faster than Python Key 1 (`244.24s`), `2.4x` faster than Python Key 2 (`48.39s`), and emits deterministic certificates verified both in Rust (`verify_proof_tree == Ok(())`) and exportable directly to Lean 4.

---

## 6. Pure Lean 4.36.0 `ProofTree` Verification and `F7` Certificate

### 6.1 1-to-1 Schema Extension, Positive/Negative Tests, and `F7120s121001Cert`

To close the Rust Layer 3.0 $\to$ Lean 4 bridge without touching Paper II's frozen blindness modules (`BlindnessLemmas.lean`, `DualPhiImmunity.lean`, `Lambda2Obstruction.lean`), we extended `lean4_layer3/` in pure Lean `4.36.0` (zero Mathlib, zero `sorry`, zero `Float`, zero `native_decide`, zero custom axioms):
- **`Certificate.lean` (`2,113` lines, `35` theorems):** Expands `UnifiedProofStep` from `25` to `32` constructors (lines `533–578`), extends `checkStep` and `checkStep_sound` while leaving `checkSubStep` strictly depth-1 (`unified_certificate_sound` preserved intact for Papers I–II), and adds `ProofTree`, `checkProofTree`, `verifyProofTree`, and `proof_tree_sound` / `proof_tree_sound_forall` (lines `2024–2111`).
- **`Examples.lean` (`418` lines, `22` theorems):** Retains all `6` Paper II `by decide` theorems and adds `3` positive Layer 3.0 theorems (`layer3_farkas_const_ann_unsat`, `layer3_equiv_anti_equality_unsat`, `layer3_sp_split_tree_unsat`) plus **`4` negative `by decide` rejection theorems** proving `verifyProofTree ... = false`: `bad_farkas_mult_rejected`, `bad_split_gap_rejected` ($b_{\mathrm{ge}} = b_{\mathrm{le}} + 2$), `unclosed_branch_rejected`, and `nested_z_implied_in_fle_rejected`.
- **Real `F7` ($g_{\mathrm{hyp}} = 6$) Export (`export_f7_certs.py`, `1,427` lines):** Translates the backward-cone pruned Rust `ProofTree` for `F7_rand_g6_n120_m94_s121001` ($n=120, m=94, g_{\mathrm{hyp}}=6$) into `F7120s121001Cert.lean` (`3,444` lines): `19,671` raw Rust steps $\to$ `3,264` pruned Rust steps (`6.03x`) $\to$ `3,268` Lean steps (`+4` `.f2Contradiction` closers), `3` splits, `4` leaves, max depth `3`, `18` Farkas lifts (`19` pre-pruning), `max_int_bits = 2`, and `max_farkas_int_bits = 6`. `VerifyBridge.lean` (`79` lines, lines `69–77`) declares `f7_120_s121001_cert_valid` (`by decide`) and `f7_120_s121001_unsat` (`proof_tree_sound`).

| File | Role / Key Formalized Theorems | Lines | Honest Verification Status |
| :--- | :--- | ---: | :--- |
| `Monotone1in3Layer3.lean` | Root import manifest | 9 | `[VERIFIED IN LEAN 4]` (`34/34` jobs) |
| `Semantics.lean` | Clause $\mathbb{F}_2/\mathbb{Z}$ & unit-collapse projections | 136 | `[VERIFIED IN LEAN 4]` (zero axioms) |
| `F2AndGadgets.lean` | `f2_xor_reduce_sound`, `local_cluster_f2_sound` | 113 | `[VERIFIED IN LEAN 4]` (zero axioms) |
| `CuttingPlanes.lean` | `gomory_chvatal_cut_sound`, `integer_contradiction_sound` | 222 | `[VERIFIED IN LEAN 4]` (zero axioms) |
| `Certificate.lean` (P5) | `32`-ctor `UnifiedProofStep`, `ProofTree`, `proof_tree_sound` | 2,113 | `[VERIFIED IN LEAN 4]` (`34/34` jobs; std axioms) |
| `Examples.lean` (P5) | `6` Paper II + `3` pos + `4` neg Layer 3.0 `by decide` tests | 418 | `[VERIFIED IN LEAN 4]` (`34/34` jobs; `by decide`) |
| `BlindnessLemmas.lean` | Lemma D1, Lemma A (`hypertree_affine_hull`), `extension_lemma_1_8` | 1,216 | `[VERIFIED IN LEAN 4]` (frozen; zero axioms) |
| `Lambda2Obstruction.lean` | `odd_boundary_bilinear_identity`, `sumOmega_vanishes_...` | 522 | `[VERIFIED IN LEAN 4]` (frozen; zero axioms) |
| `DualPhiImmunity.lean` | Sec 1–11: Dual-$\phi$, Rainbow 3-Coloring, `expansion18_rank_inf_immunity` | 6,596 | `[VERIFIED IN LEAN 4]` (frozen; zero axioms) |
| **Core Subtotal** | **Root + 8 core modules** | **11,345** | **0 errors, 0 warnings** |
| `Tseitin610Cert.lean` | `F3-600` ($n=610, m=433$, `3,780 -> 626` steps) | 1,086 | `[VERIFIED IN LEAN 4]` (kernel `by decide`) |
| `Pigeonhole637Cert.lean` | `PHP9_10` ($n=637, m=556$, `9,936 -> 1,914` steps) | 2,515 | `[VERIFIED IN LEAN 4]` (kernel `by decide`) |
| `HybridF2Z600Cert.lean` | `F6-600` ($n=783, m=580$, `11,629 -> 1,329` steps) | 1,946 | `[VERIFIED IN LEAN 4]` (kernel `by decide`) |
| `F4300s4511Cert.lean` | `F4-300 s4511` ($n=306, m=221$, `956` Lean steps) | 1,211 | `[VERIFIED IN LEAN 4]` (kernel `by decide` `6.03s`) |
| `F4600s9736Cert.lean` | `F4-600 s9736` ($n=610, m=441$, `4,662` Lean steps) | 5,189 | `[VERIFIED IN LEAN 4]` (`lake build` + `#eval` `0.32s` + replay) |
| `F7120s121001Cert.lean` (P5) | `F7 n=120 s121001` ($g_{\mathrm{hyp}}=6$, `3,268` Lean steps, depth `3`) | 3,444 | `[VERIFIED IN LEAN 4]` (kernel `by decide`; std axioms) |
| `VerifyBridge.lean` (P5) | `tseitin`, `php`, `hybrid`, `f4_300`, `f7_120_s121001_unsat` | 79 | `[VERIFIED IN LEAN 4]` (`34/34` jobs; std axioms) |
| **GeneratedCerts Subtotal** | **7 files in `GeneratedCerts/`** | **15,470** | **Total Lean 4: `26,815` (`16` files)** |
| `export_f4_certs.py` | Python `F4` exporter & AST replay validator | 616 | `[VERIFIED IN PYTHON]` |
| `export_f7_certs.py` (P5) | Python `F7` `ProofTree` exporter & `20/20` AST replay validator | 1,427 | `[VERIFIED IN PYTHON]` (Grand total: `28,858`) |

*Table 6: Complete Pure Lean `4.36.0` Verification Ledger (`26,815` lines across `16` `.lean` files; `28,858` lines including Python exporters). Live `lake build` passes `34/34` jobs with `0` errors, `0` warnings, and zero occurrences of `sorry`, `admit`, `axiom`, `Float`, `native_decide`, `unsafe`, `implemented_by`, `csimp`, `Mathlib`, or `partial`.*

![End-to-End Rust Layer 3.0 to Pure Lean 4.36.0 ProofTree Pipeline](../reports/the_door/paper3_fig4_lean4_proof_tree_pipeline.png)
*Figure 4: End-to-end Rust Layer 3.0 $\to$ Pure Lean `4.36.0` `ProofTree` pipeline: (A) Backward-cone pruning compression across all `5` `F7` scales (`6.66x -> 28.08x`; `21.60x` aggregate from `9,234,372 -> 427,489` metadata steps) and `F7_n120_s121001` export (`19,671 -> 3,264 -> 3,268` Lean steps); (B) `26,815`-line Lean 4 codebase ledger across `16` files (`34/34` `lake build` jobs, pure-kernel `by decide`).*

### 6.2 Live Lean 4 Kernel Build and Axiom Audit

Live `lake build` under Lean `4.36.0` (`Lake 5.0.0`) completed cleanly across all `34/34` jobs (`0` errors, `0` warnings), certifying both the Phase 1–4 core (`22,568` lines) and the Phase 5 Layer 3.0 extensions (`+4,247` lines, bringing the codebase to `26,815` lines across `16` files), including all `3` positive + `4` negative Layer 3.0 `Examples.lean` theorems and the real $g_{\mathrm{hyp}} = 6$ `F7120s121001Cert` refutation (`f7_120_s121001_unsat`) via pure-kernel `by decide`. Running `lake env lean --stdin` `#print axioms` on `Monotone1in3.proof_tree_sound`, `Monotone1in3.unified_certificate_sound`, and `Monotone1in3.Bridge.f7_120_s121001_unsat` confirmed standard Lean axioms `[propext, Classical.choice, Quot.sound]` only (no `sorryAx`, no `Lean.ofReduceBool`, no custom axioms), alongside 1:1 Python AST semantic replay across all `20/20` `F7` JSON certificates (`export_f7_certs.py --validate-only`).

---

## 7. Conclusion, Remaining Horizons, and Paper III Status Ledger

With *The Door*, the Monotone 1-in-3 SAT trilogy reaches closure: *The Wall* built a `328.8 KB` zero-backtracking proof-carrying solver (`69/72`), *Its Map* formalized why unidirectional $\Pi_{\mathrm{DL}}(d, R)$ stalls at $g_{\mathrm{hyp}} \ge 6$ and lifted Rust Layer 2.8 to `72/72`, and *The Door* demonstrates that Farkas-certified bidirectional $\mathbb{Z} \leftrightarrow \mathbb{F}_2$ lifting plus Top-4 FLE lookahead and shallow `max_int_bits = 2` Stabbing Planes (`ProofTree`) break the $g_{\mathrm{hyp}} = 6$ `F7` vault at `20/20` (`92/92` combined `F1`–`F5`+`F7`; `110/110` including `F6`) in `19.998s` while cleanly falsifying pure SP+quotient ordering, standalone root SoS, and exponential-table tensor contraction above $n \ge 350$.

Three crisp horizons remain honestly open beyond this paper:
1. **Larger `F7` Kernel Timing ($n \ge 180$) `[OPEN OBSTRUCTION]`:** Benchmarking pure-kernel `by decide` vs. `#eval` timing on larger $n \ge 180$ `F7` certificates (`6,916–78,180` pruned steps) beyond the kernel-verified $n = 120$ certificate.
2. **`key4_tensor_chain_v1` Bridge `[OPEN OBSTRUCTION]`:** Extending `UnifiedProofStep` with full step-by-step dual-hypergraph tensor projection certificates for $n \le 250$ instances.
3. **Paper II Theoretical Obstructions `[OPEN OBSTRUCTION]`:** Closing Global Rank-$R$ D2(b) and the dense MQ/Fröberg $\mathrm{PC}_{\Omega(n)}$ degree lower bound inside $\Pi_{\mathrm{DL}}(d, R)$ [9].

| Component / Claim | Status | Authoritative Evidence |
| :--- | :--- | :--- |
| `F7` Vault Invariants | `[VERIFIED IN PYTHON]` + `[VERIFIED IN RUST]` | `20/20` $g_{\mathrm{hyp}}=6$, `L2_null=0`, $\omega=3$; `0/20` under L2.8, $\mathrm{PC}_2$, $\mathrm{PC}_3$; `20/20` UNSAT via CaDiCaL/CMS5/Z3. |
| $n=80$ $\mathrm{PC}_3$ Floor & $g \in \{5,6,7\}$ Sharpness | `[VERIFIED IN PYTHON]` | $\binom{18}{\le 3}=988 < 1,116$, $\binom{17}{\le 3}=834 < 1,071$; `g5_n120` collapses (`5,780` steps) vs. `g6`/`g7` locked. |
| Bidirectional Farkas & `ProofTree` Soundness | `[PROVED]` + `[VERIFIED IN LEAN 4]` | `7` bridge rules (`32` ctors total) + `ProofTree` (`geRhs <= leRhs + 1`), root/prefix-only invariant, `proof_tree_sound`. |
| Control Baseline (`MaxDeg+FLE`) | `[VERIFIED IN PYTHON]` | `14/20` (`439.02s`, `0/4` at `n=500`, `45s` cap). |
| Key 1 ($\mathbb{Z} \leftrightarrow \mathbb{F}_2$ + SP) | `[VERIFIED IN PYTHON]` + `[PROVED]` | `19/20` at `50s` (`20/20` at `65s`), `251` lifts, `214` SP splits, `max_int_bits <= 2`. |
| Key 2 Pure SP+Quotient (No Lookahead) | `[FALSIFIED]` | Stage A converges `6/20` (`0/12` at $n \ge 250$); `7`-inst. ablation `292` vs. `283` splits (`1.0318x`). |
| Key 2 Top-4 Bounded FLE Lookahead | `[VERIFIED IN PYTHON]` | `20/20` in `48.39s` (`6.62s` med at `n=500`); `167` 2-way splits (`0.5901x`). |
| Key 3 Standalone Root Deg-2 SoS/SDP | `[FALSIFIED]` | `0/20` closed at root (`115–6,850` Padberg cuts); `4/4` `n=120` strictly primal-feasible. |
| Key 3 Spectral Feedback Brancher | `[VERIFIED IN PYTHON]` | `20/20` in `488.41s` (`pair_forced_eqs = 0`; leverage-guided branching). |
| Key 4 Tensor Min-Cut & $w \approx 0.18n$ Wall | `[VERIFIED IN PYTHON]` + `[FALSIFIED]` ($n \ge 350$) | `12/12` for $n \le 250$; `0/8` `MEM_CAP` ($2^{20}$) at $n \ge 350$ (`seq_min_cut = 62.00 -> 91.25`). |
| Rust Layer 3.0 (`92/92` + `18/18` `F6`) | `[VERIFIED IN RUST]` | `20/20` `F7` in `19.998s` (`744` pre / `734` post Farkas, `224` SP, `max_int_bits=2`, `21.60x` pruning), `72/72` `F1`–`F5`, `18/18` `F6`, `140/140` parity, `22/22` `cargo test` (`6` neg). |
| Lean 4.36.0 Phase 5 & `F7120s121001Cert` | `[VERIFIED IN LEAN 4]` | `26,815` lines (`16` files), `34/34` `lake build` jobs (`0` errors/warnings), `3` pos + `4` neg `Examples`, `F7120s121001Cert` (`3,268` steps, depth `3`) proved via `by decide`; std axioms only. |

*Table 7: Paper III 1-to-1 Status Ledger audited against `e2e_audit.json`, `f7_audit.json`, `door_metrics.json`, `rust_layer30_f7_results.json`, and `VERIFICATION_SUMMARY.md`.*

---

## 8. Verified Bibliography

1. D. Achlioptas, A. Chtcherba, G. Istrate, and C. Moore, "The phase transition in 1-in-$k$ SAT and NAE 3-SAT," *Proc. 12th ACM-SIAM SODA*, pp. 721–722, 2001.
2. P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova, D. Pankratov, T. Pitassi, and R. Robere, "Stabbing planes," *Proc. 9th ITCS*, LIPIcs 94, pp. 10:1–10:20, 2018.
3. A. Biere, T. Faller, K. Fazekas, M. Fleury, N. Froleyks, and F. Pollitt, "CaDiCaL 2.0," *Proc. CAV 2024*, LNCS 14681, pp. 133–152, 2024.
4. W. Cook, C. R. Coullard, and G. Turán, "On the complexity of cutting-plane proofs," *Discrete Appl. Math.*, 18(1):25–38, 1987.
5. L. de Moura and N. Bjørner, "Z3: An efficient SMT solver," *Proc. TACAS 2008*, LNCS 4963, pp. 337–340, 2008.
6. J. Elffers and J. Nordström, "Divide and conquer: Towards faster pseudo-Boolean solving," *Proc. IJCAI 2018*, pp. 1291–1299, 2018.
7. S. Gocht, R. Martins, J. Nordström, and A. Oertel, "Certified CNF translations for pseudo-Boolean solving," *Proc. SAT 2022*, LIPIcs 236, 2022.
8. M. Gutierrez, "Don't Lie: Fast, zero-backtracking constraint solving with machine-checked proofs in Lean 4," Repository manuscript (*Paper I: The Wall*), https://github.com/its-miguel/dont-lie, November 2026.
9. M. Gutierrez, "Its Map: Formalized algebraic–integer blindness barriers for Monotone 1-in-3 SAT in pure Lean 4," Repository manuscript (*Paper II: Its Map*), https://github.com/its-miguel/dont-lie, November 2026.
10. D. Itsykson and D. Sokolov, "Resolution over linear equations modulo two," *Ann. Pure Appl. Logic*, 171(1):102722, 2020.
11. J. B. Lasserre, "Global optimization with polynomials and the problem of moments," *SIAM J. Optim.*, 11(3):796–817, 2001.
12. M. Mézard, G. Parisi, and R. Zecchina, "Analytic and algorithmic solution of random satisfiability problems," *Science*, 297(5582):812–815, 2002.
13. P. A. Parrilo, "Semidefinite programming relaxations for semialgebraic problems," *Math. Program.*, 96(2):293–320, 2003.
14. J. Raymond, A. Sportiello, and L. Zdeborová, "Phase diagram of the 1-in-3 satisfiability problem," *Phys. Rev. E*, 76:011101, 2007.
15. A. A. Razborov, "Lower bounds for the polynomial calculus," *Comput. Complexity*, 7(4):291–324, 1998.
16. T. J. Schaefer, "The complexity of satisfiability problems," *Proc. 10th ACM STOC*, pp. 216–226, 1978.
17. M. Soos, K. Nohl, and C. Castelluccia, "Extending SAT solvers to cryptographic problems," *Proc. SAT 2009*, LNCS 5584, pp. 244–257, 2009.
