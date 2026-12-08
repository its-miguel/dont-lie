# Its Map
*Formalized Algebraic–Integer Blindness Barriers for Monotone 1-in-3 SAT in Pure Lean 4*  
*Paper II of the Trilogy: The Wall $\longrightarrow$ Its Map $\longrightarrow$ The Door*

**Miguel Gutierrez** — Independent Researcher (`miguelgutierrezbarcelo@gmail.com`)  
**Code & Lean 4 Artifacts:** https://github.com/its-miguel/dont-lie  
*November 2026*

---

**Abstract.** In Paper I (*Don't Lie*, *The Wall* — `paper/dont_lie_paper.*`), we built a zero-backtracking Rust solver combining $\mathbb{F}_2$ parity algebra, local gadget peeling, $\mathbb{Z}$ cutting planes, and depth-1 Failed-Literal Elimination (FLE), leaving three unresolved $n \ge 600$ unsatisfiable frontier instances and posing an explicit Open Problem: characterize the exact proof-complexity barriers of the unified unidirectional system $\Pi_{\mathrm{DL}}(d, R)$ on high-girth expanding Monotone 1-in-3 SAT formulas. In this sequel (**Paper II: *Its Map***), we chart that boundary systematically through proof complexity, adversarial falsification, and machine-checked formalization in pure Lean `4.36.0` (zero Mathlib, zero `sorry`, zero `Float`, zero custom axioms).

First, we give an exact 5-module formalization of $\Pi_{\mathrm{DL}}(d, R)$ mirroring `verifier.rs` (`25` `UnifiedProofStep` constructors) and prove Module 1 $\subseteq \mathrm{PC}_3(\mathbb{F}_2)$ `[PROVED]`. Second, we map **Algebraic Blindness**: we verify the Hypertree Affine Hull Theorem (Lemma A) in Lean 4, characterize $\mathrm{PC}_2(\mathbb{F}_2)$ via the $\Lambda^2$ Odd-Boundary Non-Isotropy equivalence (`Lambda2Obstruction.lean`), *falsify* naive global expansion sufficiency using an explicit $g=6$ self-dual $[A \mid A^\top]$ family, measure the $\mathrm{PC}_3(\mathbb{F}_2)$ matched-density $g=6$ wall (`8/8` blind vs. `3/3` refuted at $\alpha = 0.850$), and prove a sharp solver-vs-model separation between `algebra.rs` and `verifier.rs` FLE at $g=5$ (`0/200` vs. `4/200` on `g5_dense_n200_m130`) and on `F4-600`. Third, we map **Geometric Blindness**: we formalize $d=2$ clique-cut inertness (Lemma D1), falsify naive single-coordinate protection, naive $L_\infty$ level-set bounds, and global-only expansion, establish the Dual-$\phi$ IFF, Hall-Flow bound ($G \ge 1/8$), and sharp D2(a) empirical phase boundary across `45` grid cells and `1,617` witnesses (`0/9` separating at $\beta \ge 1.76$), and prove constructive **Rainbow 3-Coloring Local Rank-$\infty$ Cutting Planes Immunity** (`expansion18_rank_inf_immunity` in `DualPhiImmunity.lean` Section 11, `6,596` lines) for all cyclic $g_{\mathrm{hyp}} \ge 3$, $(9/5)$-expanding sub-hypergraphs and every rank $R \in \mathbb{N}$. Fourth, we report that causal diagnosis of `verifier.rs` FLE lifted **Rust Layer 2.8 to `72/72` (`100.0%`)** on the high-scale benchmark (`7.898s`), and we seal the end-to-end Rust $\to$ Lean 4 `Certificate.lean` bridge (`1,488` lines), kernel-verifying `f4_300_s4511_unsat` (`by decide`, `956` Lean steps, `6.03s` user) and compiling/`#eval`-checking `F4600s9736Cert` (`4,662` Lean steps, `75.29x` pruning) across **`22,568` Lean 4 lines** (`32/32` `lake build` jobs). Finally, we isolate the two remaining open obstructions—Global Rank-$R$ D2(b) and the dense MQ/Fröberg wall—pointing directly toward Paper III (*The Door*).

---

## 1. Introduction and Trilogy Context: *The Wall* $\to$ *Its Map*

### 1.1 From Paper I's Empirical Frontier to Paper II's Structural Map

In Paper I (*Don't Lie: Fast, Zero-Backtracking Constraint Solving with Machine-Checked Proofs in Lean 4* [12], repo: `paper/dont_lie_paper.tex`, hereafter **Paper I / *The Wall***), we constructed a zero-backtracking Rust solver for Monotone 1-in-3 SAT ($x_a + x_b + x_c = 1$) by iterating through four falsification-driven lenses: (1) local gadget peeling and bit-packed $\mathbb{F}_2$ RREF with quadratic annihilators, (2) divisor-2 Gomory–Chvátal cutting planes over $\mathbb{Z}$, (3) depth-1 Failed-Literal Elimination (FLE), and (4) 9-state Survey Propagation [16] with nogoods and WalkSAT polish. While that baseline resolved `140/140` parity instances and `69/72` (`95.8%`) high-scale benchmarks in its original snapshot, three unsatisfiable $n \ge 600$ instances resisted it completely: a critical random instance `F1-600 (s0565)` ($n=600, m=376$) and two high-girth Schaefer-reduced 3-SAT instances `F4-600 (s8727)` and `F4-600 (s9736)` ($n=610, m=441$).

> **The Open Problem Posed in Paper I (*The Wall*):**  
> Prove unconditional super-polynomial size (or $\Omega(n)$ width/rank) lower bounds for the *unified proof system* $\Pi_{\mathrm{DL}}(d, R)$ combining bounded-degree $\mathbb{F}_2$ Polynomial Calculus with local gadget projection, bounded-rank Gomory–Chvátal Cutting Planes over $\mathbb{Z}$, and depth-1 Failed-Literal Elimination on high-girth random Monotone 1-in-3 SAT formulas near the critical threshold $\alpha_c \approx 0.6263$.

Paper II (***Its Map***) answers that challenge rigorously. Rather than assuming an overarching lower bound holds blindly, we subjected every piece of the conjectured barrier to adversarial falsification (via Z3 MILP, sparse $\mathbb{F}_2$ algebra, Rust trace dissection, and pure Lean 4 proof mechanization). That discipline yielded a dual payoff:

1. **It falsified oversimplified conjectures and drew the exact theoretical map.** Naive single-coordinate Cutting Planes protection [7], naive $L_\infty$ level-set bounds, global-only expansion criteria, and global $\mathrm{PC}_2(\mathbb{F}_2)$ sufficiency from expansion + girth alone were all cleanly `[FALSIFIED]` with concrete counterexamples. In their place stand sharp iff characterizations and machine-checked Lean 4 theorems: Hypertree Affine Hull (Lemma A), $\Lambda^2$ Odd-Boundary Non-Isotropy IFF (`Lambda2Obstruction.lean`), Dual-$\phi$ IFF, and **Rainbow 3-Coloring Local Rank-$\infty$ Cutting Planes Immunity** (`DualPhiImmunity.lean` Section 11) across cyclic $g_{\mathrm{hyp}} \ge 3$, $(9/5)$-expanding sub-hypergraphs.
2. **It broke the empirical Paper I frontier.** Auditing `verifier.rs` against `algebra.rs` revealed that *model* blindness for `verifier.rs` depth-1 FLE was itself `[FALSIFIED]` at $g=5$ and on `F4-600` via fixed-zero `F2Xor` $\to$ `SubstAnnihilator` $\to$ `Deg3TransitivityAnnihilator` chains plus an escalated probe budget. Incorporating those exact rules promoted **Rust Layer 2.8 to `72/72` (`100.0%`)** on the high-scale benchmark (`49` SAT, `23` UNSAT, `0` unresolved in `7.898s`), and closing the Milestone 2 `Certificate.lean` bridge brought all `24` Rust `ProofStep` rules inside pure Lean 4.

### 1.2 The Pocket Mental Model: Two Ghosts That Never Collide

Why can an unsatisfiable Monotone 1-in-3 SAT formula blind both $\mathbb{F}_2$ parity algebra and $\mathbb{Z}$ integer cutting planes simultaneously? Because each lens admits its own consistent "ghost" assignment:

- **The $\mathbb{F}_2$ Ghost (Underdetermined Parity Space):** Near $\alpha_c \approx 0.6263 < 1$ (and even on `F4` at $\alpha \approx 0.723 < 1$), there are fewer clauses than variables ($m < n$). The raw linear system $x_a \oplus x_b \oplus x_c = 1$ has full row rank $m$ and nullity $k = n - m > 0$ (e.g., $k = 224$ on `F1-600` and $k = 169$ on `F4-600`). Thus $2^{n-m}$ assignments satisfy all linear parities; the contradiction lives solely in the forbidden $(1,1,1)$ state encoded by the quadratic annihilators $x_a x_b = 0$.
- **The $\mathbb{Z}$ Ghost (The Uniform Fractional Point $x^* = \mathbf{1}/3$):** Over $\mathbb{Q}$, setting $x^*_i = 1/3$ for all $i$ satisfies every clause equality ($\frac{1}{3} + \frac{1}{3} + \frac{1}{3} = 1$), every box bound ($0 \le \frac{1}{3} \le 1$), every pairwise exclusion ($x_u + x_v \le 1$, since $\frac{2}{3} \le 1$), and every triangle clique cut ($x_a + x_b + x_c \le 1$). As long as the unidirectional $\mathbb{F}_2 \to \mathbb{Z}$ bridge exports no new constant ($x_v = c$) or useful binary equivalence, Lens 2 cannot see any contradiction unless Cutting Planes separates $x^* = \mathbf{1}/3$.

### 1.3 Architecture of *Its Map*: Dependency DAG and Headline Phase Boundary

Figure 1 previews our flagship geometric map—the sharp D2(a) $(\beta, g_{\min})$ phase boundary and the Lean 4 Local Rank-$\infty$ Immunity region proved via Rainbow 3-Coloring—while the dependency DAG below summarizes how Lemmas A, B, C, D1, and D2 interlock to characterize $\Pi_{\mathrm{DL}}(d, R)$.

```mermaid
flowchart TD
    H["High-Girth Expanding Monotone 1-in-3 SAT F<br/>(g_hyp > M, local (r, beta)-vertex expansion, odd-boundary non-isotropy)"]
    LA["Lemma A: Local Gadget Inertness<br/>Hypertree Affine Hull [VERIFIED IN LEAN 4]"]
    LB["Lemma B: PC_2 / PC_3 Blindness<br/>Lambda^2 Odd-Boundary IFF [VERIFIED IN LEAN 4]; g=6 [A|A^T] [FALSIFIED]<br/>PC_3 g=6 wall [VERIFIED IN PYTHON]; d=Omega(n) [OPEN OBSTRUCTION]"]
    LD1["Lemma D1: d=2 Clique Inertness<br/>omega(G_excl)=3, x* = 1/3 [VERIFIED IN LEAN 4]"]
    LC["Lemma C: Bridge & Depth-1 FLE<br/>Root Mod 1 (g>=4) & algebra.rs (g>=5) [PROVED]<br/>verifier.rs FLE at g=5, F4-600 [FALSIFIED]; L2.8 72/72 [VERIFIED IN RUST]"]
    LD2["Lemma D2: Bounded-Rank CP Immunity<br/>Dual-phi IFF, Hypertree Rank-inf, Hall-Flow G>=1/8 [VERIFIED IN LEAN 4]<br/>Local D2(a) beta=9/5, g>=3 Rank-inf (M1) [VERIFIED IN LEAN 4]<br/>Global |S|>r & naive L_inf [FALSIFIED]; Rank-R D2(b) [OPEN OBSTRUCTION]"]
    MAIN["Exact Map of Pi_DL(d, R) & Pure Lean 4 TCB<br/>Sealed Certificate.lean (25 rules, 22,568 Lean lines) [VERIFIED IN LEAN 4]"]

    H --> LA
    H --> LB
    H --> LD1
    LA --> LC
    LB --> LC
    LD1 --> LD2
    LC --> MAIN
    LD2 --> MAIN
```

![Sharp Local Lemma D2(a) Phase Boundary and Rainbow 3-Coloring Local Rank-Inf Immunity](../reports/open_problem_figures/paper2_fig1_d2a_phase_boundary.png)
*Figure 1: Sharp Local Lemma D2(a) $(\beta, g_{\min})$ phase boundary across `45` grid cells (`1,617` Z3-verified separating witnesses) and the Lean 4 Local Rank-$\infty$ Immunity region ($\beta \ge 9/5$, $g_{\mathrm{hyp}} \ge 3$) proved via constructive Rainbow 3-Coloring (`expansion18_rank_inf_immunity`, Section 4).*

> **Remark 1.1 (Baseline Continuity Across Paper I and Paper II):** Paper I (`dont_lie_paper.tex`, Table 1) recorded an earlier Layer 2 snapshot (`46/72 = 44S/2U` in `1.631s`) and Layer 2.8 pre-upgrade snapshot (`69/72 = 49S/20U` in `5.951s`). Throughout Paper II, we report the authoritative Phase 3–4 baseline from `reports/rust_layer28_comparison.md`: Layer 2 at `47/72` (`44S/3U/25?` in `2.145s`), Layer 2.5 at `61/72` (`49S/12U/11?` in `2.420s`), Layer 2.75 at `67/72` (`49S/18U/5?` in `1.415s`), and upgraded Layer 2.8 at **`72/72` (`49S/23U/0?` in `7.898s`)**.

---

## 2. Preliminaries and Exact Formalization of $\Pi_{\mathrm{DL}}(d, R)$

### 2.1 Monotone 1-in-3 SAT, Hypergraph Girth, Expansion, and Odd Boundary

A Monotone 1-in-3 SAT formula $F = (V, \mathcal{C})$ consists of $n = |V|$ Boolean variables $x_0, \dots, x_{n-1} \in \{0, 1\}$ and $m = |\mathcal{C}|$ ordered ternary clauses $C = (a, b, c) \in V^3$, satisfied by $x : V \to \{0, 1\}$ iff $x_a + x_b + x_c = 1$ for every $C \in \mathcal{C}$. By Schaefer's dichotomy theorem [20], Monotone 1-in-3 SAT is NP-complete. On random 3-uniform hypergraphs $\mathcal{H}_3(n, m)$ with $m = \lfloor \alpha n \rfloor$, satisfiability undergoes a sharp phase transition at $\alpha_c \approx 0.6263$ [18] (distinct from signed 1-in-3 SAT at $1/3$ [1]).

1. **Hypergraph vs. Bipartite Girth:** A Berge $k$-cycle ($k \ge 2$) is an alternating sequence $(v_0, C_0, v_1, C_1, \dots, v_{k-1}, C_{k-1}, v_0)$ of $k$ distinct vertices and $k$ distinct clauses with $v_i, v_{i+1} \in C_i$. The *hypergraph girth* $g_{\mathrm{hyp}}(F)$ is the minimum length $k$ of a Berge cycle ($g_{\mathrm{hyp}} = \infty$ if $F$ is a forest of hypertrees); the bipartite variable–clause incidence graph has girth $g_{\mathrm{bip}}(F) = 2 g_{\mathrm{hyp}}(F)$. In particular, $g_{\mathrm{hyp}} \ge 3$ forbids two distinct clauses from sharing $\ge 2$ variables (`NoBerge2Cycle`), and $g_{\mathrm{hyp}} \ge 4$ additionally forbids 3-clause triangles (`NoBerge3Cycle`).
2. **Vertex Expansion:** For a clause subset $S \subseteq \mathcal{C}$, let $V(S) \subseteq V$ denote its variable support. $F$ has $(r, \beta)$-*local vertex expansion* if $|V(S')| \ge \beta |S'|$ for every nonempty $S' \subseteq \mathcal{C}$ with $|S'| \le r$.
3. **Odd Boundary:** For $S \subseteq \mathcal{C}$ with distinct-variable clauses, the *odd boundary* $\partial_{\mathrm{odd}}(S) \subseteq V$ is the set of variables occurring an odd number of times in $S$. When $S$ is a subformula with possible repeated literals, $\partial_{\mathrm{odd}}(S)$ is defined by the mod-2 parity of total literal occurrences across $S$.

### 2.2 Exact Mapping from `verifier.rs` to $\Pi_{\mathrm{DL}}(d, R)$

To avoid proving barriers for a strawman system, we pin $\Pi_{\mathrm{DL}}(d, R)$ directly to the implemented Rust certificate checker `rust_layer2/src/verifier.rs` (lines 56–178) and its exact 1-to-1 Lean 4 mirror `UnifiedProofStep` (`Certificate.lean`, lines 533–567). Every proof step belongs to one of five modules:

| Module | `verifier.rs` `ProofStep` / Lean 4 Constructors | Proof-Complexity Characterization |
| :--- | :--- | :--- |
| **1. Lens 1 ($\mathbb{F}_2$ Core)** | `ClauseF2Axiom`, `F2Xor`, `ClauseAnnihilator`, `DupLiteralZero`, `TripleLiteralContradiction`, `EquivAnnihilatorZero`, `ConstOneAnnihilator`, `ConstZeroAnnihilator`, `SubstAnnihilator`, `ClauseMulAllZero`, `Deg3TransitivityAnnihilator`, `NegEquivClauseZero`, `UnitOneForcesZero`, `UnitTwoZerosForceOne`, `UnitAllZeroContradiction`, `UnitTwoOnesContradiction` (plus `.f2Contradiction`) | Fragment of $\mathrm{PC}_3(\mathbb{F}_2)$ over $I(F) = \langle x_a + x_b + x_c + 1,\ x_a x_b,\ x_b x_c,\ x_a x_c \rangle$. Generalized to $\mathrm{PC}_d(\mathbb{F}_2)$ with $d = o(n)$ in the lower-bound model. |
| **2. Local Gadget Projection** | `LocalClusterF2Axiom` (`localClusterF2`) | Exhaustive $\{0,1\}$ truth-table projection of a local subcluster ($\le 4$ core boundary vars, $\le 8$ auxiliary vars per subcluster, plus verified root constants) onto a core $\mathbb{F}_2$-linear equation. |
| **3. Depth-1 FLE** | `FailedLiteralElim` (`failedLiteralElim`) | Strictly non-recursive (depth-1) probe: assume $x_v = 1 - b$ plus verified root constants; if Module 1 derives $1=0$ (without nested FLE, `ConstZeroAnnihilator`, `LocalClusterF2Axiom`, or `Integer*`), deduce $x_v = b$ at root. |
| **4. Unidirectional Bridge ($\mathbb{F}_2 \to \mathbb{Z}$)** | `IntegerConstLift`, `IntegerEquivLift` | Lifts verified root $\mathbb{F}_2$ constants ($x_v = c$) to $x_v \le c, -x_v \le -c$ and root binary equivalences ($x_u \oplus x_v = 0$) to $x_u - x_v \le 0, x_v - x_u \le 0$. **Zero $\mathbb{Z} \to \mathbb{F}_2$ return rules.** |
| **5. Lens 2 ($\mathbb{Z}$ Cutting Planes)** | `IntegerClauseLift`, `IntegerBoxBound`, `IntegerCut`, `IntegerContradiction` | Gomory–Chvátal Cutting Planes [8] over $\mathbb{Z}$: nonnegative integer combinations, exact division by $d \ge 1$, RHS flooring, terminating in $0 \le -1$; bounded rank $R = o(n)$ (or $d=2$ clique cuts). |

**Proposition 2.2 (Module 1 $\subseteq \mathrm{PC}_3(\mathbb{F}_2)$ `[PROVED]`).** *Every rule in Module 1 of `verifier.rs` is simulated in Polynomial Calculus over $\mathbb{F}_2[x_0,\dots,x_{n-1}]/\langle x_i^2 - x_i \rangle$ at polynomial degree at most $3$.*  
*Proof.* `ClauseF2Axiom`, `F2Xor`, and `NegEquivClauseZero` (adding $x_a + x_b + 1$ and $x_a + x_b + x_c + 1$ to obtain $x_c$) have degree $1$. `ClauseAnnihilator` ($x_a x_b$) is a degree-$2$ axiom. `EquivAnnihilatorZero` multiplies $x_u + x_v$ by $x_u$ (using $x_u^2 = x_u$) and adds $x_u x_v$ (degree $2$). `ClauseMulAllZero` multiplies $x_a + x_b + x_c + 1$ by $x_w$ and cancels $x_w x_a, x_w x_b, x_w x_c$ (degree $2$). `Deg3TransitivityAnnihilator` derives $x_w x_z = 0$ from $x_a + x_b + x_c + 1$, $x_w x_a$, $x_w x_b$, and $x_c x_z$ via the degree-$3$ identity
$$x_w x_z (x_a + x_b + x_c + 1) + x_z(x_w x_a + x_w x_b) + x_w(x_c x_z) = x_w x_z.$$
All `DupLiteralZero`, `TripleLiteralContradiction`, `ConstOneAnnihilator`, `ConstZeroAnnihilator`, `SubstAnnihilator`, and `Unit*` rules likewise require degree $\le 2$. $\blacksquare$

### 2.3 Empirical Frontier Anatomy: `F1` vs. `F4` (`frontier_metrics.json`)

Random critical `F1` ($\alpha = 0.6267$) has a Poisson-like degree profile ($\mathrm{deg}_{\max} = 7$), zero root constants, and three raw binary equivalences. Schaefer-reduced high-girth 3-SAT `F4` ($\alpha \approx 0.723$) has $g_{\mathrm{hyp}} = 4$ ($g_{\mathrm{bip}} = 8$) and a strongly bimodal degree distribution: `89.2%–89.3%` of variables are degree-$\le 2$ Schaefer helpers, while core variables reach degree `17` ($t=300$) and `33` ($t=600$). Every `F4` instance contains exactly one degenerate repeated-variable clause `(a, a, b)` encoding the constant-0 anchor; excluding that single anchor, *zero* non-degenerate degree-$\le 2$ clusters produce a new $\mathbb{F}_2$ equation on any of the five instances.

| Instance | $n$ | $m$ | $\alpha$ | $g_{\mathrm{hyp}}$ ($g_{\mathrm{bip}}$) | $\mathbb{F}_2$ Rank/Null | Non-Deg. Clust. | 1x Unfixed FLE | Max Casc. | $\omega(G_{\mathrm{excl}})$ ($K_4$) | L2.8 Time |
| :--- | ---: | ---: | ---: | :---: | :---: | :---: | :---: | ---: | :---: | ---: |
| `F4-300 (s4511)` | 306 | 221 | 0.7222 | 4 (8) | 221 / 85 | **0** / 69 | 16 (2.63%) | 73.53% | 3 (0) | 0.0131s |
| `F4-300 (s5520)` | 306 | 221 | 0.7222 | 4 (8) | 221 / 85 | **0** / 69 | 15 (2.47%) | 61.76% | 3 (0) | 0.0138s |
| `F1-600 (s0565)` | 600 | 376 | 0.6267 | 2 (4) | 376 / 224 | **0** / 244 | 0 (0.00%) | 8.00% | 3 (0) | 0.4159s |
| `F4-600 (s8727)` | 610 | 441 | 0.7230 | 4 (8) | 441 / 169 | **0** / 137 | 0 (0.00%) | 7.70% | 3 (0) | 0.5589s |
| `F4-600 (s9736)` | 610 | 441 | 0.7230 | 4 (8) | 441 / 169 | **0** / 137 | 0 (0.00%) | 7.38% | 3 (0) | 0.5630s |

---

## 3. Algebraic Blindness: Hypertrees, $\Lambda^2$ Non-Isotropy, $\mathrm{PC}_3$, and FLE

### 3.1 Lemma A: Hypertree Affine Hull Theorem `[VERIFIED IN LEAN 4]`

Because a 1-in-3 clause $(a,b,c)$ forbids $(1,1,1)$ in addition to enforcing $x_a \oplus x_b \oplus x_c = 1$, a local gadget peeler (`LocalClusterF2Axiom`) might in principle discover new linear parity equations on a subcluster's boundary variables. Lemma A rules this out completely whenever the subcluster is acyclic.

**Theorem 3.1 (Lemma A — Hypertree Affine Hull Theorem `[VERIFIED IN LEAN 4]`).** *Let $C_S$ be any acyclic 3-uniform hypergraph (a forest of hypertrees with 3 distinct variables per clause), let $S_{\mathrm{1in3}}(C_S) \subseteq \{0,1\}^{V(C_S)}$ be its set of 1-in-3 assignments, and let $S_{\mathbb{F}_2}(C_S) = \{x \in \mathbb{F}_2^{V(C_S)} : x_a \oplus x_b \oplus x_c = 1 \ \forall (a,b,c) \in C_S\}$. Then*
$$\mathrm{aff}_{\mathbb{F}_2}\!\big(S_{\mathrm{1in3}}(C_S)\big) = S_{\mathbb{F}_2}(C_S).$$
*Consequently, for any boundary $B \subseteq V(C_S)$, every $\mathbb{F}_2$-linear equation valid on $\pi_B(S_{\mathrm{1in3}}(C_S))$ lies in the linear span of raw clause parities of $C_S$ (and likewise under any single-literal restriction $x_v = b$, modulo degree-2 unit propagation). Whenever $g_{\mathrm{hyp}}(F) > M$ (maximum clause count in a single `LocalClusterF2Axiom`), every `LocalClusterF2Axiom` equation is linearly redundant.*

*Proof Sketch and Lean 4 Formalization.* By induction on the clause count $m$ of a connected hypertree $T$: for $m=1$, $\{(1,0,0), (0,1,0), (0,0,1)\}$ has affine dimension $2 = \dim S_{\mathbb{F}_2}(C)$. For $m \ge 2$, choose a maximum-depth pendant clause $C = (u, a, b)$ where $a, b$ are degree-1 leaves and $u$ connects to $T' = T \setminus \{C\}$. A top-down greedy assignment on $T'$ guarantees a solution $y^*$ with $y^*_u = 0$, admitting both extensions $(y^*, 1, 0)$ and $(y^*, 0, 1)$ whose $\mathbb{F}_2$-difference $e_a \oplus e_b \neq 0$ lies in $\ker(\pi_{V(T')})$, while every $y \in S_{\mathrm{1in3}}(T')$ extends to at least one solution of $T$. Rank–nullity gives $\dim \mathrm{aff}_{\mathbb{F}_2}(S_{\mathrm{1in3}}(T)) \ge \dim S_{\mathbb{F}_2}(T') + 1 = \dim S_{\mathbb{F}_2}(T)$. Formalized in `BlindnessLemmas.lean` as `hypertree_satisfiable_with_value` and `hypertree_affine_hull`. $\blacksquare$

### 3.2 Restriction-to-Refutation and Exact Quotient-Ring Equivalence

Once `LocalClusterF2Axiom` is eliminated by Lemma A, deriving root constants or binary equivalences in $\mathrm{PC}_d(\mathbb{F}_2)$ reduces cleanly to refutation under $|\rho| \le 2$ restrictions `[PROVED]`:
- Deriving $x_u + c = 0$ from $F$ restricts via $\rho = \{x_u \mapsto 1 - c\}$ to a $\mathrm{PC}_d(\mathbb{F}_2)$ refutation of $F|_{x_u = 1-c}$.
- Deriving $x_u + x_w = 0$ ($u \neq w$) restricts via $\rho = \{x_u \mapsto 1, x_w \mapsto 0\}$ to a $\mathrm{PC}_d(\mathbb{F}_2)$ refutation of $F|_{x_u = 1, x_w = 0}$ (and anti-equivalences $x_u + x_w + 1 = 0$ restrict via $\{x_u \mapsto 0, x_w \mapsto 0\}$).

Moreover, whenever the linear parity system $L(F|_\rho)$ is consistent with nullity $k = n - \mathrm{rank}(L(F|_\rho))$ and free coordinates $Z = \{z_1, \dots, z_k\}$ ($x_v \equiv \ell_v(Z) \pmod{L(F|_\rho)}$), $\mathrm{PC}_d(\mathbb{F}_2)$ over $\mathbb{F}_2[x]/\langle x_i^2 - x_i \rangle$ is **exact-degree equivalent** (for every $d \ge 1$) to $\mathrm{PC}_d(\mathbb{F}_2)$ over $\mathbb{F}_2[Z]/\langle z_j^2 - z_j \rangle$ modulo the $m$ rank-1 quadratic axioms $q_C(Z) = \ell_{a_C}(Z)\ell_{b_C}(Z) = 0$ `[PROVED]` + `[VERIFIED IN PYTHON]`.

### 3.3 $\mathrm{PC}_2(\mathbb{F}_2)$ and the $\Lambda^2$ Odd-Boundary Non-Isotropy IFF `[VERIFIED IN LEAN 4]`

Let $V = \mathrm{span}_{\mathbb{F}_2}\{z_1, \dots, z_k\}$ and let $\omega_C = \bar{\ell}_{a_C} \wedge \bar{\ell}_{b_C} \in \Lambda^2(V)$ be the degree-2 leading part of $q_C(Z)$ in the exterior algebra $\Lambda^*(V)$. In `pc2_lambda2_rigor_results.json`, $\mathrm{PC}_2(\mathbb{F}_2)$ derives zero new linear equations and fails to refute **if and only if** $\ker(\omega) = \ker(q)$ (distinct from $\ker(\omega) = 0$); across all `9` `F1` and `F4` benchmark runs, `deg1_span_dim == l2_nullity - q_nullity` holds exactly, with `PC2_ref = False` on all `9` entries.

Dualizing from $\Lambda^2(V)$ to the homogeneous parity kernel $W = \ker(L(S)) \subseteq \mathbb{F}_2^n$ yields an exact graph-theoretic criterion. On every clause $C = (a,b,c) \in S$, define $\omega_C(z, z') = (z_a \wedge z'_b) \oplus (z_b \wedge z'_a)$ and $B_S(z, z') = \bigoplus_{C \in S} \omega_C(z, z')$.

**Theorem 3.2 (Odd-Boundary Bilinear Identity & Non-Isotropy IFF `[PROVED]` + `[VERIFIED IN LEAN 4]`).** *For every subformula $S$ and any $z, z' \in \ker(L(S))$,*
$$B_S(z, z') \equiv \sum_{v \in \partial_{\mathrm{odd}}(S)} z_v z'_v \pmod 2.$$
*Consequently, $\sum_{C \in S} \omega_C = 0$ on a subspace $W \subseteq \ker(L(S))$ **if and only if** the projection $\Pi_{\partial_{\mathrm{odd}}(S)}(W)$ is totally isotropic with respect to the standard dot product on $\mathbb{F}_2^{\partial_{\mathrm{odd}}(S)}$.*

Theorem 3.2 is completely mechanized in `Lambda2Obstruction.lean` (`522` lines, `0` `sorry`, `0` Mathlib) via `odd_boundary_bilinear_identity`, `odd_boundary_bilinear_identity_mod2`, `odd_boundary_even_weight`, `sumOmega_vanishes_iff_totally_isotropic`, and `mem_oddBoundary_of_allDistinctVars`. Combined with `extension_lemma_1_8` (`BlindnessLemmas.lean`), it governs both local and restricted regimes:

- **Local Expanding Regime `[PROVED]` + `[VERIFIED IN PYTHON]`:** Across `2,877` random expanding hypergraphs ($\beta > 1.8$, $|T| \in [3, 12]$: `668` at $g \ge 3$, `1,032` at $g \ge 4$, `1,177` at $g \ge 5$), **`0/2,877`** have `L2_null > 0`. Adversarial maximization subject to `L2_null > 0` hits sharp ratio ceilings `1.7500` ($g=3$), `1.6667` ($g=4$, `n=10, m=6`), and `1.6000` ($g=5$, `n=18, m=11`).
- **Restriction Invariance `[FALSIFIED]` ($g=4$) vs. `[VERIFIED IN PYTHON]` ($g \in \{5,6\}$):** At $g=4$ (`g4_n60`), $|\rho| \in \{1, 2\}$ breaks invariance (`3/40` and `12/40` with active $L_2 > 0$; `2/40` and `10/40` beyond local; `1` $\mathrm{PC}_2$ refutation). In contrast, across all `8` rows of `g5_n75`, `g5_n90`, `g6_n105`, and `g6_n120` (`40` probes/row = `320` total probes: `160` at $|\rho|=1$ and `160` at $|\rho|=2$), active $L_2$ and $\mathrm{PC}_2$ beyond local propagation are **`0/40` on every row**.

> **Falsified Conjecture — Global Expansion + Girth + Boundary Distance $\nRightarrow \mathrm{PC}_2$ Blindness `[FALSIFIED]`:**  
> An explicit $g_{\mathrm{hyp}} = 6$ **self-dual $[A \mid A^\top]$ tree-coupled family** ($n = 5t, m = 4t, k = t$ for $t \in \{13, 17, 22, 26, 29, 37, 53\}$, `root_consts = 0`, `root_equiv_pairs = 0`, `L2_null = 2`) satisfies `min_small_ratio` $\in [1.8333, 2.0000]$ (and Z3 exact $\min |\partial_{\mathrm{odd}}(S)| = 5$ for $|S| \ge 6$ at $t=17$), yet has `PC2_new_lin_dim = 1` on all `7` instances and **`PC2_refuted = True` on all `5` odd $t \in \{13, 17, 29, 37, 53\}$** (and `False` on even $t \in \{22, 26\}$). On all `14` `alt_form_checks` across the `7` instances, $\Pi_{\partial_{\mathrm{odd}}(S)}(W)$ has dimension $t-1$ or $t$ with `nonzero_pairs = 0` (total isotropy). Thus **Odd-Boundary Non-Isotropy** is the exact missing global hypothesis.

### 3.4 $\mathrm{PC}_3(\mathbb{F}_2)$ Girth Wall, Minimal Support, and Sparse Markowitz `F4-600` `[VERIFIED IN PYTHON]`

1. **Matched-Density $g=6$ Blindness vs. $\alpha = 0.850$ Dense 2-Core:** At matched density ($n=120, \alpha=0.800$), $\mathrm{PC}_3(\mathbb{F}_2)$ refutes `4/4` ($g=4$) and `4/4` ($g=5$) instances, yet goes completely blind on **`4/4` at $g=6$** (`avg_nL3 = 0.0`, `avg_alpha_2core = 0.0`). At $(n=150, \alpha=0.7867)$, it refutes `4/4` ($g=4$), `3/4` ($g=5$), and **`0/4` at $g=6$**. Only when density is pushed to $\alpha = 0.850$ ($n=120, m=102$) does a dense 2-core emerge (`avg_alpha_2core = 0.8387`), allowing $\mathrm{PC}_3$ to refute `3/3` at $g=5$ and **`3/3` at $g=6$** (`avg_nL3 = 17.67`).
2. **Schaefer `F4` Sweep and $g=4$ Minimal Supports:** Across `12/12` UNSAT `F4` instances ($n \in [62, 172]$, $g_{\mathrm{na}} = 4$), `PC2_ref = False` and `PC3_ref = True` (with `6/6` raw Schaefer cores giving `src_nL3` $\in [10, 29]$). Dissecting $g=4$ UNSAT formulas ($n \in \{54, 60, 72, 78\}$) shows every minimal $\mathrm{PC}_3$ refutation support $S_{\min,\mathrm{ref}}$ requires $|V|/|S| \le 1.3871$ (`1.3571` at $n=54, 60$; `1.3871` at $n=72, 78$), and even a single new linear equation ($S_{\min,\mathrm{lin1}}$) requires $|V|/|S| \le 1.5882 < 1.8$ (`1.5625, 1.5385, 1.5714, 1.5882`).
3. **Sparse Markowitz Quotient $\mathrm{PC}_3$ on `F4-600`:** Sparse Markowitz quotient $\mathrm{PC}_3$ matches dense $\mathrm{PC}_3$ `100%` on `F4-150.cnf`, `F4-300.cnf`, and `F4-300.opb`, and terminates cleanly on `F4-600` without refutation: `F4-600.cnf (s8727)` (`refuted=False, nL3=0, basis=72,012`, `0.2316s`), `F4-600.opb (s8727)` (`refuted=False, nL3=1` anchor-only, `basis=266,830`, `0.8451s`), and `F4-600.opb (s9736)` (`refuted=False, nL3=1`, `basis=259,626`, `1.3819s`).

### 3.5 Depth-1 FLE Separation: `algebra.rs` vs. `verifier.rs` `[PROVED]` + `[FALSIFIED]`

1. **Root Module 1 ($g_{\mathrm{hyp}} \ge 4$) `[PROVED]`:** Whenever $g_{\mathrm{hyp}} \ge 4$ and clean $L(F)$ is consistent, root Module 1 derives zero linear equations beyond $L(F)$ and zero annihilators outside $E(G_{\mathrm{excl}})$ (`0/5` on all five frontier instances).
2. **Phase 2 Baseline `algebra.rs` Depth-1 FLE ($g_{\mathrm{hyp}} \ge 5$) `[PROVED]`:** Prior to Layer 2.8, `algebra.rs` skipped fixed $w$ in `Deg3TransitivityAnnihilator` and restricted `sig_by_rhs` tails to `total_bits >= 2`, yielding a sharp $g=4$ (`3/4` UNSAT/dense solved) vs. $g \ge 5$ blindness threshold (`SeqFLE = 0` at `1x` budget on `F4-600`, `F1-600`, and all `5/5` $g \in \{5,6\}$ expanders).
3. **`verifier.rs` Depth-1 FLE Blindness at $g=5$ and `F4-600` `[FALSIFIED]` + `[VERIFIED IN RUST]`:** Unlike the Phase 2 heuristic, `verifier.rs` permits `F2Xor` of two fixed zeros ($x_{a_1} = 0 \oplus x_{a_2} = 0 \implies x_{a_1} \oplus x_{a_2} = 0$) to trigger `SubstAnnihilator` on fixed variables and `Deg3TransitivityAnnihilator` on fixed $w$. On `g5_expander_deg3_fle_gadget`, `verifier.rs` refutes $x_0 = 1$ (`Subst=280, Deg3=425`) while baseline `algebra.rs` fails. On `g5_dense_n200_m130` (`6,529,173` connected subsets with expansion $\ge 13/7 = 1.8571$), baseline `algebra.rs` gets **`0/200`** refutations whereas `verifier.rs` gets **`4/200`** ($v \in \{27, 70, 85, 123\}$); at $g=6$ (`g6_crit_n220_m138`, `g6_dense_n260_m165`), `Deg3` fires in `200/220` and `231/260` probes with `0` refutations. Most decisively, `verifier.rs` certifies both `F4-600 (s8727)` (`2` FLE eliminations, `192,158` steps) and `F4-600 (s9736)` (`1` FLE elimination, `191,668` steps).

Causal ablation (`f4_fle_anatomy_results.json`) pinpoints the exact transition: at `1x` probe budget (`7,072` on `F4-600`, `6,032` on `F1-600`), every rule toggle yields `unsat=False`. Under `verifier.rs` rules, `F4-600` flips to UNSAT at `16x` (`113,152`) and saturates at `32x` (`226,304`), while `F1-600` flips at `8x` (`48,256`) and saturates at `16x` (`96,512`). Removing `fixed_w_deg3` inflates probes from `2 -> 138` on `s8727` and `1 -> 136` on `s9736`.

![Algebraic Blindness Phase Diagram](../reports/open_problem_figures/paper2_fig2_algebraic_blindness.png)
*Figure 2: Algebraic Blindness Phase Diagram: (A) $\mathrm{PC}_2(\mathbb{F}_2)$ local `0/2,877` expanding instances, restriction invariance at $g \in \{5,6\}$, and $g=6$ self-dual $[A \mid A^\top]$ counterexamples; (B) $\mathrm{PC}_3(\mathbb{F}_2)$ matched-density $g=6$ wall vs. $\alpha = 0.85$ dense 2-core and `F4-600` Sparse Markowitz; (C) `algebra.rs` vs. `verifier.rs` FLE separation and `1x–64x` probe budget transition.*

---

## 4. Geometric Blindness: Cutting Planes and Rainbow 3-Coloring

When Lemma C empties the unidirectional $\mathbb{F}_2 \to \mathbb{Z}$ bridge, Lens 2 operates solely on the raw Monotone 1-in-3 polytope $P(F) = \{x \in [0, 1]^n : x_a + x_b + x_c = 1 \ \forall (a,b,c) \in F\}$.

### 4.1 Lemma D1: Inertness of $d=2$ Clique Cuts `[VERIFIED IN LEAN 4]`

**Theorem 4.1 (Lemma D1 — $d=2$ Clique-Cut Inertness `[VERIFIED IN LEAN 4]`).** *If $g_{\mathrm{hyp}}(F) \ge 4$ (`NoBerge2Cycle F` and `NoBerge3Cycle F`), then every triangle in the pairwise exclusion graph $G_{\mathrm{excl}}$ is contained in a single clause (`triangle_contained_in_clause`), $G_{\mathrm{excl}}$ is $K_4$-free (`excl_graph_k4_free`), $\omega(G_{\mathrm{excl}}) \le 3$ (`excl_clique_length_le_three`), and $x^* = \mathbf{1}/3$ satisfies every clique inequality $\sum_{v \in K} x_v \le 1$ (`scaled_uniform_point_satisfies_clique_cut` in `BlindnessLemmas.lean`).*

### 4.2 Falsification Atlas of Naive Protection and Geometric Bounds `[FALSIFIED]`

1. **Naive BO06 Single-Coordinate Protection ($1/3$ Asymmetry & Wave Cancellation) `[FALSIFIED]`:** In 3-SAT, $x^* = \mathbf{1}/2$ sits in the interior of $x_a + x_b + x_c \ge 1$. For 1-in-3 equalities, pushing one coordinate to $0$ raises $(-e_u - e_v)^\top x^* = -2/3$ only to $-1/3 < 0 = \lceil -2/3 \rceil$, failing to protect against $-x_u - x_v \le -1$. Simultaneously, equality-coupled wave perturbations $f(t) = \frac{1}{3} + \frac{2}{3}(-\frac{1}{2})^t$ alternate signs across neighbors, allowing off-coordinate cancellation. On `F1_n75_m50_g4`, single-coordinate wave points fail to protect `79/80` negative-pair objectives while $P(F)$ itself protects `79/80`.
2. **Naive $L_\infty$ Level-Set Bound `[FALSIFIED]`:** Exact Z3 MILP solves (`cp_dual_phi_results.json`) falsify the conjectured level-set bound $\Phi(u) \ge \int_0^{1/2} |\partial_1(S_\tau)|\,d\tau$ on `5/8` `F1` `rem=1` scaling rows (`0.4 > 4/15` at `F1_n21_m16_g3`, `0.8333 > 1/2` at `F1_n75_m50_g4`, `0.7083 > 13/24` at `F1_n60_m44_g5`, `0.8485 > 19/33` at `F1_n80_m56_g5`, and `0.3333 > 4/15` at `F1_n50_m35_g4`) plus `F1_n50_m35_g4 rem=2` (`0.4375 > 13/48`) and `F4-150_raw_anchor` (`0.3333 > 1/6`).
3. **Global-Only ($|S| > r$) Expansion `[FALSIFIED]`:** Two explicit 3-regular-expander-minus-1-vertex constructions satisfy local expansion `2.25` on $|S| \le 4$ and global ratio $> 1.51$, yet separate $x^* = \mathbf{1}/3$ with $G = 1/6 < 2/3$: at $g=5$ (`n=38, m=25`, global ratio `1.52`) and at $g=7$ (`n=65, m=43`, global ratio `1.5116`).
4. **2-Scale Aggregated $L_6$ LP Bound `[FALSIFIED]`:** In `cp_d2a_sharp_bound_results.json`, 1-scale $L_6$ closes $G \ge 2/3$, whereas 2-scale aggregated $L_6$ vertex inequalities leave an open LP gap for $a_0 = 1$ (`0/8` closed, $\min G = 7/15$; `9/18` for $a_0 = -2$).

### 4.3 Dual-$\phi$ IFF, Hypertree Rank-$\infty$, and Hall-Flow Bound `[VERIFIED IN LEAN 4]`

For a multiplier vector $u \in (-1/2, 1/2]^m$, set $a_i = \mathrm{round}((A^\top u)_i)$ and $r_i = (A^\top u)_i - a_i = r_i^+ - r_i^-$ ($r_i^\pm \ge 0$), and define the Dual-$\phi$ gap
$$G(u, a) := \sum_{i=1}^n \left(\frac{1}{3} r_i^+ + \frac{2}{3} r_i^-\right) \ge \sum_{i=1}^n \phi\big((A^\top u)_i\big), \qquad \phi(t) := \min\!\left(\frac{1}{3}\{t\},\ \frac{2}{3}(1 - \{t\})\right).$$
In `DualPhiImmunity.lean` (integer-scaled via `phiScaled D t := min (t % D) (2 * (D - t % D))`), we formalize and verify:
- **Dual-$\phi$ Necessary Condition & Normalization:** `rank1_cg_cut_sound`, `dual_phi_sum_bound`, `dual_phi_necessary_condition` ($G < \tau(\sum a_i \bmod 3)$ with $\tau(1) = 2/3, \tau(2) = 1/3$), and `rank1_cg_normalize`.
- **Hypertree Rank-$\infty$ Immunity:** Using `CPDerivable` (`cpDerivable_sound`, `rank1_cg_cut_cp_derivable`), `hypertree_balanced_ensemble` constructs an exact $1/3$-marginal solution ensemble on any hypertree, proving `hypertree_rank_inf_immunity`, `hypertree_no_one_third_separation`, and `hypertree_no_zero_le_neg_one`.
- **Unconditional Hall-Flow Bound:** Whenever every nonempty $S' \subseteq \mathrm{supp}(u)$ satisfies $|V(S')| \ge \beta |S'|$ ($\beta > 3/2$), `vertex_Mv_phiScaled_bound` + `HallFlowCertificate` yield `hall_flow_l1_phi_bound` and `hall_flow_dual_phi_expansion`: $G(u, a) \ge \frac{2\beta - 3}{3(2\beta - 2)}$. At $\beta = 9/5$, `hall_flow_18_expansion_bound` proves $G(u, a) \ge 1/8$.

### 4.4 Sharp D2(a) Boundary and Rainbow 3-Coloring Local Rank-$\infty$ Immunity (M1) `[VERIFIED IN LEAN 4]`

Across `45` grid cells (`15` $\beta \in [1.40, 1.85] \times g_{\min} \in \{2, 3, 4\}$) in `cp_d2a_sharp_bound_results.json` (`1,312.74s`, Z3 `5.4.1`):
- Across `1,617` separating witnesses (`751` at $g=2$, `808` at $g=3$, `58` at $g=4$), **all `9` grid cells at $\beta \ge 1.76$ ($\beta \in \{44/25, 9/5, 37/20\} \times g_{\min} \in \{2,3,4\}$) recorded `0` separating witnesses and `0` timeouts**, with $\min G = 2/3$ (`rem=1`) and `1/3` (`rem=2`).
- Tight separating gadgets establish exact sharp empirical thresholds (`beta_star_observed`): `7/4 = 1.75` for $g \ge 2$ and $g \ge 3$ (`rem=1`, `g3_4_7_gadget`, $G=1/3$); `11/7` for $g \ge 2$ (`rem=2`, confirmed by exhaustive `8,300`-class $m=7$ check); `10/7` for $g \ge 3$ (`rem=2`); and `18/11` for $g \ge 4$ (`rem=1`), with `Gadget(m2, m2-1)` converging $\uparrow 5/3$ (`13/8, 18/11, 23/14, 28/17`).

In `DualPhiImmunity.lean` Sections 8–11 (`6,596` total lines), we closed Local Lemma D2(a) unconditionally at $\beta = 9/5, g_{\mathrm{hyp}} \ge 3$—and in Milestone 1 upgraded it from rank-1 to **arbitrary Chvátal rank $R \in \mathbb{N}$**:

**Theorem 4.2 (Constructive Rainbow 3-Coloring & Local Rank-$\infty$ CP Immunity (M1) `[VERIFIED IN LEAN 4]`).** *Let $S$ be a duplicate-free Monotone 1-in-3 formula with distinct variables per clause (`AllDistinctVars S`), no Berge 2-cycles (`NoBerge2Cycle S`, i.e. $g_{\mathrm{hyp}}(S) \ge 3$), and all-subsets vertex expansion $|V(S')| \ge \frac{9}{5} |S'|$ for every nonempty $S' \subseteq S$. Then:*
1. ***Rainbow 3-Colorability (`rainbow_three_coloring_18`):*** *Via leaf/degree-2 peeling and constructive subcubic $K_4$-free 3-colorability (`subcubic_no_k4_three_colorable`), $S$ admits a coloring $\chi : \mathbb{N} \to \mathrm{Fin}\,3$ such that every clause of $S$ contains all three colors.*
2. ***Balanced 3-Solution Ensemble (`rainbow_balanced_ensemble`):*** *The three color-class indicators $\chi_k(v) := \mathbf{1}[\chi(v) = k]$ ($k \in \{0, 1, 2\}$) form a nonempty ensemble of genuine 1-in-3 satisfying assignments of $S$ whose coordinate averages equal $1/3$ identically.*
3. ***Local Rank-$\infty$ CP Immunity (`expansion18_rank_inf_immunity`):*** *For every Cutting Planes inequality derivable at any Chvátal rank $R \in \mathbb{N}$ (`CPDerivable S n ineq`), $x^* = \mathbf{1}/3$ satisfies `ineq` (`expansion18_no_one_third_separation`), and neither $0 \le \mathrm{rhs}$ ($\mathrm{rhs} < 0$) nor $0 \le -1$ is derivable (`expansion18_no_integer_contradiction`, `expansion18_no_zero_le_neg_one`).*

All eight Section 11 theorems (`balanced_ensemble_rank_inf_immunity`, `rainbow_balanced_ensemble`, `rainbow_rank_inf_immunity`, `expansion18_rank_inf_immunity`, `expansion18_no_one_third_separation`, `expansion18_no_integer_contradiction`, `expansion18_no_zero_le_neg_one`, and `expansion18_pred_rank_inf_immunity`) pass `#print axioms` cleanly (`[propext, Classical.choice, Quot.sound]`, with `rainbow_balanced_ensemble` using only `[propext, Quot.sound]`), and were instantiated non-vacuously on the cyclic $g_{\mathrm{hyp}} = 3$ witness `[(0,1,2), (2,3,4), (4,5,0)]`.

---

## 5. Rust Layer 2.8 (`72/72`) and Pure Lean 4 Verification Ledger

### 5.1 Rust Layer 2.8 Performance `[VERIFIED IN RUST]`

Upgrading `rust_layer2/` (`algebra.rs`: `max_rounds = 32usize.min(n + 2)`, `sig_by_rhs` for `total_bits >= 1`, `Deg3TransitivityAnnihilator` without the `fixed[w]` guard, `run_root_failed_literal_elim_with_budget`; `cutting_planes.rs`: `int_row_offset`; `solver_v25.rs`: escalated FLE fallback + CP rollback) closed every remaining benchmark:
- **Unit Tests & Parity (`140/140`):** `cargo test` passes `11/11` (`0` warnings); on the `140`-instance parity suite ($n \in \{15,30,60\}$, `101S/39U`), L2 (`0.0121s`), L2.5 (`0.0113s`), L2.75 (`0.0166s`), and L2.8 (`0.1438s`) all achieve `140/140` with `0` unresolved, `0` false claims, and `0` overflows.
- **High-Scale `72`-Instance Suite (`72/72 = 100.0%`):** Layer 2.8 resolves all `49` SAT and `23` UNSAT instances in `7.898s` total (`0` false claims, `0` overflows), with mean $n=600$ runtimes of `0.0012s` (`F3_U`), `0.0082s` (`F5`), `0.2181s` (`F1`), `0.2331s` (`F2`), `0.3810s` (`F3_S`), and `0.4088s` (`F4`), alongside `18/18` on `generate_f6_suite(20261125)` (`9S/9U/0?`) and `5/5` `--frontier-l28` `VERIFIED_UNSAT`.

![Rust Layer 2.8 Scoreboard and Backward-Cone Pruning](../reports/open_problem_figures/paper2_fig3_layer28_and_pruning.png)
*Figure 3: Rust Layer 2.8 Progression and Backward-Cone Pruning: (A) Progression across the `72`-instance high-scale suite from Layer 2 (`47/72`) to Layer 2.8 (`72/72`, `100.0%`) and $n=600$ family runtimes; (B) Log-scale step compression across Phase 1–2 kernel certificates (`Tseitin-610`, `PHP-637`, `Hybrid-783`) and Layer 2.8 FLE certificates (`19.6x–75.29x`).*

### 5.2 Backward-Cone Pruning and Sealed M2 `Certificate.lean` Bridge `[VERIFIED IN LEAN 4]`

Raw Layer 2.8 FLE traces on $n \ge 600$ reach `136,223–413,421` combined steps. Backward-cone pruning compresses them to `< 7,000` steps: `F4-600 (s8727)` drops `413,421 -> 6,833` (**`60.5x`**), `F4-600 (s9736)` drops `350,857 -> 4,660` (**`75.29x`**), and `F1-600 (s0565)` drops `136,223 -> 6,950` (**`19.6x`**).

In Milestone 2, we closed all three logged gaps between Rust Layer 2.8 and Lean 4 in `Certificate.lean` (`1,488` lines, zero Mathlib, zero `sorry`, zero custom axioms). Unlike standard CDCL solvers such as CaDiCaL [6], XOR-enhanced SAT solvers such as CryptoMiniSat [21], or pseudo-Boolean cutting-planes engines [9] backed by external proof-logging checkers [11], our pipeline checks unified $\mathbb{F}_2$-parity, depth-1 FLE, and $\mathbb{Z}$-cutting-planes certificates directly inside pure Lean 4:
1. **Canonicalized Annihilator Store (`annMap`):** `VerifierState` tracks `annMap : PosMap (PosMap (Nat × Nat))` indexed by `canonPair u v`, with `hasAnn_sound` and `All_setAnn` maintaining `AnnihilatorHolds` inside `StateSound`.
2. **Complete `25`-Constructor `UnifiedProofStep` & Depth-1 `failedLiteralElim`:** Mirrors all `24` Rust `ProofStep` rules plus `.f2Contradiction`. Non-recursive `checkSubStep` verifies depth-1 Module-1 subproofs seeded with `⟨[v], !forcedVal⟩` and verified `rootConstRefs`, returning `none` on nested `failedLiteralElim`, `constZeroAnnihilator`, `localClusterF2`, and all `6` `integer*` rules; `unified_certificate_sound` remains proved end-to-end. `Examples.lean` (`251` lines) adds `3` new `by decide` theorems (`annihilator_rules_unsat`, `neg_equiv_two_ones_unsat`, `fle_rule_unsat`) exercising all `11` new rules.
3. **`PosMap.set` Fuel `20` & Exported `F4` Certificates (`export_f4_certs.py`, `616` lines):** Raising `setAux 20` extends trie coverage to keys `< 2^19 = 524,288` (with a benign soundness-preserving no-op ceiling at `>= 2^19`). `F4300s4511Cert.lean` (`1,211` lines; `14,403` raw root $\to 954$ pruned $\to 956$ Lean steps, `1` FLE) is kernel-verified via `by decide` in `VerifyBridge.lean` (`f4_300_s4511_unsat`, `6.03s` user / `36.21s` real). `F4600s9736Cert.lean` (`5,189` lines; `350,857` raw combined $\to 4,660$ pruned [`75.29x`] $\to 4,662$ Lean steps, `1` FLE on `v=262`) compiles and typechecks inside `lake build`, evaluates to `true` under Lean `#eval verifyCertificate` in `0.32s` user, and passes 1:1 OPB/JSON/AST replay; pure-kernel `by decide` reduction exceeds `120s` standalone (`>180s` in bridge) and is documented honestly under the Milestone 2 Kernel-Timing Fallback.

| File | Role / Key Formalized Theorems | Lines | Verification / Axiom Status |
| :--- | :--- | ---: | :--- |
| `Monotone1in3Layer3.lean` | Root import manifest | 9 | `[VERIFIED IN LEAN 4]` (`32/32` jobs) |
| `Semantics.lean` | Clause $\mathbb{F}_2/\mathbb{Z}$ & unit-collapse projections | 136 | `[VERIFIED IN LEAN 4]` (zero axioms) |
| `F2AndGadgets.lean` | `f2_xor_reduce_sound`, `local_cluster_f2_sound` | 113 | `[VERIFIED IN LEAN 4]` (zero axioms) |
| `CuttingPlanes.lean` | `gomory_chvatal_cut_sound`, `integer_contradiction_sound` | 222 | `[VERIFIED IN LEAN 4]` (zero axioms) |
| `Certificate.lean` (M2) | `25`-ctor `UnifiedProofStep`, `annMap`, `unified_certificate_sound` | 1,488 | `[VERIFIED IN LEAN 4]` (`#print axioms` clean) |
| `Examples.lean` (M2) | `6` `by decide` unit theorems (incl. `11` new M2 rules) | 251 | `[VERIFIED IN LEAN 4]` (`by decide`) |
| `BlindnessLemmas.lean` | Lemma D1, Lemma A (`hypertree_affine_hull`), `extension_lemma_1_8` | 1,216 | `[VERIFIED IN LEAN 4]` (`#print axioms` clean) |
| `Lambda2Obstruction.lean` | `odd_boundary_bilinear_identity`, `sumOmega_vanishes_iff_...` | 522 | `[VERIFIED IN LEAN 4]` (`#print axioms` clean) |
| `DualPhiImmunity.lean` (M1) | Sec 1–11: Dual-$\phi$, Brooks, Rainbow, `expansion18_rank_inf_immunity` | 6,596 | `[VERIFIED IN LEAN 4]` (`#print axioms` clean) |
| **Core Subtotal** | **Root + 8 core modules** | **10,553** | **(`10,544` inside `Monotone1in3Layer3/`)** |
| `Tseitin610Cert.lean` | `F3-600` (`n=610, m=433`, `3,780 -> 626` steps) | 1,086 | Kernel `by decide` |
| `Pigeonhole637Cert.lean` | `PHP9_10` (`n=637, m=556`, `9,936 -> 1,914` steps) | 2,515 | Kernel `by decide` |
| `HybridF2Z600Cert.lean` | `F6-600` (`n=783, m=580`, `11,629 -> 1,329` steps) | 1,946 | Kernel `by decide` |
| `F4300s4511Cert.lean` (M2) | `F4-300 s4511` (`n=306, m=221`, `956` Lean steps) | 1,211 | Kernel `by decide` (`6.03s` user) |
| `F4600s9736Cert.lean` (M2) | `F4-600 s9736` (`n=610, m=441`, `4,662` Lean steps) | 5,189 | `lake build` + `#eval true` (`0.32s`) + replay |
| `VerifyBridge.lean` (M2) | `tseitin_610`, `php_637`, `hybrid_f2_z_783`, `f4_300_s4511` | 68 | `[VERIFIED IN LEAN 4]` (`#print axioms` clean) |
| **GeneratedCerts Subtotal** | **6 files in `GeneratedCerts/`** | **12,015** | **Total Lean 4: `22,568` (`15` files)** |
| `export_f4_certs.py` (M2) | Python F4 certificate exporter & AST replay validator | 616 | `[VERIFIED IN PYTHON]` (Grand total: `23,184`) |

![Dual-Phi Gap Scaling, Falsified Bounds, and Pure Lean 4 Verification Ledger](../reports/open_problem_figures/paper2_fig4_falsification_and_lean.png)
*Figure 4: Dual-$\phi$ Falsification Atlas and Pure Lean 4 Verification Ledger: (A) Monotonic growth of $\min G$ across `F1` scaling rows vs. `5/8` falsified naive $L_\infty$ bounds and the two global-only $g=5,7$ ($G=1/6$) counterexamples; (B) The `22,559`-line `Monotone1in3Layer3/` codebase (`22,568` total Lean 4 lines with root manifest) compiled with zero Mathlib and zero `sorry`.*

---

## 6. Honest Open Frontiers and Preview of Paper III (*The Door*)

| Stronger Proof System | Relaxation Beyond $\Pi_{\mathrm{DL}}(d, R)$ | Known Proof-Complexity Status |
| :--- | :--- | :--- |
| **Unbounded-Rank Cutting Planes** | Removes the $R = o(n)$ rank cap on Lens 2. | Exponential size lower bounds hold for random $\Theta(\log n)$-CNFs [13, 10], but remain **open** for constant-width random 3-CNFs / 1-in-3 SAT. |
| **Bidirectional $\mathrm{Res}(\mathrm{lin}_{\mathbb{F}_2})$ / $\mathrm{Res}(\mathrm{lin}_{\mathbb{Z}})$** | Permits arbitrary $\mathbb{Z}$-cuts to feed back into $\mathbb{F}_2$ equations. | Tree-like and restricted dag-like lower bounds are known [14, 17]; general dag-like lower bounds remain **open**. |
| **Stabbing Planes (SP)** | Replaces depth-1 FLE with recursive integer hyperplane branching. | Introduced in [3]; refutes Tseitin in quasipolynomial size; superpolynomial lower bounds remain **open**. |
| **Recursive FLE Hierarchy $\mathcal{U}_k$** | Allows arbitrary nesting depth $k$ in FLE. | Matches Kullmann's $\mathcal{U}_k$ hierarchy [15]; unbounded $k$ simulates tree-like Resolution [5]. |

Inside $\Pi_{\mathrm{DL}}(d, R)$ itself, two crisp mathematical gaps remain honestly marked `[OPEN OBSTRUCTION]`:
1. **Global Iterated Rank-$R$ D2(b) & Tightening $\beta_*(g)$ `[OPEN OBSTRUCTION]`:** Theorem 4.2 proves Rank-$\infty$ CP immunity for every *local* $(9/5)$-expanding $g_{\mathrm{hyp}} \ge 3$ sub-hypergraph. Extending this to a multi-round iterated rank-$R$ equality-polytope induction on full global formulas $F$ (for $R = \Omega(n)$) and tightening the Lean-verified threshold from $\beta = 9/5$ down toward the sharp observed gadgets $\beta_*(3) = 7/4$ and $\beta_*(4) = 5/3$ remain open.
2. **Dense MQ / Fröberg Wall for $\mathrm{PC}_d(\mathbb{F}_2)$ at $d = \Omega(n)$ `[OPEN OBSTRUCTION]`:** In the quotient ring $\mathbb{F}_2[Z]$, a dense 2-core above $\alpha_c$ produces $m \approx 1.676 k$ rank-1 quadratic equations; proving $\Omega(n)$ degree lower bounds here faces the semi-regularity / Fröberg wall beyond non-binomial methods [4, 2, 19].

**Preview of Paper III (*The Door*).** The map drawn in Paper II is not only a catalog of barriers—it is an exact architectural blueprint for escaping them. *Its Map* shows that unidirectional, shallow-probe solvers stall precisely when (a) local degree-$\le 2$ clusters are acyclic (Lemma A), (b) $\mathrm{PC}_2$ odd boundaries are non-isotropic (Theorem 3.2), (c) depth-1 FLE lacks multi-variable coupling beyond $g \ge 6$, and (d) $\mathbb{F}_2$ exports nothing to break $x^* = \mathbf{1}/3$ (Theorem 4.2). Crossing those thresholds requires controlled bidirectional coupling and multi-variable structural decomposition beyond $\Pi_{\mathrm{DL}}(d, R)$—the subject of **Paper III (*The Door*)**.

### Complete 1-to-1 Status Ledger

| Component / Claim | Status | Authoritative Evidence |
| :--- | :--- | :--- |
| Module 1 $\subseteq \mathrm{PC}_3(\mathbb{F}_2)$ | `[PROVED]` | Algebraic simulation of all `16` Lens-1 rules at degree $\le 3$ (Prop. 2.2). |
| Lemma A (Hypertree Affine Hull) | `[VERIFIED IN LEAN 4]` | `hypertree_affine_hull` in `BlindnessLemmas.lean` (`1,216` lines). |
| `1.8` Extension Lemma | `[VERIFIED IN LEAN 4]` | `extension_lemma_1_8` in `BlindnessLemmas.lean`. |
| Lemma D1 ($d=2$ Clique-Cut Inertness) | `[VERIFIED IN LEAN 4]` | `excl_graph_k4_free`, `scaled_uniform_point_satisfies_clique_cut`. |
| Restriction Reduction & $\mathbb{F}_2[x] \equiv \mathbb{F}_2[Z]$ | `[PROVED]` + `[VERIFIED IN PYTHON]` | Constants $\to$ `1`-lit, equivs $\to$ `2`-lit; exact quotient equivalence $\forall d \ge 1$. |
| $\mathrm{PC}_2(\mathbb{F}_2)$ $\Lambda^2$ Odd-Boundary IFF | `[PROVED]` + `[VERIFIED IN PYTHON]` + `[VERIFIED IN LEAN 4]` | `odd_boundary_bilinear_identity`, `sumOmega_vanishes_iff_totally_isotropic` (`Lambda2Obstruction.lean`, `522` lines); `0/2,877` expanding `L2_null > 0`; `0/40` across `8` $g\ge 5$ restriction rows. |
| Global $\mathrm{PC}_2$ from Expansion+$g\ge 5$ Alone | `[FALSIFIED]` | $g=6$ self-dual $[A \mid A^\top]$ (`t=13..53`): `5/5` odd $t$ refuted, `0` nonzero alt-form pairs. |
| $\mathrm{PC}_3(\mathbb{F}_2)$ Girth Wall & Sparse `F4-600` | `[VERIFIED IN PYTHON]` | `0/8` matched-density $g=6$ refuted vs. `3/3` at $\alpha=0.850$; `12/12` `F4` UNSAT; `0/3` `F4-600` Sparse Markowitz (`<1.4s`). |
| Root Mod 1 ($g\ge 4$) & baseline `algebra.rs` ($g\ge 5$) | `[PROVED]` + `[VERIFIED IN PYTHON]` | Root Mod 1 blind for $g\ge 4$; pre-L2.8 `algebra.rs` FLE blind at $g\ge 5$ (`SeqFLE = 0`). |
| `verifier.rs` FLE Blindness ($g=5$, `F4-600`) | `[FALSIFIED]` + `[VERIFIED IN PYTHON]` + `[VERIFIED IN RUST]` | `g5_dense` `4/200` vs. `0/200`; `F4-600 s8727` (`2` elims), `s9736` (`1` elim); Layer 2.8 `72/72` (`7.898s`), `140/140` parity, `18/18` `F6`, `5/5` `--frontier-l28`, `11/11` `cargo test`. |
| Naive BO06, $L_\infty$, Global $|S|>r$, 2-Scale $L_6$ | `[FALSIFIED]` | `79/80` BO06 failures; `5/8` `F1` $L_\infty$ violations; $g=5,7$ ($G=1/6$) global-only falsifiers; `0/8` $L_6$ (`a_0=1`). |
| Dual-$\phi$ IFF, Hypertree Rank-$\infty$, Hall-Flow | `[VERIFIED IN LEAN 4]` | `DualPhiImmunity.lean` Sec 1–7 ($G \ge 1/8$ at $\beta = 9/5$, `hypertree_rank_inf_immunity`). |
| Sharp D2(a) Sweep & Rainbow Threshold ($\beta=9/5$) | `[VERIFIED IN PYTHON]` + `[VERIFIED IN LEAN 4]` | `45` grid rows, `1,617` witnesses, `0/9` separating at $\beta \ge 1.76$; `rainbow_three_coloring_18`, `expansion18_exact_threshold`. |
| **M1:** Local Rank-$\infty$ CP Immunity ($g\ge 3, \beta=9/5$) | `[VERIFIED IN LEAN 4]` | `DualPhiImmunity.lean` Sec 11 (`6,596` lines): `rainbow_balanced_ensemble`, `expansion18_rank_inf_immunity`, `expansion18_no_zero_le_neg_one`. |
| **M2:** Closed `25`-Rule Bridge & `F4` Certs | `[VERIFIED IN LEAN 4]` + `[VERIFIED IN PYTHON]` | `Certificate.lean` (`1,488` lines), `Examples.lean` (`251`), `f4_300_s4511_unsat` (`by decide` `6.03s`), `F4600s9736Cert` (`4,662` Lean steps, `#eval` `0.32s`, `75.29x` pruning); `22,568` Lean lines (`32/32` jobs). |
| Global Rank-$R$ D2(b) & Dense MQ/Fröberg Wall | `[OPEN OBSTRUCTION]` | Multi-round global CP induction, $\beta_*(g)$ below $9/5$, and quotient $\mathrm{PC}_{\Omega(n)}$ above $\alpha_c$. |

---

## 7. Verified Bibliography

1. D. Achlioptas, A. Chtcherba, G. Istrate, and C. Moore, "The phase transition in 1-in-$k$ SAT and NAE 3-SAT," *Proc. 12th ACM-SIAM SODA*, pp. 721–722, 2001.
2. M. Alekhnovich and A. A. Razborov, "Lower bounds for polynomial calculus: Non-binomial case," *Proc. 42nd IEEE FOCS*, pp. 190–199, 2001 (also *Proc. Steklov Inst. Math.*, 242:18–35, 2003).
3. P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova, D. Pankratov, T. Pitassi, and R. Robere, "Stabbing planes," *Proc. 9th ITCS*, LIPIcs 94, pp. 10:1–10:20, 2018.
4. E. Ben-Sasson and R. Impagliazzo, "Random CNF's are hard for the polynomial calculus," *Proc. 40th IEEE FOCS*, pp. 415–421, 1999 (also *Comput. Complexity*, 19(4):501–519, 2010).
5. E. Ben-Sasson and A. Wigderson, "Short proofs are narrow—resolution made simple," *J. ACM*, 48(2):149–169, 2001.
6. A. Biere, T. Faller, K. Fazekas, M. Fleury, N. Froleyks, and F. Pollitt, "CaDiCaL 2.0," *Proc. CAV 2024*, LNCS 14681, pp. 133–152, 2024.
7. J. Buresh-Oppenheim, N. Galesi, S. Hoory, A. Magen, and T. Pitassi, "Rank bounds and integrality gaps for cutting planes procedures," *Theory of Computing*, 2(4):65–90, 2006.
8. W. Cook, C. R. Coullard, and G. Turán, "On the complexity of cutting-plane proofs," *Discrete Appl. Math.*, 18(1):25–38, 1987.
9. J. Elffers and J. Nordström, "Divide and conquer: Towards faster pseudo-Boolean solving," *Proc. IJCAI 2018*, pp. 1291–1299, 2018.
10. N. Fleming, D. Pankratov, T. Pitassi, and R. Robere, "Random $\Theta(\log n)$-CNFs are hard for cutting planes," *J. ACM*, 69(3):19:1–19:32, 2022.
11. S. Gocht, R. Martins, J. Nordström, and A. Oertel, "Certified CNF translations for pseudo-Boolean solving," *Proc. SAT 2022*, LIPIcs 236, 2022.
12. M. Gutierrez, "Don't Lie: Fast, zero-backtracking constraint solving with machine-checked proofs in Lean 4," Repository manuscript (*Paper I: The Wall*), https://github.com/its-miguel/dont-lie, November 2026.
13. P. Hrubeš and P. Pudlák, "Random formulas, monotone circuits, and interpolation," *Proc. 58th IEEE FOCS*, pp. 121–131, 2017 (ECCC TR17-042).
14. D. Itsykson and D. Sokolov, "Resolution over linear equations modulo two," *Ann. Pure Appl. Logic*, 171(1):102722, 2020.
15. O. Kullmann, "Investigating a general hierarchy of polynomially decidable classes of CNF's based on short tree-like resolution proofs," *ECCC* TR99-041, 1999.
16. M. Mézard, G. Parisi, and R. Zecchina, "Analytic and algorithmic solution of random satisfiability problems," *Science*, 297(5582):812–815, 2002.
17. F. Part and I. Tzameret, "Resolution with counting: Dag-like lower bounds and different moduli," *Proc. 11th ITCS*, LIPIcs 151, pp. 76:1–76:37, 2020.
18. J. Raymond, A. Sportiello, and L. Zdeborová, "Phase diagram of the 1-in-3 satisfiability problem," *Phys. Rev. E*, 76:011101, 2007.
19. A. A. Razborov, "Lower bounds for the polynomial calculus," *Comput. Complexity*, 7(4):291–324, 1998.
20. T. J. Schaefer, "The complexity of satisfiability problems," *Proc. 10th ACM STOC*, pp. 216–226, 1978.
21. M. Soos, K. Nohl, and C. Castelluccia, "Extending SAT solvers to cryptographic problems," *Proc. SAT 2009*, LNCS 5584, pp. 244–257, 2009.
