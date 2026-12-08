# Don't Lie: The Wall $\longrightarrow$ Its Map $\longrightarrow$ The Door
### Proof-Carrying Monotone 1-in-3 SAT Solving & Algebraic–Integer Blindness Barriers in Pure Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24959336.svg)](https://doi.org/10.5281/zenodo.24959336)

**Author:** Miguel Gutierrez (Independent Researcher, `miguelgutierrezbarcelo@gmail.com`)  
**Repository:** https://github.com/its-miguel/dont-lie  
**DOI:** https://doi.org/10.5281/zenodo.24959336  
**License:** Code & Lean 4 formalization under [Apache-2.0](LICENSE); manuscripts under [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/).

---

## The *Don't Lie* Trilogy

This repository contains the complete code, benchmarks, falsification artifacts, pure Lean `4.36.0` formalization (**`26,815` lines**, zero Mathlib, zero `sorry`, zero custom axioms), and all three manuscripts of the ***Don't Lie*** Monotone 1-in-3 SAT trilogy:

1. **Paper I — *The Wall*:** *Fast, Zero-Backtracking Constraint Solving with Machine-Checked Proofs in Lean 4*  
   [PDF](paper/dont_lie_paper.pdf) · [Markdown](paper/dont_lie_paper.md) · [LaTeX](paper/dont_lie_paper.tex)  
   Builds a zero-backtracking, proof-carrying Rust solver combining $\mathbb{F}_2$ parity algebra, local gadget peeling, $\mathbb{Z}$ cutting planes, depth-1 Failed-Literal Elimination (FLE), and Survey Propagation (`328.8 KB` RAM, `140/140` parity, `69/72` initial high-scale, pure-kernel Lean 4 `by decide` verification up to `n = 783`), and poses the Open Problem on the proof-complexity barriers of the unified unidirectional system $\Pi_{\mathrm{DL}}(d, R)$.

2. **Paper II — *Its Map*:** *Formalized Algebraic–Integer Blindness Barriers for Monotone 1-in-3 SAT in Pure Lean 4*  
   [PDF](paper/its_map_paper.pdf) · [Markdown](paper/its_map_paper.md) · [LaTeX](paper/its_map_paper.tex)  
   Formally maps both algebraic and geometric blindness of $\Pi_{\mathrm{DL}}(d, R)$ in `22,568` lines of pure Lean 4: proves Hypertree Affine Hull (Lemma A), $\mathrm{PC}_2(\mathbb{F}_2)$ $\Lambda^2$ Odd-Boundary Non-Isotropy IFF (`Lambda2Obstruction.lean`), $d=2$ Clique-Cut Inertness (Lemma D1), and **Constructive Rainbow 3-Coloring Local Rank-$\infty$ Cutting Planes Immunity** (`expansion18_rank_inf_immunity` in `DualPhiImmunity.lean`). Auditing `verifier.rs` FLE also cracks Paper I's three $n \ge 600$ frontier instances, lifting Rust Layer 2.8 to **`72/72` (`100.0%`)** in `7.898s` with a closed 25-rule Lean 4 `Certificate.lean` bridge.

3. **Paper III — *The Door*:** *Breaking Algebraic–Integer Blindness via Bidirectional $\mathbb{Z} \leftrightarrow \mathbb{F}_2$ Lifting and Shallow Stabbing Planes*  
   [PDF](paper/the_door_paper.pdf) · [Markdown](paper/the_door_paper.md) · [LaTeX](paper/the_door_paper.tex)  
   Constructs the 20-instance $g_{\mathrm{hyp}} = 6$ `F7` locked vault ($n \in \{120\text{--}500\}$, `L2_null = 0`, $K_4$-free) where Layer 2.8, $\mathrm{PC}_2$, $\mathrm{PC}_3$, and standalone root degree-2 SoS all score **`0/20`**. Introduces **Rust Layer 3.0**—combining Farkas-certified bidirectional $\mathbb{Z} \leftrightarrow \mathbb{F}_2$ lifts, Top-4 bounded FLE lookahead, and shallow Stabbing Planes (`max_int_bits = 2`)—which breaks `F7` at **`20/20` (`100%`)** in `19.998s` (**`92/92`** combined `F1`–`F5`+`F7`; **`110/110`** with `F6`; **`140/140`** parity). Extends pure Lean 4 to **`26,815` lines** (`34/34` `lake build` jobs, `32` `UnifiedProofStep` rules + recursive `ProofTree` soundness `proof_tree_sound`) and kernel-verifies a real $g_{\mathrm{hyp}} = 6$ refutation (`f7_120_s121001_unsat`, `3,268` Lean steps) via `by decide`.

*(Companion Paper I guides are also in `paper/`: [Technical Paper](paper/monotone_1in3_dual_proof_solver.pdf) and [Undergraduate Guide](paper/monotone_1in3_undergrad_guide.pdf).)*

---

## Headline Verification Summary

| Layer | Implementation | Verified Result |
| :--- | :--- | :--- |
| **Layer 1 (Python Prototype)** | `src/monotone_1in3/`, `tests/` | `71/71` unit tests passing (`unittest`) |
| **Layer 2.8 / 3.0 (Pure Rust `std`)** | `rust_layer2/` | `22/22` `cargo test` (`6` negative cert tests); `140/140` parity; `72/72` `F1`–`F5`; `18/18` `F6`; **`20/20` `F7` ($g_{\mathrm{hyp}}=6$)** (`19.998s`, `max_int_bits = 2`) |
| **Layer 3 (Pure Lean `4.36.0`)** | `lean4_layer3/` | **`26,815` lines across `16` `.lean` files**, **`34/34` `lake build` jobs**, `0` errors, `0` warnings, `0` `sorry`, `0` Mathlib, `0` `Float`, `0` custom axioms (`#print axioms`: `[propext, Classical.choice, Quot.sound]` only) |

See [lean4_layer3/VERIFICATION_SUMMARY.md](lean4_layer3/VERIFICATION_SUMMARY.md) for the complete 1-to-1 Rust $\leftrightarrow$ Lean 4 theorem and certificate inventory.

---

## Open Theoretical Frontiers

Two crisp proof-complexity obstructions inside $\Pi_{\mathrm{DL}}(d, R)$ remain open for downstream formalization:
1. **Global Iterated Rank-$R$ D2(b) & Tightening $\beta_*(g)$:** Lifting our Lean-verified *local* $(9/5)$-expanding Rank-$\infty$ Cutting Planes immunity (`expansion18_rank_inf_immunity`) to a *global* multi-round rank-$R$ ($R = \Omega(n)$) lower bound on full formulas, and tightening $\beta = 9/5$ toward $\beta_*(3) = 7/4$ and $\beta_*(4) = 5/3$.
2. **Dense MQ / Fröberg Wall for $\mathrm{PC}_d(\mathbb{F}_2)$ at $d = \Omega(n)$:** Proving $\Omega(n)$ degree lower bounds in the parity quotient ring $\mathbb{F}_2[Z]$ above $\alpha_c \approx 0.6263$.

---

## Repository Layout

- `paper/` — All three trilogy manuscripts (*The Wall*, *Its Map*, *The Door*) in `.md`, `.tex`, and `.pdf`, plus companion guides.
- `lean4_layer3/` — Pure Lean `4.36.0` proof-system formalization (`Certificate.lean`, `BlindnessLemmas.lean`, `Lambda2Obstruction.lean`, `DualPhiImmunity.lean`, `CuttingPlanes.lean`, `F2AndGadgets.lean`, `Semantics.lean`, `Examples.lean`, `GeneratedCerts/`) and `VERIFICATION_SUMMARY.md`.
- `rust_layer2/` — Zero-dependency `std`-only Rust Layer 2.0–3.0 solver, certificate pruner, and independent `ProofTree` verifier.
- `benchmarks/` — High-scale `F1`–`F6` suites, the 20-instance $g_{\mathrm{hyp}} = 6$ `F7` vault (`benchmarks/f7/`), and SOTA baseline harnesses.
- `reports/` — Audited CSV/JSON metrics, falsification reports, and Paper II/III figures (`reports/open_problem_figures/`, `reports/the_door/`).
- `src/` & `tests/` — Layer 1 pure-Python stdlib prototype and `71`-test unit suite.

---

## Quick Reproducibility Commands

```zsh
# 1. Layer 1: Python unit tests (71/71)
PYTHONPATH=src python3 -m unittest discover -s tests -v

# 2. Layer 2/3.0: Rust tests (22/22) and benchmarks
cd rust_layer2
cargo test --release
cargo run --release

# 3. Layer 3: Pure Lean 4.36.0 kernel verification (34/34 jobs)
cd ../lean4_layer3
lake build
```

---

## Citation

If you build on this work, please cite the repository via GitHub's **"Cite this repository"** button ([CITATION.cff](CITATION.cff)) or:

```bibtex
@misc{gutierrez2026dontlie,
  author       = {Miguel Gutierrez},
  title        = {Don't Lie (The Wall, Its Map, and The Door): Proof-Carrying Monotone 1-in-3 SAT Solving and Algebraic--Integer Blindness Barriers in Pure Lean 4},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {v3.0.1},
  doi          = {10.5281/zenodo.24959336},
  url          = {https://doi.org/10.5281/zenodo.24959336}
}
```
