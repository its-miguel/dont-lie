# Layer 3 (Lean 4) Verification Summary — Unified $\mathbb{F}_2 + \mathbb{Z}$ Monotone 1-in-3 SAT Proof System

> **Phase 1–4 Lean 4 Build Status (`[VERIFIED IN LEAN 4]`):** **VERIFIED — `Build completed successfully (32 jobs)`** across all 15 Phase 1–4 Lean 4 modules (`22,568` verified Lean 4 lines) under `Lean 4.36.0` (`Lake 5.0.0`, `arm64-apple-darwin24.6.0`), with **zero errors, zero warnings, zero `sorry` placeholders, zero Mathlib, zero `Float`, and zero custom axioms** (`#print axioms` verified: standard Lean axioms `[propext, Classical.choice, Quot.sound]` only; pure kernel reduction `by decide`, no `native_decide` / `Lean.ofReduceBool`).
>
> **Phase 5 Layer 3.0 Extension Status (`[VERIFIED IN LEAN 4]`):** **VERIFIED — `Build completed successfully (34 jobs)`** across all 16 Lean 4 modules (**`26,815` verified Lean 4 lines**, `28,858` total with exporters) under `Lean 4.36.0` (`Lake 5.0.0`, `arm64-apple-darwin24.6.0`), with **zero errors, zero warnings, zero `sorry`, zero Mathlib, zero `Float`, and zero custom axioms**. Added `7` bidirectional $\mathbb{F}_2 \leftrightarrow \mathbb{Z}$ constructors (`32` total in `UnifiedProofStep`) and recursive Stabbing Planes `ProofTree` + `proof_tree_sound` / `proof_tree_sound_forall` to `Certificate.lean` (`2,113` lines), `3` positive + `4` negative `by decide` tests to `Examples.lean` (`418` lines), `export_f7_certs.py` (`1,427` lines), exported `F7120s121001Cert.lean` (`3,444` lines, `3,268` Lean steps), and proved `f7_120_s121001_unsat` (`by decide` + `proof_tree_sound`) in `VerifyBridge.lean` (`79` lines). `#print axioms` verified on `proof_tree_sound`, `unified_certificate_sound`, and `f7_120_s121001_unsat`: `[propext, Classical.choice, Quot.sound]` only.
>
> **Python Unit-Test Suite (`[VERIFIED IN PYTHON]`):** `PYTHONPATH=src /opt/homebrew/bin/python3.11 -m unittest discover -s tests -v` passes **`71/71` tests (`OK`)**.
>
> **Rust Layer 3.0 (`[VERIFIED IN RUST]`):** `cargo check --all-targets` (`0` errors, `0` warnings), `cargo test` (`22/22` passed, including `6` Layer 3.0 negative malformed-cert tests), `140/140` parity (`101S/39U/0?`), `72/72` high-scale `F1`–`F5` (`49S/23U/0?`), `18/18` `F6` (`9S/9U/0?`), and **`20/20` `F7` ($g_{\mathrm{hyp}}=6$) `VERIFIED_UNSAT` (`92/92` total)** with all UNSAT `ProofTree` certificates verified `Ok(())` by `verifier::verify_proof_tree`.

---

## 1. Module & Theorem Inventory (1-to-1 Mapping to `rust_layer2/src/verifier.rs`)

### `Monotone1in3Layer3/Semantics.lean`
| Lean 4 Theorem | Exact Signature | Rust `verifier.rs` Mapping |
|---|---|---|
| `clause_f2_parity` | `Clause1in3 x a b c → (bit (x a) + bit (x b) + bit (x c)) % 2 = 1` | `ProofStep::ClauseF2Axiom` |
| `clause_f2_xor` | `Clause1in3 x a b c → xor (xor (x a) (x b)) (x c) = true` | `ProofStep::ClauseF2Axiom` |
| `clause_annihilator_ab` / `_bc` / `_ac` | `Clause1in3 x a b c → bit (x a) * bit (x b) = 0` | `ProofStep::ClauseAnnihilator` |
| `clause_dup_literal_zero` | `Clause1in3 x a a b → x a = false` | `ProofStep::DupLiteralZero` |
| `clause_triple_literal_false` | `Clause1in3 x a a a → False` | `ProofStep::TripleLiteralContradiction` |
| `clause_z_upper` | `Clause1in3 x a b c → bitInt (x a) + bitInt (x b) + bitInt (x c) ≤ 1` | `ProofStep::IntegerClauseLift { is_upper: true }` |
| `clause_z_lower` | `Clause1in3 x a b c → -(bitInt (x a)) - bitInt (x b) - bitInt (x c) ≤ -1` | `ProofStep::IntegerClauseLift { is_upper: false }` |
| `unit_collapse_true` | `Clause1in3 x a b c → x a = true → x b = false ∧ x c = false` | `ProofStep::UnitOneForcesZero` |
| `unit_collapse_two_false` | `Clause1in3 x a b c → x a = false → x b = false → x c = true` | `ProofStep::UnitTwoZerosForceOne` |
| `unit_all_false_contradiction` | `Clause1in3 x a b c → x a = false → x b = false → x c = false → False` | `ProofStep::UnitAllZeroContradiction` |
| `unit_two_true_contradiction` | `Clause1in3 x a b c → x a = true → x b = true → False` | `ProofStep::UnitTwoOnesContradiction` |

### `Monotone1in3Layer3/F2AndGadgets.lean`
| Lean 4 Theorem | Exact Signature | Rust `verifier.rs` Mapping |
|---|---|---|
| `f2_xor_combine_sound` | `SatisfiesF2 x c1 → SatisfiesF2 x c2 → SatisfiesF2 x ⟨c1.vars ++ c2.vars, xor c1.rhs c2.rhs⟩` | `ProofStep::F2Xor` |
| `f2_xor_reduce_sound` | `SatisfiesF2 x c1 → SatisfiesF2 x c2 → SatisfiesF2 x ⟨f2XorReduce c1.vars c2.vars, xor c1.rhs c2.rhs⟩` | `ProofStep::F2Xor` (mod-2 cancellation) |
| `f2_contradiction_sound` | `SatisfiesF2 x ⟨[], true⟩ → False` | `LinEq::is_contradiction` (`0 = 1 mod 2`) |
| `clause_to_f2_sound` | `Clause1in3 x a b c → SatisfiesF2 x ⟨f2XorReduce [a, b] [c], true⟩` | `ProofStep::ClauseF2Axiom` |
| `local_cluster_f2_sound` | `(F : Formula1in3) → (ax : LocalClusterF2Axiom F) → SatisfiesFormula F x → SatisfiesF2 x ax.eq` | `ProofStep::LocalClusterF2Axiom` |

### `Monotone1in3Layer3/CuttingPlanes.lean`
| Lean 4 Theorem | Exact Signature | Rust `verifier.rs` Mapping |
|---|---|---|
| `scale_ineq_sound` | `0 ≤ lam → SatisfiesIntIneq x ineq → SatisfiesIntIneq x (scaleIneq lam ineq)` | `ProofStep::IntegerCut` (`multipliers[k] >= 0`) |
| `add_ineq_sound` | `SatisfiesIntIneq x i1 → SatisfiesIntIneq x i2 → SatisfiesIntIneq x (addIneq i1 i2)` | `ProofStep::IntegerCut` row summation |
| `lin_comb_sound` | `(∀ t ∈ terms, 0 ≤ t.1) → (∀ t ∈ terms, SatisfiesIntIneq x t.2) → SatisfiesIntIneq x (linComb terms)` | `ProofStep::IntegerCut` linear combination |
| `simplify_ineq_sound` | `SatisfiesIntIneq x ineq → SatisfiesIntIneq x ⟨simplifyCoeffs ineq.coeffs, ineq.rhs⟩` | `BTreeMap` coefficient aggregation & zero drop |
| `gomory_chvatal_cut_sound` | `0 < d → (∀ p ∈ ineq.coeffs, p.1 % d = 0) → SatisfiesIntIneq x ineq → SatisfiesIntIneq x ⟨ineq.coeffs.map (fun (c, v) => (c / d, v)), ineq.rhs / d⟩` | `ProofStep::IntegerCut` (`% d == 0`, `div_euclid(d)`) |
| `integer_contradiction_sound` | `SatisfiesIntIneq x ⟨[], rhs⟩ → rhs < 0 → False` | `ProofStep::IntegerContradiction` (`0 ≤ -1`) |
| `clause_lift_upper_sound` / `_lower_sound` | `Clause1in3 x a b c → SatisfiesIntIneq x ...` | `ProofStep::IntegerClauseLift` |
| `box_upper_sound` / `box_lower_sound` | `SatisfiesIntIneq x ⟨[(1, v)], 1⟩` / `⟨[(-1, v)], 0⟩` | `ProofStep::IntegerBoxBound` |

### `Monotone1in3Layer3/Certificate.lean` (`2,114` lines — Phase 1–4 `[VERIFIED IN LEAN 4]`; Phase 5 Layer 3.0 `[STATIC + PYTHON REPLAY VERIFIED]`)
Closed 1:1 mirror of all `31` `ProofStep` rules in `rust_layer2/src/verifier.rs` plus `.f2Contradiction` (`32` `UnifiedProofStep` constructors total, lines `533–578`) and recursive Stabbing Planes `ProofTree` (`2025–2112`), using `PosMap.set` (`setAux 20`, lines `44–45`, `108–110`, covering keys `< 2^19 = 524,288` with a benign soundness-preserving no-op ceiling at `≥ 2^19`) and canonicalized nested quadratic annihilator trie `annMap : PosMap (PosMap (Nat × Nat))` (`AnnihilatorHolds`, `canonPair`, `hasAnn`, `setAnn`, `hasAnn_sound`, `All_setAnn`, lines `424–482`, plus `isConstF2`, `isPairEqF2`, lines `484–527`).

| Lean 4 Item (Line) | Exact Signature / Specification | Rust `verifier.rs` Mapping |
|---|---|---|
| `checkSubStep` (`844–962`) / `checkSubSteps` (`965–971`) | Non-recursive depth-1 checker covering `15` Module-1 rules + `.f2Contradiction`; returns `none` on `constZeroAnnihilator`, `localClusterF2`, all `integer*` / `zImplied*` rules, and `failedLiteralElim` | `verify_subproof_with_assumptions` (depth-1 restriction) |
| `checkStep` (`974–1134`) / `checkSteps` (`1137–1143`) | Root checker adding `constZeroAnnihilator`, `localClusterF2`, `failedLiteralElim`, `6` existing `integer*` rules, plus `7` Layer 3.0 bidirectional lifts (`integerAntiEquivLift`, `integerAnnLift`, `integerCliqueLift`, `zImpliedConstToF2`, `zImpliedAnnToF2`, `zImpliedEquivToF2`, `zImpliedEqualityToF2`) | `apply_root_step` in `verify_unsat_certificate` & `verify_proof_tree` |
| `StateSound` (`1152–1156`) | `PosMap.All (SatisfiesF2 x) st.f2Map ∧ PosMap.All (SatisfiesIntIneq x) st.intMap ∧ PosMap.All (PosMap.All (AnnihilatorHolds x)) st.annMap ∧ (st.refuted = true → False)` | Soundness invariant across `f2`, `int`, and `ann` stores |
| `checkSubStep_sound` (`1158`) / `checkSubSteps_sound` (`1519`) / `checkStep_sound` (`1564`) / `checkSteps_sound` (`1985`) | `SatisfiesFormula F x → StateSound x st → ... → StateSound x st'` | Step-by-step soundness of `apply_root_step` |
| `unified_certificate_sound` (`2006`) | `verifyCertificate F cert = true → ¬ ∃ x : Nat → Bool, SatisfiesFormula F x` | End-to-end soundness of `verify_unsat_certificate` |
| `ProofTree` (`2025`) / `checkProofTree` (`2035`) / `verifyProofTree` (`2053`) | Recursive `.leaf steps` and `.split prefixSteps coeffs leRhs geRhs leBranch geBranch` checking `!coeffs.isEmpty && decide (geRhs ≤ leRhs + 1)` and pushing `⟨coeffs, leRhs⟩` / `⟨-coeffs, -geRhs⟩` onto `stPre` | `ProofTree` + `verify_proof_tree` (`ge_rhs <= le_rhs + 1`) |
| `proof_tree_sound` (`2099`) / `proof_tree_sound_forall` (`2109`) | `verifyProofTree F tree = true → ¬ ∃ x : Nat → Bool, SatisfiesFormula F x` | End-to-end Layer 3.0 `ProofTree` soundness |

### `Monotone1in3Layer3/Examples.lean` (`418` lines — Phase 1–4 `[VERIFIED IN LEAN 4]`; Phase 5 Layer 3.0 `[STATIC + PYTHON REPLAY VERIFIED]`)
| Theorem (Line) | Description |
|---|---|
| `parity_example_unsat` (`40`) | Concrete $\mathbb{F}_2$ parity contradiction (`[(0,1,2), (0,1,3), (2,3,0), (0,0,4)]`) verified via `verifyCertificate` (`by decide`) + `unified_certificate_sound`. |
| `k4_3_unsat` (`69`) | Concrete $K_4^3$ refutation via divisor-3 Gomory–Chvátal cuts (`3*S ≤ 4 → S ≤ 1`, `-3*S ≤ -4 → -S ≤ -2`, `0 ≤ -1`). |
| `php2_3_unsat` (`140`) | Concrete Pigeonhole Principle $\text{PHP}_2^3$ refutation via divisor-2 Gomory–Chvátal clique cuts (`2*S ≤ 3 → S ≤ 1` for both holes + 3 pigeon lower bounds $\implies$ `0 ≤ -1`). |
| `annihilator_rules_unsat` (`182`) | Synthetic `by decide` + `unified_certificate_sound` theorem exercising `.clauseAnnihilator`, `.constOneAnnihilator`, `.equivAnnihilatorZero`, `.constZeroAnnihilator`, `.substAnnihilator`, `.deg3TransitivityAnnihilator`, `.clauseMulAllZero`, and `.unitAllZeroContradiction`. |
| `neg_equiv_two_ones_unsat` (`211`) | Synthetic `by decide` + `unified_certificate_sound` theorem exercising `.negEquivClauseZero` and `.unitTwoOnesContradiction`. |
| `fle_rule_unsat` (`247`) | Synthetic `by decide` + `unified_certificate_sound` theorem exercising depth-1 `.failedLiteralElim` (with `rootConstRefs`, depth-1 subproof, `.unitOneForcesZero`, `.clauseAnnihilator`, `.constOneAnnihilator`, `.f2Contradiction`). |
| `layer3_farkas_const_ann_unsat` (`286`) | Layer 3.0 `ProofTree.leaf` `by decide` + `proof_tree_sound` theorem exercising `.zImpliedConstToF2`, `.zImpliedAnnToF2`, `.integerAnnLift`, and `.integerCliqueLift`. |
| `layer3_equiv_anti_equality_unsat` (`326`) | Layer 3.0 `ProofTree.leaf` `by decide` + `proof_tree_sound` theorem exercising `.zImpliedEquivToF2`, `.integerAntiEquivLift`, and `.zImpliedEqualityToF2`. |
| `layer3_sp_split_tree_unsat` (`373`) | Layer 3.0 depth-2, 3-leaf `ProofTree.split` Stabbing Planes refutation of $K_4^3$ (`by decide` + `proof_tree_sound`). |
| Negative Layer 3.0 rejections (`385–416`) | `bad_farkas_mult_rejected`, `bad_split_gap_rejected` (`geRhs = leRhs + 2`), `unclosed_branch_rejected`, and `nested_z_implied_in_fle_rejected` (testing `.zImpliedConstToF2` directly inside `.failedLiteralElim`) proving `verifyProofTree ... = false` via `by decide`. |

### `Monotone1in3Layer3/GeneratedCerts/VerifyBridge.lean` (`79` lines) & Layer 2.8 / 3.0 Certificates
Exported via `lean4_layer3/export_f4_certs.py` (`616` lines; Paper II Layer 2.8), `lean4_layer3/export_f7_certs.py` (`1,427` lines; Paper III Layer 3.0 `ProofTree` JSON-to-Lean exporter + disk AST replay validator), and `rust_layer2 --export-cert`:

| Theorem / Module | Exported Instance | Scale ($n, m$) | Raw $\to$ Pruned $\to$ Lean Steps | Verification Mode |
|---|---|---:|---:|---|
| `tseitin_610_unsat` (`Tseitin610Cert.lean`, `1,086` lines) | `F3_tseitin_expander_unsat_t600_s20324691` | $610, 433$ | `3,780` $\to$ `626` | Pure kernel (`by decide` + `unified_certificate_sound`) |
| `php_637_unsat` (`Pigeonhole637Cert.lean`, `2,515` lines) | `F5_pigeonhole_PHP9_10_s20332763` | $637, 556$ | `9,936` $\to$ `1,914` | Pure kernel (`by decide` + `unified_certificate_sound`) |
| `hybrid_f2_z_783_unsat` (`HybridF2Z600Cert.lean`, `1,946` lines) | `F6_hybrid_f2_z_unsat_trap_t600_s20274242` | $783, 580$ | `11,629` $\to$ `1,329` | Pure kernel (`by decide` + `unified_certificate_sound`) |
| `f4_300_s4511_unsat` (`F4300s4511Cert.lean`, `1,211` lines) | `F4_3sat_high_girth_t300_s20304511` | $306, 221$ | `14,403` raw root $\to$ `954` pruned (`457+497`) $\to$ `956` Lean (`458+498`, `1` FLE) | Pure kernel (`by decide` in `6.03s` user / `36.21s` real + `unified_certificate_sound`) |
| `F4600s9736Cert` (`F4600s9736Cert.lean`, `5,189` lines) | `F4_3sat_high_girth_t600_s20329736` | $610, 441$ | `350,857` raw combined (`191,668` root + `159,189` sub) $\to$ `4,660` pruned (`2,105+2,555`, `75.29x`) $\to$ `4,662` Lean (`2,106+2,556`, `1` FLE on `v=262`) | Compiled/typechecked in `lake build`; `#eval verifyCertificate` = `true` (`0.32s` user); 1:1 OPB/JSON/AST replay verified; pure-kernel `by decide` `>120s` standalone / `>180s` bridge timing fallback |
| `f7_120_s121001_unsat` (`F7120s121001Cert.lean`, `3,444` lines) | `F7_rand_g6_n120_m94_s121001` ($g_{\mathrm{hyp}}=6$) | $120, 94$ | `19,671` raw $\to$ `3,264` pruned (`4` leaves, `3` splits, depth `3`, `18` Farkas lifts, `max_int_bits=2`, `max_farkas_bits=6`) $\to$ `3,268` Lean (`+4` `.f2Contradiction`) | Pure kernel (`by decide` + `proof_tree_sound`; live `lake build` `34/34` jobs `[VERIFIED IN LEAN 4]`, standard axioms only) |

*(Note: `Certificate.lean` also retains machine-checked soundness proofs for `.integerEquivLift`, `.unitOneForcesZero`, and `.unitTwoZerosForceOne` used by `HybridF2Z600Cert.lean`, alongside all `11` newly closed Layer 2.8 constructors.)*

### `Monotone1in3Layer3/BlindnessLemmas.lean` (Phase 1 — `[VERIFIED IN LEAN 4]`, 1,216 lines)
| Lean 4 Theorem | Exact Statement | Paper Mapping |
|---|---|---|
| `triangle_contained_in_clause` | `NoBerge3Cycle F → ExclEdge F u v → ExclEdge F v w → ExclEdge F w u → ∃ cl ∈ F, inClause u cl ∧ inClause v cl ∧ inClause w cl` | **Lemma D1** ($g_{\mathrm{hyp}} \ge 4$ triangle-clause correspondence) |
| `excl_graph_k4_free` | `NoBerge2Cycle F → NoBerge3Cycle F → ¬ (4-clique in ExclEdge F)` | **Lemma D1** ($G_{\mathrm{excl}}$ is $K_4$-free) |
| `excl_clique_length_le_three` | `NoBerge2Cycle F → NoBerge3Cycle F → IsExclClique F K → K.length ≤ 3` | **Lemma D1** ($\omega(G_{\mathrm{excl}}) \le 3$) |
| `scaled_uniform_point_satisfies_clique_cut` | `NoBerge2Cycle F → NoBerge3Cycle F → IsExclClique F K → (K.map (fun _ => (1 : Int))).sum ≤ 3` | **Lemma D1** ($x^* = \mathbf{1}/3$ survives all clique cuts) |
| `hypertree_satisfiable_with_value` | `IsHypertree V F → v ∈ V → ∃ x, SatisfiesFormula F x ∧ x v = val` | **Lemma A** (hypertree root-extension lemma) |
| `hypertree_affine_hull` | `IsHypertree V F → (∀ x, SatisfiesFormula F x → SatisfiesF2 x eq) → (∀ x, SatisfiesFormulaF2 F x → SatisfiesF2 x eq)` | **Lemma A** (Hypertree Affine Hull Theorem) |
| `extension_lemma_1_8` | `B.Nodup → AllDistinctVars B → Expansion18 B U → ∀ x0, ∃ x, (∀ u ∈ U, x u = x0 u) ∧ SatisfiesFormula B x` | **Lemma B** ($1.8$ Extension Lemma via exact $9/5$ discharging) |

---

### `Monotone1in3Layer3/DualPhiImmunity.lean` (Phase 2 Sections 1–7 + Phase 3 Sections 8–10 + Phase 4 Milestone 1 Section 11 — `[VERIFIED IN LEAN 4]`, total `6,596` lines, imported in `Monotone1in3Layer3.lean:8`)

All definitions and theorems below use exact integer-scaled rational arithmetic (`Int` / `Nat`, zero `Float`, zero Mathlib, zero `sorry`, zero custom axioms). The complete file (`6,596` lines; Phase 2 lines `1–2679` SHA256 `d5917352ed53ba80be14ef44adf4302f2f608f7a8246d62ac5d0981506deea7e` + Phase 3 Sections 8–10 lines `2682–6462` + Phase 4 Milestone 1 Section 11 lines `6464–6594`) compiles cleanly under live `lake build` (`32 jobs`, `0 errors`, `0 warnings`, `#print axioms` verified: `[propext, Classical.choice, Quot.sound]`, with `rainbow_balanced_ensemble` using `[propext, Quot.sound]`).

| Lean 4 Item (Line) | Exact Statement / Specification | Paper Mapping |
|---|---|---|
| `phiScaled` (`396`) / `ATu` (`510`) / `Rank1CGCut` (`574`) | `phiScaled D t := min (t % D) (2 * (D - t % D))` ($= 3D\phi(t/D)$); `Rank1CGCut` with `D * a[i] = (A^T U)_i + muHi_i - muLo_i` | **Milestone A** exact rational rank-1 CG cut & Dual-$\phi$ function |
| `rank1_cg_cut_sound` (`710`) | `SatisfiesFormula F x → SatisfiesIntIneq x cut.ineq` | Soundness of `Rank1CGCut` |
| `dual_phi_sum_bound` (`762`) | `∑_{i<n} phiScaled cut.D (ATu F cut.U i) ≤ 3 * cut.preRHS - cut.D * cut.a.sum` | **Milestone A** Dual-$\phi$ gap bound |
| `dual_phi_necessary_condition` (`800`) | `cut.separatesOneThird → cut.a.sum % 3 ≠ 0 ∧ ∑_{i<n} phiScaled cut.D (ATu F cut.U i) < 2 * cut.D` | **Milestone C**: Dual-$\phi$ Necessary Condition Theorem |
| `rank1_cg_normalize` (`897`) | `∃ cut', (-cut'.D < 2 * u' ≤ cut'.D) ∧ (ATu % D preserved) ∧ (phiScaled preserved) ∧ (a.sum % 3 preserved) ∧ (separatesOneThird ↔)` | **Milestone C**: Multiplier Normalization to $(-1/2, 1/2]^m$ |
| `CPDerivable` (`989`) / `cpDerivable_sound` (`1016`) / `rank1_cg_cut_cp_derivable` (`1471`) | Inductive CP closure over `CuttingPlanes.lean` primitives + exact bridge from `Rank1CGCut` | Arbitrary-rank Cutting Planes formalization |
| `hypertree_balanced_ensemble` (`1676`) | `IsHypertree V F → ∃ xs ≠ [], (∀ x ∈ xs, SatisfiesFormula F x) ∧ (∀ v, 3 * ∑ bitInt (x v) = xs.length)` | **Milestone C**: Exact $1/3$-marginal hypertree ensemble |
| `hypertree_rank_inf_immunity` (`1853`) | `IsHypertree V F → CPDerivable F n ineq → evalOneThirdScaled ineq.coeffs ≤ 3 * ineq.rhs` | **Milestone C**: Hypertree Rank-$\infty$ (all-rank) CP immunity |
| `hypertree_no_one_third_separation` (`1878`) / `hypertree_no_zero_le_neg_one` (`1895`) / `hypertree_rank1_cg_no_separation` (`1910`) | `¬ (3 * ineq.rhs < evalOneThirdScaled ineq.coeffs)`, `¬ CPDerivable F n ⟨[], -1⟩`, `¬ cut.separatesOneThird` | Corollaries: no CP separation or `0 ≤ -1` refutation on hypertrees |
| `vertex_Mv_phiScaled_bound` (`2231`) | `2 * absInt (getInt U c) ≤ ATu F (U.map absInt) i + phiScaled D (ATu F U i)` (under `AllDistinctVars F`, `2 * |U_c| ≤ D`) | **Milestone A** per-vertex $M_v$ inequality |
| `HallFlowCertificate` (`2306`) / `hall_flow_l1_phi_bound` (`2323`) | `(2 * β_num - 3 * β_den) * ||U||_1 ≤ β_den * ∑_i phiScaled D (ATu F U i)` | **Milestone A** Hall-flow $L_1$-mass Dual-$\phi$ expansion bound |
| `hall_flow_dual_phi_expansion` (`2618`) | `cut.a.sum % 3 ≠ 0 → HallFlowCertificate F n cut.U → (2 * β_num - 3 * β_den) * cut.D ≤ 2 * (β_num - β_den) * (3 * cut.preRHS - cut.D * cut.a.sum)` | **Milestone A** unconditional $G(u,a) \ge \frac{2\beta-3}{3(2\beta-2)}$ bound (arbitrary unnormalized `cut`) |
| `hall_flow_18_expansion_bound` (`2670`) | `hf.betaNum = 9 → hf.betaDen = 5 → 3 * cut.D ≤ 8 * (3 * cut.preRHS - cut.D * cut.a.sum)` | **Milestone A** $\beta = 9/5 = 1.8 \implies G(u,a) \ge 1/8$ corollary |

#### Phase 3 Sections 8–10 (`lines 2682–6462` — `[VERIFIED IN LEAN 4]`, `32/32` jobs, `0` errors, `0` warnings)

| Lean 4 Item (Line) | Exact Statement / Specification | Paper Mapping |
|---|---|---|
| `supportVars` (`2985`) / `SubsetExpansion` (`3006`) | Active variable support of `S'` and exact `(betaNum / betaDen)` all-subsets vertex expansion `betaDen * (supportVars F n S').length ≥ betaNum * S'.length` | **Local Lemma D2(a)** subset-expansion predicate |
| `hallFlow_implies_subset_expansion` (`3011`) / `expansion18_implies_subset_expansion` (`3068`) | `HallFlowCertificate F n cut.U → SubsetExpansion ...` and `Expansion18 F [] → SubsetExpansion F n U 9 5` | Bridges from `HallFlowCertificate` & `Expansion18` to `SubsetExpansion` |
| `IsSimpleGraph` (`3237`) / `IsSubcubic` (`3245`) / `NoK4Subgraph` (`3249`) / `NoK4Component` (`5080`) | Finite simple graph predicates, max degree $\le 3$, and $K_4$-freeness on `reach` components | Constructive Brooks' theorem setup |
| `subcubic_no_k4_three_colorable` (`5139`) / `subcubic_no_k4_subgraph_three_colorable` (`5145`) | Every finite simple subcubic graph with `NoK4Component` / `NoK4Subgraph` admits a `ProperThreeColoring` (`Fin 3`) | Constructive subcubic $K_4$-free 3-colorability |
| `IsRainbowThreeColoring` (`5152`) / `rainbow_three_coloring_18` (`6163`) | Under `AllDistinctVars`, `Nodup`, `NoBerge2Cycle` ($g \ge 3$), and `SubsetExpansion S n U 9 5`, every nonempty support admits a rainbow 3-coloring `chi : Nat → Fin 3` | **Local Lemma D2(a)** Rainbow 3-Coloring theorem |
| `subset_expansion_18_exact_threshold` (`6397`) | `SubsetExpansion F n cut.U 9 5 → ... → (cut.a.sum % 3 = 1 → 2 * cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧ (cut.a.sum % 3 = 2 → cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧ ¬ cut.separatesOneThird` | **Local Lemma D2(a)** exact case-split threshold ($\tau(1)=2/3, \tau(2)=1/3$, `g >= 3, beta = 9/5`) |
| `hall_flow_18_exact_threshold` (`6410`) / `hall_flow_18_no_separation` (`6425`) | `hall_flow_18_exact_threshold` (`6410`) proves the two threshold bounds `(cut.a.sum % 3 = 1 → 2 * cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧ (cut.a.sum % 3 = 2 → cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum)`; `hall_flow_18_no_separation` (`6425`) proves `¬ cut.separatesOneThird` | Upgrades Phase 2 `hall_flow_18_expansion_bound` (`G ≥ 1/8`) to exact $\tau(1)=2/3, \tau(2)=1/3$ |
| `hall_flow_18_exact_threshold_g4` (`6437`) | `NoBerge2Cycle` + `NoBerge3Cycle` ($g \ge 4$) specialization proving `(cut.a.sum % 3 = 1 → 2 * cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧ (cut.a.sum % 3 = 2 → cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧ ¬ cut.separatesOneThird` | Direct `g >= 4, beta = 9/5` specialization |
| `expansion18_exact_threshold` (`6453`) | `Expansion18 F [] → (cut.a.sum % 3 = 1 → 2 * cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧ (cut.a.sum % 3 = 2 → cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧ ¬ cut.separatesOneThird` | Direct `Expansion18` exact threshold theorem |

#### Phase 4 Milestone 1 — Section 11: Local Rank-$\infty$ CP Immunity via Rainbow 3-Coloring (`lines 6464–6594`, total `6,596` lines — `[VERIFIED IN LEAN 4]`)

| Lean 4 Item (Line) | Exact Statement / Specification | Paper Mapping |
|---|---|---|
| `balanced_ensemble_rank_inf_immunity` (`6469`) | `xs ≠ [] → (∀ x ∈ xs, SatisfiesFormula F x) → (∀ v, 3 * ∑ bitInt (x v) = xs.length) → CPDerivable F n ineq → evalOneThirdScaled ineq.coeffs ≤ 3 * ineq.rhs` | Generic $1/3$-balanced ensemble Rank-$\infty$ CP immunity |
| `rainbow_balanced_ensemble` (`6498`) | `IsRainbowThreeColoring S chi → ∃ xs, xs ≠ [] ∧ xs.length = 3 ∧ (∀ x ∈ xs, SatisfiesFormula S x) ∧ (∀ v, 3 * ∑ bitInt (x v) = xs.length)` | Rainbow 3-coloring $\implies$ balanced 3-solution ensemble `[χ₀, χ₁, χ₂]` |
| `rainbow_rank_inf_immunity` (`6525`) | `IsRainbowThreeColoring S chi → CPDerivable S n ineq → evalOneThirdScaled ineq.coeffs ≤ 3 * ineq.rhs` | Rank-$\infty$ CP immunity for rainbow 3-colorable formulas |
| `expansion18_rank_inf_immunity` (`6536`) | `S.Nodup → AllDistinctVars S → NoBerge2Cycle S → (∀ S' ⊆ S, 9 * |S'| ≤ 5 * |formulaVars S'|) → CPDerivable S n ineq → evalOneThirdScaled ineq.coeffs ≤ 3 * ineq.rhs` | **Local Rank-$\infty$ CP Immunity** ($\beta = 9/5, g_{\mathrm{hyp}} \ge 3$) |
| `expansion18_no_one_third_separation` (`6549`) | `... → CPDerivable S n ineq → ¬ (3 * ineq.rhs < evalOneThirdScaled ineq.coeffs)` | Arbitrary-rank CP cannot separate $x^* = \mathbf{1}/3$ |
| `expansion18_no_integer_contradiction` (`6560`) | `... → rhs < 0 → ¬ CPDerivable S n ⟨[], rhs⟩` | Arbitrary-rank CP cannot derive `0 ≤ rhs` for `rhs < 0` |
| `expansion18_no_zero_le_neg_one` (`6572`) | `... → ¬ CPDerivable S n ⟨[], -1⟩` | Arbitrary-rank CP cannot refute $S$ (`0 ≤ -1`) |
| `expansion18_pred_rank_inf_immunity` (`6582`) | `S.Nodup → AllDistinctVars S → NoBerge2Cycle S → Expansion18 S [] → CPDerivable S n ineq → evalOneThirdScaled ineq.coeffs ≤ 3 * ineq.rhs` | Direct `BlindnessLemmas.Expansion18` bridge |

> **Axiom & Non-Vacuity Verification (`[VERIFIED IN LEAN 4]`):** `#print axioms` confirms all 8 Section 11 theorems depend solely on `[propext, Classical.choice, Quot.sound]` (`rainbow_balanced_ensemble` depends only on `[propext, Quot.sound]`). Furthermore, adversarial challenge instantiated these theorems with zero `sorry` on a concrete cyclic $g_{\mathrm{hyp}} = 3$, $(9/5)$-expanding non-hypertree witness `S_cycle3 := [(0, 1, 2), (2, 3, 4), (4, 5, 0)]` (satisfying `S_cycle3.Nodup`, `AllDistinctVars S_cycle3`, `NoBerge2Cycle S_cycle3`, and `Expansion18 S_cycle3 []`), confirming non-vacuity and strict generalization beyond hypertrees.

---

### `Monotone1in3Layer3/Lambda2Obstruction.lean` (Phase 3 Stretch — `[VERIFIED IN LEAN 4]`, `522` lines, imported in `Monotone1in3Layer3.lean:9`, `32/32` jobs, `0` errors, `0` warnings)

| Lean 4 Item (Line) | Exact Statement / Specification | Paper Mapping |
|---|---|---|
| `InKerL` (`25`) / `inKerL_iff` (`32`) / `inKerL_xor_of_satisfiesFormulaF2` (`53`) | Homogeneous $\mathbb{F}_2$ kernel `z ∈ ker(L(F))` (`z_a ⊕ z_b ⊕ z_c = false` on every clause) | **Lemma B.2** homogeneous parity kernel $W = \ker(L(F))$ |
| `omegaClause` (`71`) / `omega_clause_identity` (`101`) | `ω_C(z, z') = (z_a ∧ z'_b) ⊕ (z_b ∧ z'_a)` equals `(z_a ∧ z'_a) ⊕ (z_b ∧ z'_b) ⊕ (z_c ∧ z'_c)` on `ker(L({cl}))` | Single-clause alternating 2-form identity |
| `sumOmega` (`111`) / `sumOmega_self_false` (`120`) / `sumOmega_symm` (`128`) / `sumOmega_xor_left` (`134`) / `sumOmega_xor_right` (`143`) | $\mathbb{F}_2$ sum `∑_{C ∈ S} ω_C(z, z')` is alternating, symmetric, and bilinear | Alternating bilinear form $B_S(z, z')$ |
| `oddDegBool` (`219`) / `oddBoundary` (`225`) / `mem_oddBoundary` (`243`) | Mod-2 occurrence parity and duplicate-free `∂_odd(S)` | Odd boundary $\partial_{\mathrm{odd}}(S)$ |
| `odd_boundary_bilinear_identity` (`321`) / `odd_boundary_bilinear_identity_mod2` (`356`) | For `z, z' ∈ ker(L(S))`, `sumOmega S z z' = ⨁_{v ∈ ∂_odd(S)} (z_v ∧ z'_v)` (and `Nat % 2` form) | **Lemma B.2** core Odd-Boundary Bilinear Identity |
| `odd_boundary_bilinear_identity_subformula` (`365`) / `odd_boundary_empty_sumOmega_false` (`381`) / `odd_boundary_even_weight` (`391`) | Subformula restriction, Eulerian vanishing (`∂_odd(S) = [] → sumOmega = false`), and even Hamming weight on `∂_odd(S)` | Eulerian & even-weight corollaries |
| `IsSubspaceTotallyIsotropicOn` (`403`) / `sumOmega_vanishes_iff_totally_isotropic` (`410`) | `sumOmega S` vanishes identically on subspace `W ⊆ ker(L(S))` $\iff$ `W` is totally isotropic on `oddBoundary S` | **Lemma B.2** Odd-Boundary Non-Isotropy IFF criterion |
| `clauseOccParity_eq_inClauseB` (`426`) / `oddDegBool_eq_clauseDeg_odd` (`461`) / `mem_oddBoundary_of_allDistinctVars` (`487`) | Under `AllDistinctVars S`, `v ∈ oddBoundary S ↔ clauseDeg S v % 2 = 1` | Compatibility with `BlindnessLemmas.clauseDeg` |

---

## 2. Phase 3 Rust Layer 2.8 Scoreboard & `Certificate.lean` Bridge Audit

### 2.1 Rust Layer 2.8 Official Verification (`[VERIFIED IN RUST]`)
- **Build & Unit Tests:** `cargo check --all-targets` (`0` errors, `0` warnings); `cargo test` **`11/11` passed**.
- **140-Instance Parity Suite (`n ∈ {15, 30, 60}`):** `101/101` `VERIFIED_SAT`, `39/39` `VERIFIED_UNSAT`, `0` `UNRESOLVED`, `0` `FALSE_SAT`, `0` `FALSE_UNSAT`, `0` `OVERFLOW` (`0.1438s`).
- **72-Instance High-Scale Suite (`n ∈ {150, 300, 600}`):** **`72/72` (`100.0%`)** (`49 VERIFIED_SAT`, `23 VERIFIED_UNSAT`, `0 UNRESOLVED`, `0 FALSE_SAT`, `0 FALSE_UNSAT`, `0 OVERFLOW`, `7.898s`; up from `47/72` L2 $\to$ `61/72` L2.5 $\to$ `67/72` L2.75).
- **`--frontier-l28` (`5/5 VERIFIED_UNSAT`, `verifier::verify_unsat_certificate == Ok(())`):**
  - `F4_3sat_high_girth_t300_s20304511`: `33,555` steps (`0.0131s`)
  - `F4_3sat_high_girth_t300_s20305520`: `24,368` steps (`0.0138s`)
  - `F1_random_crit_n600_s20310565`: `34,436` steps (`0.4159s`)
  - `F4_3sat_high_girth_t600_s20328727`: `192,177` steps (`0.5589s`)
  - `F4_3sat_high_girth_t600_s20329736`: `191,758` steps (`0.5630s`)
- **`generate_f6_suite(20261125)`:** `18/18` (`9 VerifiedSat`, `9 VerifiedUnsat`, `0 Unresolved`, `0` errors).

### 2.2 Closed Rust Layer 2.8 $\to$ Lean 4 `Certificate.lean` Bridge (Phase 4 Milestone 2 — `[VERIFIED IN LEAN 4]`)
All three previously logged bridge gaps are closed in pure Lean `4.36.0`:
1. **Canonicalized Annihilator Store (`annMap`, `Certificate.lean:424–482, 576, 585–586`):** `VerifierState` tracks `annMap : PosMap (PosMap (Nat × Nat))` keyed by `canonPair u v = if u ≤ v then (u, v) else (v, u)`, with `hasAnn_sound` and `All_setAnn` preserving `PosMap.All (PosMap.All (AnnihilatorHolds x)) st.annMap` inside `StateSound` (`872–876`).
2. **Complete `25`-Rule `UnifiedProofStep` & Depth-1 `FailedLiteralElim` (`Certificate.lean:533–854`):** Mirrors all `24` `ProofStep` rules in `rust_layer2/src/verifier.rs` plus `.f2Contradiction`, including all `11` newly added Layer 2.8 rules (`clauseAnnihilator`, `equivAnnihilatorZero`, `constOneAnnihilator`, `constZeroAnnihilator`, `substAnnihilator`, `clauseMulAllZero`, `deg3TransitivityAnnihilator`, `negEquivClauseZero`, `unitAllZeroContradiction`, `unitTwoOnesContradiction`, `failedLiteralElim`). Non-recursive `checkSubStep` (`641–759`) enforces depth-1 Module-1 subproofs (`failedLiteralElim` initializes a fresh `{}` state with `⟨[v], !forcedVal⟩` and verified `rootConstRefs`, rejecting nested `failedLiteralElim`, `constZeroAnnihilator`, `localClusterF2`, and all `6` `integer*` rules). All `11` new constructors are kernel-verified (`by decide` + `unified_certificate_sound`) in `Examples.lean` (`annihilator_rules_unsat`, `neg_equiv_two_ones_unsat`, `fle_rule_unsat`).
3. **`PosMap.set` Fuel `20` & Backward-Cone Pruned `F4` Certificates (`export_f4_certs.py`, `616` lines):** `PosMap.set` (`setAux 20`) supports keys `< 2^19 = 524,288` (with a benign soundness-preserving no-op ceiling at `k ≥ 2^19`). `F4300s4511Cert.lean` (`1,211` lines; `n=306, m=221`; `14,403` raw root steps $\to$ `954` pruned $\to$ `956` Lean steps) is kernel-verified in `VerifyBridge.lean` (`f4_300_s4511_unsat`, `6.03s` user / `36.21s` real). `F4600s9736Cert.lean` (`5,189` lines; `n=610, m=441`; `350,857` raw combined steps $\to$ `4,660` pruned [`75.29x` compression] $\to$ `4,662` Lean steps, `1` FLE on `v=262`) is compiled/typechecked in `lake build`, evaluates to `true` under Lean `#eval verifyCertificate` (`0.32s` user), and passes 1:1 OPB/JSON/AST replay; pure-kernel `by decide` reduction exceeds `120s` standalone (`> 180s` in bridge) and is covered under the Milestone 2 Kernel-Timing Fallback.

---

## 3. Lean 4 Line-Count Ledger (`wc -l`)

| File | Category | Lines | Status |
|---|---|---:|---|
| `lean4_layer3/Monotone1in3Layer3.lean` | Root import manifest | 9 | `[VERIFIED IN LEAN 4]` |
| `lean4_layer3/Monotone1in3Layer3/Semantics.lean` | Clause & $\mathbb{F}_2$/$\mathbb{Z}$ semantics | 136 | `[VERIFIED IN LEAN 4]` |
| `lean4_layer3/Monotone1in3Layer3/F2AndGadgets.lean` | $\mathbb{F}_2$ XOR & local cluster soundness | 113 | `[VERIFIED IN LEAN 4]` |
| `lean4_layer3/Monotone1in3Layer3/CuttingPlanes.lean` | Gomory–Chvátal & integer linear soundness | 222 | `[VERIFIED IN LEAN 4]` |
| `lean4_layer3/Monotone1in3Layer3/Certificate.lean` | Unified 32-rule verifier, `ProofTree`, `proof_tree_sound` | 2,113 | `[VERIFIED IN LEAN 4]` (`34/34` `lake build` jobs) |
| `lean4_layer3/Monotone1in3Layer3/Examples.lean` | 6 Paper II + 3 positive Layer 3.0 + 4 negative `by decide` tests | 418 | `[VERIFIED IN LEAN 4]` (`34/34` `lake build` jobs) |
| `lean4_layer3/Monotone1in3Layer3/BlindnessLemmas.lean` | Phase 1: Lemma D1, Lemma A, 1.8 Extension Lemma | 1,216 | `[VERIFIED IN LEAN 4]` (frozen) |
| `lean4_layer3/Monotone1in3Layer3/DualPhiImmunity.lean` | Phase 2–4: Dual-$\phi$, Brooks, Rainbow 3-Coloring, Rank-$\infty$ Immunity | 6,596 | `[VERIFIED IN LEAN 4]` (frozen) |
| `lean4_layer3/Monotone1in3Layer3/Lambda2Obstruction.lean` | Phase 3: $\mathbb{F}_2$ Odd-Boundary Bilinear Identity | 522 | `[VERIFIED IN LEAN 4]` (frozen) |
| **Core Lean 4 Modules Subtotal** | **`Monotone1in3Layer3.lean` + 8 core modules** | **11,345** | **`[VERIFIED IN LEAN 4]` (`0` errors, `0` warnings)** |
| `GeneratedCerts/Tseitin610Cert.lean` | Exported `F3-600` (`n=610, m=433`, `626` steps) | 1,086 | Kernel `by decide` |
| `GeneratedCerts/Pigeonhole637Cert.lean` | Exported `PHP9_10` (`n=637, m=556`, `1,914` steps) | 2,515 | Kernel `by decide` |
| `GeneratedCerts/HybridF2Z600Cert.lean` | Exported `F6-600` (`n=783, m=580`, `1,329` steps) | 1,946 | Kernel `by decide` |
| `GeneratedCerts/F4300s4511Cert.lean` | Exported `F4-300 s4511` (`n=306, m=221`, `956` Lean steps) | 1,211 | Kernel `by decide` (`6.03s` user) |
| `GeneratedCerts/F4600s9736Cert.lean` | Exported `F4-600 s9736` (`n=610, m=441`, `4,662` Lean steps) | 5,189 | Compiled + `#eval` `true` (`0.32s` user) + 1:1 replay |
| `GeneratedCerts/F7120s121001Cert.lean` | Exported `F7 n=120 s121001` (`n=120, m=94`, `3,268` Lean steps, depth `3`) | 3,444 | `[VERIFIED IN LEAN 4]` (pure kernel `by decide`) |
| `GeneratedCerts/VerifyBridge.lean` | Kernel bridge theorems (`tseitin`, `php`, `hybrid`, `f4_300`, `f7_120_s121001`) | 79 | `[VERIFIED IN LEAN 4]` (`34/34` `lake build` jobs) |
| **Generated Certs & Bridge Subtotal** | **7 files in `GeneratedCerts/`** | **15,470** | **0 forbidden constructs** |
| **Total Lean 4 Codebase** | **16 `.lean` files** | **26,815** | **Zero `sorry`, zero Mathlib, zero custom axioms** |
| `lean4_layer3/export_f4_certs.py` | Python F4 certificate exporter & AST replay validator | 616 | `[VERIFIED IN PYTHON]` |
| `lean4_layer3/export_f7_certs.py` | Python F7 `ProofTree` exporter & 20/20 AST replay validator | 1,427 | `[VERIFIED IN PYTHON]` |
| **Grand Total (`lean4_layer3/` Measured Sources)** | **16 `.lean` + 2 `.py`** | **28,858** | — |

---

## 4. `#print axioms` & Forbidden-Construct Audit (`Lean 4.36.0`)

Static forbidden-construct scans across all 16 `.lean` files (`Monotone1in3Layer3.lean`, `Monotone1in3Layer3/*.lean`, `GeneratedCerts/*.lean`, `lakefile.toml`) confirmed **zero code occurrences** of `sorry`, `admit`, `axiom`, `Float`, `native_decide`, `unsafe`, `implemented_by`, `csimp`, `Mathlib`, or `partial` (only comment/docstring prose mentioning zero `sorry`/Mathlib/axioms). Live `lake build` (`34/34` jobs, `0` errors, `0` warnings) and `lake env lean --stdin` `#print axioms` checks across Phases 1–5 confirmed standard Lean axioms only:

| Audited Lean 4 Theorem | Module | Axioms Reported (`#print axioms`) |
|---|---|---|
| `Monotone1in3.extension_lemma_1_8` | `BlindnessLemmas.lean` | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.hypertree_rank_inf_immunity` | `DualPhiImmunity.lean` (§5) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.hall_flow_18_exact_threshold` | `DualPhiImmunity.lean` (§10) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.expansion18_exact_threshold` | `DualPhiImmunity.lean` (§10) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.odd_boundary_bilinear_identity` | `Lambda2Obstruction.lean` | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.sumOmega_vanishes_iff_totally_isotropic` | `Lambda2Obstruction.lean` | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.balanced_ensemble_rank_inf_immunity` | `DualPhiImmunity.lean` (§11, M1) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.rainbow_balanced_ensemble` | `DualPhiImmunity.lean` (§11, M1) | `[propext, Quot.sound]` |
| `Monotone1in3.rainbow_rank_inf_immunity` | `DualPhiImmunity.lean` (§11, M1) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.expansion18_rank_inf_immunity` | `DualPhiImmunity.lean` (§11, M1) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.expansion18_no_one_third_separation` | `DualPhiImmunity.lean` (§11, M1) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.expansion18_no_integer_contradiction` | `DualPhiImmunity.lean` (§11, M1) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.expansion18_no_zero_le_neg_one` | `DualPhiImmunity.lean` (§11, M1) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.expansion18_pred_rank_inf_immunity` | `DualPhiImmunity.lean` (§11, M1) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.unified_certificate_sound` | `Certificate.lean` (M2) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.Examples.parity_example_unsat` | `Examples.lean` | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.Examples.k4_3_unsat` | `Examples.lean` | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.Examples.php2_3_unsat` | `Examples.lean` | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.Examples.annihilator_rules_unsat` | `Examples.lean` (M2) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.Examples.neg_equiv_two_ones_unsat` | `Examples.lean` (M2) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.Examples.fle_rule_unsat` | `Examples.lean` (M2) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.Bridge.tseitin_610_unsat` | `VerifyBridge.lean` | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.Bridge.php_637_unsat` | `VerifyBridge.lean` | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.Bridge.hybrid_f2_z_783_unsat` | `VerifyBridge.lean` | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.Bridge.f4_300_s4511_unsat` | `VerifyBridge.lean` (M2) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.proof_tree_sound` | `Certificate.lean` (P5) | `[propext, Classical.choice, Quot.sound]` |
| `Monotone1in3.Bridge.f7_120_s121001_unsat` | `VerifyBridge.lean` (P5) | `[propext, Classical.choice, Quot.sound]` |
