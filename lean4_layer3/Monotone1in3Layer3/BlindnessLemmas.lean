import Monotone1in3Layer3.Semantics
import Monotone1in3Layer3.F2AndGadgets

/-!
# Algebraic-Integer Blindness Lemmas (Milestone 3)

Pure Lean 4 (zero Mathlib, zero `sorry`, zero custom axioms) formalization of three
combinatorial pillars for the Unidirectional Algebraic-Integer Blindness Conjecture
on Monotone 1-in-3 SAT:

1. **Lemma D1 (Exclusion Graph $K_4$-Freeness & Triangle-Clause Correspondence):**
   When $g_{\mathrm{hyp}} \ge 4$ (`NoBerge2Cycle` and `NoBerge3Cycle`), every triangle
   in the pairwise exclusion graph `ExclEdge F` is contained in a single clause,
   `ExclEdge F` is $K_4$-free, every clique has size $\le 3$, and the scaled uniform
   fractional point ($3 x^*_v = 1$) satisfies all clique cuts.
2. **Lemma A (Hypertree Affine Hull Theorem — Combinatorial Core):**
   Every inductively built 3-uniform hypertree `IsHypertree V F` is satisfiable with any
   prescribed bit at any vertex, and every `F2Constraint` valid on all 1-in-3 satisfying
   assignments of `F` is already valid on all raw $\mathbb{F}_2$ parity solutions of `F`.
3. **The 1.8 Extension Lemma (Combinatorial Core):**
   If every nonempty subset $B' \subseteq B$ of distinct-variable 1-in-3 clauses satisfies
   $5 \cdot |V(B') \setminus U| > 9 \cdot |B'|$ (i.e., $|V(B') \setminus U| > 1.8 |B'|$),
   then every Boolean assignment on $U$ extends to a 1-in-3 satisfying assignment of $B$.
-/

namespace Monotone1in3

/-! ## Section 1: Lemma D1 — Exclusion Graph & $K_4$-Freeness -/

/-- Variable membership in a 1-in-3 clause triple `(a, b, c)`. -/
def inClause (v : Nat) (cl : Nat × Nat × Nat) : Prop :=
  v = cl.1 ∨ v = cl.2.1 ∨ v = cl.2.2

/-- Decidable Boolean check for variable membership in a 1-in-3 clause triple. -/
def inClauseB (v : Nat) (cl : Nat × Nat × Nat) : Bool :=
  (v == cl.1) || (v == cl.2.1) || (v == cl.2.2)

theorem inClauseB_eq_true (v : Nat) (cl : Nat × Nat × Nat) :
    inClauseB v cl = true ↔ inClause v cl := by
  simp [inClauseB, inClause, Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem inClauseB_eq_false (v : Nat) (cl : Nat × Nat × Nat) :
    inClauseB v cl = false ↔ ¬ inClause v cl := by
  rw [← inClauseB_eq_true]
  cases inClauseB v cl <;> simp

/-- All three variables in a clause are pairwise distinct. -/
def DistinctVarsClause (cl : Nat × Nat × Nat) : Prop :=
  cl.1 ≠ cl.2.1 ∧ cl.1 ≠ cl.2.2 ∧ cl.2.1 ≠ cl.2.2

/-- Every clause in `F` has three pairwise distinct variables. -/
def AllDistinctVars (F : Formula1in3) : Prop :=
  ∀ cl ∈ F, DistinctVarsClause cl

/-- Pairwise exclusion graph edge: distinct vertices `u, v` co-occurring in some clause of `F`. -/
def ExclEdge (F : Formula1in3) (u v : Nat) : Prop :=
  u ≠ v ∧ ∃ cl ∈ F, inClause u cl ∧ inClause v cl

theorem excl_edge_symm (F : Formula1in3) {u v : Nat} (h : ExclEdge F u v) :
    ExclEdge F v u := by
  rcases h with ⟨hne, cl, hcl, hu, hv⟩
  exact ⟨hne.symm, cl, hcl, hv, hu⟩

/-- No Berge 2-cycle: no two distinct clauses share two or more distinct variables. -/
def NoBerge2Cycle (F : Formula1in3) : Prop :=
  ∀ c1 ∈ F, ∀ c2 ∈ F, ∀ u v : Nat,
    u ≠ v → inClause u c1 → inClause v c1 → inClause u c2 → inClause v c2 → c1 = c2

/-- No Berge 3-cycle: no three pairwise distinct clauses form a 3-cycle through three distinct vertices. -/
def NoBerge3Cycle (F : Formula1in3) : Prop :=
  ∀ c1 ∈ F, ∀ c2 ∈ F, ∀ c3 ∈ F, ∀ u v w : Nat,
    u ≠ v → v ≠ w → w ≠ u →
    c1 ≠ c2 → c2 ≠ c3 → c3 ≠ c1 →
    inClause u c1 → inClause v c1 →
    inClause v c2 → inClause w c2 →
    inClause w c3 → inClause u c3 → False

/-- **Lemma D1 (Triangle-Clause Correspondence):**
    Under `NoBerge3Cycle`, every triangle `(u, v, w)` in `ExclEdge F` is contained in a single clause. -/
theorem triangle_contained_in_clause (F : Formula1in3) (hNo3 : NoBerge3Cycle F)
    {u v w : Nat}
    (huv : ExclEdge F u v) (hvw : ExclEdge F v w) (hwu : ExclEdge F w u) :
    ∃ cl ∈ F, inClause u cl ∧ inClause v cl ∧ inClause w cl := by
  rcases huv with ⟨huv_ne, c1, hc1, hu1, hv1⟩
  rcases hvw with ⟨hvw_ne, c2, hc2, hv2, hw2⟩
  rcases hwu with ⟨hwu_ne, c3, hc3, hw3, hu3⟩
  by_cases h12 : c1 = c2
  · subst h12
    exact ⟨c1, hc1, hu1, hv1, hw2⟩
  · by_cases h23 : c2 = c3
    · subst h23
      exact ⟨c2, hc2, hu3, hv2, hw2⟩
    · by_cases h31 : c3 = c1
      · subst h31
        exact ⟨c3, hc3, hu3, hv1, hw3⟩
      · exact False.elim (hNo3 c1 hc1 c2 hc2 c3 hc3 u v w
          huv_ne hvw_ne hwu_ne h12 h23 h31 hu1 hv1 hv2 hw2 hw3 hu3)

/-- Pigeonhole on a 3-variable clause: four pairwise distinct vertices cannot all lie in one clause. -/
theorem not_four_distinct_in_clause (cl : Nat × Nat × Nat) {u v w z : Nat}
    (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (hu : inClause u cl) (hv : inClause v cl) (hw : inClause w cl) (hz : inClause z cl) :
    False := by
  rcases hu with rfl | rfl | rfl <;>
  rcases hv with rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl <;>
  rcases hz with rfl | rfl | rfl <;>
  first | exact huv rfl | exact huw rfl | exact huz rfl | exact hvw rfl | exact hvz rfl | exact hwz rfl

/-- **Lemma D1 ($K_4$-Free Exclusion Graph):**
    Under `NoBerge2Cycle` and `NoBerge3Cycle`, `ExclEdge F` contains no $K_4$. -/
theorem excl_graph_k4_free (F : Formula1in3)
    (hNo2 : NoBerge2Cycle F) (hNo3 : NoBerge3Cycle F)
    {u v w z : Nat}
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (huz_ne : u ≠ z)
    (hvw_ne : v ≠ w) (hvz_ne : v ≠ z) (hwz_ne : w ≠ z)
    (huv : ExclEdge F u v) (huw : ExclEdge F u w) (huz : ExclEdge F u z)
    (hvw : ExclEdge F v w) (hvz : ExclEdge F v z) (_hwz : ExclEdge F w z) :
    False := by
  have ⟨c1, hc1, hu1, hv1, hw1⟩ :=
    triangle_contained_in_clause F hNo3 huv hvw (excl_edge_symm F huw)
  have ⟨c2, hc2, hu2, hv2, hz2⟩ :=
    triangle_contained_in_clause F hNo3 huv hvz (excl_edge_symm F huz)
  have heq : c1 = c2 := hNo2 c1 hc1 c2 hc2 u v huv_ne hu1 hv1 hu2 hv2
  subst heq
  exact not_four_distinct_in_clause c1 huv_ne huw_ne huz_ne hvw_ne hvz_ne hwz_ne hu1 hv1 hw1 hz2

/-- A clique in the exclusion graph `ExclEdge F` represented as a duplicate-free vertex list. -/
def IsExclClique (F : Formula1in3) (K : List Nat) : Prop :=
  K.Nodup ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ExclEdge F u v

/-- **Lemma D1 (Clique Number Bound $\omega(G_{\mathrm{excl}}) \le 3$):**
    Every clique in `ExclEdge F` has size at most 3 under `NoBerge2Cycle` and `NoBerge3Cycle`. -/
theorem excl_clique_length_le_three (F : Formula1in3)
    (hNo2 : NoBerge2Cycle F) (hNo3 : NoBerge3Cycle F)
    (K : List Nat) (hK : IsExclClique F K) :
    K.length ≤ 3 := by
  rcases hK with ⟨hNodup, hAdj⟩
  match K with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | [_, _, _] => simp
  | u :: v :: w :: z :: rest =>
    exfalso
    have hnd1 : u ∉ v :: w :: z :: rest ∧ (v :: w :: z :: rest).Nodup :=
      List.nodup_cons.mp hNodup
    have hnd2 : v ∉ w :: z :: rest ∧ (w :: z :: rest).Nodup :=
      List.nodup_cons.mp hnd1.2
    have hnd3 : w ∉ z :: rest ∧ (z :: rest).Nodup :=
      List.nodup_cons.mp hnd2.2
    have huv_ne : u ≠ v := fun h => hnd1.1 (by simp [h])
    have huw_ne : u ≠ w := fun h => hnd1.1 (by simp [h])
    have huz_ne : u ≠ z := fun h => hnd1.1 (by simp [h])
    have hvw_ne : v ≠ w := fun h => hnd2.1 (by simp [h])
    have hvz_ne : v ≠ z := fun h => hnd2.1 (by simp [h])
    have hwz_ne : w ≠ z := fun h => hnd3.1 (by simp [h])
    have hu_in : u ∈ u :: v :: w :: z :: rest := by simp
    have hv_in : v ∈ u :: v :: w :: z :: rest := by simp
    have hw_in : w ∈ u :: v :: w :: z :: rest := by simp
    have hz_in : z ∈ u :: v :: w :: z :: rest := by simp
    exact excl_graph_k4_free F hNo2 hNo3
      huv_ne huw_ne huz_ne hvw_ne hvz_ne hwz_ne
      (hAdj u hu_in v hv_in huv_ne)
      (hAdj u hu_in w hw_in huw_ne)
      (hAdj u hu_in z hz_in huz_ne)
      (hAdj v hv_in w hw_in hvw_ne)
      (hAdj v hv_in z hz_in hvz_ne)
      (hAdj w hw_in z hz_in hwz_ne)

private theorem sum_map_const_one_int (K : List Nat) :
    (K.map (fun _ => (1 : Int))).sum = (K.length : Int) := by
  induction K with
  | nil => rfl
  | cons _ ks ih =>
    simp [ih]
    omega

/-- **Lemma D1 (Scaled Uniform Point Survival):**
    Under `NoBerge2Cycle` and `NoBerge3Cycle`, the scaled uniform point $3 x^*_v = 1$
    (representing $x^* = (1/3, \dots, 1/3)$) satisfies every clique inequality
    $\sum_{v \in K} 3 x^*_v \le 3$ (equivalent to $\sum_{v \in K} (1/3) \le 1$). -/
theorem scaled_uniform_point_satisfies_clique_cut (F : Formula1in3)
    (hNo2 : NoBerge2Cycle F) (hNo3 : NoBerge3Cycle F)
    (K : List Nat) (hK : IsExclClique F K) :
    (K.map (fun _ => (1 : Int))).sum ≤ 3 := by
  rw [sum_map_const_one_int]
  have hlen := excl_clique_length_le_three F hNo2 hNo3 K hK
  omega


/-! ## Section 2: Lemma A — Hypertree Affine Hull Theorem (Combinatorial Core) -/

/-- Raw $\mathbb{F}_2$ parity satisfaction of a 1-in-3 formula:
    `x_a ⊕ x_b ⊕ x_c = true` for every clause `(a, b, c) ∈ F`. -/
def SatisfiesFormulaF2 (F : Formula1in3) (x : Nat → Bool) : Prop :=
  ∀ cl ∈ F, xor (xor (x cl.1) (x cl.2.1)) (x cl.2.2) = true

/-- Every 1-in-3 satisfying assignment satisfies the raw $\mathbb{F}_2$ clause parities. -/
theorem satisfies_formula_to_f2 (F : Formula1in3) (x : Nat → Bool)
    (h : SatisfiesFormula F x) : SatisfiesFormulaF2 F x := by
  intro cl hcl
  exact clause_f2_xor x cl.1 cl.2.1 cl.2.2 (h cl hcl)

/-- Pointwise update of a Boolean assignment at variable `v`. -/
def setVar (x : Nat → Bool) (v : Nat) (val : Bool) : Nat → Bool :=
  fun w => if w = v then val else x w

@[simp] theorem setVar_self (x : Nat → Bool) (v : Nat) (val : Bool) :
    setVar x v val v = val := by
  simp [setVar]

theorem setVar_ne (x : Nat → Bool) (v w : Nat) (val : Bool) (h : w ≠ v) :
    setVar x v val w = x w := by
  simp [setVar, h]

/-- Mod-2 multiplicity (occurrence parity) of variable `v` in an `F2Constraint` variable list. -/
def countParity (v : Nat) : List Nat → Bool
  | [] => false
  | w :: ws => xor (w == v) (countParity v ws)

theorem evalF2_setVar_flip (x : Nat → Bool) (v : Nat) (l : List Nat) :
    evalF2 (setVar x v (!x v)) l = xor (countParity v l) (evalF2 x l) := by
  induction l with
  | nil => simp [evalF2, countParity]
  | cons w ws ih =>
    simp only [evalF2, countParity, ih]
    by_cases hwv : w = v
    · subst hwv
      simp [setVar]
      cases x w <;> cases countParity w ws <;> cases evalF2 x ws <;> rfl
    · have hbeq : (w == v) = false := beq_false_of_ne hwv
      simp [setVar, hwv, hbeq]
      cases x w <;> cases countParity v ws <;> cases evalF2 x ws <;> rfl

theorem evalF2_setVar_of_countParity_false (x : Nat → Bool) (v : Nat) (val : Bool)
    (l : List Nat) (hp : countParity v l = false) :
    evalF2 (setVar x v val) l = evalF2 x l := by
  by_cases hval : val = x v
  · subst hval
    have hfun : setVar x v (x v) = x := by
      funext w
      by_cases hw : w = v
      · subst hw; simp [setVar]
      · simp [setVar, hw]
    rw [hfun]
  · have hflip : val = !x v := by
      cases val <;> cases hxv : x v <;> simp_all
    rw [hflip, evalF2_setVar_flip, hp]
    simp

/-- Inductive characterization of a 3-uniform hypertree `(V, F)` via pendant-clause attachment:
    start with a single root vertex `[r]`, and inductively attach a pendant 1-in-3 clause
    `(u, a, b)` to an existing vertex `u ∈ V` with two fresh distinct leaves `a, b ∉ V`. -/
inductive IsHypertree : List Nat → Formula1in3 → Prop where
  | root (r : Nat) : IsHypertree [r] []
  | attach (V : List Nat) (F : Formula1in3) (u a b : Nat) :
      IsHypertree V F →
      u ∈ V →
      a ∉ V →
      b ∉ V →
      a ≠ b →
      IsHypertree (a :: b :: V) ((u, a, b) :: F)

theorem hypertree_clause_vars_in {V : List Nat} {F : Formula1in3} (hT : IsHypertree V F) :
    ∀ cl ∈ F, cl.1 ∈ V ∧ cl.2.1 ∈ V ∧ cl.2.2 ∈ V := by
  induction hT with
  | root r =>
    intro cl hcl
    simp at hcl
  | attach V F u a b _ hu _ _ _ ih =>
    intro cl hcl
    simp only [List.mem_cons] at hcl
    rcases hcl with rfl | hmem
    · exact ⟨by simp [hu], by simp, by simp⟩
    · have ⟨h1, h2, h3⟩ := ih cl hmem
      exact ⟨by simp [h1], by simp [h2], by simp [h3]⟩

private theorem satisfiesFormula_congr {F : Formula1in3} {x y : Nat → Bool}
    (h : ∀ cl ∈ F, x cl.1 = y cl.1 ∧ x cl.2.1 = y cl.2.1 ∧ x cl.2.2 = y cl.2.2) :
    SatisfiesFormula F x → SatisfiesFormula F y := by
  intro hx cl hcl
  have ⟨h1, h2, h3⟩ := h cl hcl
  have hc := hx cl hcl
  unfold Clause1in3 at hc ⊢
  rw [← h1, ← h2, ← h3]
  exact hc

/-- **Lemma A (Part a — Hypertree Satisfiability with Prescribed Vertex Value):**
    For any hypertree `(V, F)`, any vertex `v ∈ V`, and any target bit `val : Bool`,
    there exists a 1-in-3 satisfying assignment `x` of `F` with `x v = val`. -/
theorem hypertree_satisfiable_with_value {V : List Nat} {F : Formula1in3}
    (hT : IsHypertree V F) :
    ∀ v ∈ V, ∀ val : Bool, ∃ x : Nat → Bool, SatisfiesFormula F x ∧ x v = val := by
  induction hT with
  | root r =>
    intro v hv val
    simp only [List.mem_singleton] at hv
    subst hv
    exact ⟨fun _ => val, fun _ hcl => by simp at hcl, rfl⟩
  | attach V F u a b hT' hu ha hb hab ih =>
    intro v hv val
    have hua : u ≠ a := fun h => ha (h ▸ hu)
    have hub : u ≠ b := fun h => hb (h ▸ hu)
    have hvars := hypertree_clause_vars_in hT'
    simp only [List.mem_cons] at hv
    rcases hv with hva | hvb | hvV
    · -- v = a
      subst v
      cases val with
      | true =>
        have ⟨y, hyF, hyu⟩ := ih u hu false
        let x := setVar (setVar y a true) b false
        refine ⟨x, ?_, ?_⟩
        · intro cl hcl
          simp only [List.mem_cons] at hcl
          rcases hcl with rfl | hmem
          · unfold Clause1in3
            simp [x, setVar, hua, hub, hab, hyu]
          · have ⟨h1, h2, h3⟩ := hvars cl hmem
            have h1a : cl.1 ≠ a := fun h => ha (h ▸ h1)
            have h1b : cl.1 ≠ b := fun h => hb (h ▸ h1)
            have h2a : cl.2.1 ≠ a := fun h => ha (h ▸ h2)
            have h2b : cl.2.1 ≠ b := fun h => hb (h ▸ h2)
            have h3a : cl.2.2 ≠ a := fun h => ha (h ▸ h3)
            have h3b : cl.2.2 ≠ b := fun h => hb (h ▸ h3)
            have hc := hyF cl hmem
            unfold Clause1in3 at hc ⊢
            simp only [x, setVar, h1a, h1b, h2a, h2b, h3a, h3b, ↓reduceIte]
            exact hc
        · simp [x, setVar, hab]
      | false =>
        have ⟨y, hyF, hyu⟩ := ih u hu true
        let x := setVar (setVar y a false) b false
        refine ⟨x, ?_, ?_⟩
        · intro cl hcl
          simp only [List.mem_cons] at hcl
          rcases hcl with rfl | hmem
          · unfold Clause1in3
            simp [x, setVar, hua, hub, hab, hyu]
          · have ⟨h1, h2, h3⟩ := hvars cl hmem
            have h1a : cl.1 ≠ a := fun h => ha (h ▸ h1)
            have h1b : cl.1 ≠ b := fun h => hb (h ▸ h1)
            have h2a : cl.2.1 ≠ a := fun h => ha (h ▸ h2)
            have h2b : cl.2.1 ≠ b := fun h => hb (h ▸ h2)
            have h3a : cl.2.2 ≠ a := fun h => ha (h ▸ h3)
            have h3b : cl.2.2 ≠ b := fun h => hb (h ▸ h3)
            have hc := hyF cl hmem
            unfold Clause1in3 at hc ⊢
            simp only [x, setVar, h1a, h1b, h2a, h2b, h3a, h3b, ↓reduceIte]
            exact hc
        · simp [x, setVar, hab]
    · -- v = b
      subst v
      cases val with
      | true =>
        have ⟨y, hyF, hyu⟩ := ih u hu false
        let x := setVar (setVar y a false) b true
        refine ⟨x, ?_, ?_⟩
        · intro cl hcl
          simp only [List.mem_cons] at hcl
          rcases hcl with rfl | hmem
          · unfold Clause1in3
            simp [x, setVar, hua, hub, hab, hyu]
          · have ⟨h1, h2, h3⟩ := hvars cl hmem
            have h1a : cl.1 ≠ a := fun h => ha (h ▸ h1)
            have h1b : cl.1 ≠ b := fun h => hb (h ▸ h1)
            have h2a : cl.2.1 ≠ a := fun h => ha (h ▸ h2)
            have h2b : cl.2.1 ≠ b := fun h => hb (h ▸ h2)
            have h3a : cl.2.2 ≠ a := fun h => ha (h ▸ h3)
            have h3b : cl.2.2 ≠ b := fun h => hb (h ▸ h3)
            have hc := hyF cl hmem
            unfold Clause1in3 at hc ⊢
            simp only [x, setVar, h1a, h1b, h2a, h2b, h3a, h3b, ↓reduceIte]
            exact hc
        · simp [x]
      | false =>
        have ⟨y, hyF, hyu⟩ := ih u hu true
        let x := setVar (setVar y a false) b false
        refine ⟨x, ?_, ?_⟩
        · intro cl hcl
          simp only [List.mem_cons] at hcl
          rcases hcl with rfl | hmem
          · unfold Clause1in3
            simp [x, setVar, hua, hub, hab, hyu]
          · have ⟨h1, h2, h3⟩ := hvars cl hmem
            have h1a : cl.1 ≠ a := fun h => ha (h ▸ h1)
            have h1b : cl.1 ≠ b := fun h => hb (h ▸ h1)
            have h2a : cl.2.1 ≠ a := fun h => ha (h ▸ h2)
            have h2b : cl.2.1 ≠ b := fun h => hb (h ▸ h2)
            have h3a : cl.2.2 ≠ a := fun h => ha (h ▸ h3)
            have h3b : cl.2.2 ≠ b := fun h => hb (h ▸ h3)
            have hc := hyF cl hmem
            unfold Clause1in3 at hc ⊢
            simp only [x, setVar, h1a, h1b, h2a, h2b, h3a, h3b, ↓reduceIte]
            exact hc
        · simp [x]
    · -- v ∈ V
      have ⟨y, hyF, hyv⟩ := ih v hvV val
      have hva : v ≠ a := fun h => ha (h ▸ hvV)
      have hvb : v ≠ b := fun h => hb (h ▸ hvV)
      let x := setVar (setVar y a (!y u)) b false
      refine ⟨x, ?_, ?_⟩
      · intro cl hcl
        simp only [List.mem_cons] at hcl
        rcases hcl with rfl | hmem
        · unfold Clause1in3
          simp [x, setVar, hua, hub, hab]
          cases y u <;> rfl
        · have ⟨h1, h2, h3⟩ := hvars cl hmem
          have h1a : cl.1 ≠ a := fun h => ha (h ▸ h1)
          have h1b : cl.1 ≠ b := fun h => hb (h ▸ h1)
          have h2a : cl.2.1 ≠ a := fun h => ha (h ▸ h2)
          have h2b : cl.2.1 ≠ b := fun h => hb (h ▸ h2)
          have h3a : cl.2.2 ≠ a := fun h => ha (h ▸ h3)
          have h3b : cl.2.2 ≠ b := fun h => hb (h ▸ h3)
          have hc := hyF cl hmem
          unfold Clause1in3 at hc ⊢
          simp only [x, setVar, h1a, h1b, h2a, h2b, h3a, h3b, ↓reduceIte]
          exact hc
      · simp [x, setVar, hva, hvb, hyv]

/-- Every hypertree is 1-in-3 satisfiable. -/
theorem hypertree_satisfiable {V : List Nat} {F : Formula1in3} (hT : IsHypertree V F) :
    ∃ x : Nat → Bool, SatisfiesFormula F x := by
  have hne : ∃ v, v ∈ V := by
    cases hT with
    | root r => exact ⟨r, by simp⟩
    | attach _ _ _ a _ _ _ _ _ _ => exact ⟨a, by simp⟩
  rcases hne with ⟨v, hv⟩
  have ⟨x, hx, _⟩ := hypertree_satisfiable_with_value hT v hv false
  exact ⟨x, hx⟩

private theorem attach_extend_f2_zero_parity {V : List Nat} {F : Formula1in3}
    {u a b : Nat} (hT' : IsHypertree V F)
    (hu : u ∈ V) (ha : a ∉ V) (hb : b ∉ V) (hab : a ≠ b)
    (ih : ∀ eq : F2Constraint, (∀ x, SatisfiesFormula F x → SatisfiesF2 x eq) →
      ∀ x, SatisfiesFormulaF2 F x → SatisfiesF2 x eq)
    (eq : F2Constraint)
    (hValid : ∀ x, SatisfiesFormula ((u, a, b) :: F) x → SatisfiesF2 x eq)
    (hpa : countParity a eq.vars = false)
    (hpb : countParity b eq.vars = false) :
    ∀ x, SatisfiesFormulaF2 ((u, a, b) :: F) x → SatisfiesF2 x eq := by
  have hua : u ≠ a := fun h => ha (h ▸ hu)
  have hub : u ≠ b := fun h => hb (h ▸ hu)
  have hvars := hypertree_clause_vars_in hT'
  have hValid' : ∀ y, SatisfiesFormula F y → SatisfiesF2 y eq := by
    intro y hyF
    let x := setVar (setVar y a (!y u)) b false
    have hxF : SatisfiesFormula ((u, a, b) :: F) x := by
      intro cl hcl
      simp only [List.mem_cons] at hcl
      rcases hcl with rfl | hmem
      · unfold Clause1in3
        simp [x, setVar, hua, hub, hab]
        cases y u <;> rfl
      · have ⟨h1, h2, h3⟩ := hvars cl hmem
        have h1a : cl.1 ≠ a := fun h => ha (h ▸ h1)
        have h1b : cl.1 ≠ b := fun h => hb (h ▸ h1)
        have h2a : cl.2.1 ≠ a := fun h => ha (h ▸ h2)
        have h2b : cl.2.1 ≠ b := fun h => hb (h ▸ h2)
        have h3a : cl.2.2 ≠ a := fun h => ha (h ▸ h3)
        have h3b : cl.2.2 ≠ b := fun h => hb (h ▸ h3)
        have hc := hyF cl hmem
        unfold Clause1in3 at hc ⊢
        simp only [x, setVar, h1a, h1b, h2a, h2b, h3a, h3b, ↓reduceIte]
        exact hc
    have hxeq := hValid x hxF
    unfold SatisfiesF2 at hxeq ⊢
    rw [evalF2_setVar_of_countParity_false _ b false eq.vars hpb] at hxeq
    rw [evalF2_setVar_of_countParity_false _ a (!y u) eq.vars hpa] at hxeq
    exact hxeq
  intro x hxF2
  apply ih eq hValid' x
  intro cl hcl
  exact hxF2 cl (List.mem_cons_of_mem _ hcl)

/-- **Lemma A (Part b — Hypertree Affine Hull Theorem):**
    Every $\mathbb{F}_2$-linear equation `eq` that holds on all 1-in-3 satisfying assignments
    of a hypertree `F` already holds on all raw $\mathbb{F}_2$ parity solutions of `F`. -/
theorem hypertree_affine_hull {V : List Nat} {F : Formula1in3}
    (hT : IsHypertree V F) (eq : F2Constraint)
    (hValid : ∀ x : Nat → Bool, SatisfiesFormula F x → SatisfiesF2 x eq) :
    ∀ x : Nat → Bool, SatisfiesFormulaF2 F x → SatisfiesF2 x eq := by
  induction hT generalizing eq with
  | root r =>
    intro x _
    exact hValid x (fun _ hcl => by simp at hcl)
  | attach V F u a b hT' hu ha hb hab ih =>
    have hua : u ≠ a := fun h => ha (h ▸ hu)
    have hub : u ≠ b := fun h => hb (h ▸ hu)
    have hvars := hypertree_clause_vars_in hT'
    -- Step 1: Pick y0 ∈ S_1in3(F) with y0 u = false
    have ⟨y0, hy0F, hy0u⟩ := hypertree_satisfiable_with_value hT' u hu false
    let x1 := setVar (setVar y0 a true) b false
    let x2 := setVar (setVar x1 a (!x1 a)) b (!x1 b)
    have hx1a : x1 a = true := by simp [x1, setVar, hab]
    have hx1b : x1 b = false := by simp [x1]
    have hx1u : x1 u = false := by simp [x1, setVar, hua, hub, hy0u]
    have hx2_eq : x2 = setVar (setVar y0 a false) b true := by
      funext w
      by_cases hwb : w = b
      · subst hwb; simp [x2, setVar, hx1b]
      · by_cases hwa : w = a
        · subst hwa; simp [x2, setVar, hwb, hx1a]
        · simp [x2, x1, setVar, hwa, hwb]
    have hx1F : SatisfiesFormula ((u, a, b) :: F) x1 := by
      intro cl hcl
      simp only [List.mem_cons] at hcl
      rcases hcl with rfl | hmem
      · unfold Clause1in3
        simp [hx1u, hx1a, hx1b]
      · have ⟨h1, h2, h3⟩ := hvars cl hmem
        have h1a : cl.1 ≠ a := fun h => ha (h ▸ h1)
        have h1b : cl.1 ≠ b := fun h => hb (h ▸ h1)
        have h2a : cl.2.1 ≠ a := fun h => ha (h ▸ h2)
        have h2b : cl.2.1 ≠ b := fun h => hb (h ▸ h2)
        have h3a : cl.2.2 ≠ a := fun h => ha (h ▸ h3)
        have h3b : cl.2.2 ≠ b := fun h => hb (h ▸ h3)
        have hc := hy0F cl hmem
        unfold Clause1in3 at hc ⊢
        simp only [x1, setVar, h1a, h1b, h2a, h2b, h3a, h3b, ↓reduceIte]
        exact hc
    have hx2F : SatisfiesFormula ((u, a, b) :: F) x2 := by
      rw [hx2_eq]
      intro cl hcl
      simp only [List.mem_cons] at hcl
      rcases hcl with rfl | hmem
      · unfold Clause1in3
        simp [setVar, hua, hub, hab, hy0u]
      · have ⟨h1, h2, h3⟩ := hvars cl hmem
        have h1a : cl.1 ≠ a := fun h => ha (h ▸ h1)
        have h1b : cl.1 ≠ b := fun h => hb (h ▸ h1)
        have h2a : cl.2.1 ≠ a := fun h => ha (h ▸ h2)
        have h2b : cl.2.1 ≠ b := fun h => hb (h ▸ h2)
        have h3a : cl.2.2 ≠ a := fun h => ha (h ▸ h3)
        have h3b : cl.2.2 ≠ b := fun h => hb (h ▸ h3)
        have hc := hy0F cl hmem
        unfold Clause1in3 at hc ⊢
        simp only [setVar, h1a, h1b, h2a, h2b, h3a, h3b, ↓reduceIte]
        exact hc
    -- Step 2: Deduce countParity a eq.vars = countParity b eq.vars
    have heq1 : evalF2 x1 eq.vars = eq.rhs := hValid x1 hx1F
    have heq2 : evalF2 x2 eq.vars = eq.rhs := hValid x2 hx2F
    have hflip_eq : evalF2 x2 eq.vars =
        xor (countParity b eq.vars) (xor (countParity a eq.vars) (evalF2 x1 eq.vars)) := by
      have hxa : (setVar x1 a (!x1 a)) b = x1 b := by simp [setVar, hab.symm]
      have hx2' : x2 = setVar (setVar x1 a (!x1 a)) b (!(setVar x1 a (!x1 a) b)) := by
        simp [x2, hxa]
      rw [hx2', evalF2_setVar_flip, evalF2_setVar_flip]
    have hpar_eq : countParity a eq.vars = countParity b eq.vars := by
      rw [hflip_eq, heq1] at heq2
      cases hpa : countParity a eq.vars <;>
      cases hpb : countParity b eq.vars <;>
      cases hr : eq.rhs <;>
      simp_all
    -- Step 3: Split on countParity a eq.vars
    cases hpa : countParity a eq.vars with
    | false =>
      have hpb : countParity b eq.vars = false := hpar_eq.symm.trans hpa
      exact attach_extend_f2_zero_parity hT' hu ha hb hab ih eq hValid hpa hpb
    | true =>
      have hpb : countParity b eq.vars = true := hpar_eq.symm.trans hpa
      let eq' : F2Constraint := ⟨u :: a :: b :: eq.vars, !eq.rhs⟩
      have hpa' : countParity a eq'.vars = false := by
        have hbeq_ua : (u == a) = false := beq_false_of_ne hua
        have hbeq_ba : (b == a) = false := beq_false_of_ne hab.symm
        simp [eq', countParity, hbeq_ua, hbeq_ba, hpa]
      have hpb' : countParity b eq'.vars = false := by
        have hbeq_ub : (u == b) = false := beq_false_of_ne hub
        have hbeq_ab : (a == b) = false := beq_false_of_ne hab
        simp [eq', countParity, hbeq_ub, hbeq_ab, hpb]
      have hValid' : ∀ x, SatisfiesFormula ((u, a, b) :: F) x → SatisfiesF2 x eq' := by
        intro x hxF
        have hcl := clause_f2_xor x u a b (hxF (u, a, b) (by simp))
        have heq := hValid x hxF
        unfold SatisfiesF2 at heq ⊢
        simp only [eq', evalF2, heq]
        cases hxu : x u <;> cases hxa : x a <;> cases hxb : x b <;> cases hr : eq.rhs <;> simp_all
      have hF2' := attach_extend_f2_zero_parity hT' hu ha hb hab ih eq' hValid' hpa' hpb'
      intro x hxF2
      have hcl := hxF2 (u, a, b) (by simp)
      have heq' := hF2' x hxF2
      unfold SatisfiesF2 at heq' ⊢
      simp only [eq', evalF2] at heq'
      cases hxu : x u <;> cases hxa : x a <;> cases hxb : x b <;>
        cases hv : evalF2 x eq.vars <;> cases hr : eq.rhs <;> simp_all


/-! ## Section 3: The 1.8 Extension Lemma (Combinatorial Core) -/

/-- Simple computable duplicate removal preserving membership. -/
def dedupList : List Nat → List Nat
  | [] => []
  | v :: vs => if vs.contains v then dedupList vs else v :: dedupList vs

theorem mem_dedupList (v : Nat) (l : List Nat) : v ∈ dedupList l ↔ v ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons u us ih =>
    simp only [dedupList]
    by_cases hu : us.contains u
    · simp only [hu, ↓reduceIte, ih, List.mem_cons]
      have hu_mem : u ∈ us := List.contains_iff_mem.mp hu
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h)
        · exact hu_mem
        · exact h
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

theorem nodup_dedupList (l : List Nat) : (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList]
  | cons u us ih =>
    simp only [dedupList]
    cases hu : us.contains u with
    | true => exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons, mem_dedupList]
      refine ⟨?_, ih⟩
      intro h
      rw [List.contains_iff_mem.mpr h] at hu
      cases hu

theorem length_dedupList_le (l : List Nat) : (dedupList l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupList]
  | cons u us ih =>
    simp only [dedupList]
    cases hu : us.contains u with
    | true => simp; omega
    | false => simp; omega

/-- Duplicate-free list of all variables occurring in a formula `B`. -/
def formulaVars (B : Formula1in3) : List Nat :=
  dedupList (B.flatMap (fun cl => [cl.1, cl.2.1, cl.2.2]))

theorem mem_formulaVars (v : Nat) (B : Formula1in3) :
    v ∈ formulaVars B ↔ ∃ cl ∈ B, inClause v cl := by
  simp [formulaVars, mem_dedupList, inClause]

theorem nodup_formulaVars (B : Formula1in3) : (formulaVars B).Nodup :=
  nodup_dedupList _

theorem length_formulaVars_le (B : Formula1in3) : (formulaVars B).length ≤ 3 * B.length := by
  have h2 : (B.flatMap (fun cl => [cl.1, cl.2.1, cl.2.2])).length = 3 * B.length := by
    induction B with
    | nil => simp
    | cons cl Bs ih =>
      change ([cl.1, cl.2.1, cl.2.2] ++ Bs.flatMap (fun c => [c.1, c.2.1, c.2.2])).length =
        3 * (Bs.length + 1)
      rw [List.length_append, ih]
      simp
      omega
  unfold formulaVars
  have h1 := length_dedupList_le (B.flatMap (fun cl => [cl.1, cl.2.1, cl.2.2]))
  omega

/-- Duplicate-free list of free variables `V(B) \ U` occurring in `B` and not in `U`. -/
def freeVars (B : Formula1in3) (U : List Nat) : List Nat :=
  (formulaVars B).filter (fun v => !U.contains v)

theorem mem_freeVars (v : Nat) (B : Formula1in3) (U : List Nat) :
    v ∈ freeVars B U ↔ (∃ cl ∈ B, inClause v cl) ∧ v ∉ U := by
  simp [freeVars, mem_formulaVars]

theorem nodup_freeVars (B : Formula1in3) (U : List Nat) : (freeVars B U).Nodup :=
  (nodup_formulaVars B).filter _

/-- Number of clauses in `B` containing variable `v`. -/
def clauseDeg (B : Formula1in3) (v : Nat) : Nat :=
  (B.filter (fun cl => inClauseB v cl)).length

/-- The 1.8 Expansion Condition: every nonempty duplicate-free subset `B' ⊆ B`
    satisfies `5 * |V(B') \ U| > 9 * |B'|` (i.e. `|V(B') \ U| > 1.8 * |B'|`). -/
def Expansion18 (B : Formula1in3) (U : List Nat) : Prop :=
  ∀ B' : Formula1in3, B'.Nodup → (∀ cl ∈ B', cl ∈ B) → B' ≠ [] →
    5 * (freeVars B' U).length > 9 * B'.length

private theorem length_filter_split {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (fun a => !p a)).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hp : p a <;> simp [hp, ih] <;> omega

private theorem length_nodup_le_of_subset {α : Type} [DecidableEq α]
    (l1 l2 : List α) (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a as ih =>
    have ⟨hna, hnd_as⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l2 := hsub a (by simp)
    have hsub' : ∀ x ∈ as, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (by simp [hx]))
    have hle := ih (l2.erase a) hnd_as hsub'
    have herase : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha2]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha2
      omega
    simp
    omega

private theorem sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map (fun v => f v + g v)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [ih]
    omega

private theorem sum_map_indicator (W : List Nat) (p : Nat → Bool) :
    (W.map (fun v => if p v then 1 else 0)).sum = (W.filter p).length := by
  induction W with
  | nil => simp
  | cons a as ih =>
    cases hp : p a <;> simp [hp, ih] <;> omega

private theorem sum_map_le (l : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have has := ih (fun x hx => h x (by simp [hx]))
    omega

private theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons _ as ih =>
    simp [ih, Nat.mul_succ]
    omega

/-- Double counting between a vertex list `W` and a clause list `B`:
    `∑_{v ∈ W} deg_B(v) = ∑_{cl ∈ B} |W ∩ cl|`. -/
private theorem double_count_incidences (W : List Nat) (B : Formula1in3) :
    (W.map (fun v => clauseDeg B v)).sum =
    (B.map (fun cl => (W.filter (fun v => inClauseB v cl)).length)).sum := by
  induction B with
  | nil =>
    simp only [clauseDeg, List.filter_nil, List.length_nil, List.map_nil, List.sum_nil]
    rw [sum_map_const]
    simp
  | cons cl Bs ih =>
    have hstep : ∀ v, clauseDeg (cl :: Bs) v =
        (if inClauseB v cl then 1 else 0) + clauseDeg Bs v := by
      intro v
      simp only [clauseDeg, List.filter_cons]
      cases inClauseB v cl <;> simp <;> omega
    have hmap : W.map (fun v => clauseDeg (cl :: Bs) v) =
        W.map (fun v => (if inClauseB v cl then 1 else 0) + clauseDeg Bs v) := by
      congr 1; funext v; exact hstep v
    rw [hmap, sum_map_add, sum_map_indicator, ih]
    simp

private theorem filter_inClause_length_le_three (W : List Nat) (hnd : W.Nodup)
    (cl : Nat × Nat × Nat) :
    (W.filter (fun v => inClauseB v cl)).length ≤ 3 := by
  have hsub : ∀ v ∈ W.filter (fun v => inClauseB v cl), v ∈ [cl.1, cl.2.1, cl.2.2] := by
    intro v hv
    have hmem := (List.mem_filter.mp hv).2
    have hin := (inClauseB_eq_true v cl).mp hmem
    rcases hin with rfl | rfl | rfl <;> simp
  have hle := length_nodup_le_of_subset _ [cl.1, cl.2.1, cl.2.2] (hnd.filter _) hsub
  simpa using hle

private theorem sum_deg_le_three_mul (W : List Nat) (hnd : W.Nodup) (B : Formula1in3) :
    (W.map (fun v => clauseDeg B v)).sum ≤ 3 * B.length := by
  rw [double_count_incidences]
  have hle2 : (B.map (fun cl => (W.filter (fun v => inClauseB v cl)).length)).sum ≤
      (B.map (fun _ => 3)).sum := by
    induction B with
    | nil => simp
    | cons cl Bs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := filter_inClause_length_le_three W hnd cl
      omega
  rw [sum_map_const] at hle2
  exact hle2

private theorem sum_map_filter_split (l : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun v => !p v)).map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hp : p a <;> simp [hp, ih] <;> omega

private theorem deg_pos_of_mem_freeVars (B : Formula1in3) (U : List Nat) (v : Nat)
    (hv : v ∈ freeVars B U) : 1 ≤ clauseDeg B v := by
  have ⟨⟨cl, hclB, hvin⟩, _⟩ := (mem_freeVars v B U).mp hv
  have hmem : cl ∈ B.filter (fun c => inClauseB v c) :=
    List.mem_filter.mpr ⟨hclB, (inClauseB_eq_true v cl).mpr hvin⟩
  exact List.length_pos_of_mem hmem

/-- Given a clause `cl` with distinct variables and two variables `a, b` in `cl`,
    return the third variable of `cl`. -/
private def thirdVar (cl : Nat × Nat × Nat) (a b : Nat) : Nat :=
  if cl.1 != a && cl.1 != b then cl.1
  else if cl.2.1 != a && cl.2.1 != b then cl.2.1
  else cl.2.2

private theorem clause1in3_of_perm (x : Nat → Bool) (cl : Nat × Nat × Nat)
    (hdist : DistinctVarsClause cl) {a b c : Nat}
    (ha : inClause a cl) (hb : inClause b cl) (hc : inClause c cl)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1in3 : bit (x a) + bit (x b) + bit (x c) = 1) :
    Clause1in3 x cl.1 cl.2.1 cl.2.2 := by
  unfold Clause1in3
  rcases hdist with ⟨h12, h13, h23⟩
  rcases ha with rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl <;>
  first
  | exact False.elim (hab rfl)
  | exact False.elim (hac rfl)
  | exact False.elim (hbc rfl)
  | omega

private theorem thirdVar_spec (cl : Nat × Nat × Nat) (hdist : DistinctVarsClause cl)
    {a b : Nat} (ha : inClause a cl) (hb : inClause b cl) (hab : a ≠ b) :
    inClause (thirdVar cl a b) cl ∧ thirdVar cl a b ≠ a ∧ thirdVar cl a b ≠ b := by
  rcases hdist with ⟨h12, h13, h23⟩
  rcases ha with rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl <;>
  simp [thirdVar, inClause, h12, h13, h23, h12.symm, h13.symm, h23.symm]

private theorem deg_one_unique_clause {B : Formula1in3} {v : Nat}
    (hdeg : clauseDeg B v = 1) {cl1 cl2 : Nat × Nat × Nat}
    (h1 : cl1 ∈ B) (hv1 : inClause v cl1)
    (h2 : cl2 ∈ B) (hv2 : inClause v cl2) :
    cl1 = cl2 := by
  unfold clauseDeg at hdeg
  have hm1 : cl1 ∈ B.filter (fun c => inClauseB v c) :=
    List.mem_filter.mpr ⟨h1, (inClauseB_eq_true v cl1).mpr hv1⟩
  have hm2 : cl2 ∈ B.filter (fun c => inClauseB v c) :=
    List.mem_filter.mpr ⟨h2, (inClauseB_eq_true v cl2).mpr hv2⟩
  generalize hL : B.filter (fun c => inClauseB v c) = L at hdeg hm1 hm2
  cases L with
  | nil => simp at hdeg
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at hm1 hm2
      rw [hm1, hm2]
    | cons _ _ =>
      simp at hdeg

/-- Core inductive worker for the 1.8 Extension Lemma, by strong induction on `B.length`. -/
private theorem extension_lemma_1_8_aux :
    ∀ n : Nat, ∀ B : Formula1in3, B.length ≤ n →
      ∀ U : List Nat,
      B.Nodup →
      AllDistinctVars B →
      Expansion18 B U →
      ∀ x0 : Nat → Bool,
      ∃ x : Nat → Bool, (∀ u ∈ U, x u = x0 u) ∧ SatisfiesFormula B x := by
  intro n
  induction n with
  | zero =>
    intro B hlen U _ _ _ x0
    cases B with
    | nil => exact ⟨x0, fun _ _ => rfl, fun _ h => by simp at h⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro B hlen U hNodup hDist hExp x0
    cases B with
    | nil => exact ⟨x0, fun _ _ => rfl, fun _ h => by simp at h⟩
    | cons c0 cs =>
      let B := c0 :: cs
      have hBne : B ≠ [] := by simp [B]
      let W := freeVars B U
      have hWnd : W.Nodup := nodup_freeVars B U
      let W1 := W.filter (fun v => clauseDeg B v == 1)
      let W2 := W.filter (fun v => !(clauseDeg B v == 1))
      have hW1nd : W1.Nodup := hWnd.filter _
      have hW2nd : W2.Nodup := hWnd.filter _
      -- Check Case 1: some clause in B contains at least 2 variables of W1
      by_cases hCase1 : ∃ cl ∈ B, 2 ≤ (W1.filter (fun v => inClauseB v cl)).length
      · rcases hCase1 with ⟨cl, hclB, h2⟩
        have hnd_sub : (W1.filter (fun v => inClauseB v cl)).Nodup := hW1nd.filter _
        -- Extract two distinct variables a, b ∈ W1 occurring in cl
        match hflt : W1.filter (fun v => inClauseB v cl) with
        | [] => rw [hflt] at h2; simp at h2
        | [_] => rw [hflt] at h2; simp at h2
        | a :: b :: rest =>
          rw [hflt] at hnd_sub
          have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd_sub).1 (by simp [h])
          have ha_flt : a ∈ W1.filter (fun v => inClauseB v cl) := by rw [hflt]; simp
          have hb_flt : b ∈ W1.filter (fun v => inClauseB v cl) := by rw [hflt]; simp
          have haW1 : a ∈ W1 := (List.mem_filter.mp ha_flt).1
          have hbW1 : b ∈ W1 := (List.mem_filter.mp hb_flt).1
          have ha_cl : inClause a cl := (inClauseB_eq_true a cl).mp (List.mem_filter.mp ha_flt).2
          have hb_cl : inClause b cl := (inClauseB_eq_true b cl).mp (List.mem_filter.mp hb_flt).2
          have haW : a ∈ W := (List.mem_filter.mp haW1).1
          have hbW : b ∈ W := (List.mem_filter.mp hbW1).1
          have ha_deg : clauseDeg B a = 1 := beq_iff_eq.mp (List.mem_filter.mp haW1).2
          have hb_deg : clauseDeg B b = 1 := beq_iff_eq.mp (List.mem_filter.mp hbW1).2
          have ha_notU : a ∉ U := ((mem_freeVars a B U).mp haW).2
          have hb_notU : b ∉ U := ((mem_freeVars b B U).mp hbW).2
          -- Peel cl from B
          let B' := B.erase cl
          have hBlen : B.length ≤ n + 1 := hlen
          have hB'len : B'.length ≤ n := by
            have he := List.length_erase_of_mem hclB
            have hpos : 0 < B.length := List.length_pos_of_mem hclB
            simp only [B']
            omega
          have hB'nd : B'.Nodup := hNodup.erase cl
          have hB'sub : ∀ c ∈ B', c ∈ B := fun c hc => List.mem_of_mem_erase hc
          have hB'dist : AllDistinctVars B' := fun c hc => hDist c (hB'sub c hc)
          have hB'exp : Expansion18 B' U := fun B'' hnd'' hsub'' hne'' =>
            hExp B'' hnd'' (fun c hc => hB'sub c (hsub'' c hc)) hne''
          have ⟨x', hx'U, hx'B'⟩ := ih B' hB'len U hB'nd hB'dist hB'exp x0
          let z := thirdVar cl a b
          have ⟨hz_cl, hza, hzb⟩ := thirdVar_spec cl (hDist cl hclB) ha_cl hb_cl hab
          let x := setVar (setVar x' a (!x' z)) b false
          refine ⟨x, ?_, ?_⟩
          · intro u huU
            have hua : u ≠ a := fun h => ha_notU (h ▸ huU)
            have hub : u ≠ b := fun h => hb_notU (h ▸ huU)
            simp [x, setVar, hua, hub, hx'U u huU]
          · intro c hcB
            by_cases hceq : c = cl
            · subst hceq
              apply clause1in3_of_perm x c (hDist c hclB) ha_cl hb_cl hz_cl hab hza.symm hzb.symm
              have hxa : x a = !x' z := by simp [x, setVar, hab]
              have hxb : x b = false := by simp [x]
              have hxz : x z = x' z := by
                show setVar (setVar x' a (!x' z)) b false z = x' z
                rw [setVar_ne _ b z false hzb, setVar_ne _ a z (!x' z) hza]
              rw [hxa, hxb, hxz]
              cases x' z <;> rfl
            · have hcB' : c ∈ B' := (List.mem_erase_of_ne hceq).mpr hcB
              have hna : ¬ inClause a c := fun hin =>
                hceq (deg_one_unique_clause ha_deg hcB hin hclB ha_cl)
              have hnb : ¬ inClause b c := fun hin =>
                hceq (deg_one_unique_clause hb_deg hcB hin hclB hb_cl)
              have h1a : c.1 ≠ a := fun h => hna (Or.inl h.symm)
              have h1b : c.1 ≠ b := fun h => hnb (Or.inl h.symm)
              have h2a : c.2.1 ≠ a := fun h => hna (Or.inr (Or.inl h.symm))
              have h2b : c.2.1 ≠ b := fun h => hnb (Or.inr (Or.inl h.symm))
              have h3a : c.2.2 ≠ a := fun h => hna (Or.inr (Or.inr h.symm))
              have h3b : c.2.2 ≠ b := fun h => hnb (Or.inr (Or.inr h.symm))
              have hc := hx'B' c hcB'
              unfold Clause1in3 at hc ⊢
              simp only [x, setVar, h1a, h1b, h2a, h2b, h3a, h3b, ↓reduceIte]
              exact hc
      · -- Not Case 1: every clause in B has at most 1 variable in W1
        have hLe1 : ∀ cl ∈ B, (W1.filter (fun v => inClauseB v cl)).length ≤ 1 := by
          intro cl hclB
          exact Nat.le_of_not_lt (fun hgt => hCase1 ⟨cl, hclB, hgt⟩)
        let B1 := B.filter (fun cl => (W1.filter (fun v => inClauseB v cl)).length == 1)
        let B0 := B.filter (fun cl => !((W1.filter (fun v => inClauseB v cl)).length == 1))
        -- Check Case 2: some w ∈ W2 appears in NO clause of B0
        by_cases hCase2 : ∃ w ∈ W2, ∀ cl ∈ B0, ¬ inClause w cl
        · rcases hCase2 with ⟨w, hwW2, hw_not_B0⟩
          have hwW : w ∈ W := (List.mem_filter.mp hwW2).1
          have hw_deg_ne1 : clauseDeg B w ≠ 1 := by
            have h := (List.mem_filter.mp hwW2).2
            simp at h
            exact h
          have hw_deg_ge1 : 1 ≤ clauseDeg B w := deg_pos_of_mem_freeVars B U w hwW
          have hw_deg_ge2 : 2 ≤ clauseDeg B w := by omega
          have hw_notU : w ∉ U := ((mem_freeVars w B U).mp hwW).2
          -- Split B into Bw (clauses containing w) and B' (clauses not containing w)
          let Bw := B.filter (fun cl => inClauseB w cl)
          let B' := B.filter (fun cl => !inClauseB w cl)
          have hBlen_split : B.length = Bw.length + B'.length :=
            length_filter_split B (fun cl => inClauseB w cl)
          have hBlen : B.length ≤ n + 1 := hlen
          have hBw_pos : 2 ≤ Bw.length := hw_deg_ge2
          have hB'len : B'.length ≤ n := by omega
          have hB'nd : B'.Nodup := hNodup.filter _
          have hB'sub : ∀ c ∈ B', c ∈ B := fun c hc => (List.mem_filter.mp hc).1
          have hB'dist : AllDistinctVars B' := fun c hc => hDist c (hB'sub c hc)
          have hB'exp : Expansion18 B' U := fun B'' hnd'' hsub'' hne'' =>
            hExp B'' hnd'' (fun c hc => hB'sub c (hsub'' c hc)) hne''
          have ⟨x', hx'U, hx'B'⟩ := ih B' hB'len U hB'nd hB'dist hB'exp x0
          -- Every clause cl ∈ Bw is in B1 (has a unique free deg-1 variable d_cl ∈ W1)
          have hBw_in_B1 : ∀ cl ∈ Bw, (W1.filter (fun v => inClauseB v cl)).length = 1 := by
            intro cl hclBw
            have hclB : cl ∈ B := (List.mem_filter.mp hclBw).1
            have hwcl : inClause w cl := (inClauseB_eq_true w cl).mp (List.mem_filter.mp hclBw).2
            exact Classical.byContradiction fun hne1 =>
              hw_not_B0 cl (List.mem_filter.mpr ⟨hclB, by simp [hne1]⟩) hwcl
          -- Define x: set w ↦ false; for each v ∈ W1 occurring in some cl ∈ Bw, set v ↦ !(x' (thirdVar cl w v)); else x' v
          let x : Nat → Bool := fun v =>
            if v == w then false
            else if !U.contains v && clauseDeg B v == 1 then
              match Bw.find? (fun cl => inClauseB v cl) with
              | some cl => !(x' (thirdVar cl w v))
              | none => x' v
            else x' v
          refine ⟨x, ?_, ?_⟩
          · -- Agrees with x0 on U
            intro u huU
            have huw : u ≠ w := fun h => hw_notU (h ▸ huU)
            have hcu : U.contains u = true := List.contains_iff_mem.mpr huU
            change (if (u == w) = true then false
              else if (!U.contains u && clauseDeg B u == 1) = true then _ else x' u) = x0 u
            rw [beq_false_of_ne huw, hcu]
            simp [hx'U u huU]
          · -- Satisfies every clause in B
            intro cl hclB
            by_cases hwcl : inClause w cl
            · -- cl ∈ Bw
              have hclBw : cl ∈ Bw :=
                List.mem_filter.mpr ⟨hclB, (inClauseB_eq_true w cl).mpr hwcl⟩
              have hlen1 := hBw_in_B1 cl hclBw
              match hflt : W1.filter (fun v => inClauseB v cl) with
              | [] => rw [hflt] at hlen1; simp at hlen1
              | _ :: _ :: _ => rw [hflt] at hlen1; simp at hlen1
              | [d] =>
                have hd_flt : d ∈ W1.filter (fun v => inClauseB v cl) := by rw [hflt]; simp
                have hdW1 : d ∈ W1 := (List.mem_filter.mp hd_flt).1
                have hd_cl : inClause d cl := (inClauseB_eq_true d cl).mp (List.mem_filter.mp hd_flt).2
                have hdW : d ∈ W := (List.mem_filter.mp hdW1).1
                have hd_deg : clauseDeg B d = 1 := beq_iff_eq.mp (List.mem_filter.mp hdW1).2
                have hd_notU : d ∉ U := ((mem_freeVars d B U).mp hdW).2
                have hdw : d ≠ w := by
                  intro h; subst h; omega
                let a := thirdVar cl w d
                have ⟨ha_cl, haw, had⟩ := thirdVar_spec cl (hDist cl hclB) hwcl hd_cl hdw.symm
                have hxw : x w = false := by simp [x]
                have hfind_d : Bw.find? (fun c => inClauseB d c) = some cl := by
                  cases hf : Bw.find? (fun c => inClauseB d c) with
                  | none =>
                    exfalso
                    have hnone := List.find?_eq_none.mp hf cl hclBw
                    exact hnone ((inClauseB_eq_true d cl).mpr hd_cl)
                  | some cl' =>
                    have hcl'Bw : cl' ∈ Bw := List.mem_of_find?_eq_some hf
                    have hcl'B : cl' ∈ B := (List.mem_filter.mp hcl'Bw).1
                    have hd_cl' : inClause d cl' :=
                      (inClauseB_eq_true d cl').mp (List.find?_some hf)
                    have heq : cl' = cl :=
                      deg_one_unique_clause hd_deg hcl'B hd_cl' hclB hd_cl
                    rw [heq]
                have hxd : x d = !(x' a) := by
                  have hcd : U.contains d = false := by
                    cases hc : U.contains d with
                    | false => rfl
                    | true => exact False.elim (hd_notU (List.contains_iff_mem.mp hc))
                  change (if (d == w) = true then false
                    else if (!U.contains d && clauseDeg B d == 1) = true then
                      match Bw.find? (fun c => inClauseB d c) with
                      | some c => !(x' (thirdVar c w d))
                      | none => x' d
                    else x' d) = !(x' a)
                  rw [beq_false_of_ne hdw, hcd, hd_deg, hfind_d]
                  rfl
                have hxa : x a = x' a := by
                  have hnot_guard : (!U.contains a && clauseDeg B a == 1) = false := by
                    cases hb : (!U.contains a && clauseDeg B a == 1) with
                    | false => rfl
                    | true =>
                      exfalso
                      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
                      have ha_notU : a ∉ U := fun h => by
                        have := List.contains_iff_mem.mpr h
                        rw [hb.1] at this; cases this
                      have haW : a ∈ W := (mem_freeVars a B U).mpr ⟨⟨cl, hclB, ha_cl⟩, ha_notU⟩
                      have haW1 : a ∈ W1 := List.mem_filter.mpr ⟨haW, by simp [hb.2]⟩
                      have ha_flt : a ∈ W1.filter (fun v => inClauseB v cl) :=
                        List.mem_filter.mpr ⟨haW1, (inClauseB_eq_true a cl).mpr ha_cl⟩
                      rw [hflt, List.mem_singleton] at ha_flt
                      exact had ha_flt
                  change (if (a == w) = true then false
                    else if (!U.contains a && clauseDeg B a == 1) = true then _ else x' a) = x' a
                  rw [beq_false_of_ne haw, hnot_guard]
                  rfl
                apply clause1in3_of_perm x cl (hDist cl hclB) hwcl hd_cl ha_cl hdw.symm haw.symm had.symm
                rw [hxw, hxd, hxa]
                cases x' a <;> rfl
            · -- cl ∈ B'
              have hclB' : cl ∈ B' := by
                apply List.mem_filter.mpr
                refine ⟨hclB, ?_⟩
                simp [(inClauseB_eq_false w cl).mpr hwcl]
              have hx_eq_x' : ∀ v, inClause v cl → x v = x' v := by
                intro v hvcl
                have hvw : v ≠ w := fun h => hwcl (h ▸ hvcl)
                change (if (v == w) = true then false
                  else if (!U.contains v && clauseDeg B v == 1) = true then
                    match Bw.find? (fun c => inClauseB v c) with
                    | some c => !(x' (thirdVar c w v))
                    | none => x' v
                  else x' v) = x' v
                rw [beq_false_of_ne hvw]
                cases hguard : (!U.contains v && clauseDeg B v == 1) with
                | false => rfl
                | true =>
                  have hvdeg : clauseDeg B v = 1 := by
                    simp only [Bool.and_eq_true, beq_iff_eq] at hguard
                    exact hguard.2
                  have hnone : Bw.find? (fun c => inClauseB v c) = none := by
                    apply List.find?_eq_none.mpr
                    intro c hcBw hv_c
                    have hcB : c ∈ B := (List.mem_filter.mp hcBw).1
                    have hwc : inClause w c := (inClauseB_eq_true w c).mp (List.mem_filter.mp hcBw).2
                    have hvc : inClause v c := (inClauseB_eq_true v c).mp hv_c
                    have heq : c = cl := deg_one_unique_clause hvdeg hcB hvc hclB hvcl
                    exact hwcl (heq ▸ hwc)
                  simp only [Bool.false_eq_true, ↓reduceIte, hnone]
              have h1 := hx_eq_x' cl.1 (Or.inl rfl)
              have h2 := hx_eq_x' cl.2.1 (Or.inr (Or.inl rfl))
              have h3 := hx_eq_x' cl.2.2 (Or.inr (Or.inr rfl))
              have hc := hx'B' cl hclB'
              unfold Clause1in3 at hc ⊢
              rw [h1, h2, h3]
              exact hc
        · -- Neither Case 1 nor Case 2: derive 5 * |W| ≤ 9 * |B|, contradicting Expansion18!
          have hExpB : 5 * W.length > 9 * B.length := hExp B hNodup (fun _ h => h) hBne
          have hW_split : W.length = W1.length + W2.length :=
            length_filter_split W (fun v => clauseDeg B v == 1)
          have hB_split : B.length = B1.length + B0.length :=
            length_filter_split B (fun cl => (W1.filter (fun v => inClauseB v cl)).length == 1)
          -- Bound 1: W1.length + 2 * W2.length ≤ 3 * B.length
          have hSum_le : (W.map (fun v => clauseDeg B v)).sum ≤ 3 * B.length :=
            sum_deg_le_three_mul W hWnd B
          have hSum_split : (W.map (fun v => clauseDeg B v)).sum =
              (W1.map (fun v => clauseDeg B v)).sum + (W2.map (fun v => clauseDeg B v)).sum :=
            sum_map_filter_split W (fun v => clauseDeg B v == 1) (fun v => clauseDeg B v)
          have hW1_sum : (W1.map (fun v => clauseDeg B v)).sum = W1.length := by
            have h1 : ∀ v ∈ W1, clauseDeg B v = 1 := fun v hv =>
              beq_iff_eq.mp (List.mem_filter.mp hv).2
            have heq : W1.map (fun v => clauseDeg B v) = W1.map (fun _ => 1) := by
              apply List.map_congr_left
              intro v hv
              exact h1 v hv
            rw [heq, sum_map_const]
            omega
          have hW2_sum : 2 * W2.length ≤ (W2.map (fun v => clauseDeg B v)).sum := by
            have h2 : ∀ v ∈ W2, 2 ≤ clauseDeg B v := by
              intro v hv
              have hvW : v ∈ W := (List.mem_filter.mp hv).1
              have hne1 : clauseDeg B v ≠ 1 := by
                have h := (List.mem_filter.mp hv).2
                simp at h; exact h
              have hge1 := deg_pos_of_mem_freeVars B U v hvW
              omega
            have hle := sum_map_le W2 (fun _ => 2) (fun v => clauseDeg B v) h2
            rw [sum_map_const] at hle
            exact hle
          have hBound1 : W1.length + 2 * W2.length ≤ 3 * B.length := by
            rw [hSum_split, hW1_sum] at hSum_le
            omega
          -- Bound 2: W1.length = B1.length
          have hBound2 : W1.length = B1.length := by
            have hdc := double_count_incidences W1 B
            rw [hW1_sum] at hdc
            have hB1_sum : (B1.map (fun cl => (W1.filter (fun v => inClauseB v cl)).length)).sum = B1.length := by
              have heq : B1.map (fun cl => (W1.filter (fun v => inClauseB v cl)).length) =
                  B1.map (fun _ => 1) := by
                apply List.map_congr_left
                intro cl hcl
                exact beq_iff_eq.mp (List.mem_filter.mp hcl).2
              rw [heq, sum_map_const]
              omega
            have hB0_sum : (B0.map (fun cl => (W1.filter (fun v => inClauseB v cl)).length)).sum = 0 := by
              have heq : B0.map (fun cl => (W1.filter (fun v => inClauseB v cl)).length) =
                  B0.map (fun _ => 0) := by
                apply List.map_congr_left
                intro cl hcl
                have hclB : cl ∈ B := (List.mem_filter.mp hcl).1
                have hne1 : (W1.filter (fun v => inClauseB v cl)).length ≠ 1 := by
                  have h := (List.mem_filter.mp hcl).2
                  simp at h; exact h
                have hle1 := hLe1 cl hclB
                omega
              rw [heq, sum_map_const]
              omega
            have hsplit_any : ∀ (l : Formula1in3) (p : Nat × Nat × Nat → Bool) (f : Nat × Nat × Nat → Nat),
                (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun a => !p a)).map f).sum := by
              intro l p f
              induction l with
              | nil => simp
              | cons a as ihl =>
                cases hp : p a <;> simp [hp, ihl] <;> omega
            rw [hsplit_any B (fun cl => (W1.filter (fun v => inClauseB v cl)).length == 1)] at hdc
            rw [hB1_sum, hB0_sum] at hdc
            omega
          -- Bound 3: W2.length ≤ 3 * B0.length
          have hBound3 : W2.length ≤ 3 * B0.length := by
            have hsub : ∀ w ∈ W2, w ∈ formulaVars B0 := by
              intro w hw
              rw [mem_formulaVars]
              exact Classical.byContradiction fun hnone =>
                hCase2 ⟨w, hw, fun cl hcl hin => hnone ⟨cl, hcl, hin⟩⟩
            have h1 := length_nodup_le_of_subset W2 (formulaVars B0) hW2nd hsub
            have h2 := length_formulaVars_le B0
            omega
          -- Arithmetic contradiction: 5 * |W| ≤ 9 * |B| vs 5 * |W| > 9 * |B|
          omega

/-- **The 1.8 Extension Lemma (Combinatorial Core):**
    If `B` is a duplicate-free list of distinct-variable 1-in-3 clauses satisfying the
    1.8 expansion condition `5 * |V(B') \ U| > 9 * |B'|` for all nonempty `B' ⊆ B`,
    then every Boolean assignment `x0` on `U` extends to a 1-in-3 satisfying assignment of `B`. -/
theorem extension_lemma_1_8 (B : Formula1in3) (U : List Nat)
    (hNodup : B.Nodup)
    (hDist : AllDistinctVars B)
    (hExp : Expansion18 B U)
    (x0 : Nat → Bool) :
    ∃ x : Nat → Bool, (∀ u ∈ U, x u = x0 u) ∧ SatisfiesFormula B x :=
  extension_lemma_1_8_aux B.length B (Nat.le_refl _) U hNodup hDist hExp x0

end Monotone1in3
