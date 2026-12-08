import Monotone1in3Layer3.Semantics
import Monotone1in3Layer3.F2AndGadgets
import Monotone1in3Layer3.BlindnessLemmas

/-!
# $\Lambda^2(V)$ Odd-Boundary Bilinear Form Identity

Pure Lean 4 (zero Mathlib, zero `sorry`, zero custom axioms) formalization of the
$\mathbb{F}_2$ alternating bilinear form identity underlying the $\mathrm{PC}_2(\mathbb{F}_2)$
$\Lambda^2(V)$ obstruction criterion:
$$\sum_{C \in S} \omega_C(z, z') \equiv \sum_{v \in \partial_{\mathrm{odd}}(S)} z_v z'_v \pmod 2$$
for all $z, z' \in \ker(L(F))$ and any subformula $S \subseteq F$, together with
alternating/symmetry/bilinearity properties, the odd-boundary even-weight corollary,
total-isotropy equivalence on subspaces $W \subseteq \ker(L(S))$, Eulerian vanishing
when $\partial_{\mathrm{odd}}(S) = \emptyset$, and exact equivalence with `clauseDeg`
under `AllDistinctVars`.
-/

namespace Monotone1in3

/-! ## 1. Homogeneous $\mathbb{F}_2$ Kernel `InKerL` -/

/-- Homogeneous $\mathbb{F}_2$ parity kernel `z ∈ ker(L(F))`:
    `z_a ⊕ z_b ⊕ z_c = false` for every clause `(a, b, c) ∈ F`. -/
def InKerL (F : Formula1in3) (z : Nat → Bool) : Prop :=
  ∀ cl ∈ F, SatisfiesF2 z ⟨[cl.1, cl.2.1, cl.2.2], false⟩

private theorem xor3_false_iff_assoc (a b c : Bool) :
    xor a (xor b (xor c false)) = false ↔ xor (xor a b) c = false := by
  cases a <;> cases b <;> cases c <;> rfl

theorem inKerL_iff (F : Formula1in3) (z : Nat → Bool) :
    InKerL F z ↔ ∀ cl ∈ F, xor (xor (z cl.1) (z cl.2.1)) (z cl.2.2) = false := by
  constructor
  · intro h cl hcl
    have hc := h cl hcl
    simp only [SatisfiesF2, evalF2] at hc
    exact (xor3_false_iff_assoc (z cl.1) (z cl.2.1) (z cl.2.2)).mp hc
  · intro h cl hcl
    have hc := h cl hcl
    simp only [SatisfiesF2, evalF2]
    exact (xor3_false_iff_assoc (z cl.1) (z cl.2.1) (z cl.2.2)).mpr hc

theorem inKerL_subset {F S : Formula1in3} (hSub : ∀ cl ∈ S, cl ∈ F)
    {z : Nat → Bool} (hz : InKerL F z) : InKerL S z :=
  fun cl hcl => hz cl (hSub cl hcl)

private theorem xor_of_xor3_true (a b c a' b' c' : Bool)
    (h : xor (xor a b) c = true) (h' : xor (xor a' b') c' = true) :
    xor (xor (xor a a') (xor b b')) (xor c c') = false := by
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> simp_all

theorem inKerL_xor_of_satisfiesFormulaF2 (F : Formula1in3) (x y : Nat → Bool)
    (hx : SatisfiesFormulaF2 F x) (hy : SatisfiesFormulaF2 F y) :
    InKerL F (fun v => xor (x v) (y v)) := by
  rw [inKerL_iff]
  intro cl hcl
  exact xor_of_xor3_true (x cl.1) (x cl.2.1) (x cl.2.2)
    (y cl.1) (y cl.2.1) (y cl.2.2) (hx cl hcl) (hy cl hcl)

theorem inKerL_xor_of_satisfiesFormula (F : Formula1in3) (x y : Nat → Bool)
    (hx : SatisfiesFormula F x) (hy : SatisfiesFormula F y) :
    InKerL F (fun v => xor (x v) (y v)) :=
  inKerL_xor_of_satisfiesFormulaF2 F x y
    (satisfies_formula_to_f2 F x hx) (satisfies_formula_to_f2 F y hy)

/-! ## 2. Alternating 2-Form `omegaClause` & Finite Sum `sumOmega` -/

/-- Alternating $\mathbb{F}_2$ bilinear 2-form on clause `(a, b, c)`:
    `ω_C(z, z') = (z_a ∧ z'_b) ⊕ (z_b ∧ z'_a)`. -/
def omegaClause (cl : Nat × Nat × Nat) (z z' : Nat → Bool) : Bool :=
  xor (z cl.1 && z' cl.2.1) (z cl.2.1 && z' cl.1)

/-- Alternating property on a single clause: `ω_C(z, z) = false`. -/
theorem omega_clause_self_false (cl : Nat × Nat × Nat) (z : Nat → Bool) :
    omegaClause cl z z = false := by
  simp only [omegaClause]
  cases z cl.1 <;> cases z cl.2.1 <;> rfl

/-- Symmetry over $\mathbb{F}_2$: `ω_C(z, z') = ω_C(z', z)`. -/
theorem omega_clause_symm (cl : Nat × Nat × Nat) (z z' : Nat → Bool) :
    omegaClause cl z z' = omegaClause cl z' z := by
  simp only [omegaClause]
  cases z cl.1 <;> cases z cl.2.1 <;> cases z' cl.1 <;> cases z' cl.2.1 <;> rfl

theorem omega_clause_xor_left (cl : Nat × Nat × Nat) (z1 z2 z' : Nat → Bool) :
    omegaClause cl (fun v => xor (z1 v) (z2 v)) z' =
      xor (omegaClause cl z1 z') (omegaClause cl z2 z') := by
  simp only [omegaClause]
  cases z1 cl.1 <;> cases z1 cl.2.1 <;> cases z2 cl.1 <;> cases z2 cl.2.1 <;>
  cases z' cl.1 <;> cases z' cl.2.1 <;> rfl

private theorem omega_bool_identity (a b c a' b' c' : Bool)
    (h : xor a (xor b (xor c false)) = false)
    (h' : xor a' (xor b' (xor c' false)) = false) :
    xor (a && b') (b && a') = xor (a && a') (xor (b && b') (c && c')) := by
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> simp_all

/-- **Single-Clause Identity:** for `z, z' ∈ ker(L({cl}))`,
    `ω_cl(z, z') = (z_a ∧ z'_a) ⊕ (z_b ∧ z'_b) ⊕ (z_c ∧ z'_c)`. -/
theorem omega_clause_identity (cl : Nat × Nat × Nat) (z z' : Nat → Bool)
    (hz : SatisfiesF2 z ⟨[cl.1, cl.2.1, cl.2.2], false⟩)
    (hz' : SatisfiesF2 z' ⟨[cl.1, cl.2.1, cl.2.2], false⟩) :
    omegaClause cl z z' =
      xor (z cl.1 && z' cl.1) (xor (z cl.2.1 && z' cl.2.1) (z cl.2.2 && z' cl.2.2)) := by
  simp only [SatisfiesF2, evalF2] at hz hz'
  exact omega_bool_identity (z cl.1) (z cl.2.1) (z cl.2.2)
    (z' cl.1) (z' cl.2.1) (z' cl.2.2) hz hz'

/-- $\mathbb{F}_2$ sum `∑_{C ∈ S} ω_C(z, z')` over a formula list `S`. -/
def sumOmega (S : Formula1in3) (z z' : Nat → Bool) : Bool :=
  match S with
  | [] => false
  | cl :: rest => xor (omegaClause cl z z') (sumOmega rest z z')

private theorem xor_four_comm (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem sumOmega_self_false (S : Formula1in3) (z : Nat → Bool) :
    sumOmega S z z = false := by
  induction S with
  | nil => rfl
  | cons cl rest ih =>
    simp only [sumOmega, omega_clause_self_false, ih]
    rfl

theorem sumOmega_symm (S : Formula1in3) (z z' : Nat → Bool) :
    sumOmega S z z' = sumOmega S z' z := by
  induction S with
  | nil => rfl
  | cons cl rest ih => simp only [sumOmega, omega_clause_symm, ih]

theorem sumOmega_xor_left (S : Formula1in3) (z1 z2 z' : Nat → Bool) :
    sumOmega S (fun v => xor (z1 v) (z2 v)) z' =
      xor (sumOmega S z1 z') (sumOmega S z2 z') := by
  induction S with
  | nil => rfl
  | cons cl rest ih =>
    simp only [sumOmega, omega_clause_xor_left, ih]
    exact xor_four_comm _ _ _ _

theorem sumOmega_xor_right (S : Formula1in3) (z z1' z2' : Nat → Bool) :
    sumOmega S z (fun v => xor (z1' v) (z2' v)) =
      xor (sumOmega S z z1') (sumOmega S z z2') := by
  rw [sumOmega_symm, sumOmega_xor_left, sumOmega_symm S z1' z, sumOmega_symm S z2' z]

/-! ## 3. Odd Boundary `oddBoundary` & Vertex XOR Algebra -/

/-- XOR sum `⨁_{v ∈ V} f v` over a list of variable indices. -/
def xorSum (V : List Nat) (f : Nat → Bool) : Bool :=
  match V with
  | [] => false
  | v :: vs => xor (f v) (xorSum vs f)

private theorem xorSum_false (V : List Nat) :
    xorSum V (fun _ => false) = false := by
  induction V with
  | nil => rfl
  | cons _ vs ih => simp [xorSum, ih]

private theorem xorSum_congr (V : List Nat) {f g : Nat → Bool}
    (h : ∀ v, f v = g v) :
    xorSum V f = xorSum V g := by
  induction V with
  | nil => rfl
  | cons v vs ih => simp [xorSum, h v, ih]

private theorem xorSum_xor (V : List Nat) (f g : Nat → Bool) :
    xorSum V (fun v => xor (f v) (g v)) = xor (xorSum V f) (xorSum V g) := by
  induction V with
  | nil => rfl
  | cons v vs ih =>
    simp only [xorSum, ih]
    exact xor_four_comm _ _ _ _

private theorem xorSum_filter (V : List Nat) (p : Nat → Bool) (f : Nat → Bool) :
    xorSum (V.filter p) f = xorSum V (fun v => if p v then f v else false) := by
  induction V with
  | nil => rfl
  | cons v vs ih =>
    cases hp : p v <;> simp [xorSum, hp, ih]

private theorem xorSum_indicator_not_mem (V : List Nat) (u : Nat) (hu : u ∉ V)
    (f : Nat → Bool) :
    xorSum V (fun v => if u == v then f v else false) = false := by
  induction V with
  | nil => rfl
  | cons x xs ih =>
    have hne : u ≠ x := fun h => by subst h; exact hu List.mem_cons_self
    have hxs : u ∉ xs := fun h => hu (List.mem_cons_of_mem _ h)
    have hbeq : (u == x) = false := beq_false_of_ne hne
    simp only [xorSum, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, ih hxs]

private theorem xorSum_indicator_mem (V : List Nat) (hnd : V.Nodup) (u : Nat)
    (hu : u ∈ V) (f : Nat → Bool) :
    xorSum V (fun v => if u == v then f v else false) = f u := by
  induction V with
  | nil => simp at hu
  | cons x xs ih =>
    have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    by_cases hux : u = x
    · subst hux
      have hself : (u == u) = true := beq_iff_eq.mpr rfl
      have hrest := xorSum_indicator_not_mem xs u hx_not f
      simp only [xorSum, hself, ↓reduceIte, hrest, Bool.xor_false]
    · have hbeq : (u == x) = false := beq_false_of_ne hux
      have huxs : u ∈ xs := by
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact False.elim (hux rfl)
        · exact hmem
      simp only [xorSum, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, ih hnd_xs huxs]

/-- Mod-2 occurrence parity of variable `v` in a single clause `cl = (a, b, c)`. -/
def clauseOccParity (cl : Nat × Nat × Nat) (v : Nat) : Bool :=
  xor (xor (cl.1 == v) (cl.2.1 == v)) (cl.2.2 == v)

/-- Mod-2 occurrence parity (degree mod 2) of variable `v` in subformula `S`. -/
def oddDegBool (S : Formula1in3) (v : Nat) : Bool :=
  match S with
  | [] => false
  | cl :: rest => xor (clauseOccParity cl v) (oddDegBool rest v)

/-- Odd boundary `∂_odd(S)`: duplicate-free list of variables occurring an odd number of times in `S`. -/
def oddBoundary (S : Formula1in3) : List Nat :=
  (formulaVars S).filter (oddDegBool S)

theorem nodup_oddBoundary (S : Formula1in3) : (oddBoundary S).Nodup :=
  (nodup_formulaVars S).filter _

private theorem oddDegBool_false_of_not_mem (S : Formula1in3) (v : Nat)
    (hv : ∀ cl ∈ S, ¬ inClause v cl) : oddDegBool S v = false := by
  induction S with
  | nil => rfl
  | cons cl rest ih =>
    have hcl : ¬ inClause v cl := hv cl List.mem_cons_self
    have h1 : (cl.1 == v) = false := beq_false_of_ne (fun h => hcl (Or.inl h.symm))
    have h2 : (cl.2.1 == v) = false := beq_false_of_ne (fun h => hcl (Or.inr (Or.inl h.symm)))
    have h3 : (cl.2.2 == v) = false := beq_false_of_ne (fun h => hcl (Or.inr (Or.inr h.symm)))
    have hrest : oddDegBool rest v = false := ih (fun c hc => hv c (List.mem_cons_of_mem _ hc))
    simp [oddDegBool, clauseOccParity, h1, h2, h3, hrest]

theorem mem_oddBoundary (S : Formula1in3) (v : Nat) :
    v ∈ oddBoundary S ↔ oddDegBool S v = true := by
  unfold oddBoundary
  rw [List.mem_filter]
  constructor
  · intro h
    exact h.2
  · intro hodd
    refine ⟨?_, hodd⟩
    by_cases hv : ∃ cl ∈ S, inClause v cl
    · exact (mem_formulaVars v S).mpr hv
    · have hfalse : oddDegBool S v = false :=
        oddDegBool_false_of_not_mem S v (fun cl hcl hmem => hv ⟨cl, hcl, hmem⟩)
      rw [hfalse] at hodd
      cases hodd

private theorem if_xor3_eq (b1 b2 b3 g : Bool) :
    (if xor (xor b1 b2) b3 then g else false) =
      xor (if b1 then g else false) (xor (if b2 then g else false) (if b3 then g else false)) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases g <;> rfl

private theorem if_xor2_eq (b1 b2 g : Bool) :
    (if xor b1 b2 then g else false) =
      xor (if b1 then g else false) (if b2 then g else false) := by
  cases b1 <;> cases b2 <;> cases g <;> rfl

private theorem xorSum_clauseOccParity (V : List Nat) (hnd : V.Nodup)
    (cl : Nat × Nat × Nat) (h1 : cl.1 ∈ V) (h2 : cl.2.1 ∈ V) (h3 : cl.2.2 ∈ V)
    (g : Nat → Bool) :
    xorSum V (fun v => if clauseOccParity cl v then g v else false) =
      xor (g cl.1) (xor (g cl.2.1) (g cl.2.2)) := by
  have hsplit : ∀ v,
      (if clauseOccParity cl v then g v else false) =
      xor (if cl.1 == v then g v else false)
          (xor (if cl.2.1 == v then g v else false) (if cl.2.2 == v then g v else false)) := by
    intro v
    simp only [clauseOccParity]
    exact if_xor3_eq _ _ _ _
  rw [xorSum_congr V hsplit, xorSum_xor, xorSum_xor]
  rw [xorSum_indicator_mem V hnd cl.1 h1 g]
  rw [xorSum_indicator_mem V hnd cl.2.1 h2 g]
  rw [xorSum_indicator_mem V hnd cl.2.2 h3 g]

private theorem xorSum_oddDegBool_eq_sumOmega (V : List Nat) (hnd : V.Nodup)
    (S : Formula1in3) (hV : ∀ cl ∈ S, cl.1 ∈ V ∧ cl.2.1 ∈ V ∧ cl.2.2 ∈ V)
    (z z' : Nat → Bool) (hz : InKerL S z) (hz' : InKerL S z') :
    sumOmega S z z' = xorSum V (fun v => if oddDegBool S v then (z v && z' v) else false) := by
  induction S with
  | nil =>
    simp only [sumOmega, oddDegBool, Bool.false_eq_true, ↓reduceIte]
    exact (xorSum_false V).symm
  | cons cl rest ih =>
    have hclV := hV cl List.mem_cons_self
    have hrestV : ∀ c ∈ rest, c.1 ∈ V ∧ c.2.1 ∈ V ∧ c.2.2 ∈ V :=
      fun c hc => hV c (List.mem_cons_of_mem _ hc)
    have hcl_z := hz cl List.mem_cons_self
    have hcl_z' := hz' cl List.mem_cons_self
    have hrest_z : InKerL rest z := inKerL_subset (fun _ hc => List.mem_cons_of_mem _ hc) hz
    have hrest_z' : InKerL rest z' := inKerL_subset (fun _ hc => List.mem_cons_of_mem _ hc) hz'
    have homega := omega_clause_identity cl z z' hcl_z hcl_z'
    have hcl_xor := xorSum_clauseOccParity V hnd cl hclV.1 hclV.2.1 hclV.2.2 (fun v => z v && z' v)
    have hih := ih hrestV hrest_z hrest_z'
    have hsplit : ∀ v,
        (if oddDegBool (cl :: rest) v then (z v && z' v) else false) =
        xor (if clauseOccParity cl v then (z v && z' v) else false)
            (if oddDegBool rest v then (z v && z' v) else false) := by
      intro v
      simp only [oddDegBool]
      exact if_xor2_eq _ _ _
    simp only [sumOmega]
    rw [homega, ← hcl_xor, hih, ← xorSum_xor]
    exact (xorSum_congr V hsplit).symm

/-! ## 4. Main Odd-Boundary Bilinear Identity & Corollaries -/

/-- **Main Theorem (Boolean XOR Form):**
    For any `S : Formula1in3` and `z, z' ∈ ker(L(S))`,
    `∑_{C ∈ S} ω_C(z, z') = ⨁_{v ∈ ∂_odd(S)} (z_v ∧ z'_v)`. -/
theorem odd_boundary_bilinear_identity (S : Formula1in3) (z z' : Nat → Bool)
    (hz : InKerL S z) (hz' : InKerL S z') :
    sumOmega S z z' = xorSum (oddBoundary S) (fun v => z v && z' v) := by
  rw [oddBoundary, xorSum_filter]
  apply xorSum_oddDegBool_eq_sumOmega (formulaVars S) (nodup_formulaVars S) S _ z z' hz hz'
  intro cl hcl
  refine ⟨(mem_formulaVars cl.1 S).mpr ⟨cl, hcl, Or.inl rfl⟩,
    (mem_formulaVars cl.2.1 S).mpr ⟨cl, hcl, Or.inr (Or.inl rfl)⟩,
    (mem_formulaVars cl.2.2 S).mpr ⟨cl, hcl, Or.inr (Or.inr rfl)⟩⟩

private theorem bit_xor (a b : Bool) : bit (xor a b) = (bit a + bit b) % 2 := by
  cases a <;> cases b <;> rfl

private theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> rfl

private theorem sumOmega_mod_two (S : Formula1in3) (z z' : Nat → Bool) :
    (S.map (fun cl => bit (omegaClause cl z z'))).sum % 2 = bit (sumOmega S z z') := by
  induction S with
  | nil => rfl
  | cons cl rest ih =>
    simp only [List.map_cons, List.sum_cons, sumOmega, bit_xor]
    omega

private theorem xorSum_mod_two (V : List Nat) (z z' : Nat → Bool) :
    (V.map (fun v => bit (z v) * bit (z' v))).sum % 2 =
      bit (xorSum V (fun v => z v && z' v)) := by
  induction V with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, xorSum, bit_xor, bit_and]
    omega

/-- **Main Theorem (`Nat` mod 2 Form):**
    `∑_{C ∈ S} ω_C(z, z') ≡ ∑_{v ∈ ∂_odd(S)} z_v z'_v (mod 2)`. -/
theorem odd_boundary_bilinear_identity_mod2 (S : Formula1in3) (z z' : Nat → Bool)
    (hz : InKerL S z) (hz' : InKerL S z') :
    (S.map (fun cl => bit (omegaClause cl z z'))).sum % 2 =
      ((oddBoundary S).map (fun v => bit (z v) * bit (z' v))).sum % 2 := by
  rw [sumOmega_mod_two, xorSum_mod_two, odd_boundary_bilinear_identity S z z' hz hz']

/-- **Subformula Corollary (Boolean XOR Form):**
    For any `F`, any subformula `S ⊆ F`, and `z, z' ∈ ker(L(F))`,
    `sumOmega S z z' = xorSum (oddBoundary S) (fun v => z v && z' v)`. -/
theorem odd_boundary_bilinear_identity_subformula (F S : Formula1in3)
    (hSub : ∀ cl ∈ S, cl ∈ F) (z z' : Nat → Bool)
    (hz : InKerL F z) (hz' : InKerL F z') :
    sumOmega S z z' = xorSum (oddBoundary S) (fun v => z v && z' v) :=
  odd_boundary_bilinear_identity S z z' (inKerL_subset hSub hz) (inKerL_subset hSub hz')

/-- **Subformula Corollary (`Nat` mod 2 Form):** -/
theorem odd_boundary_bilinear_identity_subformula_mod2 (F S : Formula1in3)
    (hSub : ∀ cl ∈ S, cl ∈ F) (z z' : Nat → Bool)
    (hz : InKerL F z) (hz' : InKerL F z') :
    (S.map (fun cl => bit (omegaClause cl z z'))).sum % 2 =
      ((oddBoundary S).map (fun v => bit (z v) * bit (z' v))).sum % 2 :=
  odd_boundary_bilinear_identity_mod2 S z z' (inKerL_subset hSub hz) (inKerL_subset hSub hz')

/-- **Eulerian Vanishing Corollary:**
    If `∂_odd(S) = []`, then `∑_{C ∈ S} ω_C(z, z') = false` on `ker(L(F))`. -/
theorem odd_boundary_empty_sumOmega_false (F S : Formula1in3)
    (hSub : ∀ cl ∈ S, cl ∈ F) (hEmpty : oddBoundary S = [])
    (z z' : Nat → Bool) (hz : InKerL F z) (hz' : InKerL F z') :
    sumOmega S z z' = false := by
  rw [odd_boundary_bilinear_identity_subformula F S hSub z z' hz hz', hEmpty]
  rfl

/-- **Odd-Boundary Even-Weight Corollary:**
    For every `z ∈ ker(L(S))`, the projection of `z` onto `∂_odd(S)` has even Hamming weight:
    `⨁_{v ∈ ∂_odd(S)} z_v = false`. -/
theorem odd_boundary_even_weight (S : Formula1in3) (z : Nat → Bool)
    (hz : InKerL S z) :
    xorSum (oddBoundary S) z = false := by
  have hid := odd_boundary_bilinear_identity S z z hz hz
  rw [sumOmega_self_false] at hid
  have hcongr : xorSum (oddBoundary S) (fun v => z v && z v) = xorSum (oddBoundary S) z :=
    xorSum_congr (oddBoundary S) (fun v => by cases z v <;> rfl)
  rw [hcongr] at hid
  exact hid.symm

/-- Total isotropy of a subspace `W ⊆ (Nat → Bool)` on a vertex list `U`
    under the $\mathbb{F}_2$ dot product `⨁_{v ∈ U} (z_v ∧ z'_v) = false`. -/
def IsSubspaceTotallyIsotropicOn (W : (Nat → Bool) → Prop) (U : List Nat) : Prop :=
  ∀ z z' : Nat → Bool, W z → W z' →
    xorSum U (fun v => z v && z' v) = false

/-- **Total-Isotropy IFF Theorem:**
    For any subspace `W` contained in `ker(L(S))`, the bilinear form `sumOmega S`
    vanishes identically on `W` if and only if `W` is totally isotropic on `oddBoundary S`. -/
theorem sumOmega_vanishes_iff_totally_isotropic
    (S : Formula1in3) (W : (Nat → Bool) → Prop)
    (hW : ∀ z : Nat → Bool, W z → InKerL S z) :
    (∀ z z' : Nat → Bool, W z → W z' → sumOmega S z z' = false) ↔
      IsSubspaceTotallyIsotropicOn W (oddBoundary S) := by
  constructor
  · intro hVanish z z' hz hz'
    rw [← odd_boundary_bilinear_identity S z z' (hW z hz) (hW z' hz')]
    exact hVanish z z' hz hz'
  · intro hIso z z' hz hz'
    rw [odd_boundary_bilinear_identity S z z' (hW z hz) (hW z' hz')]
    exact hIso z z' hz hz'

/-! ## 5. Compatibility with Distinct-Variable Clause Degree `clauseDeg` -/

/-- Under `DistinctVarsClause cl`, occurrence parity equals `inClauseB v cl`. -/
theorem clauseOccParity_eq_inClauseB (cl : Nat × Nat × Nat)
    (hdist : DistinctVarsClause cl) (v : Nat) :
    clauseOccParity cl v = inClauseB v cl := by
  rcases hdist with ⟨h12, h13, h23⟩
  unfold clauseOccParity inClauseB
  by_cases hv1 : cl.1 = v
  · subst hv1
    have h2 : (cl.2.1 == cl.1) = false := beq_false_of_ne h12.symm
    have h3 : (cl.2.2 == cl.1) = false := beq_false_of_ne h13.symm
    have h2' : (cl.1 == cl.2.1) = false := beq_false_of_ne h12
    have h3' : (cl.1 == cl.2.2) = false := beq_false_of_ne h13
    simp [h2, h3, h2', h3']
  · by_cases hv2 : cl.2.1 = v
    · subst hv2
      have h1 : (cl.1 == cl.2.1) = false := beq_false_of_ne h12
      have h3 : (cl.2.2 == cl.2.1) = false := beq_false_of_ne h23.symm
      have h1' : (cl.2.1 == cl.1) = false := beq_false_of_ne h12.symm
      have h3' : (cl.2.1 == cl.2.2) = false := beq_false_of_ne h23
      simp [h1, h3, h1', h3']
    · by_cases hv3 : cl.2.2 = v
      · subst hv3
        have h1 : (cl.1 == cl.2.2) = false := beq_false_of_ne h13
        have h2 : (cl.2.1 == cl.2.2) = false := beq_false_of_ne h23
        have h1' : (cl.2.2 == cl.1) = false := beq_false_of_ne h13.symm
        have h2' : (cl.2.2 == cl.2.1) = false := beq_false_of_ne h23.symm
        simp [h1, h2, h1', h2']
      · have h1 : (cl.1 == v) = false := beq_false_of_ne hv1
        have h2 : (cl.2.1 == v) = false := beq_false_of_ne hv2
        have h3 : (cl.2.2 == v) = false := beq_false_of_ne hv3
        have h1' : (v == cl.1) = false := beq_false_of_ne (Ne.symm hv1)
        have h2' : (v == cl.2.1) = false := beq_false_of_ne (Ne.symm hv2)
        have h3' : (v == cl.2.2) = false := beq_false_of_ne (Ne.symm hv3)
        simp [h1, h2, h3, h1', h2', h3']

/-- Under `AllDistinctVars S`, `oddDegBool S v` matches `clauseDeg S v % 2 == 1`. -/
theorem oddDegBool_eq_clauseDeg_odd (S : Formula1in3) (hdist : AllDistinctVars S) (v : Nat) :
    oddDegBool S v = (clauseDeg S v % 2 == 1) := by
  induction S with
  | nil => rfl
  | cons cl rest ih =>
    have hcl_dist : DistinctVarsClause cl := hdist cl List.mem_cons_self
    have hrest_dist : AllDistinctVars rest := fun c hc => hdist c (List.mem_cons_of_mem _ hc)
    have hih := ih hrest_dist
    have hocc : clauseOccParity cl v = inClauseB v cl :=
      clauseOccParity_eq_inClauseB cl hcl_dist v
    have hdeg : clauseDeg (cl :: rest) v =
        (if inClauseB v cl then 1 else 0) + clauseDeg rest v := by
      simp only [clauseDeg, List.filter_cons]
      cases inClauseB v cl <;> simp <;> omega
    simp only [oddDegBool, hocc, hih, hdeg]
    have hmod : clauseDeg rest v % 2 = 0 ∨ clauseDeg rest v % 2 = 1 := by omega
    cases inClauseB v cl
    · rcases hmod with h0 | h1
      · simp [h0]
      · simp [h1]
    · rcases hmod with h0 | h1
      · have h1' : (1 + clauseDeg rest v) % 2 = 1 := by omega
        simp [h0, h1']
      · have h0' : (1 + clauseDeg rest v) % 2 = 0 := by omega
        simp [h1, h0']

theorem mem_oddBoundary_of_allDistinctVars (S : Formula1in3) (hdist : AllDistinctVars S)
    (v : Nat) : v ∈ oddBoundary S ↔ clauseDeg S v % 2 = 1 := by
  rw [mem_oddBoundary, oddDegBool_eq_clauseDeg_odd S hdist v, beq_iff_eq]

/-! ## 6. Computable `decide` Sanity Checks -/

/-- Repeated-variable clause `(0, 0, 1)`: occurrence parity gives `oddBoundary [(0, 0, 1)] = [1]`. -/
example :
    let S : Formula1in3 := [(0, 0, 1)]
    let z : Nat → Bool := fun v => v == 0
    oddBoundary S = [1] ∧
      sumOmega S z z = xorSum (oddBoundary S) (fun v => z v && z v) := by
  decide

/-- Duplicate-clause cancellation: `[(0, 1, 2), (0, 1, 2)]` has empty odd boundary and zero `sumOmega`. -/
example :
    let S : Formula1in3 := [(0, 1, 2), (0, 1, 2)]
    let z : Nat → Bool := fun v => v == 0 || v == 1
    let z' : Nat → Bool := fun v => v == 1 || v == 2
    oddBoundary S = [] ∧ sumOmega S z z' = false := by
  decide

/-- `K_{3,3}` 6-clause 2-regular hypergraph: empty odd boundary forces `sumOmega = false`
    on kernel vectors `z` and `z'` (even when individual clauses have `omegaClause = true`). -/
example :
    let K33 : Formula1in3 :=
      [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7), (2, 5, 8)]
    let z : Nat → Bool := fun v => v == 0 || v == 1 || v == 3 || v == 4
    let z' : Nat → Bool := fun v => v == 4 || v == 5 || v == 7 || v == 8
    oddBoundary K33 = [] ∧
      K33.all (fun cl => !(xor (xor (z cl.1) (z cl.2.1)) (z cl.2.2))) = true ∧
      K33.all (fun cl => !(xor (xor (z' cl.1) (z' cl.2.1)) (z' cl.2.2))) = true ∧
      sumOmega K33 z z' = false := by
  decide

end Monotone1in3
