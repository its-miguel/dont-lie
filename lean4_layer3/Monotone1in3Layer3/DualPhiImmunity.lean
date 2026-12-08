import Monotone1in3Layer3.Semantics
import Monotone1in3Layer3.CuttingPlanes
import Monotone1in3Layer3.BlindnessLemmas

/-!
# Dual-$\phi$ Necessary Condition & Hypertree Rank-$\infty$ Cutting Planes Immunity

Pure Lean 4 (zero Mathlib, zero `sorry`, zero custom axioms) formalization of two core
integer-programming blindness results for Monotone 1-in-3 SAT:

1. **Dual-$\phi$ Necessary Condition Theorem (Exact `Int`-Scaled Formulation):**
   For any rank-1 Gomory–Chvátal cut `a · x ≤ bFloor` derived from rational clause
   multipliers `u = U / D` (`U : List Int`, `D : Int`, `0 < D`) and non-negative box
   multipliers `muHi muLo : List Nat` satisfying
   `D * a[i] = (A^T U)[i] + muHi[i] - muLo[i]` and `bFloor = (U.sum + muHi.sum) / D`:
   - **Soundness:** Every 1-in-3 satisfying assignment satisfies `a · x ≤ bFloor`
     (proved directly and connected to `CuttingPlanes.lean` via `CPDerivable`).
   - **Normalization Lemma:** `U` can be shifted by integer multiples `D * k` into
     `(-D/2, D/2]` (`-D < 2 * u' ∧ 2 * u' ≤ D`), preserving `(A^T U)[i] % D`,
     `phiScaled D ((A^T U)[i])`, `a.sum % 3`, and separation of `x^* = 1/3`.
   - **Necessary Condition:** If the cut separates `x^* = 1/3` (`3 * bFloor < a.sum`),
     then `a.sum % 3 ≠ 0` and
     `((List.range n).map (fun i => phiScaled D (ATu F U i))).sum < 2 * D`,
     where `phiScaled D t := min (t % D) (2 * (D - t % D))` equals `3 * D * φ(t / D)`.

2. **Hypertree Rank-$\infty$ (All-Rank Cutting Planes) Immunity:**
   By structural induction on `IsHypertree V F`, every hypertree admits a nonempty
   list `xs : List (Nat → Bool)` of 1-in-3 satisfying assignments whose coordinate
   averages are all identically `1/3` (`3 * ∑_{x ∈ xs} bitInt (x v) = xs.length`).
   Combining with an explicit inductive `CPDerivable` predicate over `CuttingPlanes.lean`,
   every Cutting Planes inequality of arbitrary rank satisfies `evalOneThirdScaled ≤ 3 * rhs`
   and cannot derive `0 ≤ -1` (`integer_contradiction`) or separate `x^* = 1/3`.

3. **Hall-Flow Dual-$\phi$ Expansion Bound:**
   For any formula with pairwise distinct variables per clause (`AllDistinctVars F`) and any
   integer-scaled fractional Hall-flow certificate (`HallFlowCertificate`, $\beta = \beta_{\text{num}}/\beta_{\text{den}} > 3/2$),
   we prove the unconditional vertex $M_v$ inequality
   `2 * |U_c| ≤ (A^T |U|)_i + phiScaled D (A^T U)_i`, the $L_1$-mass expansion bound
   `(2 * β_num - 3 * β_den) * ||U||_1 ≤ β_den * ∑_i phiScaled D (A^T U)_i`,
   and the global gap lower bound
   `(2 * β_num - 3 * β_den) * D ≤ 2 * (β_num - β_den) * (3 * preRHS - D * a.sum)`
   (yielding `3 * D ≤ 8 * (3 * preRHS - D * a.sum)`, i.e. $G \ge 1/8$, at $\beta = 9/5 = 1.8$).
-/

namespace Monotone1in3

/-! ## Section 1: Exact `Int` Arithmetic, Division, Modulo, and List Helpers -/

private theorem int_mul_neg (a b : Int) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by
    rw [← Int.mul_add]
    have hz : b + -b = 0 := by omega
    rw [hz, Int.mul_zero]
  omega

private theorem int_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by
  have h1 : b - c = b + -c := by omega
  rw [h1, Int.mul_add, int_mul_neg]
  omega

private theorem int_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  rw [Int.mul_comm, int_mul_sub, Int.mul_comm c a, Int.mul_comm c b]

private theorem int_le_of_mul_le_mul_left {a b c : Int} (ha : 0 < a) (h : a * b ≤ a * c) :
    b ≤ c := by
  apply Classical.byContradiction
  intro hlt
  have hcb : c + 1 ≤ b := by omega
  have hmul : a * (c + 1) ≤ a * b := Int.mul_le_mul_of_nonneg_left hcb (Int.le_of_lt ha)
  rw [Int.mul_add, Int.mul_one] at hmul
  omega

private theorem int_eq_of_mul_eq_mul_left {a b c : Int} (ha : 0 < a) (h : a * b = a * c) :
    b = c := by
  have h1 := int_le_of_mul_le_mul_left ha (by omega : a * b ≤ a * c)
  have h2 := int_le_of_mul_le_mul_left ha (by omega : a * c ≤ a * b)
  omega

private theorem int_min_le_left (a b : Int) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  split <;> omega

private theorem int_min_le_right (a b : Int) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  split <;> omega

private theorem int_le_min {a b c : Int} (ha : c ≤ a) (hb : c ≤ b) : c ≤ min a b := by
  change c ≤ (if a ≤ b then a else b)
  split <;> omega

private theorem int_mul_ediv_add_emod (t D : Int) : D * (t / D) + t % D = t := by
  have h := Int.emod_add_mul_ediv t D
  omega

/-- Uniqueness of Euclidean quotient and remainder for `D > 0`. -/
theorem ediv_emod_unique {D t q r : Int} (hD : 0 < D)
    (heq : t = D * q + r) (hr0 : 0 ≤ r) (hrD : r < D) :
    t / D = q ∧ t % D = r := by
  have hdiv : D * (t / D) + t % D = t := int_mul_ediv_add_emod t D
  have hm0 : 0 ≤ t % D := @Int.emod_nonneg t D (by omega)
  have hmD : t % D < D := @Int.emod_lt_of_pos t D hD
  have hdiff : D * (q - t / D) = t % D - r := by
    rw [int_mul_sub]
    omega
  have hq_le : q - t / D ≤ 0 := by
    apply Classical.byContradiction
    intro hgt
    have h1 : 1 ≤ q - t / D := by omega
    have hmul : D * 1 ≤ D * (q - t / D) := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hD)
    rw [Int.mul_one] at hmul
    omega
  have hq_ge : 0 ≤ q - t / D := by
    apply Classical.byContradiction
    intro hlt
    have h1 : q - t / D ≤ -1 := by omega
    have hmul : D * (q - t / D) ≤ D * (-1) := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hD)
    rw [int_mul_neg, Int.mul_one] at hmul
    omega
  have hq : t / D = q := by omega
  have hr : t % D = r := by
    rw [hq] at hdiff
    have hz : D * (q - q) = 0 := by
      have h0 : q - q = 0 := by omega
      rw [h0, Int.mul_zero]
    omega
  exact ⟨hq, hr⟩

theorem ediv_shift_mul {D t k : Int} (hD : 0 < D) :
    (t + D * k) / D = t / D + k := by
  have hdiv : D * (t / D) + t % D = t := int_mul_ediv_add_emod t D
  have hm0 : 0 ≤ t % D := @Int.emod_nonneg t D (by omega)
  have hmD : t % D < D := @Int.emod_lt_of_pos t D hD
  have heq : t + D * k = D * (t / D + k) + t % D := by
    rw [Int.mul_add]
    omega
  exact (ediv_emod_unique hD heq hm0 hmD).1

theorem emod_shift_mul {D t k : Int} (hD : 0 < D) :
    (t + D * k) % D = t % D := by
  have hdiv : D * (t / D) + t % D = t := int_mul_ediv_add_emod t D
  have hm0 : 0 ≤ t % D := @Int.emod_nonneg t D (by omega)
  have hmD : t % D < D := @Int.emod_lt_of_pos t D hD
  have heq : t + D * k = D * (t / D + k) + t % D := by
    rw [Int.mul_add]
    omega
  exact (ediv_emod_unique hD heq hm0 hmD).2

theorem ediv_bounds {D B : Int} (hD : 0 < D) :
    D * (B / D) ≤ B ∧ B < D * (B / D + 1) := by
  have hdiv : D * (B / D) + B % D = B := int_mul_ediv_add_emod B D
  have hm0 : 0 ≤ B % D := @Int.emod_nonneg B D (by omega)
  have hmD : B % D < D := @Int.emod_lt_of_pos B D hD
  rw [Int.mul_add, Int.mul_one]
  omega

theorem bFloor_eq_ediv {D B bFloor : Int} (hD : 0 < D)
    (hlo : D * bFloor ≤ B) (hhi : B < D * (bFloor + 1)) :
    bFloor = B / D := by
  have heq : B = D * bFloor + (B - D * bFloor) := by omega
  have hr0 : 0 ≤ B - D * bFloor := by omega
  have hrD : B - D * bFloor < D := by
    rw [Int.mul_add, Int.mul_one] at hhi
    omega
  exact (ediv_emod_unique hD heq hr0 hrD).1.symm

private theorem sum_append_int (l1 l2 : List Int) :
    (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp
  | cons a as ih => simp [ih, Int.add_assoc]

private theorem sum_map_add_int {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [ih]
    omega

private theorem sum_map_sub_int {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun a => f a - g a)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [ih]
    omega

private theorem sum_map_mul_left_int {α : Type} (l : List α) (c : Int) (f : α → Int) :
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [ih, Int.mul_add]

private theorem sum_map_le_int {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_map_const_int {α : Type} (l : List α) (c : Int) :
    (l.map (fun _ => c)).sum = Int.ofNat l.length * c := by
  induction l with
  | nil => simp
  | cons _ as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    have hnat : Int.ofNat (as.length + 1) = Int.ofNat as.length + 1 := Int.natCast_add as.length 1
    rw [hnat, Int.add_mul, Int.one_mul]
    omega

private theorem flatMap_append_list {α β : Type} (l1 l2 : List α) (f : α → List β) :
    (l1 ++ l2).flatMap f = l1.flatMap f ++ l2.flatMap f := by
  induction l1 with
  | nil => simp
  | cons a as ih =>
    change f a ++ (as ++ l2).flatMap f = (f a ++ as.flatMap f) ++ l2.flatMap f
    rw [ih, List.append_assoc]

private theorem mem_flatMap_iff {α β : Type} {l : List α} {f : α → List β} {b : β} :
    b ∈ l.flatMap f ↔ ∃ a ∈ l, b ∈ f a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    change b ∈ f x ++ xs.flatMap f ↔ _
    rw [List.mem_append, ih]
    constructor
    · rintro (h | ⟨a, ha, hb⟩)
      · exact ⟨x, List.mem_cons_self, h⟩
      · exact ⟨a, List.mem_cons_of_mem _ ha, hb⟩
    · rintro ⟨a, ha, hb⟩
      rw [List.mem_cons] at ha
      rcases ha with rfl | hxs
      · exact Or.inl hb
      · exact Or.inr ⟨a, hxs, hb⟩

private theorem sum_map_flatMap_int {α β : Type} (l : List α) (f : α → List β) (g : β → Int) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    change ((f a ++ as.flatMap f).map g).sum =
      ((f a).map g).sum + (as.map (fun x => ((f x).map g).sum)).sum
    rw [List.map_append, sum_append_int, ih]

private theorem lt_of_mem_range {m n : Nat} (h : m ∈ List.range n) : m < n := by
  induction n with
  | zero =>
    simp at h
  | succ k ih =>
    rw [List.range_succ, List.mem_append] at h
    rcases h with hk | hm
    · exact Nat.lt_succ_of_lt (ih hk)
    · simp only [List.mem_singleton] at hm
      omega

private theorem length_range_eq (n : Nat) : (List.range n).length = n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.length_append, ih]
    simp

private theorem sum_range_shift_int (n : Nat) (f : Nat → Int) :
    ((List.range (n + 1)).map f).sum = f 0 + ((List.range n).map (fun i => f (i + 1))).sum := by
  induction n with
  | zero =>
    rw [List.range_succ]
    simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, sum_append_int, ih]
    have hr : List.range (k + 1) = List.range k ++ [k] := by rw [List.range_succ]
    rw [hr, List.map_append, sum_append_int]
    simp
    omega

private theorem sum_range_le_int (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    ((List.range n).map f).sum ≤ ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, sum_append_int, sum_append_int]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    omega

private theorem sum_range_indicator_int (n v : Nat) (hv : v < n) :
    ((List.range n).map (fun i => if v == i then (1 : Int) else 0)).sum = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, sum_append_int]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    by_cases hvk : v = k
    · subst hvk
      have hzeros : ((List.range v).map (fun i => if v == i then (1 : Int) else 0)).sum = 0 := by
        have hzero_list : (List.range v).map (fun i => if v == i then (1 : Int) else 0) =
            (List.range v).map (fun _ => (0 : Int)) := by
          apply List.map_congr_left
          intro i hi
          have hilt : i < v := lt_of_mem_range hi
          have hne : v ≠ i := by omega
          simp [beq_false_of_ne hne]
        rw [hzero_list, sum_map_const_int, Int.mul_zero]
      rw [hzeros]
      simp
    · have hvlt : v < k := by omega
      have hbeq : (v == k) = false := beq_false_of_ne hvk
      rw [ih hvlt, hbeq]
      simp

/-- Total 0-indexed list lookup for `Int` (returns `0` out of bounds). -/
def getInt (l : List Int) (i : Nat) : Int :=
  match l, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getInt xs k

/-- Total 0-indexed list lookup for `Nat` (returns `0` out of bounds). -/
def getNat (l : List Nat) (i : Nat) : Nat :=
  match l, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getNat xs k

private theorem getInt_append_left (l1 l2 : List Int) (j : Nat) (hj : j < l1.length) :
    getInt (l1 ++ l2) j = getInt l1 j := by
  induction l1 generalizing j with
  | nil => simp at hj
  | cons _ xs ih =>
    cases j with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hj
      exact ih k (by omega)

private theorem getInt_append_at (l1 : List Int) (x : Int) :
    getInt (l1 ++ [x]) l1.length = x := by
  induction l1 with
  | nil => rfl
  | cons _ xs ih => exact ih

private theorem getInt_range_map (n : Nat) (f : Nat → Int) (j : Nat) (hj : j < n) :
    getInt ((List.range n).map f) j = f j := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append]
    by_cases hjk : j = k
    · subst hjk
      have hlen : ((List.range j).map f).length = j := by
        rw [List.length_map, length_range_eq]
      have hAt := getInt_append_at ((List.range j).map f) (f j)
      rw [hlen] at hAt
      exact hAt
    · have hjlt : j < k := by omega
      have hlen : j < ((List.range k).map f).length := by
        rw [List.length_map, length_range_eq]
        exact hjlt
      simp only [List.map_cons, List.map_nil]
      rw [getInt_append_left ((List.range k).map f) [f k] j hlen]
      exact ih hjlt

private theorem sum_range_getInt (l : List Int) :
    ((List.range l.length).map (fun i => getInt l i)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons]
    rw [sum_range_shift_int]
    change x + ((List.range xs.length).map (fun i => getInt xs i)).sum = x + xs.sum
    rw [ih]

private theorem sum_range_getNat_ofNat (l : List Nat) :
    ((List.range l.length).map (fun i => Int.ofNat (getNat l i))).sum = Int.ofNat l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons]
    rw [sum_range_shift_int]
    change Int.ofNat x + ((List.range xs.length).map (fun i => Int.ofNat (getNat xs i))).sum =
      Int.ofNat (x + xs.sum)
    rw [ih]
    simp only [Int.ofNat_eq_natCast, Int.natCast_add]


/-! ## Section 2: Exact Integer-Scaled Dual Potential `phiScaled` -/

/-- Exact integer-scaled dual potential `3 * D * φ(t / D) = min (t % D) (2 * (D - t % D))`
    where `φ(s) = min ((1/3) {s}, (2/3) (1 - {s}))`. -/
def phiScaled (D t : Int) : Int :=
  min (t % D) (2 * (D - t % D))

theorem phiScaled_nonneg {D : Int} (hD : 0 < D) (t : Int) : 0 ≤ phiScaled D t := by
  unfold phiScaled
  have hm0 : 0 ≤ t % D := @Int.emod_nonneg t D (by omega)
  have hmD : t % D < D := @Int.emod_lt_of_pos t D hD
  exact int_le_min hm0 (by omega)

/-- Equivalence with the exact floor-remainder decomposition `t = D * q + r` (`0 ≤ r < D`,
    corresponding to `{t / D} = r / D`, so `3 * D * min((1/3)(r/D), (2/3)(1 - r/D)) = min r (2*(D - r))`). -/
theorem phiScaled_eq_of_decomp {D t q r : Int} (hD : 0 < D)
    (heq : t = D * q + r) (hr0 : 0 ≤ r) (hrD : r < D) :
    phiScaled D t = min r (2 * (D - r)) := by
  have hmod : t % D = r := (ediv_emod_unique hD heq hr0 hrD).2
  simp [phiScaled, hmod]

theorem phiScaled_shift_mul {D t k : Int} (hD : 0 < D) :
    phiScaled D (t + D * k) = phiScaled D t := by
  simp [phiScaled, emod_shift_mul hD]

/-- Core pointwise Dual-$\phi$ lower bound:
    whenever `D * ai = Si + muHi - muLo` with `0 < D` and `muHi, muLo : Nat`,
    `phiScaled D Si ≤ (Si - D * ai) + 3 * Int.ofNat muHi`. -/
theorem phiScaled_le_wave_residual {D Si ai : Int} {muHi muLo : Nat}
    (hD : 0 < D)
    (hcoeff : D * ai = Si + Int.ofNat muHi - Int.ofNat muLo) :
    phiScaled D Si ≤ (Si - D * ai) + 3 * Int.ofNat muHi := by
  have hdiv : D * (Si / D) + Si % D = Si := int_mul_ediv_add_emod Si D
  have hm0 : 0 ≤ Si % D := @Int.emod_nonneg Si D (by omega)
  have hmD : Si % D < D := @Int.emod_lt_of_pos Si D hD
  have hmuHi0 : (0 : Int) ≤ Int.ofNat muHi := Int.natCast_nonneg muHi
  have hmuLo0 : (0 : Int) ≤ Int.ofNat muLo := Int.natCast_nonneg muLo
  let k : Int := Si / D - ai
  have hSi_ai : Si - D * ai = D * k + Si % D := by
    dsimp [k]
    rw [int_mul_sub]
    omega
  by_cases hk : 0 ≤ k
  · have hDk0 : 0 ≤ D * k := by
      have hmul := Int.mul_le_mul_of_nonneg_left hk (Int.le_of_lt hD)
      rw [Int.mul_zero] at hmul
      exact hmul
    have hmin : phiScaled D Si ≤ Si % D := int_min_le_left _ _
    omega
  · have hk1 : k + 1 ≤ 0 := by omega
    have hDk1 : D * (k + 1) ≤ 0 := by
      have hmul := Int.mul_le_mul_of_nonneg_left hk1 (Int.le_of_lt hD)
      rw [Int.mul_zero] at hmul
      exact hmul
    rw [Int.mul_add, Int.mul_one] at hDk1
    have hhi_bound : D - Si % D ≤ Int.ofNat muHi := by omega
    have hmin : phiScaled D Si ≤ 2 * (D - Si % D) := int_min_le_right _ _
    omega


/-! ## Section 3: Hypergraph Incidence `(A^T U)_i` and Rank-1 CG Cut Model -/

/-- Multiplicity of variable `i` in clause `cl = (a, b, c)` (equals `1` if `i ∈ cl` and `0`
    otherwise whenever the clause has three distinct variables). -/
def clauseVarMult (cl : Nat × Nat × Nat) (i : Nat) : Int :=
  (if cl.1 == i then 1 else 0) +
  (if cl.2.1 == i then 1 else 0) +
  (if cl.2.2 == i then 1 else 0)

theorem clauseVarMult_distinct (cl : Nat × Nat × Nat) (hdist : DistinctVarsClause cl) (i : Nat) :
    clauseVarMult cl i = if inClauseB i cl then 1 else 0 := by
  rcases hdist with ⟨h12, h13, h23⟩
  unfold clauseVarMult inClauseB
  by_cases h1 : cl.1 = i <;> by_cases h2 : cl.2.1 = i <;> by_cases h3 : cl.2.2 = i
  · exfalso; exact h12 (h1.trans h2.symm)
  · exfalso; exact h12 (h1.trans h2.symm)
  · exfalso; exact h13 (h1.trans h3.symm)
  · subst h1
    have hb2 : (cl.2.1 == cl.1) = false := beq_false_of_ne h12.symm
    have hb3 : (cl.2.2 == cl.1) = false := beq_false_of_ne h13.symm
    simp [hb2, hb3]
  · exfalso; exact h23 (h2.trans h3.symm)
  · subst h2
    have hb1 : (cl.1 == cl.2.1) = false := beq_false_of_ne h12
    have hb3 : (cl.2.2 == cl.2.1) = false := beq_false_of_ne h23.symm
    simp [hb1, hb3]
  · subst h3
    have hb1 : (cl.1 == cl.2.2) = false := beq_false_of_ne h13
    have hb2 : (cl.2.1 == cl.2.2) = false := beq_false_of_ne h23
    simp [hb1, hb2]
  · have hb1 : (cl.1 == i) = false := beq_false_of_ne h1
    have hb2 : (cl.2.1 == i) = false := beq_false_of_ne h2
    have hb3 : (cl.2.2 == i) = false := beq_false_of_ne h3
    have hb1' : (i == cl.1) = false := beq_false_of_ne (Ne.symm h1)
    have hb2' : (i == cl.2.1) = false := beq_false_of_ne (Ne.symm h2)
    have hb3' : (i == cl.2.2) = false := beq_false_of_ne (Ne.symm h3)
    simp [hb1, hb2, hb3, hb1', hb2', hb3']

private theorem sum_range_clauseVarMult (n : Nat) (cl : Nat × Nat × Nat)
    (h1 : cl.1 < n) (h2 : cl.2.1 < n) (h3 : cl.2.2 < n) :
    ((List.range n).map (fun i => clauseVarMult cl i)).sum = 3 := by
  have hmap : ((List.range n).map (fun i => clauseVarMult cl i)).sum =
      ((List.range n).map (fun i => if cl.1 == i then (1 : Int) else 0)).sum +
      ((List.range n).map (fun i => if cl.2.1 == i then (1 : Int) else 0)).sum +
      ((List.range n).map (fun i => if cl.2.2 == i then (1 : Int) else 0)).sum := by
    unfold clauseVarMult
    rw [sum_map_add_int (List.range n)
      (fun i => (if cl.1 == i then (1 : Int) else 0) + (if cl.2.1 == i then 1 else 0))
      (fun i => if cl.2.2 == i then (1 : Int) else 0)]
    rw [sum_map_add_int (List.range n)
      (fun i => if cl.1 == i then (1 : Int) else 0)
      (fun i => if cl.2.1 == i then (1 : Int) else 0)]
  rw [hmap, sum_range_indicator_int n cl.1 h1,
    sum_range_indicator_int n cl.2.1 h2,
    sum_range_indicator_int n cl.2.2 h3]
  omega

/-- Transpose incidence action `(A^T U)_i = ∑_{c} U_c · A_{c,i}`. -/
def ATu (F : Formula1in3) (U : List Int) (i : Nat) : Int :=
  ((F.zip U).map (fun p => p.2 * clauseVarMult p.1 i)).sum

private theorem ATu_cons (cl : Nat × Nat × Nat) (Fs : Formula1in3)
    (u : Int) (Us : List Int) (i : Nat) :
    ATu (cl :: Fs) (u :: Us) i = u * clauseVarMult cl i + ATu Fs Us i := by
  unfold ATu
  change (((cl, u) :: Fs.zip Us).map (fun p => p.2 * clauseVarMult p.1 i)).sum =
    u * clauseVarMult cl i + ((Fs.zip Us).map (fun p => p.2 * clauseVarMult p.1 i)).sum
  simp

theorem sum_ATu_eq_three_mul_sum (F : Formula1in3) (n : Nat) (U : List Int)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hU : U.length = F.length) :
    ((List.range n).map (fun i => ATu F U i)).sum = 3 * U.sum := by
  induction F generalizing U with
  | nil =>
    cases U with
    | nil => simp [ATu, sum_map_const_int]
    | cons _ _ => simp at hU
  | cons cl Fs ih =>
    cases U with
    | nil => simp at hU
    | cons u Us =>
      simp only [List.length_cons] at hU
      have hU' : Us.length = Fs.length := by omega
      have hcl := hVars cl List.mem_cons_self
      have hFs : ∀ c ∈ Fs, c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n :=
        fun c hc => hVars c (List.mem_cons_of_mem _ hc)
      have hcongr : (List.range n).map (fun i => ATu (cl :: Fs) (u :: Us) i) =
          (List.range n).map (fun i => u * clauseVarMult cl i + ATu Fs Us i) := by
        apply List.map_congr_left
        intro i _
        rw [ATu_cons]
      rw [hcongr, sum_map_add_int, sum_map_mul_left_int,
        sum_range_clauseVarMult n cl hcl.1 hcl.2.1 hcl.2.2, ih Us hFs hU']
      simp only [List.sum_cons]
      omega

theorem ATu_zipWith_shift (F : Formula1in3) (U k : List Int) (D : Int) (i : Nat)
    (hU : U.length = F.length) (hk : k.length = F.length) :
    ATu F (List.zipWith (fun u ki => u + D * ki) U k) i = ATu F U i + D * ATu F k i := by
  induction F generalizing U k with
  | nil =>
    cases U <;> cases k <;> simp_all [ATu]
  | cons cl Fs ih =>
    cases U with
    | nil => simp at hU
    | cons u Us =>
      cases k with
      | nil => simp at hk
      | cons ki ks =>
        simp only [List.length_cons] at hU hk
        have hU' : Us.length = Fs.length := by omega
        have hk' : ks.length = Fs.length := by omega
        have hih := ih Us ks hU' hk'
        change ATu (cl :: Fs) ((u + D * ki) :: List.zipWith (fun u ki => u + D * ki) Us ks) i =
          ATu (cl :: Fs) (u :: Us) i + D * ATu (cl :: Fs) (ki :: ks) i
        rw [ATu_cons, ATu_cons, ATu_cons, hih, Int.add_mul, Int.mul_add, Int.mul_assoc]
        omega

/-- Rank-1 Gomory–Chvátal cut specification over `F : Formula1in3` on `n` variables `0 .. n-1`:
    rational clause multipliers `u = U / D`, non-negative box multipliers `muHi, muLo`,
    and integer target cut coefficients `a` satisfying `D * a[i] = (A^T U)[i] + muHi[i] - muLo[i]`. -/
structure Rank1CGCut (F : Formula1in3) (n : Nat) where
  U : List Int
  D : Int
  muHi : List Nat
  muLo : List Nat
  a : List Int
  hU : U.length = F.length
  hD : 0 < D
  hHi : muHi.length = n
  hLo : muLo.length = n
  ha : a.length = n
  hCoeff : ∀ i, i < n →
    D * getInt a i = ATu F U i + Int.ofNat (getNat muHi i) - Int.ofNat (getNat muLo i)

/-- Pre-division RHS `B = ∑ U_c + ∑ muHi_i`. -/
def Rank1CGCut.preRHS {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n) : Int :=
  cut.U.sum + Int.ofNat cut.muHi.sum

/-- Exact integer floor-divided RHS `bFloor = B / D` (`Int.ediv`). -/
def Rank1CGCut.bFloor {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n) : Int :=
  cut.preRHS / cut.D

/-- The resulting `IntLinearIneq` `a · x ≤ bFloor`. -/
def Rank1CGCut.ineq {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n) : IntLinearIneq :=
  ⟨(List.range n).map (fun i => (getInt cut.a i, i)), cut.bFloor⟩

/-- Separation of the uniform fractional point `x^* = (1/3, ..., 1/3)` by `a · x ≤ bFloor`:
    `a · x^* > bFloor`, expressed in exact `Int` as `3 * bFloor < a.sum`. -/
def Rank1CGCut.separatesOneThird {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n) : Prop :=
  3 * cut.bFloor < cut.a.sum

theorem rank1_cg_bFloor_bounds {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n) :
    cut.D * cut.bFloor ≤ cut.preRHS ∧ cut.preRHS < cut.D * (cut.bFloor + 1) :=
  ediv_bounds cut.hD

theorem rank1_cg_bFloor_unique {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    {b : Int} (hlo : cut.D * b ≤ cut.preRHS) (hhi : cut.preRHS < cut.D * (b + 1)) :
    b = cut.bFloor :=
  bFloor_eq_ediv cut.hD hlo hhi


/-! ## Section 4: Soundness of Rank-1 Gomory–Chvátal Cuts -/

private theorem evalLin_range_int (x : Nat → Bool) (n : Nat) (f : Nat → Int) :
    evalLin x ((List.range n).map (fun i => (f i, i))) =
    ((List.range n).map (fun i => f i * bitInt (x i))).sum := by
  induction n with
  | zero => simp [evalLin]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, evalLin_append, sum_append_int, ih]
    simp [evalLin]

private theorem sum_range_clauseVarMult_mul_bitInt (x : Nat → Bool) (n : Nat)
    (cl : Nat × Nat × Nat) (h1 : cl.1 < n) (h2 : cl.2.1 < n) (h3 : cl.2.2 < n) :
    ((List.range n).map (fun i => clauseVarMult cl i * bitInt (x i))).sum =
    bitInt (x cl.1) + bitInt (x cl.2.1) + bitInt (x cl.2.2) := by
  have hsplit : ∀ (m v : Nat), v < m →
      ((List.range m).map (fun i => (if v == i then (1 : Int) else 0) * bitInt (x i))).sum =
      bitInt (x v) := by
    intro m v hv
    induction m with
    | zero => omega
    | succ k ih =>
      rw [List.range_succ, List.map_append, sum_append_int]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      by_cases hvk : v = k
      · subst hvk
        have hzeros : ((List.range v).map
            (fun i => (if v == i then (1 : Int) else 0) * bitInt (x i))).sum = 0 := by
          have hcongr : (List.range v).map
              (fun i => (if v == i then (1 : Int) else 0) * bitInt (x i)) =
              (List.range v).map (fun _ => (0 : Int)) := by
            apply List.map_congr_left
            intro i hi
            have hilt : i < v := lt_of_mem_range hi
            have hne : v ≠ i := by omega
            simp [beq_false_of_ne hne]
          rw [hcongr, sum_map_const_int, Int.mul_zero]
        rw [hzeros]
        simp
      · have hvlt : v < k := by omega
        have hbeq : (v == k) = false := beq_false_of_ne hvk
        rw [ih hvlt, hbeq]
        simp
  have hcongr : (List.range n).map (fun i => clauseVarMult cl i * bitInt (x i)) =
      (List.range n).map (fun i =>
        ((if cl.1 == i then (1 : Int) else 0) * bitInt (x i) +
         (if cl.2.1 == i then (1 : Int) else 0) * bitInt (x i)) +
         (if cl.2.2 == i then (1 : Int) else 0) * bitInt (x i)) := by
    apply List.map_congr_left
    intro i _
    unfold clauseVarMult
    rw [Int.add_mul, Int.add_mul]
  rw [hcongr, sum_map_add_int, sum_map_add_int,
    hsplit n cl.1 h1, hsplit n cl.2.1 h2, hsplit n cl.2.2 h3]

private theorem sum_range_ATu_mul_bitInt (F : Formula1in3) (n : Nat) (U : List Int)
    (x : Nat → Bool)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hU : U.length = F.length)
    (hSat : SatisfiesFormula F x) :
    ((List.range n).map (fun i => ATu F U i * bitInt (x i))).sum = U.sum := by
  induction F generalizing U with
  | nil =>
    cases U with
    | nil => simp [ATu, sum_map_const_int]
    | cons _ _ => simp at hU
  | cons cl Fs ih =>
    cases U with
    | nil => simp at hU
    | cons u Us =>
      simp only [List.length_cons] at hU
      have hU' : Us.length = Fs.length := by omega
      have hcl_vars := hVars cl List.mem_cons_self
      have hFs_vars : ∀ c ∈ Fs, c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n :=
        fun c hc => hVars c (List.mem_cons_of_mem _ hc)
      have hFs_sat : SatisfiesFormula Fs x :=
        fun c hc => hSat c (List.mem_cons_of_mem _ hc)
      have hcl_sat : Clause1in3 x cl.1 cl.2.1 cl.2.2 := hSat cl List.mem_cons_self
      have hcl_sum : bitInt (x cl.1) + bitInt (x cl.2.1) + bitInt (x cl.2.2) = 1 := by
        unfold Clause1in3 at hcl_sat
        cases h1 : x cl.1 <;> cases h2 : x cl.2.1 <;> cases h3 : x cl.2.2 <;>
          simp [h1, h2, h3, bitInt] at hcl_sat ⊢
      have hcongr : (List.range n).map (fun i => ATu (cl :: Fs) (u :: Us) i * bitInt (x i)) =
          (List.range n).map (fun i =>
            u * (clauseVarMult cl i * bitInt (x i)) + ATu Fs Us i * bitInt (x i)) := by
        apply List.map_congr_left
        intro i _
        rw [ATu_cons, Int.add_mul, Int.mul_assoc]
      rw [hcongr, sum_map_add_int, sum_map_mul_left_int,
        sum_range_clauseVarMult_mul_bitInt x n cl hcl_vars.1 hcl_vars.2.1 hcl_vars.2.2,
        hcl_sum, ih Us hFs_vars hU' hFs_sat]
      simp only [List.sum_cons, Int.mul_one]

/-- **Soundness of Rank-1 Gomory–Chvátal Cuts:**
    Every 1-in-3 satisfying assignment `x` of `F` satisfies `cut.ineq` (`a · x ≤ bFloor`). -/
theorem rank1_cg_cut_sound {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (x : Nat → Bool) (hSat : SatisfiesFormula F x) :
    SatisfiesIntIneq x cut.ineq := by
  unfold SatisfiesIntIneq Rank1CGCut.ineq
  have hlhs : cut.D * evalLin x ((List.range n).map (fun i => (getInt cut.a i, i))) =
      ((List.range n).map (fun i => (cut.D * getInt cut.a i) * bitInt (x i))).sum := by
    rw [evalLin_range_int, ← sum_map_mul_left_int]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [Int.mul_assoc]
  have hle : ((List.range n).map (fun i => (cut.D * getInt cut.a i) * bitInt (x i))).sum ≤
      ((List.range n).map (fun i => ATu F cut.U i * bitInt (x i) +
        Int.ofNat (getNat cut.muHi i))).sum := by
    apply sum_range_le_int
    intro i hi
    have hc := cut.hCoeff i hi
    rw [hc]
    have hx0 := bitInt_nonneg (x i)
    have hx1 := bitInt_le_one (x i)
    have hhi0 : 0 ≤ Int.ofNat (getNat cut.muHi i) := Int.natCast_nonneg _
    have hlo0 : 0 ≤ Int.ofNat (getNat cut.muLo i) := Int.natCast_nonneg _
    have hbox_hi : Int.ofNat (getNat cut.muHi i) * bitInt (x i) ≤
        Int.ofNat (getNat cut.muHi i) := by
      have hm := Int.mul_le_mul_of_nonneg_left hx1 hhi0
      rw [Int.mul_one] at hm
      exact hm
    have hbox_lo : 0 ≤ Int.ofNat (getNat cut.muLo i) * bitInt (x i) := by
      have hm := Int.mul_le_mul_of_nonneg_left hx0 hlo0
      rw [Int.mul_zero] at hm
      exact hm
    rw [int_sub_mul, Int.add_mul]
    omega
  rw [sum_map_add_int, sum_range_ATu_mul_bitInt F n cut.U x hVars cut.hU hSat] at hle
  have hhi_sum : ((List.range n).map (fun i => Int.ofNat (getNat cut.muHi i))).sum =
      Int.ofNat cut.muHi.sum := by
    have h := sum_range_getNat_ofNat cut.muHi
    rw [cut.hHi] at h
    exact h
  rw [hhi_sum] at hle
  have hmul_le : cut.D * evalLin x ((List.range n).map (fun i => (getInt cut.a i, i))) ≤
      cut.preRHS := by
    rw [hlhs]
    exact hle
  exact int_le_ediv_of_mul_le cut.D _ cut.preRHS cut.hD hmul_le


/-! ## Section 5: Dual-$\phi$ Necessary Condition Theorem & Normalization Lemma -/

/-- Exact integer-scaled Dual-$\phi$ inequality:
    `∑_{i=0}^{n-1} phiScaled D (A^T U)_i ≤ 3 * B - D * ∑ a_i`. -/
theorem dual_phi_sum_bound {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n) :
    ((List.range n).map (fun i => phiScaled cut.D (ATu F cut.U i))).sum ≤
    3 * cut.preRHS - cut.D * cut.a.sum := by
  have hpw : ((List.range n).map (fun i => phiScaled cut.D (ATu F cut.U i))).sum ≤
      ((List.range n).map (fun i =>
        (ATu F cut.U i - cut.D * getInt cut.a i) +
        3 * Int.ofNat (getNat cut.muHi i))).sum := by
    apply sum_range_le_int
    intro i hi
    exact phiScaled_le_wave_residual cut.hD (cut.hCoeff i hi)
  have hsplit : ((List.range n).map (fun i =>
        (ATu F cut.U i - cut.D * getInt cut.a i) +
        3 * Int.ofNat (getNat cut.muHi i))).sum =
      ((List.range n).map (fun i => ATu F cut.U i)).sum -
      cut.D * ((List.range n).map (fun i => getInt cut.a i)).sum +
      3 * ((List.range n).map (fun i => Int.ofNat (getNat cut.muHi i))).sum := by
    rw [sum_map_add_int, sum_map_sub_int, sum_map_mul_left_int, sum_map_mul_left_int]
  have hATu : ((List.range n).map (fun i => ATu F cut.U i)).sum = 3 * cut.U.sum :=
    sum_ATu_eq_three_mul_sum F n cut.U hVars cut.hU
  have ha : ((List.range n).map (fun i => getInt cut.a i)).sum = cut.a.sum := by
    have h := sum_range_getInt cut.a
    rw [cut.ha] at h
    exact h
  have hhi : ((List.range n).map (fun i => Int.ofNat (getNat cut.muHi i))).sum =
      Int.ofNat cut.muHi.sum := by
    have h := sum_range_getNat_ofNat cut.muHi
    rw [cut.hHi] at h
    exact h
  rw [hsplit, hATu, ha, hhi] at hpw
  unfold Rank1CGCut.preRHS
  omega

/-- **Dual-$\phi$ Necessary Condition Theorem:**
    If a rank-1 Gomory–Chvátal cut `a · x ≤ bFloor` separates `x^* = 1/3` (`3 * bFloor < a.sum`),
    then:
    1. `a.sum % 3 ≠ 0` (the cut sum is not divisible by 3), AND
    2. `∑_{i=0}^{n-1} phiScaled D (A^T U)_i < 2 * D` (equivalent to `∑_i φ((A^T u)_i) < 2/3`). -/
theorem dual_phi_necessary_condition {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hSep : cut.separatesOneThird) :
    cut.a.sum % 3 ≠ 0 ∧
    ((List.range n).map (fun i => phiScaled cut.D (ATu F cut.U i))).sum < 2 * cut.D := by
  have hbound := dual_phi_sum_bound cut hVars
  have hnonneg : 0 ≤ ((List.range n).map (fun i => phiScaled cut.D (ATu F cut.U i))).sum := by
    have hzero : ((List.range n).map (fun _ => (0 : Int))).sum ≤
        ((List.range n).map (fun i => phiScaled cut.D (ATu F cut.U i))).sum := by
      apply sum_range_le_int
      intro i _
      exact phiScaled_nonneg cut.hD _
    rw [sum_map_const_int] at hzero
    omega
  have hbnds := rank1_cg_bFloor_bounds cut
  have hBhi : cut.preRHS ≤ cut.D * cut.bFloor + cut.D - 1 := by
    have h2 := hbnds.2
    rw [Int.mul_add, Int.mul_one] at h2
    omega
  have ha_ge : cut.D * (3 * cut.bFloor + 1) ≤ cut.D * cut.a.sum := by
    unfold Rank1CGCut.separatesOneThird at hSep
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_add, Int.mul_one] at ha_ge
  have hD_mul_comm : cut.D * (3 * cut.bFloor) = 3 * (cut.D * cut.bFloor) := by
    rw [← Int.mul_assoc, Int.mul_comm cut.D 3, Int.mul_assoc]
  have hlt2D : ((List.range n).map (fun i => phiScaled cut.D (ATu F cut.U i))).sum < 2 * cut.D := by
    omega
  have hmod3 : cut.a.sum % 3 ≠ 0 := by
    intro hzero
    have hdvd : cut.a.sum = 3 * (cut.a.sum / 3) :=
      (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hzero)).symm
    have hq_ge : cut.bFloor + 1 ≤ cut.a.sum / 3 := by
      unfold Rank1CGCut.separatesOneThird at hSep
      omega
    have hDq : cut.D * (cut.bFloor + 1) ≤ cut.D * (cut.a.sum / 3) :=
      Int.mul_le_mul_of_nonneg_left hq_ge (by omega)
    have hB_lt : cut.preRHS < cut.D * (cut.a.sum / 3) := by
      have h2 := hbnds.2
      omega
    have h3B_lt : 3 * cut.preRHS < cut.D * cut.a.sum := by
      have hmul3 : 3 * cut.preRHS < 3 * (cut.D * (cut.a.sum / 3)) := by omega
      have hassoc : 3 * (cut.D * (cut.a.sum / 3)) = cut.D * cut.a.sum := by
        calc
          3 * (cut.D * (cut.a.sum / 3)) = (3 * cut.D) * (cut.a.sum / 3) := by rw [Int.mul_assoc]
          _ = (cut.D * 3) * (cut.a.sum / 3) := by rw [Int.mul_comm 3 cut.D]
          _ = cut.D * (3 * (cut.a.sum / 3)) := by rw [Int.mul_assoc]
          _ = cut.D * cut.a.sum := by rw [← hdvd]
      omega
    omega
  exact ⟨hmod3, hlt2D⟩

/-- Integer shift bringing `u` into the normalized interval `(-D/2, D/2]`. -/
def normShift (D u : Int) : Int :=
  if 2 * (u % D) ≤ D then -(u / D) else -(u / D + 1)

/-- Normalized multiplier `u' = u + D * normShift D u ∈ (-D/2, D/2]`. -/
def normElem (D u : Int) : Int :=
  u + D * normShift D u

theorem normElem_bounds {D : Int} (hD : 0 < D) (u : Int) :
    -D < 2 * normElem D u ∧ 2 * normElem D u ≤ D := by
  have hdiv : D * (u / D) + u % D = u := int_mul_ediv_add_emod u D
  have hm0 : 0 ≤ u % D := @Int.emod_nonneg u D (by omega)
  have hmD : u % D < D := @Int.emod_lt_of_pos u D hD
  unfold normElem normShift
  by_cases hle : 2 * (u % D) ≤ D
  · simp only [hle, ↓reduceIte, int_mul_neg]
    have heq : u + -(D * (u / D)) = u % D := by omega
    rw [heq]
    omega
  · simp only [hle, ↓reduceIte]
    have heq : u + D * -(u / D + 1) = u % D - D := by
      rw [int_mul_neg, Int.mul_add, Int.mul_one]
      omega
    rw [heq]
    omega

private theorem map_normElem_eq_zipWith (D : Int) (U : List Int) :
    U.map (normElem D) = List.zipWith (fun u ki => u + D * ki) U (U.map (normShift D)) := by
  induction U with
  | nil => rfl
  | cons u Us ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, normElem, ih]

private theorem sum_map_normElem (D : Int) (U : List Int) :
    (U.map (normElem D)).sum = U.sum + D * (U.map (normShift D)).sum := by
  induction U with
  | nil => simp
  | cons u Us ih =>
    simp only [List.map_cons, List.sum_cons, normElem, ih, Int.mul_add]
    omega

/-- **Normalization Lemma for Rank-1 Gomory–Chvátal Cuts:**
    Any rational multiplier `U / D` can be shifted by integer multiples `D * k` (adding integer
    multiples of clause equalities `A x = 1`) into normalized multipliers `U'` satisfying
    `-D < 2 * u' ≤ D` for all `u' ∈ U'`, while preserving `(A^T U')[i] % D`,
    `phiScaled D ((A^T U')[i])`, `a.sum % 3`, and separation of `x^* = 1/3`. -/
theorem rank1_cg_normalize {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n) :
    ∃ cut' : Rank1CGCut F n,
      cut'.D = cut.D ∧
      cut'.muHi = cut.muHi ∧
      cut'.muLo = cut.muLo ∧
      (∀ u' ∈ cut'.U, -cut'.D < 2 * u' ∧ 2 * u' ≤ cut'.D) ∧
      (∀ i, (ATu F cut'.U i) % cut'.D = (ATu F cut.U i) % cut.D) ∧
      (∀ i, phiScaled cut'.D (ATu F cut'.U i) = phiScaled cut.D (ATu F cut.U i)) ∧
      cut'.a.sum % 3 = cut.a.sum % 3 ∧
      (cut'.separatesOneThird ↔ cut.separatesOneThird) := by
  let k : List Int := cut.U.map (normShift cut.D)
  let U' : List Int := cut.U.map (normElem cut.D)
  let a' : List Int := (List.range n).map (fun i => getInt cut.a i + ATu F k i)
  have hk_len : k.length = F.length := by
    simp [k, cut.hU]
  have hU'_len : U'.length = F.length := by
    simp [U', cut.hU]
  have ha'_len : a'.length = n := by
    dsimp [a']
    rw [List.length_map, length_range_eq]
  have hU'_zip : U' = List.zipWith (fun u ki => u + cut.D * ki) cut.U k :=
    map_normElem_eq_zipWith cut.D cut.U
  have hATu_shift : ∀ i, ATu F U' i = ATu F cut.U i + cut.D * ATu F k i := by
    intro i
    rw [hU'_zip]
    exact ATu_zipWith_shift F cut.U k cut.D i cut.hU hk_len
  have hget_a' : ∀ i, i < n → getInt a' i = getInt cut.a i + ATu F k i := by
    intro i hi
    exact getInt_range_map n (fun j => getInt cut.a j + ATu F k j) i hi
  have hCoeff' : ∀ i, i < n →
      cut.D * getInt a' i =
        ATu F U' i + Int.ofNat (getNat cut.muHi i) - Int.ofNat (getNat cut.muLo i) := by
    intro i hi
    rw [hget_a' i hi, Int.mul_add, cut.hCoeff i hi, hATu_shift i]
    omega
  let cut' : Rank1CGCut F n :=
    { U := U'
      D := cut.D
      muHi := cut.muHi
      muLo := cut.muLo
      a := a'
      hU := hU'_len
      hD := cut.hD
      hHi := cut.hHi
      hLo := cut.hLo
      ha := ha'_len
      hCoeff := hCoeff' }
  have ha'_sum : cut'.a.sum = cut.a.sum + 3 * k.sum := by
    dsimp [cut', a']
    rw [sum_map_add_int]
    have ha_sum : ((List.range n).map (fun i => getInt cut.a i)).sum = cut.a.sum := by
      have h := sum_range_getInt cut.a
      rw [cut.ha] at h
      exact h
    have hk_sum : ((List.range n).map (fun i => ATu F k i)).sum = 3 * k.sum :=
      sum_ATu_eq_three_mul_sum F n k hVars hk_len
    rw [ha_sum, hk_sum]
  have hb'_floor : cut'.bFloor = cut.bFloor + k.sum := by
    unfold Rank1CGCut.bFloor Rank1CGCut.preRHS
    dsimp [cut', U']
    rw [sum_map_normElem cut.D cut.U]
    have hpre : cut.U.sum + cut.D * (cut.U.map (normShift cut.D)).sum + ↑cut.muHi.sum =
        (cut.U.sum + ↑cut.muHi.sum) + cut.D * k.sum := by
      dsimp [k]
      omega
    rw [hpre, ediv_shift_mul cut.hD]
  refine ⟨cut', rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro u' hu'
    dsimp [cut', U'] at hu'
    rw [List.mem_map] at hu'
    rcases hu' with ⟨u, _, hu_eq⟩
    rw [← hu_eq]
    exact normElem_bounds cut.hD u
  · intro i
    dsimp [cut']
    rw [hATu_shift i, emod_shift_mul cut.hD]
  · intro i
    dsimp [cut']
    rw [hATu_shift i, phiScaled_shift_mul cut.hD]
  · rw [ha'_sum]
    exact emod_shift_mul (D := 3) (t := cut.a.sum) (k := k.sum) (by omega)
  · unfold Rank1CGCut.separatesOneThird
    rw [ha'_sum, hb'_floor]
    omega


/-! ## Section 6: Cutting Planes Derivation System & Hypertree Rank-$\infty$ Immunity -/

/-- Inductive Cutting Planes derivation predicate built directly over `CuttingPlanes.lean`
    primitives (`clause_lift_upper`, `clause_lift_lower`, `box_upper`, `box_lower`,
    `scale_ineq`, `add_ineq`, `simplify_ineq`, `gomory_chvatal_cut`). -/
inductive CPDerivable (F : Formula1in3) (n : Nat) : IntLinearIneq → Prop where
  | empty : CPDerivable F n ⟨[], 0⟩
  | clause_upper (cl : Nat × Nat × Nat) (hcl : cl ∈ F) :
      CPDerivable F n ⟨[(1, cl.1), (1, cl.2.1), (1, cl.2.2)], 1⟩
  | clause_lower (cl : Nat × Nat × Nat) (hcl : cl ∈ F) :
      CPDerivable F n ⟨[(-1, cl.1), (-1, cl.2.1), (-1, cl.2.2)], -1⟩
  | box_upper (v : Nat) (hv : v < n) :
      CPDerivable F n ⟨[(1, v)], 1⟩
  | box_lower (v : Nat) (hv : v < n) :
      CPDerivable F n ⟨[(-1, v)], 0⟩
  | scale (lam : Int) (ineq : IntLinearIneq) (hlam : 0 ≤ lam) :
      CPDerivable F n ineq →
      CPDerivable F n (scaleIneq lam ineq)
  | add (i1 i2 : IntLinearIneq) :
      CPDerivable F n i1 →
      CPDerivable F n i2 →
      CPDerivable F n (addIneq i1 i2)
  | simplify (ineq : IntLinearIneq) :
      CPDerivable F n ineq →
      CPDerivable F n ⟨simplifyCoeffs ineq.coeffs, ineq.rhs⟩
  | gomory_chvatal (d : Int) (ineq : IntLinearIneq) (hd : 0 < d)
      (hdiv : ∀ p ∈ ineq.coeffs, p.1 % d = 0) :
      CPDerivable F n ineq →
      CPDerivable F n ⟨ineq.coeffs.map (fun (c, v) => (c / d, v)), ineq.rhs / d⟩

/-- **Soundness of `CPDerivable`:** every derivable integer linear inequality is satisfied
    by every 1-in-3 satisfying assignment of `F`. -/
theorem cpDerivable_sound {F : Formula1in3} {n : Nat} {ineq : IntLinearIneq}
    (hDer : CPDerivable F n ineq) :
    ∀ x : Nat → Bool, SatisfiesFormula F x → SatisfiesIntIneq x ineq := by
  induction hDer with
  | empty =>
    intro x _
    simp [SatisfiesIntIneq, evalLin]
  | clause_upper cl hcl =>
    intro x hSat
    exact clause_lift_upper_sound x cl.1 cl.2.1 cl.2.2 (hSat cl hcl)
  | clause_lower cl hcl =>
    intro x hSat
    exact clause_lift_lower_sound x cl.1 cl.2.1 cl.2.2 (hSat cl hcl)
  | box_upper v _ =>
    intro x _
    exact box_upper_sound x v
  | box_lower v _ =>
    intro x _
    exact box_lower_sound x v
  | scale lam ineq hlam _ ih =>
    intro x hSat
    exact scale_ineq_sound x lam ineq hlam (ih x hSat)
  | add i1 i2 _ _ ih1 ih2 =>
    intro x hSat
    exact add_ineq_sound x i1 i2 (ih1 x hSat) (ih2 x hSat)
  | simplify ineq _ ih =>
    intro x hSat
    exact simplify_ineq_sound x ineq (ih x hSat)
  | gomory_chvatal d ineq hd hdiv _ ih =>
    intro x hSat
    exact gomory_chvatal_cut_sound x d ineq hd hdiv (ih x hSat)

private theorem cpDerivable_linComb {F : Formula1in3} {n : Nat}
    (terms : List (Int × IntLinearIneq))
    (hTerms : ∀ t ∈ terms, 0 ≤ t.1 ∧ CPDerivable F n t.2) :
    CPDerivable F n (linComb terms) := by
  induction terms with
  | nil =>
    exact CPDerivable.empty
  | cons hd tl ih =>
    rcases hd with ⟨lam, ineq⟩
    have hhd := hTerms (lam, ineq) List.mem_cons_self
    have htl : ∀ t ∈ tl, 0 ≤ t.1 ∧ CPDerivable F n t.2 :=
      fun t ht => hTerms t (List.mem_cons_of_mem _ ht)
    exact CPDerivable.add _ _ (CPDerivable.scale lam ineq hhd.1 hhd.2) (ih htl)

private def coeffOf (v : Nat) : List (Int × Nat) → Int
  | [] => 0
  | (c, w) :: rest => (if w == v then c else 0) + coeffOf v rest

private theorem coeffOf_append (v : Nat) (l1 l2 : List (Int × Nat)) :
    coeffOf v (l1 ++ l2) = coeffOf v l1 + coeffOf v l2 := by
  induction l1 with
  | nil => simp [coeffOf]
  | cons hd rest ih =>
    rcases hd with ⟨c, w⟩
    simp [coeffOf, ih, Int.add_assoc]

private theorem coeffOf_scale (v : Nat) (lam : Int) (l : List (Int × Nat)) :
    coeffOf v (l.map (fun (c, w) => (lam * c, w))) = lam * coeffOf v l := by
  induction l with
  | nil => simp [coeffOf]
  | cons hd rest ih =>
    rcases hd with ⟨c, w⟩
    simp only [List.map_cons, coeffOf, ih, Int.mul_add]
    by_cases h : w = v
    · subst h; simp
    · have hb : (w == v) = false := beq_false_of_ne h
      simp [hb, Int.mul_zero]

private theorem coeffOf_insertTerm (c : Int) (v u : Nat) (l : List (Int × Nat)) :
    coeffOf u (insertTerm c v l) = (if v == u then c else 0) + coeffOf u l := by
  induction l with
  | nil =>
    by_cases hc : c = 0
    · subst hc; simp [insertTerm, coeffOf]
    · have hbc : (c == 0) = false := beq_false_of_ne hc
      by_cases hvu : v = u
      · subst hvu; simp [insertTerm, hbc, coeffOf]
      · have hbv : (v == u) = false := beq_false_of_ne hvu
        simp [insertTerm, hbc, hbv, coeffOf]
  | cons hd rest ih =>
    rcases hd with ⟨c', v'⟩
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · have hbs : (c + c' == 0) = true := beq_iff_eq.mpr hs
        by_cases hvu : v = u
        · subst hvu; simp [insertTerm, hbs, coeffOf]; omega
        · have hbv : (v == u) = false := beq_false_of_ne hvu
          simp [insertTerm, hbs, hbv, coeffOf]
      · have hbs : (c + c' == 0) = false := beq_false_of_ne hs
        by_cases hvu : v = u
        · subst hvu; simp [insertTerm, hbs, coeffOf]; omega
        · have hbv : (v == u) = false := beq_false_of_ne hvu
          simp [insertTerm, hbs, hbv, coeffOf]
    · have hbv : (v == v') = false := beq_false_of_ne hv
      simp only [insertTerm, hbv, Bool.false_eq_true, ↓reduceIte, coeffOf, ih]
      omega

private theorem mem_map_snd_insertTerm (c : Int) (v u : Nat) (l : List (Int × Nat))
    (hu : u ∈ (insertTerm c v l).map Prod.snd) :
    u = v ∨ u ∈ l.map Prod.snd := by
  induction l with
  | nil =>
    by_cases hc : c = 0
    · subst hc; simp [insertTerm] at hu
    · have hbc : (c == 0) = false := beq_false_of_ne hc
      simp [insertTerm, hbc] at hu
      exact Or.inl hu
  | cons hd rest ih =>
    rcases hd with ⟨c', v'⟩
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · have hbs : (c + c' == 0) = true := beq_iff_eq.mpr hs
        simp only [insertTerm, beq_self_eq_true, ↓reduceIte, hbs] at hu
        exact Or.inr (List.mem_cons_of_mem _ hu)
      · have hbs : (c + c' == 0) = false := beq_false_of_ne hs
        simp only [insertTerm, beq_self_eq_true, ↓reduceIte, hbs, Bool.false_eq_true, List.map_cons] at hu
        exact Or.inr hu
    · have hbv : (v == v') = false := beq_false_of_ne hv
      simp only [insertTerm, hbv, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons] at hu
      rcases hu with rfl | hrest
      · exact Or.inr List.mem_cons_self
      · rcases ih hrest with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hm)

private theorem nodupKeys_insertTerm (c : Int) (v : Nat) (l : List (Int × Nat))
    (hnd : (l.map Prod.snd).Nodup) :
    ((insertTerm c v l).map Prod.snd).Nodup := by
  induction l with
  | nil =>
    by_cases hc : c = 0
    · subst hc; simp [insertTerm]
    · have hbc : (c == 0) = false := beq_false_of_ne hc
      simp [insertTerm, hbc]
  | cons hd rest ih =>
    rcases hd with ⟨c', v'⟩
    simp only [List.map_cons] at hnd
    have ⟨hnv', hnd_rest⟩ := List.nodup_cons.mp hnd
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · have hbs : (c + c' == 0) = true := beq_iff_eq.mpr hs
        simp [insertTerm, hbs]
        exact hnd_rest
      · have hbs : (c + c' == 0) = false := beq_false_of_ne hs
        simp only [insertTerm, beq_self_eq_true, ↓reduceIte, hbs, Bool.false_eq_true, List.map_cons]
        exact List.nodup_cons.mpr ⟨hnv', hnd_rest⟩
    · have hbv : (v == v') = false := beq_false_of_ne hv
      simp only [insertTerm, hbv, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, ih hnd_rest⟩
      intro hmem
      rcases mem_map_snd_insertTerm c v v' rest hmem with heq | hrest
      · exact hv heq.symm
      · exact hnv' hrest

private theorem nodupKeys_simplifyCoeffs (l : List (Int × Nat)) :
    ((simplifyCoeffs l).map Prod.snd).Nodup := by
  unfold simplifyCoeffs
  have hgen : ∀ acc : List (Int × Nat), (acc.map Prod.snd).Nodup →
      ((l.foldl (fun a (c, v) => insertTerm c v a) acc).map Prod.snd).Nodup := by
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons hd rest ih =>
      intro acc hacc
      rcases hd with ⟨c, v⟩
      simp only [List.foldl_cons]
      exact ih (insertTerm c v acc) (nodupKeys_insertTerm c v acc hacc)
  exact hgen [] List.nodup_nil

private theorem coeffOf_foldl_insert (u : Nat) (acc l : List (Int × Nat)) :
    coeffOf u (l.foldl (fun a (c, v) => insertTerm c v a) acc) = coeffOf u acc + coeffOf u l := by
  induction l generalizing acc with
  | nil => simp [coeffOf]
  | cons hd rest ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.foldl_cons, coeffOf]
    rw [ih, coeffOf_insertTerm c v u acc]
    omega

private theorem coeffOf_simplifyCoeffs (u : Nat) (l : List (Int × Nat)) :
    coeffOf u (simplifyCoeffs l) = coeffOf u l := by
  unfold simplifyCoeffs
  rw [coeffOf_foldl_insert]
  simp [coeffOf]

private theorem coeffOf_mem_of_nodupKeys (l : List (Int × Nat))
    (hnd : (l.map Prod.snd).Nodup) {c : Int} {v : Nat} (hmem : (c, v) ∈ l) :
    coeffOf v l = c := by
  induction l with
  | nil => cases hmem
  | cons hd rest ih =>
    rcases hd with ⟨c', v'⟩
    simp only [List.map_cons] at hnd
    have ⟨hnv', hnd_rest⟩ := List.nodup_cons.mp hnd
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hrest
    · cases heq
      have hzeros : coeffOf v rest = 0 := by
        clear ih hnd hnd_rest
        induction rest with
        | nil => rfl
        | cons hd2 r2 ihr =>
          rcases hd2 with ⟨c2, v2⟩
          have hv2 : v2 ≠ v := by
            intro h
            apply hnv'
            simp [h]
          have hnv_r2 : v ∉ r2.map Prod.snd := fun hm => hnv' (by simp [hm])
          have hb : (v2 == v) = false := beq_false_of_ne hv2
          simp [coeffOf, hb, ihr hnv_r2]
      simp [coeffOf, hzeros]
    · have hv'ne : v' ≠ v := by
        intro h
        apply hnv'
        subst h
        clear ih hnd hnd_rest hnv'
        induction rest with
        | nil => cases hrest
        | cons hd2 r2 ihr =>
          simp only [List.mem_cons] at hrest
          rcases hrest with rfl | hr2
          · simp
          · simp [ihr hr2]
      have hb : (v' == v) = false := beq_false_of_ne hv'ne
      simp [coeffOf, hb, ih hnd_rest hrest]

private def clauseTerms (F : Formula1in3) (U : List Int) : List (Int × IntLinearIneq) :=
  (F.zip U).map (fun p =>
    if 0 ≤ p.2 then (p.2, ⟨[(1, p.1.1), (1, p.1.2.1), (1, p.1.2.2)], 1⟩)
    else (-p.2, ⟨[(-1, p.1.1), (-1, p.1.2.1), (-1, p.1.2.2)], -1⟩))

private def boxTerms (n : Nat) (muHi muLo : List Nat) : List (Int × IntLinearIneq) :=
  (List.range n).flatMap (fun i =>
    [(Int.ofNat (getNat muHi i), ⟨[(1, i)], 1⟩),
     (Int.ofNat (getNat muLo i), ⟨[(-1, i)], 0⟩)])

private theorem clauseTerms_cpDerivable {F : Formula1in3} {n : Nat} (U : List Int) :
    ∀ t ∈ clauseTerms F U, 0 ≤ t.1 ∧ CPDerivable F n t.2 := by
  intro t ht
  unfold clauseTerms at ht
  rw [List.mem_map] at ht
  rcases ht with ⟨⟨cl, u⟩, hmem, rfl⟩
  have hclF : cl ∈ F := by
    induction F generalizing U with
    | nil => cases hmem
    | cons c Fs ih =>
      cases U with
      | nil => cases hmem
      | cons _ Us =>
        change (cl, u) ∈ (c, _) :: List.zip Fs Us at hmem
        rw [List.mem_cons] at hmem
        rcases hmem with heq | hrest
        · cases heq; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih Us hrest)
  by_cases hu : 0 ≤ u
  · simp only [hu, ↓reduceIte]
    exact ⟨trivial, CPDerivable.clause_upper cl hclF⟩
  · simp only [hu, ↓reduceIte]
    exact ⟨by omega, CPDerivable.clause_lower cl hclF⟩

private theorem boxTerms_cpDerivable {F : Formula1in3} {n : Nat} (muHi muLo : List Nat) :
    ∀ t ∈ boxTerms n muHi muLo, 0 ≤ t.1 ∧ CPDerivable F n t.2 := by
  intro t ht
  unfold boxTerms at ht
  rw [mem_flatMap_iff] at ht
  rcases ht with ⟨i, hi_mem, ht_mem⟩
  have hi : i < n := lt_of_mem_range hi_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_mem
  rcases ht_mem with rfl | rfl
  · exact ⟨Int.natCast_nonneg _, CPDerivable.box_upper i hi⟩
  · exact ⟨Int.natCast_nonneg _, CPDerivable.box_lower i hi⟩

private theorem coeffOf_clauseTerms (F : Formula1in3) (U : List Int) (v : Nat) :
    coeffOf v (linComb (clauseTerms F U)).coeffs = ATu F U v := by
  induction F generalizing U with
  | nil => simp [clauseTerms, linComb, coeffOf, ATu]
  | cons cl Fs ih =>
    cases U with
    | nil => simp [clauseTerms, linComb, coeffOf, ATu]
    | cons u Us =>
      have hstep : clauseTerms (cl :: Fs) (u :: Us) =
          (if 0 ≤ u then (u, ⟨[(1, cl.1), (1, cl.2.1), (1, cl.2.2)], 1⟩)
           else (-u, ⟨[(-1, cl.1), (-1, cl.2.1), (-1, cl.2.2)], -1⟩)) ::
          clauseTerms Fs Us := rfl
      rw [hstep]
      simp only [linComb, addIneq, coeffOf_append, ih Us]
      rw [ATu_cons]
      have hterm : coeffOf v (scaleIneq
          (if 0 ≤ u then u else -u)
          (if 0 ≤ u then ⟨[(1, cl.1), (1, cl.2.1), (1, cl.2.2)], 1⟩
           else ⟨[(-1, cl.1), (-1, cl.2.1), (-1, cl.2.2)], -1⟩)).coeffs =
          u * clauseVarMult cl v := by
        by_cases hu : 0 ≤ u
        · simp only [hu, ↓reduceIte, scaleIneq, coeffOf_scale, coeffOf]
          have hadd : (if cl.1 == v then (1 : Int) else 0) +
              ((if cl.2.1 == v then (1 : Int) else 0) +
                ((if cl.2.2 == v then (1 : Int) else 0) + 0)) =
              clauseVarMult cl v := by
            unfold clauseVarMult
            omega
          rw [hadd]
        · simp only [hu, ↓reduceIte, scaleIneq, coeffOf_scale, coeffOf]
          have hneg : (if cl.1 == v then (-1 : Int) else 0) +
              ((if cl.2.1 == v then (-1 : Int) else 0) +
                ((if cl.2.2 == v then (-1 : Int) else 0) + 0)) =
              -(clauseVarMult cl v) := by
            unfold clauseVarMult
            split <;> split <;> split <;> omega
          rw [hneg, int_mul_neg]
          rw [Int.mul_comm (-u) (clauseVarMult cl v), int_mul_neg,
            Int.mul_comm (clauseVarMult cl v) u]
          omega
      by_cases hu : 0 ≤ u
      · simp only [hu, ↓reduceIte] at hterm ⊢
        rw [hterm]
      · simp only [hu, ↓reduceIte] at hterm ⊢
        rw [hterm]

private theorem coeffOf_boxTerms (n : Nat) (muHi muLo : List Nat) (v : Nat) :
    coeffOf v (linComb (boxTerms n muHi muLo)).coeffs =
      if v < n then Int.ofNat (getNat muHi v) - Int.ofNat (getNat muLo v) else 0 := by
  have hlin_app : ∀ l1 l2 : List (Int × IntLinearIneq),
      coeffOf v (linComb (l1 ++ l2)).coeffs =
      coeffOf v (linComb l1).coeffs + coeffOf v (linComb l2).coeffs := by
    intro l1 l2
    induction l1 with
    | nil => simp [linComb, coeffOf]
    | cons hd tl ih =>
      cases hd
      simp only [List.cons_append, linComb, addIneq, coeffOf_append, ih]
      omega
  induction n with
  | zero => simp [boxTerms, linComb, coeffOf]
  | succ k ih =>
    unfold boxTerms
    rw [List.range_succ, flatMap_append_list, hlin_app]
    have hk_box : ((List.range k).flatMap (fun i =>
        [(Int.ofNat (getNat muHi i), ⟨[(1, i)], 1⟩),
         (Int.ofNat (getNat muLo i), ⟨[(-1, i)], 0⟩)])) = boxTerms k muHi muLo := rfl
    rw [hk_box, ih]
    have hlast : coeffOf v (linComb ([k].flatMap (fun i =>
        [(Int.ofNat (getNat muHi i), ⟨[(1, i)], 1⟩),
         (Int.ofNat (getNat muLo i), ⟨[(-1, i)], 0⟩)]))).coeffs =
        if v == k then Int.ofNat (getNat muHi k) - Int.ofNat (getNat muLo k) else 0 := by
      change coeffOf v
        [(Int.ofNat (getNat muHi k) * 1, k), (Int.ofNat (getNat muLo k) * (-1), k)] =
        if v == k then Int.ofNat (getNat muHi k) - Int.ofNat (getNat muLo k) else 0
      simp only [coeffOf, Int.mul_one, int_mul_neg, Int.add_zero]
      by_cases hvk : v = k
      · subst hvk; simp; omega
      · have hbv : (k == v) = false := beq_false_of_ne (Ne.symm hvk)
        have hbv' : (v == k) = false := beq_false_of_ne hvk
        simp [hbv, hbv']
    rw [hlast]
    by_cases hvk : v = k
    · subst hvk
      have hlt1 : v < v + 1 := Nat.lt_succ_self v
      have hnlt : ¬ (v < v) := Nat.lt_irrefl v
      simp [hlt1, hnlt]
    · by_cases hvk_lt : v < k
      · have hlt1 : v < k + 1 := Nat.lt_succ_of_lt hvk_lt
        have hbv : (v == k) = false := beq_false_of_ne hvk
        simp [hlt1, hvk_lt, hbv]
      · have hnlt1 : ¬ (v < k + 1) := by omega
        have hbv : (v == k) = false := beq_false_of_ne hvk
        simp [hnlt1, hvk_lt, hbv]

private theorem rhs_clauseTerms (F : Formula1in3) (U : List Int) (hU : U.length = F.length) :
    (linComb (clauseTerms F U)).rhs = U.sum := by
  induction F generalizing U with
  | nil =>
    cases U with
    | nil => simp [clauseTerms, linComb]
    | cons _ _ => simp at hU
  | cons cl Fs ih =>
    cases U with
    | nil => simp at hU
    | cons u Us =>
      simp only [List.length_cons] at hU
      have hU' : Us.length = Fs.length := by omega
      have hstep : clauseTerms (cl :: Fs) (u :: Us) =
          (if 0 ≤ u then (u, ⟨[(1, cl.1), (1, cl.2.1), (1, cl.2.2)], 1⟩)
           else (-u, ⟨[(-1, cl.1), (-1, cl.2.1), (-1, cl.2.2)], -1⟩)) ::
          clauseTerms Fs Us := rfl
      rw [hstep]
      simp only [linComb, addIneq, List.sum_cons]
      rw [ih Us hU']
      by_cases hu : 0 ≤ u
      · simp [hu, scaleIneq]
      · simp [hu, scaleIneq]

private theorem rhs_boxTerms (n : Nat) (muHi muLo : List Nat) (hHi : muHi.length = n) :
    (linComb (boxTerms n muHi muLo)).rhs = Int.ofNat muHi.sum := by
  have hlin_app : ∀ l1 l2 : List (Int × IntLinearIneq),
      (linComb (l1 ++ l2)).rhs = (linComb l1).rhs + (linComb l2).rhs := by
    intro l1 l2
    induction l1 with
    | nil => simp [linComb]
    | cons hd tl ih =>
      cases hd
      simp only [List.cons_append, linComb, addIneq, ih]
      omega
  have hrange : (linComb (boxTerms n muHi muLo)).rhs =
      ((List.range n).map (fun i => Int.ofNat (getNat muHi i))).sum := by
    clear hHi
    induction n with
    | zero => rfl
    | succ k ih =>
      unfold boxTerms
      rw [List.range_succ, flatMap_append_list, List.map_append, sum_append_int, hlin_app]
      have hk_box : ((List.range k).flatMap (fun i =>
          [(Int.ofNat (getNat muHi i), ⟨[(1, i)], 1⟩),
           (Int.ofNat (getNat muLo i), ⟨[(-1, i)], 0⟩)])) = boxTerms k muHi muLo := rfl
      rw [hk_box, ih]
      have hlast_lhs : (linComb ([k].flatMap (fun i =>
          [(Int.ofNat (getNat muHi i), ⟨[(1, i)], 1⟩),
           (Int.ofNat (getNat muLo i), ⟨[(-1, i)], 0⟩)]))).rhs =
          Int.ofNat (getNat muHi k) := by
        change Int.ofNat (getNat muHi k) * 1 + (Int.ofNat (getNat muLo k) * 0 + 0) =
          Int.ofNat (getNat muHi k)
        simp only [Int.mul_one, Int.mul_zero, Int.add_zero]
      have hlast_rhs : (([k].map (fun i => Int.ofNat (getNat muHi i))).sum) =
          Int.ofNat (getNat muHi k) := by
        simp
      rw [hlast_lhs, hlast_rhs]
  rw [hrange, ← hHi]
  exact sum_range_getNat_ofNat muHi

private theorem ATu_eq_zero_of_ge (F : Formula1in3) (n : Nat) (U : List Int) (v : Nat)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n) (hv : ¬ v < n) :
    ATu F U v = 0 := by
  induction F generalizing U with
  | nil => simp [ATu]
  | cons cl Fs ih =>
    cases U with
    | nil => simp [ATu]
    | cons u Us =>
      have hcl := hVars cl List.mem_cons_self
      have hFs : ∀ c ∈ Fs, c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n :=
        fun c hc => hVars c (List.mem_cons_of_mem _ hc)
      have hb1 : (cl.1 == v) = false := beq_false_of_ne (by omega)
      have hb2 : (cl.2.1 == v) = false := beq_false_of_ne (by omega)
      have hb3 : (cl.2.2 == v) = false := beq_false_of_ne (by omega)
      have hmult : clauseVarMult cl v = 0 := by simp [clauseVarMult, hb1, hb2, hb3]
      rw [ATu_cons, hmult, ih Us hFs]
      simp

/-- **Cutting Planes Bridge for Rank-1 CG Cuts:**
    Every `Rank1CGCut F n` corresponds to an explicit `CPDerivable F n` derivation
    yielding an inequality `ineq'` with identical RHS `cut.bFloor` and identical linear form
    `evalLin x ineq'.coeffs = evalLin x cut.ineq.coeffs` for all Boolean assignments `x`. -/
theorem rank1_cg_cut_cp_derivable {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n) :
    ∃ ineq' : IntLinearIneq,
      CPDerivable F n ineq' ∧
      ineq'.rhs = cut.bFloor ∧
      (∀ x : Nat → Bool, evalLin x ineq'.coeffs = evalLin x cut.ineq.coeffs) := by
  let terms := clauseTerms F cut.U ++ boxTerms n cut.muHi cut.muLo
  let ineq0 := linComb terms
  have hDer0 : CPDerivable F n ineq0 := by
    apply cpDerivable_linComb
    intro t ht
    rw [List.mem_append] at ht
    rcases ht with h1 | h2
    · exact clauseTerms_cpDerivable cut.U t h1
    · exact boxTerms_cpDerivable cut.muHi cut.muLo t h2
  let ineq1 : IntLinearIneq := ⟨simplifyCoeffs ineq0.coeffs, ineq0.rhs⟩
  have hDer1 : CPDerivable F n ineq1 := CPDerivable.simplify ineq0 hDer0
  have hlin_app_coeffs : ∀ (l1 l2 : List (Int × IntLinearIneq)) (v : Nat),
      coeffOf v (linComb (l1 ++ l2)).coeffs =
      coeffOf v (linComb l1).coeffs + coeffOf v (linComb l2).coeffs := by
    intro l1 l2 v
    induction l1 with
    | nil => simp [linComb, coeffOf]
    | cons hd tl ih =>
      cases hd
      simp only [List.cons_append, linComb, addIneq, coeffOf_append, ih]
      omega
  have hlin_app_rhs : ∀ l1 l2 : List (Int × IntLinearIneq),
      (linComb (l1 ++ l2)).rhs = (linComb l1).rhs + (linComb l2).rhs := by
    intro l1 l2
    induction l1 with
    | nil => simp [linComb]
    | cons hd tl ih =>
      cases hd
      simp only [List.cons_append, linComb, addIneq, ih]
      omega
  have hrhs0 : ineq0.rhs = cut.preRHS := by
    dsimp [ineq0, terms]
    rw [hlin_app_rhs, rhs_clauseTerms F cut.U cut.hU, rhs_boxTerms n cut.muHi cut.muLo cut.hHi]
    rfl
  have hdiv : ∀ p ∈ ineq1.coeffs, p.1 % cut.D = 0 := by
    intro p hp
    rcases p with ⟨c, v⟩
    have hnd := nodupKeys_simplifyCoeffs ineq0.coeffs
    have hc_eq : coeffOf v (simplifyCoeffs ineq0.coeffs) = c :=
      coeffOf_mem_of_nodupKeys (simplifyCoeffs ineq0.coeffs) hnd hp
    rw [coeffOf_simplifyCoeffs] at hc_eq
    dsimp [ineq0, terms] at hc_eq
    rw [hlin_app_coeffs, coeffOf_clauseTerms, coeffOf_boxTerms] at hc_eq
    by_cases hv : v < n
    · simp only [hv, ↓reduceIte] at hc_eq
      have hc_mul : c = cut.D * getInt cut.a v := by
        have h := cut.hCoeff v hv
        omega
      rw [hc_mul]
      have he := emod_shift_mul (D := cut.D) (t := 0) (k := getInt cut.a v) cut.hD
      rw [Int.zero_add] at he
      exact he
    · simp only [hv, ↓reduceIte, Int.add_zero] at hc_eq
      rw [ATu_eq_zero_of_ge F n cut.U v hVars hv] at hc_eq
      rw [← hc_eq]
      simp
  let ineq' : IntLinearIneq := ⟨ineq1.coeffs.map (fun (c, v) => (c / cut.D, v)), ineq1.rhs / cut.D⟩
  have hDer' : CPDerivable F n ineq' :=
    CPDerivable.gomory_chvatal cut.D ineq1 cut.hD hdiv hDer1
  have hrhs' : ineq'.rhs = cut.bFloor := by
    dsimp [ineq', ineq1]
    rw [hrhs0]
    rfl
  have heval_lin0 : ∀ x : Nat → Bool,
      evalLin x ineq0.coeffs = cut.D * evalLin x cut.ineq.coeffs := by
    intro x
    have hlin_app_eval : ∀ l1 l2 : List (Int × IntLinearIneq),
        evalLin x (linComb (l1 ++ l2)).coeffs =
        evalLin x (linComb l1).coeffs + evalLin x (linComb l2).coeffs := by
      intro l1 l2
      induction l1 with
      | nil => simp [linComb, evalLin]
      | cons hd tl ih =>
        cases hd
        simp only [List.cons_append, linComb, addIneq, evalLin_append, ih]
        omega
    have heval_clause : evalLin x (linComb (clauseTerms F cut.U)).coeffs =
        ((List.range n).map (fun i => ATu F cut.U i * bitInt (x i))).sum := by
      have h_eq : ∀ (G : Formula1in3) (W : List Int),
          (∀ cl ∈ G, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n) →
          evalLin x (linComb (clauseTerms G W)).coeffs =
            ((List.range n).map (fun i => ATu G W i * bitInt (x i))).sum := by
        intro G
        induction G with
        | nil =>
          intro W _
          simp [clauseTerms, linComb, evalLin, ATu, sum_map_const_int]
        | cons cl Fs ih =>
          intro W hG
          cases W with
          | nil => simp [clauseTerms, linComb, evalLin, ATu, sum_map_const_int]
          | cons u Us =>
            have hcl := hG cl List.mem_cons_self
            have hFs : ∀ c ∈ Fs, c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n :=
              fun c hc => hG c (List.mem_cons_of_mem _ hc)
            have hstep : clauseTerms (cl :: Fs) (u :: Us) =
                (if 0 ≤ u then (u, ⟨[(1, cl.1), (1, cl.2.1), (1, cl.2.2)], 1⟩)
                 else (-u, ⟨[(-1, cl.1), (-1, cl.2.1), (-1, cl.2.2)], -1⟩)) ::
                clauseTerms Fs Us := rfl
            rw [hstep]
            simp only [linComb, addIneq, evalLin_append, ih Us hFs]
            have heval_hd : evalLin x (scaleIneq
                (if 0 ≤ u then u else -u)
                (if 0 ≤ u then ⟨[(1, cl.1), (1, cl.2.1), (1, cl.2.2)], 1⟩
                 else ⟨[(-1, cl.1), (-1, cl.2.1), (-1, cl.2.2)], -1⟩)).coeffs =
                u * (bitInt (x cl.1) + bitInt (x cl.2.1) + bitInt (x cl.2.2)) := by
              by_cases hu : 0 ≤ u
              · simp only [hu, ↓reduceIte, scaleIneq, evalLin_scale, evalLin,
                  Int.one_mul, Int.add_zero, Int.add_assoc]
              · simp only [hu, ↓reduceIte, scaleIneq, evalLin_scale, evalLin, Int.add_zero]
                have hneg_sum : (-1 : Int) * bitInt (x cl.1) +
                    ((-1) * bitInt (x cl.2.1) + (-1) * bitInt (x cl.2.2)) =
                    -(bitInt (x cl.1) + bitInt (x cl.2.1) + bitInt (x cl.2.2)) := by omega
                rw [hneg_sum, int_mul_neg]
                rw [Int.mul_comm (-u) (bitInt (x cl.1) + bitInt (x cl.2.1) + bitInt (x cl.2.2)),
                  int_mul_neg,
                  Int.mul_comm (bitInt (x cl.1) + bitInt (x cl.2.1) + bitInt (x cl.2.2)) u]
                omega
            have hcongr : (List.range n).map (fun i => ATu (cl :: Fs) (u :: Us) i * bitInt (x i)) =
                (List.range n).map (fun i =>
                  u * (clauseVarMult cl i * bitInt (x i)) + ATu Fs Us i * bitInt (x i)) := by
              apply List.map_congr_left
              intro i _
              rw [ATu_cons, Int.add_mul, Int.mul_assoc]
            by_cases hu : 0 ≤ u
            · simp only [hu, ↓reduceIte] at heval_hd ⊢
              rw [heval_hd, hcongr, sum_map_add_int, sum_map_mul_left_int,
                sum_range_clauseVarMult_mul_bitInt x n cl hcl.1 hcl.2.1 hcl.2.2]
            · simp only [hu, ↓reduceIte] at heval_hd ⊢
              rw [heval_hd, hcongr, sum_map_add_int, sum_map_mul_left_int,
                sum_range_clauseVarMult_mul_bitInt x n cl hcl.1 hcl.2.1 hcl.2.2]
      exact h_eq F cut.U hVars
    have heval_box : evalLin x (linComb (boxTerms n cut.muHi cut.muLo)).coeffs =
        ((List.range n).map (fun i =>
          (Int.ofNat (getNat cut.muHi i) - Int.ofNat (getNat cut.muLo i)) * bitInt (x i))).sum := by
      have h_eq : ∀ m : Nat,
          evalLin x (linComb (boxTerms m cut.muHi cut.muLo)).coeffs =
            ((List.range m).map (fun i =>
              (Int.ofNat (getNat cut.muHi i) - Int.ofNat (getNat cut.muLo i)) *
                bitInt (x i))).sum := by
        intro m
        induction m with
        | zero => simp [boxTerms, linComb, evalLin]
        | succ k ih =>
          unfold boxTerms
          rw [List.range_succ, flatMap_append_list, List.map_append, sum_append_int, hlin_app_eval]
          have hk_box : ((List.range k).flatMap (fun i =>
              [(Int.ofNat (getNat cut.muHi i), ⟨[(1, i)], 1⟩),
               (Int.ofNat (getNat cut.muLo i), ⟨[(-1, i)], 0⟩)])) =
              boxTerms k cut.muHi cut.muLo := rfl
          rw [hk_box, ih]
          have hlast_lhs : evalLin x (linComb ([k].flatMap (fun i =>
              [(Int.ofNat (getNat cut.muHi i), ⟨[(1, i)], 1⟩),
               (Int.ofNat (getNat cut.muLo i), ⟨[(-1, i)], 0⟩)]))).coeffs =
              (Int.ofNat (getNat cut.muHi k) - Int.ofNat (getNat cut.muLo k)) * bitInt (x k) := by
            change Int.ofNat (getNat cut.muHi k) * 1 * bitInt (x k) +
                (Int.ofNat (getNat cut.muLo k) * (-1) * bitInt (x k) + 0) =
              (Int.ofNat (getNat cut.muHi k) - Int.ofNat (getNat cut.muLo k)) * bitInt (x k)
            rw [Int.mul_one, int_mul_neg, Int.mul_one, int_sub_mul]
            rw [Int.mul_comm (-(Int.ofNat (getNat cut.muLo k))) (bitInt (x k)),
              int_mul_neg, Int.mul_comm (bitInt (x k)) (Int.ofNat (getNat cut.muLo k))]
            omega
          have hlast_rhs : (([k].map (fun i =>
              (Int.ofNat (getNat cut.muHi i) - Int.ofNat (getNat cut.muLo i)) * bitInt (x i))).sum) =
              (Int.ofNat (getNat cut.muHi k) - Int.ofNat (getNat cut.muLo k)) * bitInt (x k) := by
            simp
          rw [hlast_lhs, hlast_rhs]
      exact h_eq n
    dsimp [ineq0, terms]
    rw [hlin_app_eval, heval_clause, heval_box, ← sum_map_add_int]
    have hcongr_rhs : (List.range n).map (fun i =>
        ATu F cut.U i * bitInt (x i) +
        (Int.ofNat (getNat cut.muHi i) - Int.ofNat (getNat cut.muLo i)) * bitInt (x i)) =
        (List.range n).map (fun i => (cut.D * getInt cut.a i) * bitInt (x i)) := by
      apply List.map_congr_left
      intro i hi_mem
      have hi : i < n := lt_of_mem_range hi_mem
      rw [cut.hCoeff i hi, int_sub_mul, int_sub_mul, Int.add_mul]
      omega
    rw [hcongr_rhs]
    unfold Rank1CGCut.ineq
    rw [evalLin_range_int, ← sum_map_mul_left_int]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [Int.mul_assoc]
  refine ⟨ineq', hDer', hrhs', ?_⟩
  intro x
  apply int_eq_of_mul_eq_mul_left cut.hD
  have hdiv_eq : evalLin x ineq1.coeffs = cut.D * evalLin x ineq'.coeffs :=
    evalLin_div_factor x cut.D ineq1.coeffs hdiv
  rw [← hdiv_eq]
  dsimp [ineq1]
  rw [evalLin_simplifyCoeffs, heval_lin0 x]

/-- **Hypertree Balanced `1/3`-Average Ensemble:**
    By structural induction on `IsHypertree V F`, every hypertree admits a nonempty list `xs`
    of 1-in-3 satisfying assignments whose coordinate averages are all identically `1/3`
    (`3 * ∑_{x ∈ xs} bitInt (x v) = xs.length` for every variable `v`). -/
theorem hypertree_balanced_ensemble {V : List Nat} {F : Formula1in3}
    (hT : IsHypertree V F) :
    ∃ xs : List (Nat → Bool),
      xs ≠ [] ∧
      (∀ x ∈ xs, SatisfiesFormula F x) ∧
      (∀ v : Nat, 3 * (xs.map (fun x => bitInt (x v))).sum = Int.ofNat xs.length) := by
  induction hT with
  | root _ =>
    let xs : List (Nat → Bool) := [fun _ => true, fun _ => false, fun _ => false]
    refine ⟨xs, ?_, ?_, ?_⟩
    · simp [xs]
    · intro x _ cl hcl
      simp at hcl
    · intro v
      simp [xs]
  | attach V F u a b hT' hu ha hb hab ih =>
    rcases ih with ⟨xs, hne, hSat, hBal⟩
    have hua : u ≠ a := fun h => ha (h ▸ hu)
    have hub : u ≠ b := fun h => hb (h ▸ hu)
    have hvars := hypertree_clause_vars_in hT'
    let ext : (Nat → Bool) → List (Nat → Bool) := fun y =>
      if y u then
        [setVar (setVar y a false) b false, setVar (setVar y a false) b false]
      else
        [setVar (setVar y a true) b false, setVar (setVar y a false) b true]
    let xs' : List (Nat → Bool) := xs.flatMap ext
    have hlen' : xs'.length = 2 * xs.length := by
      dsimp [xs']
      clear hSat hBal hne
      induction xs with
      | nil => rfl
      | cons y ys ihl =>
        change (ext y ++ ys.flatMap ext).length = 2 * (ys.length + 1)
        rw [List.length_append, ihl]
        have hext_len : (ext y).length = 2 := by
          dsimp [ext]
          cases y u <;> rfl
        omega
    have hne' : xs' ≠ [] := by
      intro hemp
      rw [hemp] at hlen'
      cases xs with
      | nil => exact hne rfl
      | cons _ _ => simp only [List.length_nil, List.length_cons] at hlen'; omega
    have hSat' : ∀ x ∈ xs', SatisfiesFormula ((u, a, b) :: F) x := by
      intro x hx
      dsimp [xs'] at hx
      rw [mem_flatMap_iff] at hx
      rcases hx with ⟨y, hy, hx_ext⟩
      have hpres : ∀ (ba bb : Bool) (cl : Nat × Nat × Nat), cl ∈ F →
          Clause1in3 (setVar (setVar y a ba) b bb) cl.1 cl.2.1 cl.2.2 := by
        intro ba bb cl hmem
        have ⟨h1, h2, h3⟩ := hvars cl hmem
        have h1a : cl.1 ≠ a := fun h => ha (h ▸ h1)
        have h1b : cl.1 ≠ b := fun h => hb (h ▸ h1)
        have h2a : cl.2.1 ≠ a := fun h => ha (h ▸ h2)
        have h2b : cl.2.1 ≠ b := fun h => hb (h ▸ h2)
        have h3a : cl.2.2 ≠ a := fun h => ha (h ▸ h3)
        have h3b : cl.2.2 ≠ b := fun h => hb (h ▸ h3)
        have hc := hSat y hy cl hmem
        unfold Clause1in3 at hc ⊢
        simp only [setVar, h1a, h1b, h2a, h2b, h3a, h3b, ↓reduceIte]
        exact hc
      dsimp [ext] at hx_ext
      cases hyu : y u with
      | true =>
        simp only [hyu, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx_ext
        rcases hx_ext with rfl | rfl <;>
        · intro cl hcl
          simp only [List.mem_cons] at hcl
          rcases hcl with rfl | hmem
          · unfold Clause1in3
            simp [setVar, hua, hub, hab, hyu]
          · exact hpres false false cl hmem
      | false =>
        simp only [hyu, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx_ext
        rcases hx_ext with rfl | rfl
        · intro cl hcl
          simp only [List.mem_cons] at hcl
          rcases hcl with rfl | hmem
          · unfold Clause1in3
            simp [setVar, hua, hub, hab, hyu]
          · exact hpres true false cl hmem
        · intro cl hcl
          simp only [List.mem_cons] at hcl
          rcases hcl with rfl | hmem
          · unfold Clause1in3
            simp [setVar, hua, hub, hab, hyu]
          · exact hpres false true cl hmem
    have hBal' : ∀ v : Nat,
        3 * (xs'.map (fun x => bitInt (x v))).sum = Int.ofNat xs'.length := by
      intro v
      dsimp [xs']
      rw [sum_map_flatMap_int, hlen']
      change 3 * (xs.map (fun y => ((ext y).map (fun x => bitInt (x v))).sum)).sum =
        Int.ofNat (2 * xs.length)
      by_cases hva : v = a
      · subst hva
        have hcongr : xs.map (fun y => ((ext y).map (fun x => bitInt (x v))).sum) =
            xs.map (fun y => 1 - bitInt (y u)) := by
          apply List.map_congr_left
          intro y _
          dsimp [ext]
          cases hyu : y u <;> simp [setVar, hab]
        rw [hcongr, sum_map_sub_int, sum_map_const_int, Int.mul_one]
        have hu_bal := hBal u
        have hnat2 : Int.ofNat (2 * xs.length) = 2 * Int.ofNat xs.length := by
          simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; rfl
        omega
      · by_cases hvb : v = b
        · subst hvb
          have hcongr : xs.map (fun y => ((ext y).map (fun x => bitInt (x v))).sum) =
              xs.map (fun y => 1 - bitInt (y u)) := by
            apply List.map_congr_left
            intro y _
            dsimp [ext]
            cases hyu : y u <;> simp [setVar]
          rw [hcongr, sum_map_sub_int, sum_map_const_int, Int.mul_one]
          have hu_bal := hBal u
          have hnat2 : Int.ofNat (2 * xs.length) = 2 * Int.ofNat xs.length := by
            simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; rfl
          omega
        · have hcongr : xs.map (fun y => ((ext y).map (fun x => bitInt (x v))).sum) =
              xs.map (fun y => 2 * bitInt (y v)) := by
            apply List.map_congr_left
            intro y _
            dsimp [ext]
            cases hyu : y u <;> simp [setVar, hva, hvb] <;> omega
          rw [hcongr, sum_map_mul_left_int]
          have hv_bal := hBal v
          have hnat2 : Int.ofNat (2 * xs.length) = 2 * Int.ofNat xs.length := by
            simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; rfl
          omega
    exact ⟨xs', hne', hSat', hBal'⟩

/-- Corollary restricted to vertices `v ∈ V`. -/
theorem hypertree_balanced_ensemble_on_V {V : List Nat} {F : Formula1in3}
    (hT : IsHypertree V F) :
    ∃ xs : List (Nat → Bool),
      xs ≠ [] ∧
      (∀ x ∈ xs, SatisfiesFormula F x) ∧
      (∀ v ∈ V, 3 * (xs.map (fun x => bitInt (x v))).sum = Int.ofNat xs.length) := by
  rcases hypertree_balanced_ensemble hT with ⟨xs, hne, hSat, hBal⟩
  exact ⟨xs, hne, hSat, fun v _ => hBal v⟩

/-- Exact `3`-scaled evaluation of `coeffs` at the uniform point `x^* = (1/3, ..., 1/3)`:
    `3 * ∑ (c, v) ∈ coeffs, c * (1/3) = ∑ (c, v) ∈ coeffs, c`. -/
def evalOneThirdScaled (coeffs : List (Int × Nat)) : Int :=
  (coeffs.map Prod.fst).sum

theorem evalLin_sum_of_balanced (xs : List (Nat → Bool))
    (hBal : ∀ v : Nat, 3 * (xs.map (fun x => bitInt (x v))).sum = Int.ofNat xs.length)
    (coeffs : List (Int × Nat)) :
    3 * (xs.map (fun x => evalLin x coeffs)).sum =
    Int.ofNat xs.length * evalOneThirdScaled coeffs := by
  induction coeffs with
  | nil =>
    simp [evalLin, evalOneThirdScaled, sum_map_const_int]
  | cons cv rest ih =>
    rcases cv with ⟨c, v⟩
    have hcongr : xs.map (fun x => evalLin x ((c, v) :: rest)) =
        xs.map (fun x => c * bitInt (x v) + evalLin x rest) := by
      apply List.map_congr_left
      intro x _
      rfl
    rw [hcongr, sum_map_add_int, sum_map_mul_left_int, Int.mul_add]
    have hassoc : 3 * (c * (xs.map (fun x => bitInt (x v))).sum) =
        c * (3 * (xs.map (fun x => bitInt (x v))).sum) := by
      rw [← Int.mul_assoc, Int.mul_comm 3 c, Int.mul_assoc]
    rw [hassoc, hBal v, ih]
    simp only [evalOneThirdScaled, List.map_cons, List.sum_cons]
    rw [Int.mul_add, Int.mul_comm c (Int.ofNat xs.length)]

/-- **Hypertree Rank-$\infty$ (All-Rank Cutting Planes) Immunity:**
    For any hypertree `(V, F)` and any `CPDerivable F n ineq` of arbitrary Chvátal rank,
    the uniform fractional point `x^* = 1/3` satisfies `ineq`
    (`evalOneThirdScaled ineq.coeffs ≤ 3 * ineq.rhs`, i.e. `∑ c_i / 3 ≤ rhs`). -/
theorem hypertree_rank_inf_immunity {V : List Nat} {F : Formula1in3} {n : Nat}
    (hT : IsHypertree V F) {ineq : IntLinearIneq} (hDer : CPDerivable F n ineq) :
    evalOneThirdScaled ineq.coeffs ≤ 3 * ineq.rhs := by
  rcases hypertree_balanced_ensemble hT with ⟨xs, hne, hSat, hBal⟩
  have hxs_le : (xs.map (fun x => evalLin x ineq.coeffs)).sum ≤
      (xs.map (fun _ => ineq.rhs)).sum := by
    apply sum_map_le_int
    intro x hx
    exact cpDerivable_sound hDer x (hSat x hx)
  rw [sum_map_const_int] at hxs_le
  have hmul3 : 3 * (xs.map (fun x => evalLin x ineq.coeffs)).sum ≤
      3 * (Int.ofNat xs.length * ineq.rhs) :=
    Int.mul_le_mul_of_nonneg_left hxs_le (by omega)
  rw [evalLin_sum_of_balanced xs hBal ineq.coeffs] at hmul3
  have hcomm : 3 * (Int.ofNat xs.length * ineq.rhs) =
      Int.ofNat xs.length * (3 * ineq.rhs) := by
    rw [← Int.mul_assoc, Int.mul_comm 3 (Int.ofNat xs.length), Int.mul_assoc]
  rw [hcomm] at hmul3
  have hpos : 0 < Int.ofNat xs.length := by
    cases xs with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp
  exact int_le_of_mul_le_mul_left hpos hmul3

/-- No `CPDerivable` inequality of any rank over a hypertree can separate `x^* = 1/3`. -/
theorem hypertree_no_one_third_separation {V : List Nat} {F : Formula1in3} {n : Nat}
    (hT : IsHypertree V F) {ineq : IntLinearIneq} (hDer : CPDerivable F n ineq) :
    ¬ (3 * ineq.rhs < evalOneThirdScaled ineq.coeffs) := by
  have h := hypertree_rank_inf_immunity hT hDer
  omega

/-- No `CPDerivable` derivation of any rank over a hypertree can derive an integer contradiction
    `0 ≤ rhs` with `rhs < 0` (corresponding to `0 ≥ 1`). -/
theorem hypertree_no_integer_contradiction {V : List Nat} {F : Formula1in3} {n : Nat}
    (hT : IsHypertree V F) {rhs : Int} (hrhs : rhs < 0) :
    ¬ CPDerivable F n ⟨[], rhs⟩ := by
  intro hDer
  have h := hypertree_rank_inf_immunity hT hDer
  simp [evalOneThirdScaled] at h
  omega

/-- Special case: `0 ≤ -1` is not `CPDerivable` over any hypertree. -/
theorem hypertree_no_zero_le_neg_one {V : List Nat} {F : Formula1in3} {n : Nat}
    (hT : IsHypertree V F) :
    ¬ CPDerivable F n ⟨[], -1⟩ :=
  hypertree_no_integer_contradiction hT (by omega)

private theorem map_fst_range_pair (n : Nat) (f : Nat → Int) :
    ((List.range n).map (fun i => (f i, i))).map Prod.fst = (List.range n).map f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.map_append, ih]
    simp

/-- Direct Rank-1 immunity corollary for `Rank1CGCut`: no rank-1 Gomory–Chvátal cut over
    a hypertree separates `x^* = 1/3`. -/
theorem hypertree_rank1_cg_no_separation {V : List Nat} {F : Formula1in3} {n : Nat}
    (hT : IsHypertree V F)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (cut : Rank1CGCut F n) :
    ¬ cut.separatesOneThird := by
  intro hSep
  rcases hypertree_balanced_ensemble hT with ⟨xs, hne, hSat, hBal⟩
  have hxs_le : (xs.map (fun x => evalLin x cut.ineq.coeffs)).sum ≤
      (xs.map (fun _ => cut.bFloor)).sum := by
    apply sum_map_le_int
    intro x hx
    exact rank1_cg_cut_sound cut hVars x (hSat x hx)
  rw [sum_map_const_int] at hxs_le
  have hmul3 : 3 * (xs.map (fun x => evalLin x cut.ineq.coeffs)).sum ≤
      Int.ofNat xs.length * (3 * cut.bFloor) := by
    have h := Int.mul_le_mul_of_nonneg_left hxs_le (by omega : (0 : Int) ≤ 3)
    rw [← Int.mul_assoc, Int.mul_comm 3 (Int.ofNat xs.length), Int.mul_assoc] at h
    exact h
  rw [evalLin_sum_of_balanced xs hBal cut.ineq.coeffs] at hmul3
  have hpos : 0 < Int.ofNat xs.length := by
    cases xs with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp
  have hle := int_le_of_mul_le_mul_left hpos hmul3
  have heval : evalOneThirdScaled cut.ineq.coeffs = cut.a.sum := by
    unfold evalOneThirdScaled Rank1CGCut.ineq
    rw [map_fst_range_pair]
    have h := sum_range_getInt cut.a
    rw [cut.ha] at h
    exact h
  unfold Rank1CGCut.separatesOneThird at hSep
  omega


/-! ## Section 7: Hall-Flow Dual-$\phi$ Expansion Bound -/

private theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact Int.mul_le_mul_of_nonneg_left h hc

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have hm := Int.mul_le_mul_of_nonneg_left hb ha
  rw [Int.mul_zero] at hm
  exact hm

private theorem sum_map_mul_right_int {α : Type} (l : List α) (f : α → Int) (c : Int) :
    (l.map (fun a => f a * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [ih, Int.add_mul]

private theorem sum_range_swap_int (m n : Nat) (g : Nat → Nat → Int) :
    ((List.range m).map (fun c => ((List.range n).map (fun i => g c i)).sum)).sum =
    ((List.range n).map (fun i => ((List.range m).map (fun c => g c i)).sum)).sum := by
  induction m with
  | zero =>
    have hz : (List.range n).map (fun i => ((List.range 0).map (fun c => g c i)).sum) =
        (List.range n).map (fun _ => (0 : Int)) := by
      apply List.map_congr_left
      intro i _
      simp
    rw [hz, sum_map_const_int]
    simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, sum_append_int, ih]
    have hrhs : (List.range n).map (fun i => ((List.range k ++ [k]).map (fun c => g c i)).sum) =
        (List.range n).map (fun i => ((List.range k).map (fun c => g c i)).sum + g k i) := by
      apply List.map_congr_left
      intro i _
      rw [List.map_append, sum_append_int]
      simp
    rw [hrhs, sum_map_add_int]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]

private theorem single_le_sum_range_nonneg (n : Nat) (g : Nat → Int)
    (hg : ∀ i, i < n → 0 ≤ g i) {i : Nat} (hi : i < n) :
    g i ≤ ((List.range n).map g).sum := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, sum_append_int]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    by_cases hik : i = k
    · subst hik
      have hnonneg : 0 ≤ ((List.range i).map g).sum := by
        have hz : ((List.range i).map (fun _ => (0 : Int))).sum ≤ ((List.range i).map g).sum := by
          apply sum_range_le_int
          intro j hj
          exact hg j (Nat.lt_succ_of_lt hj)
        rw [sum_map_const_int] at hz
        omega
      omega
    · have hilt : i < k := by omega
      have hih := ih (fun j hj => hg j (Nat.lt_succ_of_lt hj)) hilt
      have hk0 : 0 ≤ g k := hg k (Nat.lt_succ_self k)
      omega

/-- Exact integer absolute value. -/
def absInt (z : Int) : Int :=
  if 0 ≤ z then z else -z

private theorem absInt_nonneg (z : Int) : 0 ≤ absInt z := by
  unfold absInt
  split <;> omega

private theorem le_absInt (z : Int) : z ≤ absInt z := by
  unfold absInt
  split <;> omega

private theorem neg_le_absInt (z : Int) : -z ≤ absInt z := by
  unfold absInt
  split <;> omega

private theorem absInt_add_le (x y : Int) : absInt (x + y) ≤ absInt x + absInt y := by
  unfold absInt
  split <;> split <;> split <;> omega

private theorem absInt_sub_le (x y : Int) : absInt (x - y) ≤ absInt x + absInt y := by
  unfold absInt
  split <;> split <;> split <;> omega

private theorem absInt_mul_nonneg {x c : Int} (hc : 0 ≤ c) :
    absInt (x * c) = absInt x * c := by
  unfold absInt
  by_cases hx : 0 ≤ x
  · have hxc : 0 ≤ x * c := int_mul_nonneg hx hc
    simp [hx, hxc]
  · have hlt : x ≤ -1 := by omega
    have hxc_le : x * c ≤ 0 := by
      have hm := int_mul_le_mul_of_nonneg_right hlt hc
      have hneg : (-1) * c = -c := by
        rw [Int.mul_comm, int_mul_neg, Int.mul_one]
      omega
    by_cases hxc0 : x * c = 0
    · have hc0 : c = 0 := by
        apply Classical.byContradiction
        intro hcne
        have hcpos : 0 < c := by omega
        have hm := int_mul_le_mul_of_nonneg_right hlt hc
        have hneg : (-1) * c = -c := by
          rw [Int.mul_comm, int_mul_neg, Int.mul_one]
        omega
      subst hc0
      simp [hx]
    · have hnot : ¬ (0 ≤ x * c) := by omega
      simp only [hx, hnot, ↓reduceIte]
      rw [Int.mul_comm (-x) c, int_mul_neg, Int.mul_comm c x]

private theorem two_mul_absInt_le_of_norm {D u : Int} (hlo : -D < 2 * u) (hhi : 2 * u ≤ D) :
    2 * absInt u ≤ D := by
  unfold absInt
  split <;> omega

/-- Total 0-indexed clause lookup in `Formula1in3` (returns `(0, 0, 0)` out of bounds). -/
def getClause (F : Formula1in3) (c : Nat) : Nat × Nat × Nat :=
  match F, c with
  | [], _ => (0, 0, 0)
  | cl :: _, 0 => cl
  | _ :: Fs, k + 1 => getClause Fs k

private theorem getInt_mem {l : List Int} {c : Nat} (hc : c < l.length) :
    getInt l c ∈ l := by
  induction l generalizing c with
  | nil => simp at hc
  | cons u Us ih =>
    cases c with
    | zero => exact List.mem_cons_self
    | succ k =>
      simp only [List.length_cons] at hc
      exact List.mem_cons_of_mem _ (ih (by omega))

private theorem getInt_map_int (g : Int → Int) (l : List Int) (c : Nat) (hc : c < l.length) :
    getInt (l.map g) c = g (getInt l c) := by
  induction l generalizing c with
  | nil => simp at hc
  | cons u Us ih =>
    cases c with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hc
      exact ih k (by omega)

private theorem sum_range_absInt_getInt (U : List Int) :
    ((List.range U.length).map (fun c => absInt (getInt U c))).sum = (U.map absInt).sum := by
  induction U with
  | nil => simp
  | cons u Us ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [sum_range_shift_int]
    change absInt u + ((List.range Us.length).map (fun c => absInt (getInt Us c))).sum =
      absInt u + (Us.map absInt).sum
    rw [ih]

private theorem clauseVarMult_nonneg (cl : Nat × Nat × Nat) (i : Nat) :
    0 ≤ clauseVarMult cl i := by
  unfold clauseVarMult
  have h1 : 0 ≤ (if cl.1 == i then (1 : Int) else 0) := by split <;> omega
  have h2 : 0 ≤ (if cl.2.1 == i then (1 : Int) else 0) := by split <;> omega
  have h3 : 0 ≤ (if cl.2.2 == i then (1 : Int) else 0) := by split <;> omega
  omega

private theorem clauseVarMult_in_distinct {cl : Nat × Nat × Nat}
    (hdist : DistinctVarsClause cl) {i : Nat} (hi : inClause i cl) :
    clauseVarMult cl i = 1 := by
  rw [clauseVarMult_distinct cl hdist i]
  have hb : inClauseB i cl = true := (inClauseB_eq_true i cl).mpr hi
  simp [hb]

private theorem clauseVarMult_le_one_of_distinct {cl : Nat × Nat × Nat}
    (hdist : DistinctVarsClause cl) (i : Nat) :
    clauseVarMult cl i ≤ 1 := by
  rw [clauseVarMult_distinct cl hdist i]
  cases inClauseB i cl <;> simp

private theorem absInt_ATu_le_ATu_abs (F : Formula1in3) (U : List Int) (i : Nat)
    (hU : U.length = F.length) :
    absInt (ATu F U i) ≤ ATu F (U.map absInt) i := by
  induction F generalizing U with
  | nil =>
    cases U with
    | nil => simp [ATu, absInt]
    | cons _ _ => simp at hU
  | cons cl Fs ih =>
    cases U with
    | nil => simp at hU
    | cons u Us =>
      simp only [List.length_cons] at hU
      have hU' : Us.length = Fs.length := by omega
      rw [ATu_cons, List.map_cons, ATu_cons]
      have hadd := absInt_add_le (u * clauseVarMult cl i) (ATu Fs Us i)
      have hmul : absInt (u * clauseVarMult cl i) = absInt u * clauseVarMult cl i :=
        absInt_mul_nonneg (clauseVarMult_nonneg cl i)
      have hih := ih Us hU'
      omega

private theorem ATu_absInt_le_sum (F : Formula1in3) (U : List Int) (i : Nat)
    (hDist : AllDistinctVars F) (hU : U.length = F.length) :
    ATu F (U.map absInt) i ≤ (U.map absInt).sum := by
  induction F generalizing U with
  | nil =>
    cases U with
    | nil => simp [ATu]
    | cons _ _ => simp at hU
  | cons cl Fs ih =>
    cases U with
    | nil => simp at hU
    | cons u Us =>
      simp only [List.length_cons] at hU
      have hU' : Us.length = Fs.length := by omega
      have hcl_dist : DistinctVarsClause cl := hDist cl List.mem_cons_self
      have hFs_dist : AllDistinctVars Fs := fun c hc => hDist c (List.mem_cons_of_mem _ hc)
      rw [List.map_cons, ATu_cons, List.sum_cons]
      have hm1 : clauseVarMult cl i ≤ 1 := clauseVarMult_le_one_of_distinct hcl_dist i
      have hu0 : 0 ≤ absInt u := absInt_nonneg u
      have hterm : absInt u * clauseVarMult cl i ≤ absInt u := by
        have hle := Int.mul_le_mul_of_nonneg_left hm1 hu0
        rw [Int.mul_one] at hle
        exact hle
      have hih := ih Us hFs_dist hU'
      omega

private theorem ATu_absInt_nonneg (F : Formula1in3) (U : List Int) (i : Nat) :
    0 ≤ ATu F (U.map absInt) i := by
  induction F generalizing U with
  | nil => simp [ATu]
  | cons cl Fs ih =>
    cases U with
    | nil => simp [ATu]
    | cons u Us =>
      rw [List.map_cons, ATu_cons]
      have h1 : 0 ≤ absInt u * clauseVarMult cl i :=
        int_mul_nonneg (absInt_nonneg u) (clauseVarMult_nonneg cl i)
      have h2 := ih Us
      omega

private theorem two_mul_absInt_clause_le_L_plus_abs_ATu (F : Formula1in3) (U : List Int)
    (c i : Nat) (hc : c < F.length) (hU : U.length = F.length)
    (hDist : AllDistinctVars F) (hi : inClause i (getClause F c)) :
    2 * absInt (getInt U c) ≤ ATu F (U.map absInt) i + absInt (ATu F U i) := by
  induction F generalizing U c with
  | nil => simp at hc
  | cons cl Fs ih =>
    cases U with
    | nil => simp at hU
    | cons u Us =>
      simp only [List.length_cons] at hU hc
      have hU' : Us.length = Fs.length := by omega
      have hcl_dist : DistinctVarsClause cl := hDist cl List.mem_cons_self
      have hFs_dist : AllDistinctVars Fs := fun d hd => hDist d (List.mem_cons_of_mem _ hd)
      cases c with
      | zero =>
        change inClause i cl at hi
        have hm1 : clauseVarMult cl i = 1 := clauseVarMult_in_distinct hcl_dist hi
        rw [List.map_cons, ATu_cons, ATu_cons, hm1, Int.mul_one, Int.mul_one]
        change 2 * absInt u ≤ absInt u + ATu Fs (Us.map absInt) i + absInt (u + ATu Fs Us i)
        have htri := absInt_sub_le (u + ATu Fs Us i) (ATu Fs Us i)
        have heq : (u + ATu Fs Us i) - ATu Fs Us i = u := by omega
        rw [heq] at htri
        have habs := absInt_ATu_le_ATu_abs Fs Us i hU'
        omega
      | succ k =>
        have hk : k < Fs.length := by omega
        have hi' : inClause i (getClause Fs k) := hi
        have hih := ih Us k hk hU' hFs_dist hi'
        rw [List.map_cons, ATu_cons, ATu_cons]
        change 2 * absInt (getInt Us k) ≤
          absInt u * clauseVarMult cl i + ATu Fs (Us.map absInt) i +
            absInt (u * clauseVarMult cl i + ATu Fs Us i)
        have htri := absInt_sub_le (u * clauseVarMult cl i + ATu Fs Us i) (u * clauseVarMult cl i)
        have heq : (u * clauseVarMult cl i + ATu Fs Us i) - u * clauseVarMult cl i = ATu Fs Us i := by
          omega
        rw [heq] at htri
        have hmul : absInt (u * clauseVarMult cl i) = absInt u * clauseVarMult cl i :=
          absInt_mul_nonneg (clauseVarMult_nonneg cl i)
        omega

/-- **Vertex $M_v$ Dual-$\phi$ Inequality (Milestone A):**
    For any normalized clause multiplier (`2 * |U_c| ≤ D`) and any clause `c` with distinct
    variables containing `i`, `2 * |U_c| ≤ (A^T |U|)_i + phiScaled D (A^T U)_i`. -/
theorem vertex_Mv_phiScaled_bound (F : Formula1in3) (U : List Int) (D : Int)
    (c i : Nat) (hD : 0 < D) (hc : c < F.length) (hU : U.length = F.length)
    (hDist : AllDistinctVars F) (hi : inClause i (getClause F c))
    (hNorm_c : 2 * absInt (getInt U c) ≤ D) :
    2 * absInt (getInt U c) ≤ ATu F (U.map absInt) i + phiScaled D (ATu F U i) := by
  let S := ATu F U i
  let L := ATu F (U.map absInt) i
  have hbase : 2 * absInt (getInt U c) ≤ L + absInt S :=
    two_mul_absInt_clause_le_L_plus_abs_ATu F U c i hc hU hDist hi
  have habsS : absInt S ≤ L := absInt_ATu_le_ATu_abs F U i hU
  have hdiv : D * (S / D) + S % D = S := int_mul_ediv_add_emod S D
  have hm0 : 0 ≤ S % D := @Int.emod_nonneg S D (by omega)
  have hmD : S % D < D := @Int.emod_lt_of_pos S D hD
  have hphi_nonneg : 0 ≤ phiScaled D S := phiScaled_nonneg hD S
  change 2 * absInt (getInt U c) ≤ L + phiScaled D S
  by_cases hq0 : S / D = 0
  · rw [hq0, Int.mul_zero] at hdiv
    have hS_eq : S = S % D := by omega
    have hS_abs : absInt S = S % D := by
      unfold absInt
      have h0 : 0 ≤ S := by omega
      simp only [h0, ↓reduceIte]
      exact hS_eq
    by_cases hmin : S % D ≤ 2 * (D - S % D)
    · have hphi : phiScaled D S = S % D := by
        unfold phiScaled
        change (if S % D ≤ 2 * (D - S % D) then S % D else 2 * (D - S % D)) = S % D
        simp [hmin]
      omega
    · have hphi : phiScaled D S = 2 * (D - S % D) := by
        unfold phiScaled
        change (if S % D ≤ 2 * (D - S % D) then S % D else 2 * (D - S % D)) = 2 * (D - S % D)
        simp [hmin]
      omega
  · by_cases hqm1 : S / D = -1
    · have hS_eq : S = S % D - D := by
        rw [hqm1, int_mul_neg, Int.mul_one] at hdiv
        omega
      have hS_abs : absInt S = D - S % D := by
        unfold absInt
        have hnot : ¬ (0 ≤ S) := by omega
        simp only [hnot, ↓reduceIte]
        omega
      by_cases hmin : S % D ≤ 2 * (D - S % D)
      · have hphi : phiScaled D S = S % D := by
          unfold phiScaled
          change (if S % D ≤ 2 * (D - S % D) then S % D else 2 * (D - S % D)) = S % D
          simp [hmin]
        omega
      · have hphi : phiScaled D S = 2 * (D - S % D) := by
          unfold phiScaled
          change (if S % D ≤ 2 * (D - S % D) then S % D else 2 * (D - S % D)) = 2 * (D - S % D)
          simp [hmin]
        omega
    · by_cases hq_pos : 1 ≤ S / D
      · have hDq : D ≤ D * (S / D) := by
          have hm := Int.mul_le_mul_of_nonneg_left hq_pos (Int.le_of_lt hD)
          rw [Int.mul_one] at hm
          exact hm
        have hSL : S ≤ absInt S := le_absInt S
        omega
      · have hq_le : S / D + 1 ≤ -1 := by omega
        have hDq1 : D * (S / D + 1) ≤ -D := by
          have hm := Int.mul_le_mul_of_nonneg_left hq_le (Int.le_of_lt hD)
          rw [int_mul_neg, Int.mul_one] at hm
          exact hm
        rw [Int.mul_add, Int.mul_one] at hDq1
        have hSL : -S ≤ absInt S := neg_le_absInt S
        omega

/-- Integer-scaled fractional Hall-flow certificate on `F` with expansion ratio
    `β = betaNum / betaDen > 3/2` (`0 < betaDen`, `3 * betaDen < 2 * betaNum`):
    `f c i ≥ 0` flows from clause `c` to incident variable `i ∈ getClause F c`,
    delivering at least `betaNum` flow out of every active clause (`getInt U c ≠ 0`)
    and at most `betaDen` total flow into each variable `i < n`. -/
structure HallFlowCertificate (F : Formula1in3) (n : Nat) (U : List Int) where
  f : Nat → Nat → Int
  betaNum : Int
  betaDen : Int
  hDenPos : 0 < betaDen
  hBetaGt32 : 3 * betaDen < 2 * betaNum
  hfNonneg : ∀ c, c < F.length → ∀ i, i < n → 0 ≤ f c i
  hfIncident : ∀ c, c < F.length → ∀ i, i < n → ¬ inClause i (getClause F c) → f c i = 0
  hfDemand : ∀ c, c < F.length → getInt U c ≠ 0 →
    betaNum ≤ ((List.range n).map (fun i => f c i)).sum
  hfCap : ∀ i, i < n → ((List.range F.length).map (fun c => f c i)).sum ≤ betaDen

/-- **Hall-Flow $L_1$-Mass Dual-$\phi$ Expansion Bound (Normalized `U`):**
    Under `AllDistinctVars F`, normalized multipliers `U ∈ (-D/2, D/2]`, and a Hall-flow
    certificate with ratio `β = betaNum / betaDen > 3/2`,
    `(2 * betaNum - 3 * betaDen) * ||U||_1 ≤ betaDen * ∑_i phiScaled D (A^T U)_i`
    and `(2 * betaNum - 3 * betaDen) * ||U||_1 ≤ betaDen * (3 * cut.preRHS - cut.D * cut.a.sum)`. -/
theorem hall_flow_l1_phi_bound {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hDist : AllDistinctVars F)
    (hNorm : ∀ u ∈ cut.U, -cut.D < 2 * u ∧ 2 * u ≤ cut.D)
    (hf : HallFlowCertificate F n cut.U) :
    (2 * hf.betaNum - 3 * hf.betaDen) * (cut.U.map absInt).sum ≤
      hf.betaDen * ((List.range n).map (fun i => phiScaled cut.D (ATu F cut.U i))).sum ∧
    (2 * hf.betaNum - 3 * hf.betaDen) * (cut.U.map absInt).sum ≤
      hf.betaDen * (3 * cut.preRHS - cut.D * cut.a.sum) := by
  have hNorm_c : ∀ c, c < F.length → 2 * absInt (getInt cut.U c) ≤ cut.D := by
    intro c hc
    have hcu : c < cut.U.length := cut.hU ▸ hc
    have hmem : getInt cut.U c ∈ cut.U := getInt_mem hcu
    have hb := hNorm (getInt cut.U c) hmem
    exact two_mul_absInt_le_of_norm hb.1 hb.2
  have hLHS : 2 * hf.betaNum * (cut.U.map absInt).sum ≤
      ((List.range F.length).map (fun c =>
        ((List.range n).map (fun i => hf.f c i * (2 * absInt (getInt cut.U c)))).sum)).sum := by
    have hpw : ((List.range F.length).map (fun c => 2 * hf.betaNum * absInt (getInt cut.U c))).sum ≤
        ((List.range F.length).map (fun c =>
          ((List.range n).map (fun i => hf.f c i * (2 * absInt (getInt cut.U c)))).sum)).sum := by
      apply sum_range_le_int
      intro c hc
      by_cases hzero : getInt cut.U c = 0
      · have habs0 : absInt (getInt cut.U c) = 0 := by simp [hzero, absInt]
        have hzero_list : (List.range n).map (fun i => hf.f c i * (2 * absInt (getInt cut.U c))) =
            (List.range n).map (fun _ => (0 : Int)) := by
          apply List.map_congr_left
          intro i _
          rw [habs0, Int.mul_zero, Int.mul_zero]
        rw [hzero_list, habs0, Int.mul_zero, sum_map_const_int, Int.mul_zero]
        omega
      · have hdem := hf.hfDemand c hc hzero
        have habs0 : 0 ≤ 2 * absInt (getInt cut.U c) := by
          have h := absInt_nonneg (getInt cut.U c)
          omega
        have hmul := int_mul_le_mul_of_nonneg_right hdem habs0
        rw [← sum_map_mul_right_int] at hmul
        have hcomm : 2 * hf.betaNum * absInt (getInt cut.U c) =
            hf.betaNum * (2 * absInt (getInt cut.U c)) := by
          rw [Int.mul_comm 2 hf.betaNum, Int.mul_assoc]
        rw [hcomm]
        exact hmul
    have hlhs_eq : ((List.range F.length).map (fun c => 2 * hf.betaNum * absInt (getInt cut.U c))).sum =
        2 * hf.betaNum * (cut.U.map absInt).sum := by
      rw [sum_map_mul_left_int, ← cut.hU, sum_range_absInt_getInt]
    rw [← hlhs_eq]
    exact hpw
  have hMid : ((List.range F.length).map (fun c =>
        ((List.range n).map (fun i => hf.f c i * (2 * absInt (getInt cut.U c)))).sum)).sum ≤
      ((List.range F.length).map (fun c =>
        ((List.range n).map (fun i =>
          hf.f c i * (ATu F (cut.U.map absInt) i + phiScaled cut.D (ATu F cut.U i)))).sum)).sum := by
    apply sum_range_le_int
    intro c hc
    apply sum_range_le_int
    intro i hi
    by_cases hinc : inClause i (getClause F c)
    · have hmv := vertex_Mv_phiScaled_bound F cut.U cut.D c i cut.hD hc cut.hU hDist hinc (hNorm_c c hc)
      exact Int.mul_le_mul_of_nonneg_left hmv (hf.hfNonneg c hc i hi)
    · have hf0 : hf.f c i = 0 := hf.hfIncident c hc i hi hinc
      rw [hf0]
      have hz1 : 0 * (2 * absInt (getInt cut.U c)) = 0 := by
        rw [Int.mul_comm, Int.mul_zero]
      have hz2 : 0 * (ATu F (cut.U.map absInt) i + phiScaled cut.D (ATu F cut.U i)) = 0 := by
        rw [Int.mul_comm, Int.mul_zero]
      rw [hz1, hz2]
      omega
  have hRHS : ((List.range F.length).map (fun c =>
        ((List.range n).map (fun i =>
          hf.f c i * (ATu F (cut.U.map absInt) i + phiScaled cut.D (ATu F cut.U i)))).sum)).sum ≤
      hf.betaDen * (3 * (cut.U.map absInt).sum +
        ((List.range n).map (fun i => phiScaled cut.D (ATu F cut.U i))).sum) := by
    rw [sum_range_swap_int]
    have hcap_sum : ((List.range n).map (fun i =>
          ((List.range F.length).map (fun c =>
            hf.f c i * (ATu F (cut.U.map absInt) i + phiScaled cut.D (ATu F cut.U i)))).sum)).sum ≤
        ((List.range n).map (fun i =>
          hf.betaDen * (ATu F (cut.U.map absInt) i + phiScaled cut.D (ATu F cut.U i)))).sum := by
      apply sum_range_le_int
      intro i hi
      rw [sum_map_mul_right_int]
      have hnonneg : 0 ≤ ATu F (cut.U.map absInt) i + phiScaled cut.D (ATu F cut.U i) := by
        have h1 := ATu_absInt_nonneg F cut.U i
        have h2 := phiScaled_nonneg cut.hD (ATu F cut.U i)
        omega
      exact int_mul_le_mul_of_nonneg_right (hf.hfCap i hi) hnonneg
    have hUabs_len : (cut.U.map absInt).length = F.length := by
      rw [List.length_map, cut.hU]
    have hATu_abs : ((List.range n).map (fun i => ATu F (cut.U.map absInt) i)).sum =
        3 * (cut.U.map absInt).sum :=
      sum_ATu_eq_three_mul_sum F n (cut.U.map absInt) hVars hUabs_len
    have hrhs_eq : ((List.range n).map (fun i =>
          hf.betaDen * (ATu F (cut.U.map absInt) i + phiScaled cut.D (ATu F cut.U i)))).sum =
        hf.betaDen * (3 * (cut.U.map absInt).sum +
          ((List.range n).map (fun i => phiScaled cut.D (ATu F cut.U i))).sum) := by
      rw [sum_map_mul_left_int, sum_map_add_int, hATu_abs]
    rw [← hrhs_eq]
    exact hcap_sum
  have hcomb : 2 * hf.betaNum * (cut.U.map absInt).sum ≤
      hf.betaDen * (3 * (cut.U.map absInt).sum +
        ((List.range n).map (fun i => phiScaled cut.D (ATu F cut.U i))).sum) :=
    Int.le_trans hLHS (Int.le_trans hMid hRHS)
  rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm hf.betaDen 3, Int.mul_assoc] at hcomb
  have hphi_bound : (2 * hf.betaNum - 3 * hf.betaDen) * (cut.U.map absInt).sum ≤
      hf.betaDen * ((List.range n).map (fun i => phiScaled cut.D (ATu F cut.U i))).sum := by
    rw [int_sub_mul, Int.mul_assoc 2 hf.betaNum]
    omega
  have hgap_bound : (2 * hf.betaNum - 3 * hf.betaDen) * (cut.U.map absInt).sum ≤
      hf.betaDen * (3 * cut.preRHS - cut.D * cut.a.sum) := by
    have hdp := dual_phi_sum_bound cut hVars
    have hmul := Int.mul_le_mul_of_nonneg_left hdp (Int.le_of_lt hf.hDenPos)
    exact Int.le_trans hphi_bound hmul
  exact ⟨hphi_bound, hgap_bound⟩

private theorem nonzero_a_D_bound {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hDist : AllDistinctVars F)
    (hNonzero : ∃ i, i < n ∧ getInt cut.a i ≠ 0) :
    cut.D ≤ (cut.U.map absInt).sum + (3 * cut.preRHS - cut.D * cut.a.sum) := by
  rcases hNonzero with ⟨i0, hi0, ha_ne⟩
  let W : Nat → Int := fun j =>
    (ATu F cut.U j - cut.D * getInt cut.a j) + 3 * Int.ofNat (getNat cut.muHi j)
  have hW_nonneg : ∀ j, j < n → 0 ≤ W j := by
    intro j hj
    dsimp [W]
    have hcj := cut.hCoeff j hj
    have hhi0 : (0 : Int) ≤ ↑(getNat cut.muHi j) := Int.natCast_nonneg _
    have hlo0 : (0 : Int) ≤ ↑(getNat cut.muLo j) := Int.natCast_nonneg _
    simp only [Int.ofNat_eq_natCast] at hcj ⊢
    omega
  have hD_le_i0 : cut.D ≤ ATu F (cut.U.map absInt) i0 + W i0 := by
    have hcoeff := cut.hCoeff i0 hi0
    have habs_S : absInt (ATu F cut.U i0) ≤ ATu F (cut.U.map absInt) i0 :=
      absInt_ATu_le_ATu_abs F cut.U i0 cut.hU
    have hS_le := le_absInt (ATu F cut.U i0)
    have hnegS_le := neg_le_absInt (ATu F cut.U i0)
    have hhi0 : (0 : Int) ≤ ↑(getNat cut.muHi i0) := Int.natCast_nonneg _
    have hlo0 : (0 : Int) ≤ ↑(getNat cut.muLo i0) := Int.natCast_nonneg _
    dsimp [W]
    simp only [Int.ofNat_eq_natCast] at hcoeff ⊢
    by_cases ha_pos : 1 ≤ getInt cut.a i0
    · have hDa : cut.D ≤ cut.D * getInt cut.a i0 := by
        have hm := Int.mul_le_mul_of_nonneg_left ha_pos (Int.le_of_lt cut.hD)
        rw [Int.mul_one] at hm
        exact hm
      omega
    · have ha_neg : getInt cut.a i0 ≤ -1 := by omega
      have hDa : cut.D * getInt cut.a i0 ≤ -cut.D := by
        have hm := Int.mul_le_mul_of_nonneg_left ha_neg (Int.le_of_lt cut.hD)
        rw [int_mul_neg, Int.mul_one] at hm
        exact hm
      omega
  have hL_le : ATu F (cut.U.map absInt) i0 ≤ (cut.U.map absInt).sum :=
    ATu_absInt_le_sum F cut.U i0 hDist cut.hU
  have hW_le : W i0 ≤ ((List.range n).map W).sum :=
    single_le_sum_range_nonneg n W hW_nonneg hi0
  have hW_sum : ((List.range n).map W).sum = 3 * cut.preRHS - cut.D * cut.a.sum := by
    dsimp [W]
    rw [sum_map_add_int, sum_map_sub_int, sum_map_mul_left_int, sum_map_mul_left_int]
    have hATu : ((List.range n).map (fun j => ATu F cut.U j)).sum = 3 * cut.U.sum :=
      sum_ATu_eq_three_mul_sum F n cut.U hVars cut.hU
    have ha : ((List.range n).map (fun j => getInt cut.a j)).sum = cut.a.sum := by
      have h := sum_range_getInt cut.a
      rw [cut.ha] at h
      exact h
    have hhi : ((List.range n).map (fun j => ↑(getNat cut.muHi j))).sum =
        Int.ofNat cut.muHi.sum := by
      have h := sum_range_getNat_ofNat cut.muHi
      rw [cut.hHi] at h
      exact h
    rw [hATu, ha, hhi]
    unfold Rank1CGCut.preRHS
    omega
  omega

/-- **Hall-Flow Dual-$\phi$ Expansion Bound (Normalized `U` with `a ≠ 0`):**
    Under `AllDistinctVars F`, normalized `U ∈ (-D/2, D/2]`, `∃ i < n, a[i] ≠ 0`, and a
    Hall-flow certificate with ratio `β = betaNum / betaDen > 3/2`,
    `(2 * betaNum - 3 * betaDen) * cut.D ≤ 2 * (betaNum - betaDen) * (3 * cut.preRHS - cut.D * cut.a.sum)`. -/
theorem hall_flow_dual_phi_expansion_of_norm {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hDist : AllDistinctVars F)
    (hNorm : ∀ u ∈ cut.U, -cut.D < 2 * u ∧ 2 * u ≤ cut.D)
    (hNonzero : ∃ i, i < n ∧ getInt cut.a i ≠ 0)
    (hf : HallFlowCertificate F n cut.U) :
    (2 * hf.betaNum - 3 * hf.betaDen) * cut.D ≤
      2 * (hf.betaNum - hf.betaDen) * (3 * cut.preRHS - cut.D * cut.a.sum) := by
  have h1 := (hall_flow_l1_phi_bound cut hVars hDist hNorm hf).2
  have h2 := nonzero_a_D_bound cut hVars hDist hNonzero
  have hpos_coeff : 0 ≤ 2 * hf.betaNum - 3 * hf.betaDen := by
    have := hf.hBetaGt32
    omega
  have hmul := Int.mul_le_mul_of_nonneg_left h2 hpos_coeff
  rw [Int.mul_add] at hmul
  have hcomb : (2 * hf.betaNum - 3 * hf.betaDen) * cut.D ≤
      hf.betaDen * (3 * cut.preRHS - cut.D * cut.a.sum) +
      (2 * hf.betaNum - 3 * hf.betaDen) * (3 * cut.preRHS - cut.D * cut.a.sum) := by
    omega
  rw [← Int.add_mul] at hcomb
  have hcoeff_eq : hf.betaDen + (2 * hf.betaNum - 3 * hf.betaDen) =
      2 * (hf.betaNum - hf.betaDen) := by
    omega
  rw [hcoeff_eq] at hcomb
  exact hcomb

private theorem normElem_zero {D : Int} (hD : 0 < D) : normElem D 0 = 0 := by
  unfold normElem normShift
  have he := ediv_emod_unique hD (by simp : (0 : Int) = D * 0 + 0) (by omega) hD
  rw [he.1, he.2]
  have h0 : (0 : Int) ≤ D := Int.le_of_lt hD
  simp [h0]

private theorem rank1_cg_normalize_for_hall {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n) :
    ∃ cut' : Rank1CGCut F n,
      cut'.D = cut.D ∧
      cut'.U = cut.U.map (normElem cut.D) ∧
      (∀ u' ∈ cut'.U, -cut'.D < 2 * u' ∧ 2 * u' ≤ cut'.D) ∧
      cut'.a.sum % 3 = cut.a.sum % 3 ∧
      3 * cut'.preRHS - cut'.D * cut'.a.sum = 3 * cut.preRHS - cut.D * cut.a.sum := by
  let k : List Int := cut.U.map (normShift cut.D)
  let U' : List Int := cut.U.map (normElem cut.D)
  let a' : List Int := (List.range n).map (fun i => getInt cut.a i + ATu F k i)
  have hk_len : k.length = F.length := by
    simp [k, cut.hU]
  have hU'_len : U'.length = F.length := by
    simp [U', cut.hU]
  have ha'_len : a'.length = n := by
    dsimp [a']
    rw [List.length_map, length_range_eq]
  have hU'_zip : U' = List.zipWith (fun u ki => u + cut.D * ki) cut.U k :=
    map_normElem_eq_zipWith cut.D cut.U
  have hATu_shift : ∀ i, ATu F U' i = ATu F cut.U i + cut.D * ATu F k i := by
    intro i
    rw [hU'_zip]
    exact ATu_zipWith_shift F cut.U k cut.D i cut.hU hk_len
  have hget_a' : ∀ i, i < n → getInt a' i = getInt cut.a i + ATu F k i := by
    intro i hi
    exact getInt_range_map n (fun j => getInt cut.a j + ATu F k j) i hi
  have hCoeff' : ∀ i, i < n →
      cut.D * getInt a' i =
        ATu F U' i + Int.ofNat (getNat cut.muHi i) - Int.ofNat (getNat cut.muLo i) := by
    intro i hi
    rw [hget_a' i hi, Int.mul_add, cut.hCoeff i hi, hATu_shift i]
    omega
  let cut' : Rank1CGCut F n :=
    { U := U'
      D := cut.D
      muHi := cut.muHi
      muLo := cut.muLo
      a := a'
      hU := hU'_len
      hD := cut.hD
      hHi := cut.hHi
      hLo := cut.hLo
      ha := ha'_len
      hCoeff := hCoeff' }
  have ha'_sum : cut'.a.sum = cut.a.sum + 3 * k.sum := by
    dsimp [cut', a']
    rw [sum_map_add_int]
    have ha_sum : ((List.range n).map (fun i => getInt cut.a i)).sum = cut.a.sum := by
      have h := sum_range_getInt cut.a
      rw [cut.ha] at h
      exact h
    have hk_sum : ((List.range n).map (fun i => ATu F k i)).sum = 3 * k.sum :=
      sum_ATu_eq_three_mul_sum F n k hVars hk_len
    rw [ha_sum, hk_sum]
  have hpre' : cut'.preRHS = cut.preRHS + cut.D * k.sum := by
    unfold Rank1CGCut.preRHS
    dsimp [cut', U', k]
    rw [sum_map_normElem cut.D cut.U]
    omega
  refine ⟨cut', rfl, rfl, ?_, ?_, ?_⟩
  · intro u' hu'
    dsimp [cut', U'] at hu'
    rw [List.mem_map] at hu'
    rcases hu' with ⟨u, _, hu_eq⟩
    rw [← hu_eq]
    exact normElem_bounds cut.hD u
  · rw [ha'_sum]
    exact emod_shift_mul (D := 3) (t := cut.a.sum) (k := k.sum) (by omega)
  · dsimp [cut']
    rw [hpre', ha'_sum, Int.mul_add, Int.mul_add]
    have hcomm : 3 * (cut.D * k.sum) = cut.D * (3 * k.sum) := by
      rw [← Int.mul_assoc, Int.mul_comm 3 cut.D, Int.mul_assoc]
    omega

/-- **Unconditional Hall-Flow Dual-$\phi$ Expansion Bound (Arbitrary Rank-1 CG Cut):**
    For *any* (not necessarily normalized) `Rank1CGCut F n` with `cut.a.sum % 3 ≠ 0`,
    under `AllDistinctVars F` and any Hall-flow certificate on `supp(cut.U)` with ratio
    `β = betaNum / betaDen > 3/2`,
    `(2 * betaNum - 3 * betaDen) * cut.D ≤ 2 * (betaNum - betaDen) * (3 * cut.preRHS - cut.D * cut.a.sum)`.
    In exact rational units (`G(u, a) = (3 * preRHS - D * a.sum) / (3 * D)`), this proves
    `G(u, a) ≥ (2 * β - 3) / (3 * (2 * β - 2))`. -/
theorem hall_flow_dual_phi_expansion {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hDist : AllDistinctVars F)
    (hMod3 : cut.a.sum % 3 ≠ 0)
    (hf : HallFlowCertificate F n cut.U) :
    (2 * hf.betaNum - 3 * hf.betaDen) * cut.D ≤
      2 * (hf.betaNum - hf.betaDen) * (3 * cut.preRHS - cut.D * cut.a.sum) := by
  rcases rank1_cg_normalize_for_hall cut hVars with
    ⟨cut', hD_eq, hU_eq, hNorm', hMod3', hGap_eq⟩
  have ha'_mod3 : cut'.a.sum % 3 ≠ 0 := by
    rw [hMod3']
    exact hMod3
  have hNonzero : ∃ i, i < n ∧ getInt cut'.a i ≠ 0 := by
    apply Classical.byContradiction
    intro hnone
    have hall0 : ∀ i, i < n → getInt cut'.a i = 0 := fun i hi =>
      Classical.byContradiction fun hne => hnone ⟨i, hi, hne⟩
    have hsum0 : cut'.a.sum = 0 := by
      rw [← sum_range_getInt cut'.a, cut'.ha]
      have hcongr : (List.range n).map (fun i => getInt cut'.a i) =
          (List.range n).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro i hi
        exact hall0 i (lt_of_mem_range hi)
      rw [hcongr, sum_map_const_int, Int.mul_zero]
    rw [hsum0] at ha'_mod3
    exact ha'_mod3 (by omega)
  let hf' : HallFlowCertificate F n cut'.U :=
    { f := hf.f
      betaNum := hf.betaNum
      betaDen := hf.betaDen
      hDenPos := hf.hDenPos
      hBetaGt32 := hf.hBetaGt32
      hfNonneg := hf.hfNonneg
      hfIncident := hf.hfIncident
      hfDemand := fun c hc hne' => by
        apply hf.hfDemand c hc
        intro h0
        apply hne'
        rw [hU_eq, getInt_map_int (normElem cut.D) cut.U c (cut.hU ▸ hc), h0]
        exact normElem_zero cut.hD
      hfCap := hf.hfCap }
  have hres := hall_flow_dual_phi_expansion_of_norm cut' hVars hDist hNorm' hNonzero hf'
  change (2 * hf.betaNum - 3 * hf.betaDen) * cut'.D ≤
    2 * (hf.betaNum - hf.betaDen) * (3 * cut'.preRHS - cut'.D * cut'.a.sum) at hres
  rw [hGap_eq, hD_eq] at hres
  exact hres

/-- **Sharp `1.8`-Expansion Corollary (`β = 9/5`):**
    When the Hall-flow expansion ratio is `β = 9/5 = 1.8` (`betaNum = 9`, `betaDen = 5`),
    every `Rank1CGCut` with `cut.a.sum % 3 ≠ 0` satisfies
    `3 * cut.D ≤ 8 * (3 * cut.preRHS - cut.D * cut.a.sum)`, i.e. `G(u, a) ≥ 1/8`. -/
theorem hall_flow_18_expansion_bound {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hDist : AllDistinctVars F)
    (hMod3 : cut.a.sum % 3 ≠ 0)
    (hf : HallFlowCertificate F n cut.U)
    (hNum : hf.betaNum = 9) (hDen : hf.betaDen = 5) :
    3 * cut.D ≤ 8 * (3 * cut.preRHS - cut.D * cut.a.sum) := by
  have h := hall_flow_dual_phi_expansion cut hVars hDist hMod3 hf
  rw [hNum, hDen] at h
  omega


/-! ## Section 8: `SubsetExpansion` and Bridges from `HallFlowCertificate` and `Expansion18` -/

private theorem nodup_append_of_disjoint {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a as ih =>
    have ⟨hna, hnd⟩ := List.nodup_cons.mp h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append]
    refine ⟨?_, ih hnd (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩
    rintro (ha | ha)
    · exact hna ha
    · exact hdisj a List.mem_cons_self ha

private theorem mem_range_of_lt {m n : Nat} (h : m < n) : m ∈ List.range n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.mem_append]
    by_cases hmk : m = k
    · subst hmk; exact Or.inr (List.mem_singleton.mpr rfl)
    · exact Or.inl (ih (by omega))

private theorem nodup_range_nat (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ]
    apply nodup_append_of_disjoint ih (by simp)
    intro x hx hmem
    have hlt : x < k := lt_of_mem_range hx
    simp only [List.mem_singleton] at hmem
    omega

private theorem any_eq_true_iff {α : Type} (l : List α) (p : α → Bool) :
    l.any p = true ↔ ∃ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a as ih =>
    change (p a || as.any p) = true ↔ ∃ x ∈ a :: as, p x = true
    simp only [Bool.or_eq_true, List.mem_cons, ih]
    constructor
    · rintro (hp | ⟨x, hx, hpx⟩)
      · exact ⟨a, Or.inl rfl, hp⟩
      · exact ⟨x, Or.inr hx, hpx⟩
    · rintro ⟨x, rfl | hx, hpx⟩
      · exact Or.inl hpx
      · exact Or.inr ⟨x, hx, hpx⟩

private def eraseNat (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x == a then xs else x :: eraseNat a xs

private theorem mem_eraseNat_of_ne {a x : Nat} {l : List Nat} (hne : x ≠ a) :
    x ∈ eraseNat a l ↔ x ∈ l := by
  induction l with
  | nil => simp [eraseNat]
  | cons y ys ih =>
    simp only [eraseNat]
    by_cases hya : y = a
    · subst hya
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · rintro (rfl | hx)
        · exact False.elim (hne rfl)
        · exact hx
    · have hb : (y == a) = false := beq_false_of_ne hya
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

private theorem not_mem_eraseNat_of_nodup {a : Nat} {l : List Nat} (hnd : l.Nodup) :
    a ∉ eraseNat a l := by
  induction l with
  | nil => simp [eraseNat]
  | cons y ys ih =>
    have ⟨hny, hnd_ys⟩ := List.nodup_cons.mp hnd
    simp only [eraseNat]
    by_cases hya : y = a
    · subst hya
      simp [hny]
    · have hb : (y == a) = false := beq_false_of_ne hya
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rintro (rfl | ha)
      · exact hya rfl
      · exact ih hnd_ys ha

private theorem nodup_eraseNat {a : Nat} {l : List Nat} (hnd : l.Nodup) :
    (eraseNat a l).Nodup := by
  induction l with
  | nil => simp [eraseNat]
  | cons y ys ih =>
    have ⟨hny, hnd_ys⟩ := List.nodup_cons.mp hnd
    simp only [eraseNat]
    by_cases hya : y = a
    · subst hya; simp [hnd_ys]
    · have hb : (y == a) = false := beq_false_of_ne hya
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih hnd_ys⟩
      intro hy_mem
      exact hny ((mem_eraseNat_of_ne hya).mp hy_mem)

private theorem length_eraseNat_of_mem {a : Nat} {l : List Nat} (ha : a ∈ l) :
    (eraseNat a l).length + 1 = l.length := by
  induction l with
  | nil => simp at ha
  | cons y ys ih =>
    simp only [eraseNat]
    by_cases hya : y = a
    · subst hya; simp
    · have hb : (y == a) = false := beq_false_of_ne hya
      have ha' : a ∈ ys := by
        rw [List.mem_cons] at ha
        rcases ha with rfl | hmem
        · exact False.elim (hya rfl)
        · exact hmem
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih ha'
      omega

private theorem length_nodup_le_of_sub (l1 l2 : List Nat)
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a as ih =>
    have ⟨hna, hnd_as⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l2 := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ as, x ∈ eraseNat a l2 := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact (mem_eraseNat_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih (eraseNat a l2) hnd_as hsub'
    have her := length_eraseNat_of_mem ha2
    simp only [List.length_cons]
    omega

private theorem sum_eraseNat_add_int (a : Nat) (l : List Nat) (ha : a ∈ l) (g : Nat → Int) :
    (l.map g).sum = g a + ((eraseNat a l).map g).sum := by
  induction l with
  | nil => simp at ha
  | cons y ys ih =>
    simp only [eraseNat]
    by_cases hya : y = a
    · subst hya; simp
    · have hb : (y == a) = false := beq_false_of_ne hya
      have ha' : a ∈ ys := by
        rw [List.mem_cons] at ha
        rcases ha with rfl | hmem
        · exact False.elim (hya rfl)
        · exact hmem
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih ha']
      omega

private theorem sum_nodup_subset_le_int (l1 l2 : List Nat) (hnd : l1.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2) (g : Nat → Int) (hg : ∀ x ∈ l2, 0 ≤ g x) :
    (l1.map g).sum ≤ (l2.map g).sum := by
  induction l1 generalizing l2 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    clear hnd hsub
    induction l2 with
    | nil => simp
    | cons y ys ih2 =>
      simp only [List.map_cons, List.sum_cons]
      have hy := hg y List.mem_cons_self
      have hys := ih2 (fun x hx => hg x (List.mem_cons_of_mem _ hx))
      omega
  | cons a as ih =>
    have ⟨hna, hnd_as⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l2 := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ as, x ∈ eraseNat a l2 := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact (mem_eraseNat_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hg' : ∀ x ∈ eraseNat a l2, 0 ≤ g x := by
      intro x hx
      by_cases hxa : x = a
      · subst hxa; exact hg x ha2
      · exact hg x ((mem_eraseNat_of_ne hxa).mp hx)
    have hih := ih (eraseNat a l2) hnd_as hsub' hg'
    rw [sum_eraseNat_add_int a l2 ha2 g]
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sum_list_swap_int (l1 l2 : List Nat) (f : Nat → Nat → Int) :
    (l1.map (fun c => (l2.map (fun i => f c i)).sum)).sum =
    (l2.map (fun i => (l1.map (fun c => f c i)).sum)).sum := by
  induction l1 with
  | nil =>
    have hz : l2.map (fun i => (([] : List Nat).map (fun c => f c i)).sum) =
        l2.map (fun _ => (0 : Int)) := by
      apply List.map_congr_left
      intro _ _; simp
    rw [hz, sum_map_const_int]
    simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sum_map_add_int l2 (fun i => f a i) (fun i => (as.map (fun c => f c i)).sum)).symm

private theorem sum_map_filter_split_int {α : Type} (l : List α) (p : α → Bool) (f : α → Int) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun a => !p a)).map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hp : p a <;> simp [hp, ih] <;> omega

private theorem getClause_mem (F : Formula1in3) (c : Nat) (hc : c < F.length) :
    getClause F c ∈ F := by
  induction F generalizing c with
  | nil => simp at hc
  | cons cl Fs ih =>
    cases c with
    | zero => exact List.mem_cons_self
    | succ k =>
      simp only [List.length_cons] at hc
      exact List.mem_cons_of_mem _ (ih k (by omega))

private theorem getClause_inj_of_nodup {F : Formula1in3} (hNodup : F.Nodup)
    {c1 c2 : Nat} (h1 : c1 < F.length) (h2 : c2 < F.length)
    (heq : getClause F c1 = getClause F c2) : c1 = c2 := by
  induction F generalizing c1 c2 with
  | nil => simp at h1
  | cons cl Fs ih =>
    have ⟨hncl, hnd⟩ := List.nodup_cons.mp hNodup
    simp only [List.length_cons] at h1 h2
    cases c1 with
    | zero =>
      cases c2 with
      | zero => rfl
      | succ k2 =>
        exfalso
        have hm := getClause_mem Fs k2 (by omega)
        change cl = getClause Fs k2 at heq
        rw [heq] at hncl
        exact hncl hm
    | succ k1 =>
      cases c2 with
      | zero =>
        exfalso
        have hm := getClause_mem Fs k1 (by omega)
        change getClause Fs k1 = cl at heq
        rw [← heq] at hncl
        exact hncl hm
      | succ k2 =>
        have hkeq := ih hnd (by omega) (by omega) heq
        omega

private theorem exists_index_getClause (F : Formula1in3) {cl : Nat × Nat × Nat} (hcl : cl ∈ F) :
    ∃ c : Nat, c < F.length ∧ getClause F c = cl := by
  induction F with
  | nil => simp at hcl
  | cons x xs ih =>
    rw [List.mem_cons] at hcl
    rcases hcl with rfl | hmem
    · exact ⟨0, by simp, rfl⟩
    · rcases ih hmem with ⟨k, hk, heq⟩
      exact ⟨k + 1, by simp; omega, heq⟩

private theorem length_dedupList_eq_iff_nodup (l : List Nat) :
    (dedupList l).length = l.length → l.Nodup := by
  induction l with
  | nil => intro _; simp
  | cons u us ih =>
    intro hlen
    simp only [dedupList] at hlen
    cases hu : us.contains u with
    | true =>
      simp only [hu, ↓reduceIte] at hlen
      have hle := length_dedupList_le us
      simp only [List.length_cons] at hlen
      omega
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
      have hnd_us := ih (by omega)
      refine List.nodup_cons.mpr ⟨?_, hnd_us⟩
      intro hmem
      have hc := List.contains_iff_mem.mpr hmem
      rw [hc] at hu
      cases hu

private theorem exists_min_nat (P : Nat → Prop) :
    ∀ n : Nat, (∃ k : Nat, k ≤ n ∧ P k) → ∃ m : Nat, m ≤ n ∧ P m ∧ ∀ j : Nat, j < m → ¬ P j := by
  intro n
  induction n with
  | zero =>
    rintro ⟨k, hk, hPk⟩
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨0, Nat.le_refl 0, hPk, fun j hj => by omega⟩
  | succ k ih =>
    rintro ⟨t, ht, hPt⟩
    by_cases hle : ∃ j : Nat, j ≤ k ∧ P j
    · rcases ih hle with ⟨m, hmle, hPm, hmin⟩
      exact ⟨m, by omega, hPm, hmin⟩
    · have htk : t = k + 1 := by
        apply Classical.byContradiction
        intro hne
        exact hle ⟨t, by omega, hPt⟩
      subst htk
      refine ⟨k + 1, Nat.le_refl (k + 1), hPt, fun j hj hPj => hle ⟨j, by omega, hPj⟩⟩

/-- Duplicate-free list of variable indices occurring in the clause-index subset `S'`. -/
def supportVars (F : Formula1in3) (n : Nat) (S' : List Nat) : List Nat :=
  (List.range n).filter (fun i => S'.any (fun c => inClauseB i (getClause F c)))

theorem mem_supportVars (F : Formula1in3) (n : Nat) (S' : List Nat) (i : Nat) :
    i ∈ supportVars F n S' ↔ i < n ∧ ∃ c ∈ S', inClause i (getClause F c) := by
  unfold supportVars
  rw [List.mem_filter, any_eq_true_iff]
  constructor
  · rintro ⟨hi, c, hc, hin⟩
    exact ⟨lt_of_mem_range hi, c, hc, (inClauseB_eq_true i (getClause F c)).mp hin⟩
  · rintro ⟨hi, c, hc, hin⟩
    refine ⟨?_, c, hc, (inClauseB_eq_true i (getClause F c)).mpr hin⟩
    exact mem_range_of_lt hi

theorem nodup_supportVars (F : Formula1in3) (n : Nat) (S' : List Nat) :
    (supportVars F n S').Nodup :=
  (nodup_range_nat n).filter _

/-- Subset-expansion predicate on the active support of `U`:
    every duplicate-free clause-index subset `S'` of `{c < F.length | U[c] ≠ 0}` satisfies
    `betaNum * |S'| ≤ betaDen * |supportVars F n S'|`. -/
def SubsetExpansion (F : Formula1in3) (n : Nat) (U : List Int) (betaNum betaDen : Int) : Prop :=
  ∀ S' : List Nat, S'.Nodup → (∀ c ∈ S', c < F.length ∧ getInt U c ≠ 0) →
    betaNum * Int.ofNat S'.length ≤ betaDen * Int.ofNat (supportVars F n S').length

/-- Every `HallFlowCertificate F n U` implies `SubsetExpansion F n U hf.betaNum hf.betaDen`. -/
theorem hallFlow_implies_subset_expansion {F : Formula1in3} {n : Nat} {U : List Int}
    (hf : HallFlowCertificate F n U) :
    SubsetExpansion F n U hf.betaNum hf.betaDen := by
  intro S' hS'nd hS'sub
  let p : Nat → Bool := fun i => S'.any (fun c => inClauseB i (getClause F c))
  have hFlowOut : ∀ c ∈ S', hf.betaNum ≤ ((supportVars F n S').map (fun i => hf.f c i)).sum := by
    intro c hcS'
    have ⟨hcLen, hcNZ⟩ := hS'sub c hcS'
    have hdem := hf.hfDemand c hcLen hcNZ
    have hsplit := sum_map_filter_split_int (List.range n) p (fun i => hf.f c i)
    have hzero : ((List.range n).filter (fun i => !p i)).map (fun i => hf.f c i) =
        ((List.range n).filter (fun i => !p i)).map (fun _ => (0 : Int)) := by
      apply List.map_congr_left
      intro i hi
      have hi_mem := List.mem_filter.mp hi
      have hilt : i < n := lt_of_mem_range hi_mem.1
      have hnot : ¬ inClause i (getClause F c) := by
        intro hin
        have hany : p i = true :=
          (any_eq_true_iff S' (fun c0 => inClauseB i (getClause F c0))).mpr
            ⟨c, hcS', (inClauseB_eq_true i (getClause F c)).mpr hin⟩
        have hnp := hi_mem.2
        rw [hany] at hnp
        cases hnp
      exact hf.hfIncident c hcLen i hilt hnot
    rw [hzero, sum_map_const_int, Int.mul_zero, Int.add_zero] at hsplit
    change ((List.range n).map (fun i => hf.f c i)).sum =
      ((supportVars F n S').map (fun i => hf.f c i)).sum at hsplit
    rw [← hsplit]
    exact hdem
  have hLHS : hf.betaNum * Int.ofNat S'.length ≤
      (S'.map (fun c => ((supportVars F n S').map (fun i => hf.f c i)).sum)).sum := by
    have hconst : (S'.map (fun _ => hf.betaNum)).sum = hf.betaNum * Int.ofNat S'.length := by
      rw [sum_map_const_int, Int.mul_comm]
    rw [← hconst]
    exact sum_map_le_int S' (fun _ => hf.betaNum)
      (fun c => ((supportVars F n S').map (fun i => hf.f c i)).sum) hFlowOut
  rw [sum_list_swap_int] at hLHS
  have hRHS : ((supportVars F n S').map (fun i => (S'.map (fun c => hf.f c i)).sum)).sum ≤
      hf.betaDen * Int.ofNat (supportVars F n S').length := by
    have hconst : ((supportVars F n S').map (fun _ => hf.betaDen)).sum =
        hf.betaDen * Int.ofNat (supportVars F n S').length := by
      rw [sum_map_const_int, Int.mul_comm]
    rw [← hconst]
    apply sum_map_le_int
    intro i hi
    have hi_lt : i < n := (mem_supportVars F n S' i).mp hi |>.1
    have hsub : ∀ c ∈ S', c ∈ List.range F.length := fun c hc =>
      mem_range_of_lt (hS'sub c hc).1
    have hnn : ∀ c ∈ List.range F.length, 0 ≤ hf.f c i := fun c hc =>
      hf.hfNonneg c (lt_of_mem_range hc) i hi_lt
    have hle1 := sum_nodup_subset_le_int S' (List.range F.length) hS'nd hsub (fun c => hf.f c i) hnn
    have hle2 := hf.hfCap i hi_lt
    exact Int.le_trans hle1 hle2
  exact Int.le_trans hLHS hRHS

/-- Bridge from `BlindnessLemmas.Expansion18 F []` to `SubsetExpansion F n U 9 5`. -/
theorem expansion18_implies_subset_expansion {F : Formula1in3} {n : Nat} (U : List Int)
    (hNodup : F.Nodup)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hExp : Expansion18 F []) :
    SubsetExpansion F n U 9 5 := by
  intro S' hS'nd hS'sub
  cases S' with
  | nil =>
    have h0 : (9 : Int) * Int.ofNat ([] : List Nat).length = 0 := rfl
    rw [h0]
    exact int_mul_nonneg (by omega) (Int.natCast_nonneg _)
  | cons c0 cs =>
    let S0 := c0 :: cs
    let B' : Formula1in3 := S0.map (getClause F)
    have hB'ne : B' ≠ [] := by simp [B', S0]
    have hB'sub : ∀ cl ∈ B', cl ∈ F := by
      intro cl hcl
      rw [List.mem_map] at hcl
      rcases hcl with ⟨c, hc, rfl⟩
      exact getClause_mem F c (hS'sub c hc).1
    have hB'nd : B'.Nodup := by
      have hinj : ∀ (L : List Nat), L.Nodup → (∀ c ∈ L, c < F.length) →
          (L.map (getClause F)).Nodup := by
        intro L hLnd hLlt
        induction L with
        | nil => simp
        | cons x xs ih =>
          have ⟨hnx, hndxs⟩ := List.nodup_cons.mp hLnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hndxs (fun c hc => hLlt c (List.mem_cons_of_mem _ hc))⟩
          intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨y, hy, hy_eq⟩
          have hxy := getClause_inj_of_nodup hNodup
            (hLlt y (List.mem_cons_of_mem _ hy)) (hLlt x List.mem_cons_self) hy_eq
          exact hnx (hxy ▸ hy)
      exact hinj S0 hS'nd (fun c hc => (hS'sub c hc).1)
    have hExpB' := hExp B' hB'nd hB'sub hB'ne
    have hFV_sub : ∀ v ∈ freeVars B' [], v ∈ supportVars F n S0 := by
      intro v hv
      have ⟨⟨cl, hclB', hvin⟩, _⟩ := (mem_freeVars v B' []).mp hv
      have hcl_vars := hVars cl (hB'sub cl hclB')
      have hv_lt : v < n := by
        rcases hvin with rfl | rfl | rfl <;> omega
      rw [List.mem_map] at hclB'
      rcases hclB' with ⟨c, hcS0, rfl⟩
      exact (mem_supportVars F n S0 v).mpr ⟨hv_lt, c, hcS0, hvin⟩
    have hFV_le : (freeVars B' []).length ≤ (supportVars F n S0).length :=
      length_nodup_le_of_sub (freeVars B' []) (supportVars F n S0) (nodup_freeVars B' []) hFV_sub
    have hB'len : B'.length = S0.length := by simp [B']
    change 9 * Int.ofNat S0.length ≤ 5 * Int.ofNat (supportVars F n S0).length
    simp only [Int.ofNat_eq_natCast]
    omega

private def clauseEqB (c1 c2 : Nat × Nat × Nat) : Bool :=
  (c1.1 == c2.1) && (c1.2.1 == c2.2.1) && (c1.2.2 == c2.2.2)

private theorem clauseEqB_eq_true (c1 c2 : Nat × Nat × Nat) :
    clauseEqB c1 c2 = true ↔ c1 = c2 := by
  rcases c1 with ⟨a1, b1, d1⟩
  rcases c2 with ⟨a2, b2, d2⟩
  simp only [clauseEqB, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  · intro h; cases h; exact ⟨⟨rfl, rfl⟩, rfl⟩

private theorem subsetExpansion_to_formulaVars {F : Formula1in3} {n : Nat} {U : List Int}
    (hNodup : F.Nodup)
    (hExp : SubsetExpansion F n U 9 5) :
    let S := ((List.range F.length).filter (fun c => getInt U c != 0)).map (getClause F)
    S.Nodup ∧
    (∀ cl ∈ S, cl ∈ F) ∧
    (∀ B' : Formula1in3, B'.Nodup → (∀ cl ∈ B', cl ∈ S) → B' ≠ [] →
      9 * B'.length ≤ 5 * (formulaVars B').length) := by
  intro S
  have hSnd : S.Nodup := by
    have hinj : ∀ (L : List Nat), L.Nodup → (∀ c ∈ L, c < F.length) →
        (L.map (getClause F)).Nodup := by
      intro L hLnd hLlt
      induction L with
      | nil => simp
      | cons x xs ih =>
        have ⟨hnx, hndxs⟩ := List.nodup_cons.mp hLnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hndxs (fun c hc => hLlt c (List.mem_cons_of_mem _ hc))⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨y, hy, hy_eq⟩
        have hxy := getClause_inj_of_nodup hNodup
          (hLlt y (List.mem_cons_of_mem _ hy)) (hLlt x List.mem_cons_self) hy_eq
        exact hnx (hxy ▸ hy)
    apply hinj
    · exact (nodup_range_nat F.length).filter _
    · intro c hc
      exact lt_of_mem_range (List.mem_filter.mp hc).1
  have hSsub : ∀ cl ∈ S, cl ∈ F := by
    intro cl hcl
    rw [List.mem_map] at hcl
    rcases hcl with ⟨c, hc, rfl⟩
    exact getClause_mem F c (lt_of_mem_range (List.mem_filter.mp hc).1)
  refine ⟨hSnd, hSsub, ?_⟩
  intro B' hB'nd hB'sub _
  let I' : List Nat := (List.range F.length).filter (fun c => B'.any (fun cl => clauseEqB cl (getClause F c)))
  have hI'nd : I'.Nodup := (nodup_range_nat F.length).filter _
  have hI'sub : ∀ c ∈ I', c < F.length ∧ getInt U c ≠ 0 := by
    intro c hc
    have hflt := List.mem_filter.mp hc
    have hc_lt : c < F.length := lt_of_mem_range hflt.1
    have ⟨cl, hclB', hcl_eq⟩ := (any_eq_true_iff B' (fun cl => clauseEqB cl (getClause F c))).mp hflt.2
    have hcl_eq' : cl = getClause F c := (clauseEqB_eq_true cl (getClause F c)).mp hcl_eq
    have hclS : cl ∈ S := hB'sub cl hclB'
    rw [List.mem_map] at hclS
    rcases hclS with ⟨c0, hc0, hc0_eq⟩
    have hc0_flt := List.mem_filter.mp hc0
    have hc0_lt : c0 < F.length := lt_of_mem_range hc0_flt.1
    have hcc0 : c0 = c := getClause_inj_of_nodup hNodup hc0_lt hc_lt (hc0_eq.trans hcl_eq')
    subst hcc0
    have hnz : getInt U c0 ≠ 0 := by
      intro h0
      have hb := hc0_flt.2
      rw [h0] at hb
      exact absurd hb (by decide)
    exact ⟨hc0_lt, hnz⟩
  have hB'le : B'.length ≤ I'.length := by
    have hsub_map : ∀ cl ∈ B', cl ∈ I'.map (getClause F) := by
      intro cl hclB'
      have hclF : cl ∈ F := hSsub cl (hB'sub cl hclB')
      rcases exists_index_getClause F hclF with ⟨c, hc_lt, hc_eq⟩
      refine List.mem_map.mpr ⟨c, ?_, hc_eq⟩
      refine List.mem_filter.mpr ⟨mem_range_of_lt hc_lt, ?_⟩
      exact (any_eq_true_iff B' (fun cl0 => clauseEqB cl0 (getClause F c))).mpr
        ⟨cl, hclB', (clauseEqB_eq_true cl (getClause F c)).mpr hc_eq.symm⟩
    have hinj_len : ∀ (L1 L2 : Formula1in3), L1.Nodup → (∀ cl ∈ L1, cl ∈ L2) →
        L1.length ≤ L2.length := by
      intro L1 L2 hL1nd hL1sub
      induction L1 generalizing L2 with
      | nil => simp
      | cons cl cls ih =>
        have ⟨hncl, hndcls⟩ := List.nodup_cons.mp hL1nd
        have hcl2 := hL1sub cl List.mem_cons_self
        have hsub' : ∀ x ∈ cls, x ∈ L2.erase cl := by
          intro x hx
          have hne : x ≠ cl := fun h => hncl (h ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr (hL1sub x (List.mem_cons_of_mem _ hx))
        have hle := ih (L2.erase cl) hndcls hsub'
        have her := List.length_erase_of_mem hcl2
        have hpos := List.length_pos_of_mem hcl2
        simp only [List.length_cons]
        omega
    have hle := hinj_len B' (I'.map (getClause F)) hB'nd hsub_map
    rw [List.length_map] at hle
    exact hle
  have hSV_le : (supportVars F n I').length ≤ (formulaVars B').length := by
    have hsub : ∀ v ∈ supportVars F n I', v ∈ formulaVars B' := by
      intro v hv
      have ⟨_, c, hcI', hvin⟩ := (mem_supportVars F n I' v).mp hv
      have hflt := List.mem_filter.mp hcI'
      have ⟨cl, hclB', hcl_eq⟩ := (any_eq_true_iff B' (fun cl => clauseEqB cl (getClause F c))).mp hflt.2
      have hcl_eq' : cl = getClause F c := (clauseEqB_eq_true cl (getClause F c)).mp hcl_eq
      exact (mem_formulaVars v B').mpr ⟨cl, hclB', hcl_eq' ▸ hvin⟩
    exact length_nodup_le_of_sub (supportVars F n I') (formulaVars B') (nodup_supportVars F n I') hsub
  have hSubExp := hExp I' hI'nd hI'sub
  simp only [Int.ofNat_eq_natCast] at hSubExp
  omega


/-! ## Section 9: Subcubic $K_4$-Free 3-Colorability & Rainbow 3-Coloring Theorem -/

/-- Simple graph predicate on vertex list `V` with Boolean adjacency `adj`. -/
def IsSimpleGraph (V : List Nat) (adj : Nat → Nat → Bool) : Prop :=
  V.Nodup ∧ (∀ v : Nat, adj v v = false) ∧ (∀ u v : Nat, adj u v = adj v u)

/-- Degree of `v` inside vertex subset `V`. -/
def degGraph (V : List Nat) (adj : Nat → Nat → Bool) (v : Nat) : Nat :=
  (V.filter (fun u => adj v u)).length

/-- Subcubic graph (`Δ ≤ 3`) on `V`. -/
def IsSubcubic (V : List Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∀ v ∈ V, degGraph V adj v ≤ 3

/-- No `K_4` subgraph inside `V`. -/
def NoK4Subgraph (V : List Nat) (adj : Nat → Nat → Bool) : Prop :=
  ¬ ∃ a b c d : Nat,
    a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ d ∈ V ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    adj a b = true ∧ adj a c = true ∧ adj a d = true ∧
    adj b c = true ∧ adj b d = true ∧ adj c d = true

/-- Proper 3-coloring of `(V, adj)`. -/
def ProperThreeColoring (V : List Nat) (adj : Nat → Nat → Bool) (chi : Nat → Fin 3) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, adj u v = true → chi u ≠ chi v

private theorem list_eq_singleton_of_length_one {α : Type} :
    ∀ (l : List α), l.length = 1 → ∃ x, l = [x]
  | [x], _ => ⟨x, rfl⟩
  | [], h => by simp at h
  | _ :: _ :: _, h => by simp at h

private theorem list_eq_pair_of_length_two {α : Type} :
    ∀ (l : List α), l.length = 2 → ∃ x y, l = [x, y]
  | [x, y], _ => ⟨x, y, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | _ :: _ :: _ :: _, h => by simp at h

private theorem list_eq_triple_of_length_three {α : Type} :
    ∀ (l : List α), l.length = 3 → ∃ x y z, l = [x, y, z]
  | [x, y, z], _ => ⟨x, y, z, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _, h => by simp at h

private def stepExpand (V : List Nat) (adj : Nat → Nat → Bool) (S : List Nat) : List Nat :=
  V.filter (fun v => S.contains v || S.any (fun u => adj u v))

private def reachStep (V : List Nat) (adj : Nat → Nat → Bool) : Nat → Nat → List Nat
  | 0, start => if V.contains start then [start] else []
  | k + 1, start => stepExpand V adj (reachStep V adj k start)

/-- Vertices in `V` reachable from `start` via bounded BFS expansion. -/
def reach (V : List Nat) (adj : Nat → Nat → Bool) (start : Nat) : List Nat :=
  reachStep V adj V.length start

/-- Connectedness of induced subgraph `(V, adj)`. -/
def IsConnected (V : List Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, v ∈ reach V adj u

private theorem reachStep_nodup (V : List Nat) (hVnd : V.Nodup) (adj : Nat → Nat → Bool)
    (k start : Nat) : (reachStep V adj k start).Nodup := by
  cases k with
  | zero =>
    unfold reachStep
    split <;> simp
  | succ _ =>
    exact hVnd.filter _

private theorem reachStep_subset (V : List Nat) (adj : Nat → Nat → Bool)
    (k start : Nat) : ∀ v ∈ reachStep V adj k start, v ∈ V := by
  cases k with
  | zero =>
    intro v hv
    unfold reachStep at hv
    by_cases h : V.contains start
    · simp only [h, ↓reduceIte, List.mem_singleton] at hv
      subst hv
      exact List.contains_iff_mem.mp h
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hv
  | succ _ =>
    intro v hv
    exact (List.mem_filter.mp hv).1

private theorem reachStep_self (V : List Nat) (adj : Nat → Nat → Bool)
    {start : Nat} (hs : start ∈ V) (k : Nat) : start ∈ reachStep V adj k start := by
  induction k with
  | zero =>
    unfold reachStep
    simp [hs]
  | succ _ ih =>
    unfold reachStep stepExpand
    exact List.mem_filter.mpr ⟨hs, by simp [ih]⟩

private theorem reachStep_mono (V : List Nat) (adj : Nat → Nat → Bool)
    (k start : Nat) : ∀ v ∈ reachStep V adj k start, v ∈ reachStep V adj (k + 1) start := by
  intro v hv
  have hvV := reachStep_subset V adj k start v hv
  unfold reachStep stepExpand
  exact List.mem_filter.mpr ⟨hvV, by simp [hv]⟩

private theorem stepExpand_congr (V : List Nat) (adj : Nat → Nat → Bool)
    {S1 S2 : List Nat} (heq : ∀ x, x ∈ S1 ↔ x ∈ S2) :
    ∀ x, x ∈ stepExpand V adj S1 ↔ x ∈ stepExpand V adj S2 := by
  intro x
  simp only [stepExpand, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem, any_eq_true_iff]
  constructor
  · rintro ⟨hxV, hx | ⟨u, hu, hadj⟩⟩
    · exact ⟨hxV, Or.inl ((heq x).mp hx)⟩
    · exact ⟨hxV, Or.inr ⟨u, (heq u).mp hu, hadj⟩⟩
  · rintro ⟨hxV, hx | ⟨u, hu, hadj⟩⟩
    · exact ⟨hxV, Or.inl ((heq x).mpr hx)⟩
    · exact ⟨hxV, Or.inr ⟨u, (heq u).mpr hu, hadj⟩⟩

private theorem reachStep_stable_add (V : List Nat) (adj : Nat → Nat → Bool) (start k : Nat)
    (hstable : ∀ x, x ∈ reachStep V adj (k + 1) start ↔ x ∈ reachStep V adj k start) :
    ∀ d : Nat, ∀ x, x ∈ reachStep V adj (k + d) start ↔ x ∈ reachStep V adj k start := by
  intro d
  induction d with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    have heq : ∀ y, y ∈ reachStep V adj (k + m + 1) start ↔ y ∈ reachStep V adj (k + 1) start :=
      stepExpand_congr V adj ih
    exact (heq x).trans (hstable x)

private theorem reach_self (V : List Nat) (adj : Nat → Nat → Bool)
    {start : Nat} (hs : start ∈ V) : start ∈ reach V adj start :=
  reachStep_self V adj hs V.length

private theorem reach_subset (V : List Nat) (adj : Nat → Nat → Bool) (start : Nat) :
    ∀ v ∈ reach V adj start, v ∈ V :=
  reachStep_subset V adj V.length start

private theorem reach_nodup (V : List Nat) (hVnd : V.Nodup) (adj : Nat → Nat → Bool) (start : Nat) :
    (reach V adj start).Nodup :=
  reachStep_nodup V hVnd adj V.length start

private theorem reach_closed (V : List Nat) (hVnd : V.Nodup) (adj : Nat → Nat → Bool)
    {start : Nat} (hs : start ∈ V) :
    ∀ u ∈ reach V adj start, ∀ v ∈ V, adj u v = true → v ∈ reach V adj start := by
  have hstab_ex : ∃ k : Nat, k < V.length ∧
      (reachStep V adj (k + 1) start).length ≤ (reachStep V adj k start).length := by
    apply Classical.byContradiction
    intro hnone
    have hinc : ∀ k : Nat, k < V.length →
        (reachStep V adj k start).length < (reachStep V adj (k + 1) start).length := by
      intro k hk
      apply Classical.byContradiction
      intro hnot
      exact hnone ⟨k, hk, by omega⟩
    have hlb : ∀ m : Nat, m ≤ V.length → 1 + m ≤ (reachStep V adj m start).length := by
      intro m
      induction m with
      | zero =>
        intro _
        unfold reachStep
        simp [hs]
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := hinc t (by omega)
        omega
    have hfin := hlb V.length (Nat.le_refl V.length)
    have hleV := length_nodup_le_of_sub (reachStep V adj V.length start) V
      (reach_nodup V hVnd adj start) (reach_subset V adj start)
    have hpos : 0 < V.length := List.length_pos_of_mem hs
    omega
  rcases hstab_ex with ⟨k, hk, hklen⟩
  have hstab : ∀ x, x ∈ reachStep V adj (k + 1) start ↔ x ∈ reachStep V adj k start := by
    intro x
    constructor
    · intro hx
      apply Classical.byContradiction
      intro hxnot
      have hnd : (x :: reachStep V adj k start).Nodup :=
        List.nodup_cons.mpr ⟨hxnot, reachStep_nodup V hVnd adj k start⟩
      have hsub : ∀ y ∈ x :: reachStep V adj k start, y ∈ reachStep V adj (k + 1) start := by
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hyk
        · exact hx
        · exact reachStep_mono V adj k start y hyk
      have hle := length_nodup_le_of_sub _ _ hnd hsub
      simp only [List.length_cons] at hle
      omega
    · exact reachStep_mono V adj k start x
  have hdiff : k + (V.length - k) = V.length := by omega
  have hreach_eq : ∀ x, x ∈ reach V adj start ↔ x ∈ reachStep V adj k start := by
    intro x
    unfold reach
    rw [← hdiff]
    exact reachStep_stable_add V adj start k hstab (V.length - k) x
  intro u hu v hv hadj
  have huk := (hreach_eq u).mp hu
  have hvk1 : v ∈ reachStep V adj (k + 1) start := by
    unfold reachStep stepExpand
    exact List.mem_filter.mpr ⟨hv, by simp; exact Or.inr ⟨u, huk, hadj⟩⟩
  exact (hreach_eq v).mpr ((hstab v).mp hvk1)

private theorem reach_subset_of_closed (V : List Nat) (adj : Nat → Nat → Bool)
    (A : List Nat) (hAsub : ∀ x ∈ A, x ∈ V)
    (hAclosed : ∀ u ∈ A, ∀ v ∈ V, adj u v = true → v ∈ A)
    {start : Nat} (hs : start ∈ A) :
    ∀ x ∈ reach V adj start, x ∈ A := by
  have hstep : ∀ k : Nat, ∀ x ∈ reachStep V adj k start, x ∈ A := by
    intro k
    induction k with
    | zero =>
      intro x hx
      unfold reachStep at hx
      have hc : V.contains start = true := List.contains_iff_mem.mpr (hAsub start hs)
      simp only [hc, ↓reduceIte, List.mem_singleton] at hx
      subst hx
      exact hs
    | succ m ih =>
      intro x hx
      unfold reachStep stepExpand at hx
      have hflt := List.mem_filter.mp hx
      simp only [Bool.or_eq_true, List.contains_iff_mem, any_eq_true_iff] at hflt
      rcases hflt.2 with hxm | ⟨u, hum, hadj⟩
      · exact ih x hxm
      · exact hAclosed u (ih u hum) x hflt.1 hadj
  exact hstep V.length

private theorem reach_symm (V : List Nat) (hVnd : V.Nodup) (adj : Nat → Nat → Bool)
    (hSymm : ∀ x y : Nat, adj x y = adj y x)
    {u v : Nat} (hu : u ∈ V) (hv : v ∈ V)
    (hvu : v ∈ reach V adj u) : u ∈ reach V adj v := by
  apply Classical.byContradiction
  intro hunot
  let A := V.filter (fun x => !(reach V adj v).contains x)
  have huA : u ∈ A := by
    refine List.mem_filter.mpr ⟨hu, ?_⟩
    cases hc : (reach V adj v).contains u with
    | false => rfl
    | true => exact False.elim (hunot (List.contains_iff_mem.mp hc))
  have hAsub : ∀ x ∈ A, x ∈ V := fun x hx => (List.mem_filter.mp hx).1
  have hAclosed : ∀ x ∈ A, ∀ y ∈ V, adj x y = true → y ∈ A := by
    intro x hx y hy hadj
    have hxflt := List.mem_filter.mp hx
    refine List.mem_filter.mpr ⟨hy, ?_⟩
    cases hc : (reach V adj v).contains y with
    | false => rfl
    | true =>
      exfalso
      have hyR : y ∈ reach V adj v := List.contains_iff_mem.mp hc
      have hadj' : adj y x = true := by rw [hSymm y x]; exact hadj
      have hxR : x ∈ reach V adj v := reach_closed V hVnd adj hv y hyR x hxflt.1 hadj'
      have hxc := List.contains_iff_mem.mpr hxR
      have hxf := hxflt.2
      rw [hxc] at hxf
      cases hxf
  have hvA := reach_subset_of_closed V adj A hAsub hAclosed huA v hvu
  have hvflt := (List.mem_filter.mp hvA).2
  have hvc := List.contains_iff_mem.mpr (reach_self V adj hv)
  rw [hvc] at hvflt
  cases hvflt

private theorem reach_trans (V : List Nat) (hVnd : V.Nodup) (adj : Nat → Nat → Bool)
    {u r v : Nat} (hu : u ∈ V)
    (hru : r ∈ reach V adj u) (hvr : v ∈ reach V adj r) :
    v ∈ reach V adj u := by
  exact reach_subset_of_closed V adj (reach V adj u)
    (reach_subset V adj u) (reach_closed V hVnd adj hu) hru v hvr

private theorem reach_mono_sub (W1 W2 : List Nat) (hW2nd : W2.Nodup) (adj : Nat → Nat → Bool)
    (hsub : ∀ x ∈ W1, x ∈ W2) {start : Nat} (hs : start ∈ W1) :
    ∀ x ∈ reach W1 adj start, x ∈ reach W2 adj start := by
  let R2 := reach W2 adj start
  have hs2 : start ∈ W2 := hsub start hs
  let A := W1.filter (fun x => R2.contains x)
  have hsA : start ∈ A :=
    List.mem_filter.mpr ⟨hs, List.contains_iff_mem.mpr (reach_self W2 adj hs2)⟩
  have hAsub : ∀ x ∈ A, x ∈ W1 := fun x hx => (List.mem_filter.mp hx).1
  have hAclosed : ∀ u ∈ A, ∀ v ∈ W1, adj u v = true → v ∈ A := by
    intro u hu v hv hadj
    have huR2 : u ∈ R2 := List.contains_iff_mem.mp (List.mem_filter.mp hu).2
    have hvR2 : v ∈ R2 := reach_closed W2 hW2nd adj hs2 u huR2 v (hsub v hv) hadj
    exact List.mem_filter.mpr ⟨hv, List.contains_iff_mem.mpr hvR2⟩
  intro x hx
  have hxA := reach_subset_of_closed W1 adj A hAsub hAclosed hsA x hx
  exact List.contains_iff_mem.mp (List.mem_filter.mp hxA).2

private theorem isConnected_of_reach_all (V : List Nat) (hVnd : V.Nodup) (adj : Nat → Nat → Bool)
    (hSymm : ∀ x y : Nat, adj x y = adj y x)
    {r : Nat} (hr : r ∈ V) (hall : ∀ v ∈ V, v ∈ reach V adj r) :
    IsConnected V adj := by
  intro u hu v hv
  have hur : u ∈ reach V adj r := hall u hu
  have hru : r ∈ reach V adj u := reach_symm V hVnd adj hSymm hr hu hur
  exact reach_trans V hVnd adj hu hru (hall v hv)

private theorem isSimpleGraph_sub {V1 V2 : List Nat} {adj : Nat → Nat → Bool} (hnd : V1.Nodup)
    (h : IsSimpleGraph V2 adj) : IsSimpleGraph V1 adj :=
  ⟨hnd, h.2.1, h.2.2⟩

private theorem isSubcubic_sub {V1 V2 : List Nat} {adj : Nat → Nat → Bool}
    (hnd : V1.Nodup) (hsub : ∀ x ∈ V1, x ∈ V2)
    (h : IsSubcubic V2 adj) : IsSubcubic V1 adj := by
  intro v hv
  have hle : (V1.filter (fun u => adj v u)).length ≤ (V2.filter (fun u => adj v u)).length := by
    apply length_nodup_le_of_sub _ _ (hnd.filter _)
    intro x hx
    have hflt := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨hsub x hflt.1, hflt.2⟩
  have h2 := h v (hsub v hv)
  unfold degGraph at h2 ⊢
  omega

private theorem noK4Subgraph_sub {V1 V2 : List Nat} {adj : Nat → Nat → Bool}
    (hsub : ∀ x ∈ V1, x ∈ V2)
    (h : NoK4Subgraph V2 adj) : NoK4Subgraph V1 adj := by
  rintro ⟨a, b, c, d, ha, hb, hc, hd, rest⟩
  exact h ⟨a, b, c, d, hsub a ha, hsub b hb, hsub c hc, hsub d hd, rest⟩

private theorem fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | _ + 3 => omega

private theorem fin3_add_one_ne {a b : Fin 3} (h : a ≠ b) : a + 1 ≠ b + 1 := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  first | exact False.elim (h rfl) | decide

private theorem fin3_add_one_self_ne (a : Fin 3) : a + 1 ≠ a := by
  rcases fin3_cases a with rfl | rfl | rfl <;> decide

private def memFin3 (c : Fin 3) : List (Fin 3) → Bool
  | [] => false
  | x :: xs => if x = c then true else memFin3 c xs

private theorem memFin3_iff (c : Fin 3) (l : List (Fin 3)) : memFin3 c l = true ↔ c ∈ l := by
  induction l with
  | nil => simp [memFin3]
  | cons x xs ih =>
    simp only [memFin3, List.mem_cons]
    by_cases hxc : x = c
    · subst hxc; simp
    · have hcx : c ≠ x := Ne.symm hxc
      simp [hxc, hcx, ih]

private def pickFreeColor (forb : List (Fin 3)) : Fin 3 :=
  if !memFin3 0 forb then 0
  else if !memFin3 1 forb then 1
  else 2

private theorem pickFreeColor_not_mem (forb : List (Fin 3)) (hex : ∃ c : Fin 3, c ∉ forb) :
    pickFreeColor forb ∉ forb := by
  rcases hex with ⟨c, hc⟩
  unfold pickFreeColor
  by_cases h0 : memFin3 0 forb = true
  · have h0m : (0 : Fin 3) ∈ forb := (memFin3_iff 0 forb).mp h0
    by_cases h1 : memFin3 1 forb = true
    · have h1m : (1 : Fin 3) ∈ forb := (memFin3_iff 1 forb).mp h1
      have hc2 : c = 2 := by
        rcases fin3_cases c with rfl | rfl | rfl
        · exact False.elim (hc h0m)
        · exact False.elim (hc h1m)
        · rfl
      subst hc2
      simp [h0, h1, hc]
    · have h1f : memFin3 1 forb = false := by
        cases hc1 : memFin3 1 forb with
        | false => rfl
        | true => exact False.elim (h1 hc1)
      simp [h0, h1f]
      intro hm
      exact h1 ((memFin3_iff 1 forb).mpr hm)
  · have h0f : memFin3 0 forb = false := by
      cases hc0 : memFin3 0 forb with
      | false => rfl
      | true => exact False.elim (h0 hc0)
    simp [h0f]
    intro hm
    exact h0 ((memFin3_iff 0 forb).mpr hm)

private theorem exists_fin3_not_mem_of_length_le_two (l : List (Fin 3)) (hlen : l.length ≤ 2) :
    ∃ c : Fin 3, c ∉ l := by
  by_cases h0 : (0 : Fin 3) ∈ l
  · by_cases h1 : (1 : Fin 3) ∈ l
    · by_cases h2 : (2 : Fin 3) ∈ l
      · exfalso
        have hind : ∀ (x : Fin 3) (xs : List (Fin 3)), x ∈ xs →
            ∃ xs' : List (Fin 3), xs'.length + 1 = xs.length ∧ ∀ y ∈ xs, y ≠ x → y ∈ xs' := by
          intro x xs hxs
          induction xs with
          | nil => simp at hxs
          | cons a as ih =>
            by_cases hax : a = x
            · subst hax
              refine ⟨as, rfl, fun y hy hne => ?_⟩
              rw [List.mem_cons] at hy
              rcases hy with rfl | hy'
              · exact False.elim (hne rfl)
              · exact hy'
            · have hx' : x ∈ as := by
                rw [List.mem_cons] at hxs
                rcases hxs with rfl | hm
                · exact False.elim (hax rfl)
                · exact hm
              rcases ih hx' with ⟨as', has'len, has'mem⟩
              refine ⟨a :: as', by simp [has'len], fun y hy hne => ?_⟩
              rw [List.mem_cons] at hy ⊢
              rcases hy with rfl | hy'
              · exact Or.inl rfl
              · exact Or.inr (has'mem y hy' hne)
        rcases hind 0 l h0 with ⟨l1, hl1, hl1m⟩
        have h1' : (1 : Fin 3) ∈ l1 := hl1m 1 h1 (by decide)
        have h2' : (2 : Fin 3) ∈ l1 := hl1m 2 h2 (by decide)
        rcases hind 1 l1 h1' with ⟨l2, hl2, hl2m⟩
        have h2'' : (2 : Fin 3) ∈ l2 := hl2m 2 h2' (by decide)
        have hpos : 0 < l2.length := List.length_pos_of_mem h2''
        omega
      · exact ⟨2, h2⟩
    · exact ⟨1, h1⟩
  · exact ⟨0, h0⟩

private def bfsStep (W : List Nat) (adj : Nat → Nat → Bool) (visited : List Nat) : List Nat :=
  W.filter (fun v => !visited.contains v && visited.any (fun u => adj u v))

private def bfsOrderAux (W : List Nat) (adj : Nat → Nat → Bool) :
    Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, visited, acc =>
    match bfsStep W adj visited with
    | [] => acc
    | hd :: tl =>
      let next := hd :: tl
      bfsOrderAux W adj k (visited ++ next) (next ++ acc)

private def HasLaterNeighbor (adj : Nat → Nat → Bool) (r : Nat) : List Nat → Prop
  | [] => True
  | v :: rest => (v = r ∨ ∃ u ∈ rest, adj v u = true) ∧ HasLaterNeighbor adj r rest

private theorem hasLaterNeighbor_append (adj : Nat → Nat → Bool) (r : Nat)
    (l1 l2 : List Nat) (hl2 : HasLaterNeighbor adj r l2)
    (hconn : ∀ v ∈ l1, ∃ u ∈ l2, adj v u = true) :
    HasLaterNeighbor adj r (l1 ++ l2) := by
  induction l1 with
  | nil => exact hl2
  | cons a as ih =>
    simp only [List.cons_append, HasLaterNeighbor]
    refine ⟨?_, ih (fun v hv => hconn v (List.mem_cons_of_mem _ hv))⟩
    rcases hconn a List.mem_cons_self with ⟨u, hu, hadj⟩
    exact Or.inr ⟨u, List.mem_append.mpr (Or.inr hu), hadj⟩

private theorem bfsOrderAux_inv (W : List Nat) (hWnd : W.Nodup) (adj : Nat → Nat → Bool)
    (hSymm : ∀ u v, adj u v = adj v u) (r : Nat) :
    ∀ (k : Nat) (visited acc : List Nat),
      visited.Nodup → acc.Nodup →
      (∀ v ∈ visited, v ∈ W) →
      (∀ x, x ∈ visited ↔ x ∈ acc) →
      HasLaterNeighbor adj r acc →
      let res := bfsOrderAux W adj k visited acc
      res.Nodup ∧
      (∀ v ∈ res, v ∈ W) ∧
      (∃ pref, res = pref ++ acc) ∧
      HasLaterNeighbor adj r res ∧
      (visited.length + k ≤ res.length ∨ ∀ u ∈ res, ∀ v ∈ W, adj u v = true → v ∈ res) := by
  intro k
  induction k with
  | zero =>
    intro visited acc _ hAccNd hVisSub hEquiv hLater
    refine ⟨hAccNd, fun v hv => hVisSub v ((hEquiv v).mpr hv), ⟨[], rfl⟩, hLater, Or.inl ?_⟩
    have hlen : acc.length = visited.length := by
      have h1 := length_nodup_le_of_sub acc visited hAccNd (fun x hx => (hEquiv x).mpr hx)
      have h2 := length_nodup_le_of_sub visited acc (by assumption) (fun x hx => (hEquiv x).mp hx)
      omega
    dsimp only [bfsOrderAux]
    omega
  | succ m ih =>
    intro visited acc hVisNd hAccNd hVisSub hEquiv hLater
    dsimp only [bfsOrderAux]
    cases hstep : bfsStep W adj visited with
    | nil =>
      dsimp only
      refine ⟨hAccNd, fun v hv => hVisSub v ((hEquiv v).mpr hv), ⟨[], rfl⟩, hLater, Or.inr ?_⟩
      intro u hu v hv hadj
      have huVis := (hEquiv u).mpr hu
      apply Classical.byContradiction
      intro hvNot
      have hvNotVis : v ∉ visited := fun hm => hvNot ((hEquiv v).mp hm)
      have hvStep : v ∈ bfsStep W adj visited := by
        unfold bfsStep
        refine List.mem_filter.mpr ⟨hv, ?_⟩
        have hany : visited.any (fun x => adj x v) = true :=
          (any_eq_true_iff visited (fun x => adj x v)).mpr ⟨u, huVis, hadj⟩
        simp [hvNotVis, hany]
      rw [hstep] at hvStep
      simp at hvStep
    | cons hd tl =>
      dsimp only
      let next := hd :: tl
      have hNextNd : next.Nodup := by
        dsimp [next]
        rw [← hstep]
        exact hWnd.filter _
      have hNextSub : ∀ v ∈ next, v ∈ W := by
        intro v hv
        dsimp [next] at hv
        rw [← hstep] at hv
        exact (List.mem_filter.mp hv).1
      have hDisjVis : ∀ v ∈ next, v ∉ visited := by
        intro v hv hmem
        dsimp [next] at hv
        rw [← hstep] at hv
        have hflt := (List.mem_filter.mp hv).2
        simp only [Bool.and_eq_true] at hflt
        have hc := List.contains_iff_mem.mpr hmem
        rw [hc] at hflt
        simp at hflt
      have hDisjAcc : ∀ v ∈ next, v ∉ acc := fun v hv hm => hDisjVis v hv ((hEquiv v).mpr hm)
      have hVis'Nd : (visited ++ next).Nodup :=
        nodup_append_of_disjoint hVisNd hNextNd (fun x hx hn => hDisjVis x hn hx)
      have hAcc'Nd : (next ++ acc).Nodup :=
        nodup_append_of_disjoint hNextNd hAccNd hDisjAcc
      have hVis'Sub : ∀ v ∈ visited ++ next, v ∈ W := by
        intro v hv
        rw [List.mem_append] at hv
        rcases hv with h1 | h2
        · exact hVisSub v h1
        · exact hNextSub v h2
      have hEquiv' : ∀ x, x ∈ visited ++ next ↔ x ∈ next ++ acc := by
        intro x
        rw [List.mem_append, List.mem_append, hEquiv x]
        constructor
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl h
      have hLater' : HasLaterNeighbor adj r (next ++ acc) := by
        apply hasLaterNeighbor_append adj r next acc hLater
        intro v hv
        dsimp [next] at hv
        rw [← hstep] at hv
        have hflt := (List.mem_filter.mp hv).2
        simp only [Bool.and_eq_true, any_eq_true_iff] at hflt
        rcases hflt.2 with ⟨u, huVis, hadj⟩
        refine ⟨u, (hEquiv u).mp huVis, ?_⟩
        rw [hSymm v u]
        exact hadj
      have ⟨hResNd, hResSub, ⟨pref, hPref⟩, hResLater, hDisj⟩ :=
        ih (visited ++ next) (next ++ acc) hVis'Nd hAcc'Nd hVis'Sub hEquiv' hLater'
      refine ⟨hResNd, hResSub, ⟨pref ++ next, by rw [hPref, List.append_assoc]⟩, hResLater, ?_⟩
      rcases hDisj with hlen | hclosed
      · left
        have hnext_pos : 1 ≤ next.length := Nat.succ_le_succ (Nat.zero_le tl.length)
        rw [List.length_append] at hlen
        dsimp only [next] at hlen hnext_pos ⊢
        omega
      · exact Or.inr hclosed

private theorem bfsOrder_spec (W : List Nat) (hWnd : W.Nodup) (adj : Nat → Nat → Bool)
    (hSymm : ∀ u v, adj u v = adj v u) {r : Nat} (hr : r ∈ W)
    (hConn : IsConnected W adj) :
    let ord := bfsOrderAux W adj W.length [r] [r]
    ord.Nodup ∧ (∀ v, v ∈ ord ↔ v ∈ W) ∧ (∃ pref, ord = pref ++ [r]) ∧
    HasLaterNeighbor adj r ord := by
  intro ord
  have hinv := bfsOrderAux_inv W hWnd adj hSymm r W.length [r] [r]
    (by simp) (by simp) (fun v hv => by simp at hv; subst hv; exact hr)
    (fun _ => ⟨fun h => h, fun h => h⟩) (by simp [HasLaterNeighbor])
  rcases hinv with ⟨hNd, hSub, ⟨pref, hPref⟩, hLater, hDisj⟩
  have hClosed : ∀ u ∈ ord, ∀ v ∈ W, adj u v = true → v ∈ ord := by
    rcases hDisj with hlen | hcl
    · exfalso
      have hle := length_nodup_le_of_sub ord W hNd hSub
      dsimp only [ord] at hle
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    · exact hcl
  have hrOrd : r ∈ ord := by dsimp only [ord]; rw [hPref]; simp
  have hWsub : ∀ v ∈ W, v ∈ ord := by
    intro v hv
    exact reach_subset_of_closed W adj ord hSub hClosed hrOrd v (hConn r hr v hv)
  exact ⟨hNd, fun v => ⟨fun h => hSub v h, fun h => hWsub v h⟩, ⟨pref, hPref⟩, hLater⟩

private def greedyColorList (adj : Nat → Nat → Bool) (colored : List Nat) (chi : Nat → Fin 3) :
    List Nat → (Nat → Fin 3)
  | [] => chi
  | v :: rest =>
    let forb := (colored.filter (fun u => adj v u)).map chi
    let c := pickFreeColor forb
    let chi' := fun w => if w == v then c else chi w
    greedyColorList adj (v :: colored) chi' rest

private theorem greedyColorList_sound (C P : List Nat) (adj : Nat → Nat → Bool)
    (hIrrefl : ∀ v : Nat, adj v v = false)
    (hSymm : ∀ u v, adj u v = adj v u)
    (hSubC : ∀ v ∈ C, degGraph C adj v ≤ 3)
    (r : Nat) (chi0 : Nat → Fin 3)
    (hBoundR : ∀ chi1 : Nat → Fin 3, (∀ x ∈ P, chi1 x = chi0 x) →
      ∃ c : Fin 3, ∀ w ∈ C, w ≠ r → adj r w = true → chi1 w ≠ c) :
    ∀ (todo colored : List Nat) (chi : Nat → Fin 3),
      (colored ++ todo).Nodup →
      (∀ x ∈ colored ++ todo, x ∈ C) →
      (∀ x ∈ P, x ∈ colored) →
      (∀ x ∈ P, chi x = chi0 x) →
      ProperThreeColoring colored adj chi →
      (todo = [] ∨ ∃ pref, todo = pref ++ [r]) →
      HasLaterNeighbor adj r todo →
      ProperThreeColoring (colored ++ todo) adj (greedyColorList adj colored chi todo) := by
  intro todo
  induction todo with
  | nil =>
    intro colored chi _ _ _ _ hProp _ _
    simp only [List.append_nil, greedyColorList]
    exact hProp
  | cons v rest ih =>
    intro colored chi hNd hInC hPin hPeq hProp hEnd hLater
    have hNd_split : colored.Nodup ∧ (v :: rest).Nodup ∧ ∀ x ∈ colored, x ∉ v :: rest := by
      have h1 : ∀ l1 l2 : List Nat, (l1 ++ l2).Nodup →
          l1.Nodup ∧ l2.Nodup ∧ ∀ x ∈ l1, x ∉ l2 := by
        intro l1 l2 hnd
        induction l1 with
        | nil =>
          simp only [List.nil_append] at hnd
          exact ⟨List.nodup_nil, hnd, fun _ h => by cases h⟩
        | cons a as ihl =>
          have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
          have ⟨h1a, h2a, h3a⟩ := ihl hnd'
          refine ⟨List.nodup_cons.mpr ⟨fun ha => hna (List.mem_append.mpr (Or.inl ha)), h1a⟩,
            h2a, fun x hx => ?_⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hxs
          · exact fun hm => hna (List.mem_append.mpr (Or.inr hm))
          · exact h3a x hxs
      exact h1 colored (v :: rest) hNd
    have hColNd := hNd_split.1
    have hvrestNd := hNd_split.2.1
    have hDisj := hNd_split.2.2
    have hvNotCol : v ∉ colored := fun hm => hDisj v hm List.mem_cons_self
    have hvC : v ∈ C := hInC v (List.mem_append.mpr (Or.inr List.mem_cons_self))
    let forb := (colored.filter (fun u => adj v u)).map chi
    let c := pickFreeColor forb
    let chi' : Nat → Fin 3 := fun w => if w == v then c else chi w
    have hcNotMem : c ∉ forb := by
      apply pickFreeColor_not_mem
      cases rest with
      | nil =>
        have hvr : v = r := by
          rcases hEnd with hemp | ⟨pref, hpf⟩
          · simp at hemp
          · cases pref with
            | nil => simp at hpf; exact hpf
            | cons _ _ => simp at hpf
        subst hvr
        rcases hBoundR chi hPeq with ⟨c0, hc0⟩
        refine ⟨c0, ?_⟩
        intro hc0_mem
        rw [List.mem_map] at hc0_mem
        rcases hc0_mem with ⟨w, hw, hw_eq⟩
        have hwflt := List.mem_filter.mp hw
        have hwC : w ∈ C := hInC w (List.mem_append.mpr (Or.inl hwflt.1))
        have hwr : w ≠ v := fun h => hvNotCol (h ▸ hwflt.1)
        exact hc0 w hwC hwr hwflt.2 hw_eq
      | cons u0 rest0 =>
        have hvr : v ≠ r := by
          intro hveq
          subst hveq
          rcases hEnd with hemp | ⟨pref, hpf⟩
          · simp at hemp
          · have hr_in : v ∈ u0 :: rest0 := by
              cases pref with
              | nil => simp at hpf
              | cons _ as =>
                injection hpf with _ hpf2
                rw [hpf2]
                simp
            exact (List.nodup_cons.mp hvrestNd).1 hr_in
        have hL1 := hLater.1
        have hu_ex : ∃ u ∈ u0 :: rest0, adj v u = true := by
          rcases hL1 with hEq | hex
          · exact False.elim (hvr hEq)
          · exact hex
        rcases hu_ex with ⟨u, huRest, hadj_vu⟩
        have huC : u ∈ C := hInC u (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ huRest)))
        have huNotCol : u ∉ colored := fun hm => hDisj u hm (List.mem_cons_of_mem _ huRest)
        have hFltSub : ∀ w ∈ colored.filter (fun x => adj v x),
            w ∈ eraseNat u (C.filter (fun x => adj v x)) := by
          intro w hw
          have hwflt := List.mem_filter.mp hw
          have hwu : w ≠ u := fun h => huNotCol (h ▸ hwflt.1)
          have hwC : w ∈ C := hInC w (List.mem_append.mpr (Or.inl hwflt.1))
          exact (mem_eraseNat_of_ne hwu).mpr (List.mem_filter.mpr ⟨hwC, hwflt.2⟩)
        have huInCFlt : u ∈ C.filter (fun x => adj v x) := List.mem_filter.mpr ⟨huC, hadj_vu⟩
        have herLen := length_eraseNat_of_mem huInCFlt
        have hSubLen := length_nodup_le_of_sub _ _ (hColNd.filter _) hFltSub
        have hdeg := hSubC v hvC
        unfold degGraph at hdeg
        have hforbLen : forb.length ≤ 2 := by
          dsimp [forb]
          rw [List.length_map]
          omega
        exact exists_fin3_not_mem_of_length_le_two forb hforbLen
    have hNd' : ((v :: colored) ++ rest).Nodup := by
      have h1 : ∀ x ∈ v :: colored, x ∉ rest := by
        intro x hx hr
        rw [List.mem_cons] at hx
        rcases hx with rfl | hxcol
        · exact (List.nodup_cons.mp hvrestNd).1 hr
        · exact hDisj x hxcol (List.mem_cons_of_mem _ hr)
      exact nodup_append_of_disjoint (List.nodup_cons.mpr ⟨hvNotCol, hColNd⟩)
        (List.nodup_cons.mp hvrestNd).2 h1
    have hInC' : ∀ x ∈ (v :: colored) ++ rest, x ∈ C := by
      intro x hx
      rw [List.mem_append, List.mem_cons] at hx
      rcases hx with (rfl | hxcol) | hxrest
      · exact hvC
      · exact hInC x (List.mem_append.mpr (Or.inl hxcol))
      · exact hInC x (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hxrest)))
    have hPin' : ∀ x ∈ P, x ∈ v :: colored := fun x hx => List.mem_cons_of_mem _ (hPin x hx)
    have hPeq' : ∀ x ∈ P, chi' x = chi0 x := by
      intro x hx
      have hxcol := hPin x hx
      have hxv : x ≠ v := fun h => hvNotCol (h ▸ hxcol)
      dsimp [chi']
      rw [beq_false_of_ne hxv]
      exact hPeq x hx
    have hProp' : ProperThreeColoring (v :: colored) adj chi' := by
      intro x hx y hy hadj
      have hchi_col : ∀ z ∈ colored, chi' z = chi z := by
        intro z hz
        have hzv : z ≠ v := fun h => hvNotCol (h ▸ hz)
        dsimp [chi']
        rw [beq_false_of_ne hzv]
        rfl
      rw [List.mem_cons] at hx hy
      rcases hx with rfl | hxcol <;> rcases hy with rfl | hycol
      · rw [hIrrefl] at hadj; cases hadj
      · have hcv : chi' x = c := by dsimp [chi']; rw [beq_iff_eq.mpr rfl]; rfl
        rw [hcv, hchi_col y hycol]
        intro hceq
        apply hcNotMem
        exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hycol, hadj⟩, hceq.symm⟩
      · have hcv : chi' y = c := by dsimp [chi']; rw [beq_iff_eq.mpr rfl]; rfl
        rw [hcv, hchi_col x hxcol]
        intro hceq
        apply hcNotMem
        have hadj' : adj y x = true := by rw [hSymm y x]; exact hadj
        exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hxcol, hadj'⟩, hceq⟩
      · rw [hchi_col x hxcol, hchi_col y hycol]
        exact hProp x hxcol y hycol hadj
    have hEnd' : rest = [] ∨ ∃ pref, rest = pref ++ [r] := by
      cases rest with
      | nil => exact Or.inl rfl
      | cons _ _ =>
        right
        rcases hEnd with hemp | ⟨pref, hpf⟩
        · simp at hemp
        · cases pref with
          | nil => simp at hpf
          | cons _ as =>
            injection hpf with _ hpf2
            exact ⟨as, hpf2⟩
    have hres := ih (v :: colored) chi' hNd' hInC' hPin' hPeq' hProp' hEnd' hLater.2
    have hGoalSub : ∀ x ∈ colored ++ v :: rest, x ∈ (v :: colored) ++ rest := by
      intro x hx
      rw [List.mem_append, List.mem_cons] at hx
      rw [List.mem_append, List.mem_cons]
      rcases hx with h1 | (rfl | h2)
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr h2
    intro x hx y hy hadj
    exact hres x (hGoalSub x hx) y (hGoalSub y hy) hadj

private theorem bfs_greedy_deg_le_two (C : List Nat) (adj : Nat → Nat → Bool)
    (hSimple : IsSimpleGraph C adj) (hSub : IsSubcubic C adj)
    (hConn : IsConnected C adj) {r : Nat} (hr : r ∈ C) (hrdeg : degGraph C adj r ≤ 2) :
    ∃ chi : Nat → Fin 3, ProperThreeColoring C adj chi := by
  have hspec := bfsOrder_spec C hSimple.1 adj hSimple.2.2 hr hConn
  rcases hspec with ⟨hOrdNd, hOrdMem, ⟨pref, hPref⟩, hLater⟩
  let ord := bfsOrderAux C adj C.length [r] [r]
  let chi0 : Nat → Fin 3 := fun _ => 0
  let chi := greedyColorList adj [] chi0 ord
  refine ⟨chi, ?_⟩
  have hBoundR : ∀ chi1 : Nat → Fin 3, (∀ x ∈ ([] : List Nat), chi1 x = chi0 x) →
      ∃ c : Fin 3, ∀ w ∈ C, w ≠ r → adj r w = true → chi1 w ≠ c := by
    intro chi1 _
    let forb := (C.filter (fun w => adj r w)).map chi1
    have hforb : forb.length ≤ 2 := by
      dsimp [forb]
      rw [List.length_map]
      exact hrdeg
    rcases exists_fin3_not_mem_of_length_le_two forb hforb with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro w hwC _ hadj heq
    apply hc
    exact List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hwC, hadj⟩, heq⟩
  have hProp := greedyColorList_sound C [] adj hSimple.2.1 hSimple.2.2 hSub r chi0 hBoundR
    ord [] chi0 (by simpa using hOrdNd) (fun x hx => (hOrdMem x).mp (by simpa using hx))
    (fun _ hx => by simp at hx) (fun _ hx => by simp at hx)
    (fun _ hx => by simp at hx) (Or.inr ⟨pref, hPref⟩) hLater
  intro u hu v hv hadj
  exact hProp u (by dsimp only [ord]; simp [(hOrdMem u).mpr hu]) v (by dsimp only [ord]; simp [(hOrdMem v).mpr hv]) hadj

private theorem bfs_greedy_two_seed (C : List Nat) (adj : Nat → Nat → Bool)
    (hSimple : IsSimpleGraph C adj) (hSub : IsSubcubic C adj)
    {r x z : Nat} (hr : r ∈ C) (hx : x ∈ C) (hz : z ∈ C)
    (hxz : x ≠ z) (hrx : adj r x = true) (hrz : adj r z = true) (hxz_no : adj x z = false)
    (hConnW : IsConnected (eraseNat z (eraseNat x C)) adj) :
    ∃ chi : Nat → Fin 3, ProperThreeColoring C adj chi := by
  let W := eraseNat z (eraseNat x C)
  have hWnd : W.Nodup := nodup_eraseNat (nodup_eraseNat hSimple.1)
  have hWsub : ∀ v ∈ W, v ∈ C := by
    intro v hv
    have hv1 : v ≠ z := fun h => not_mem_eraseNat_of_nodup (nodup_eraseNat hSimple.1) (h ▸ hv)
    have hv2 := (mem_eraseNat_of_ne hv1).mp hv
    have hv3 : v ≠ x := fun h => not_mem_eraseNat_of_nodup hSimple.1 (h ▸ hv2)
    exact (mem_eraseNat_of_ne hv3).mp hv2
  have hrx_ne : r ≠ x := by intro h; subst h; rw [hSimple.2.1] at hrx; cases hrx
  have hrz_ne : r ≠ z := by intro h; subst h; rw [hSimple.2.1] at hrz; cases hrz
  have hrW : r ∈ W := (mem_eraseNat_of_ne hrz_ne).mpr ((mem_eraseNat_of_ne hrx_ne).mpr hr)
  have hspec := bfsOrder_spec W hWnd adj hSimple.2.2 hrW hConnW
  rcases hspec with ⟨hOrdNd, hOrdMem, ⟨pref, hPref⟩, hLater⟩
  let ord := bfsOrderAux W adj W.length [r] [r]
  let P : List Nat := [x, z]
  let chi0 : Nat → Fin 3 := fun _ => 0
  let chi := greedyColorList adj P chi0 ord
  refine ⟨chi, ?_⟩
  have hPNd : P.Nodup := by simp [P, hxz]
  have hDisj : ∀ w ∈ P, w ∉ ord := by
    intro w hwP hwOrd
    have hwW := (hOrdMem w).mp hwOrd
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hwP
    rcases hwP with rfl | rfl
    · have hw1 : w ≠ z := hxz
      have hw2 := (mem_eraseNat_of_ne hw1).mp hwW
      exact not_mem_eraseNat_of_nodup hSimple.1 hw2
    · exact not_mem_eraseNat_of_nodup (nodup_eraseNat hSimple.1) hwW
  have hPropP : ProperThreeColoring P adj chi0 := by
    intro u hu v hv hadj
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rw [hSimple.2.1] at hadj; cases hadj
    · rw [hxz_no] at hadj; cases hadj
    · rw [hSimple.2.2 u v, hxz_no] at hadj; cases hadj
    · rw [hSimple.2.1] at hadj; cases hadj
  have hBoundR : ∀ chi1 : Nat → Fin 3, (∀ w ∈ P, chi1 w = chi0 w) →
      ∃ c : Fin 3, ∀ w ∈ C, w ≠ r → adj r w = true → chi1 w ≠ c := by
    intro chi1 hPeq
    let rW := W.filter (fun w => adj r w)
    have hrW_le : rW.length ≤ 1 := by
      have hxNotW : x ∉ W := fun hm => hDisj x (by simp [P]) ((hOrdMem x).mpr hm)
      have hzNotW : z ∉ W := fun hm => hDisj z (by simp [P]) ((hOrdMem z).mpr hm)
      have hsub : ∀ w ∈ (x :: z :: rW), w ∈ C.filter (fun u => adj r u) := by
        intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | rfl | hwR
        · exact List.mem_filter.mpr ⟨hx, hrx⟩
        · exact List.mem_filter.mpr ⟨hz, hrz⟩
        · have hwflt := List.mem_filter.mp hwR
          exact List.mem_filter.mpr ⟨hWsub w hwflt.1, hwflt.2⟩
      have hnd : (x :: z :: rW).Nodup :=
        List.nodup_cons.mpr ⟨fun hm => by
          simp only [List.mem_cons] at hm
          rcases hm with h1 | h2
          · exact hxz h1
          · exact hxNotW (List.mem_filter.mp h2).1,
          List.nodup_cons.mpr ⟨fun hm => hzNotW (List.mem_filter.mp hm).1, hWnd.filter _⟩⟩
      have hle := length_nodup_le_of_sub _ _ hnd hsub
      have hrdeg := hSub r hr
      unfold degGraph at hrdeg
      simp only [List.length_cons] at hle
      omega
    let forb : List (Fin 3) := (0 : Fin 3) :: rW.map chi1
    have hforbLen : forb.length ≤ 2 := by
      dsimp [forb]
      rw [List.length_map]
      omega
    rcases exists_fin3_not_mem_of_length_le_two forb hforbLen with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro w hwC hwr hadj heq
    apply hc
    by_cases hwx : w = x
    · subst hwx
      have h0 : chi1 w = 0 := hPeq w (by simp [P])
      rw [h0] at heq
      rw [← heq]
      exact List.mem_cons_self
    · by_cases hwz : w = z
      · subst hwz
        have h0 : chi1 w = 0 := hPeq w (by simp [P])
        rw [h0] at heq
        rw [← heq]
        exact List.mem_cons_self
      · have hwW : w ∈ W := (mem_eraseNat_of_ne hwz).mpr ((mem_eraseNat_of_ne hwx).mpr hwC)
        have hwrW : w ∈ rW := List.mem_filter.mpr ⟨hwW, hadj⟩
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hwrW, heq⟩)
  have hProp := greedyColorList_sound C P adj hSimple.2.1 hSimple.2.2 hSub r chi0 hBoundR
    ord P chi0 (nodup_append_of_disjoint hPNd hOrdNd hDisj)
    (fun w hw => by
      rw [List.mem_append] at hw
      rcases hw with hwP | hwOrd
      · simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hwP
        rcases hwP with rfl | rfl <;> assumption
      · exact hWsub w ((hOrdMem w).mp hwOrd))
    (fun _ hw => hw) (fun _ _ => rfl) hPropP (Or.inr ⟨pref, hPref⟩) hLater
  intro u hu v hv hadj
  have hmemAll : ∀ w ∈ C, w ∈ P ++ ord := by
    intro w hwC
    rw [List.mem_append]
    by_cases hwx : w = x
    · subst hwx; exact Or.inl (by simp [P])
    · by_cases hwz : w = z
      · subst hwz; exact Or.inl (by simp [P])
      · exact Or.inr ((hOrdMem w).mpr ((mem_eraseNat_of_ne hwz).mpr ((mem_eraseNat_of_ne hwx).mpr hwC)))
  exact hProp u (hmemAll u hu) v (hmemAll v hv) hadj

private def IsTwoCut (V : List Nat) (adj : Nat → Nat → Bool) (a b : Nat) (A : List Nat) : Prop :=
  a ∈ V ∧ b ∈ V ∧ a ≠ b ∧
  A ≠ [] ∧ A.Nodup ∧
  (∀ v ∈ A, v ∈ V ∧ v ≠ a ∧ v ≠ b) ∧
  (∃ w ∈ V, w ≠ a ∧ w ≠ b ∧ w ∉ A) ∧
  (∀ u ∈ A, ∀ v ∈ V, adj u v = true → v ∈ A ∨ v = a ∨ v = b)

private theorem isTwoCut_of_not_connected {V : List Nat} (hVnd : V.Nodup)
    (adj : Nat → Nat → Bool) {a b : Nat} (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hNotConn : ¬ IsConnected (eraseNat b (eraseNat a V)) adj) :
    ∃ A : List Nat, IsTwoCut V adj a b A := by
  let W := eraseNat b (eraseNat a V)
  have hWnd : W.Nodup := nodup_eraseNat (nodup_eraseNat hVnd)
  have hW_mem : ∀ v, v ∈ W ↔ v ∈ V ∧ v ≠ a ∧ v ≠ b := by
    intro v
    constructor
    · intro hv
      have hv1 : v ≠ b := fun h => not_mem_eraseNat_of_nodup (nodup_eraseNat hVnd) (h ▸ hv)
      have hv2 := (mem_eraseNat_of_ne hv1).mp hv
      have hv3 : v ≠ a := fun h => not_mem_eraseNat_of_nodup hVnd (h ▸ hv2)
      exact ⟨(mem_eraseNat_of_ne hv3).mp hv2, hv3, hv1⟩
    · rintro ⟨hvV, hva, hvb⟩
      exact (mem_eraseNat_of_ne hvb).mpr ((mem_eraseNat_of_ne hva).mpr hvV)
  have hex : ∃ u ∈ W, ∃ w ∈ W, w ∉ reach W adj u := by
    apply Classical.byContradiction
    intro hnone
    apply hNotConn
    intro u hu v hv
    exact Classical.byContradiction fun hn => hnone ⟨u, hu, v, hv, hn⟩
  rcases hex with ⟨u, huW, w, hwW, hwNot⟩
  let A := reach W adj u
  refine ⟨A, ha, hb, hab, ?_, reach_nodup W hWnd adj u, ?_, ?_, ?_⟩
  · intro hemp
    have huA := reach_self W adj huW
    dsimp only [A] at hemp
    rw [hemp] at huA
    simp at huA
  · intro v hvA
    exact (hW_mem v).mp (reach_subset W adj u v hvA)
  · have hw_info := (hW_mem w).mp hwW
    exact ⟨w, hw_info.1, hw_info.2.1, hw_info.2.2, hwNot⟩
  · intro x hxA v hvV hadj
    by_cases hva : v = a
    · exact Or.inr (Or.inl hva)
    · by_cases hvb : v = b
      · exact Or.inr (Or.inr hvb)
      · left
        have hvW := (hW_mem v).mpr ⟨hvV, hva, hvb⟩
        exact reach_closed W hWnd adj huW x hxA v hvW hadj

private theorem two_cut_minimal_bfs_connected (V : List Nat) (adj : Nat → Nat → Bool)
    (hSimple : IsSimpleGraph V adj)
    (hReg : ∀ v ∈ V, degGraph V adj v = 3)
    (h2Conn : ∀ w ∈ V, IsConnected (eraseNat w V) adj)
    (hHasCut : ∃ a b A, IsTwoCut V adj a b A) :
    ∃ r x z : Nat, r ∈ V ∧ x ∈ V ∧ z ∈ V ∧ x ≠ z ∧
      adj r x = true ∧ adj r z = true ∧ adj x z = false ∧
      IsConnected (eraseNat z (eraseNat x V)) adj := by
  have hExLen : ∃ k : Nat, k ≤ V.length ∧ ∃ a b A, IsTwoCut V adj a b A ∧ A.length = k := by
    rcases hHasCut with ⟨a, b, A, hCut⟩
    refine ⟨A.length, ?_, a, b, A, hCut, rfl⟩
    exact length_nodup_le_of_sub A V hCut.2.2.2.2.1 (fun v hv => (hCut.2.2.2.2.2.1 v hv).1)
  rcases exists_min_nat (fun k => ∃ a b A, IsTwoCut V adj a b A ∧ A.length = k) V.length hExLen with
    ⟨kmin, _, ⟨a, b, A, hCut, hAlen⟩, hMin⟩
  rcases hCut with ⟨ha, hb, hab, hAne, hAnd, hAinfo, ⟨w0, hw0V, hw0a, hw0b, hw0notA⟩, hAclosed⟩
  have hA_ge2 : 2 ≤ A.length := by
    cases hA : A with
    | nil => exact False.elim (hAne hA)
    | cons u rest =>
      cases rest with
      | nil =>
        exfalso
        have huA : u ∈ A := by rw [hA]; simp
        have huV := (hAinfo u huA).1
        have hsub : ∀ v ∈ V.filter (fun y => adj u y), v ∈ [a, b] := by
          intro v hv
          have hvflt := List.mem_filter.mp hv
          have hcl := hAclosed u huA v hvflt.1 hvflt.2
          rw [hA, List.mem_singleton] at hcl
          rcases hcl with rfl | rfl | rfl
          · rw [hSimple.2.1] at hvflt; cases hvflt.2
          · simp
          · simp
        have hle := length_nodup_le_of_sub _ _ (hSimple.1.filter _) hsub
        have hdeg := hReg u huV
        unfold degGraph at hdeg
        simp only [List.length_cons, List.length_nil] at hle
        omega
      | cons _ _ => simp only [List.length_cons]; omega
  let Aa := A.filter (fun u => adj a u)
  have hAa_ge2 : 2 ≤ Aa.length := by
    apply Classical.byContradiction
    intro hlt
    have hAa_le1 : Aa.length ≤ 1 := by omega
    by_cases hAa0 : Aa.length = 0
    · have hNoEdge : ∀ u ∈ A, adj a u = false := by
        intro u hu
        cases hadj : adj a u with
        | false => rfl
        | true =>
          exfalso
          have hm : u ∈ Aa := List.mem_filter.mpr ⟨hu, hadj⟩
          have hpos := List.length_pos_of_mem hm
          omega
      let Vb := eraseNat b V
      have hAsubVb : ∀ v ∈ A, v ∈ Vb := fun v hv =>
        (mem_eraseNat_of_ne (hAinfo v hv).2.2).mpr (hAinfo v hv).1
      have hAclosedVb : ∀ u ∈ A, ∀ v ∈ Vb, adj u v = true → v ∈ A := by
        intro u hu v hv hadj
        have hvne : v ≠ b := fun h => not_mem_eraseNat_of_nodup hSimple.1 (h ▸ hv)
        have hvV := (mem_eraseNat_of_ne hvne).mp hv
        rcases hAclosed u hu v hvV hadj with hvA | rfl | rfl
        · exact hvA
        · rw [hSimple.2.2, hNoEdge u hu] at hadj; cases hadj
        · exact False.elim (hvne rfl)
      have hu0ex : ∃ u0, u0 ∈ A := by
        cases hA_c : A with
        | nil => exact False.elim (hAne hA_c)
        | cons x0 _ => exact ⟨x0, List.mem_cons_self⟩
      rcases hu0ex with ⟨u0, hu0A⟩
      have hw0Vb : w0 ∈ Vb := (mem_eraseNat_of_ne hw0b).mpr hw0V
      have hw0reach := h2Conn b hb u0 (hAsubVb u0 hu0A) w0 hw0Vb
      exact hw0notA (reach_subset_of_closed Vb adj A hAsubVb hAclosedVb hu0A w0 hw0reach)
    · have hAa1 : Aa.length = 1 := by omega
      have hAa_single : ∃ a1, Aa = [a1] := list_eq_singleton_of_length_one Aa hAa1
      rcases hAa_single with ⟨a1, hAa_match⟩
      have ha1Aa : a1 ∈ Aa := by rw [hAa_match]; simp
      have ha1A : a1 ∈ A := (List.mem_filter.mp ha1Aa).1
      have ha1_info := hAinfo a1 ha1A
      have ha1_unique : ∀ u ∈ A, adj a u = true → u = a1 := by
        intro u hu hadj
        have hm : u ∈ Aa := List.mem_filter.mpr ⟨hu, hadj⟩
        rw [hAa_match, List.mem_singleton] at hm
        exact hm
      let A' := eraseNat a1 A
      have hA'len : A'.length + 1 = A.length := length_eraseNat_of_mem ha1A
      have hA'ne : A' ≠ [] := by
        intro hemp
        rw [hemp, List.length_nil] at hA'len
        omega
      have hCut' : IsTwoCut V adj a1 b A' := by
        refine ⟨ha1_info.1, hb, ha1_info.2.2, hA'ne, nodup_eraseNat hAnd, ?_, ?_, ?_⟩
        · intro v hv
          have hv1 : v ≠ a1 := fun h => not_mem_eraseNat_of_nodup hAnd (h ▸ hv)
          have hvA := (mem_eraseNat_of_ne hv1).mp hv
          have hv_info := hAinfo v hvA
          exact ⟨hv_info.1, hv1, hv_info.2.2⟩
        · refine ⟨a, ha, ha1_info.2.1.symm, hab, ?_⟩
          intro haA'
          have haA := (mem_eraseNat_of_ne ha1_info.2.1.symm).mp haA'
          exact (hAinfo a haA).2.1 rfl
        · intro u hu v hv hadj
          have hu1 : u ≠ a1 := fun h => not_mem_eraseNat_of_nodup hAnd (h ▸ hu)
          have huA := (mem_eraseNat_of_ne hu1).mp hu
          rcases hAclosed u huA v hv hadj with hvA | rfl | rfl
          · by_cases hveq : v = a1
            · exact Or.inr (Or.inl hveq)
            · exact Or.inl ((mem_eraseNat_of_ne hveq).mpr hvA)
          · exfalso
            have hadj' : adj v u = true := by rw [hSimple.2.2 v u]; exact hadj
            exact hu1 (ha1_unique u huA hadj')
          · exact Or.inr (Or.inr rfl)
      exact hMin A'.length (by omega) ⟨a1, b, A', hCut', rfl⟩
  let B := V.filter (fun v => !(v == a) && !(v == b) && !A.contains v)
  have hBmem : ∀ v, v ∈ B ↔ v ∈ V ∧ v ≠ a ∧ v ≠ b ∧ v ∉ A := by
    intro v
    simp only [B, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hvV, ⟨hva, hvb⟩, hnc⟩
      refine ⟨hvV, ?_, ?_, fun hm => ?_⟩
      · intro h; rw [beq_iff_eq.mpr h] at hva; cases hva
      · intro h; rw [beq_iff_eq.mpr h] at hvb; cases hvb
      · have hc := List.contains_iff_mem.mpr hm
        rw [hc] at hnc
        cases hnc
    · rintro ⟨hvV, hva, hvb, hna⟩
      refine ⟨hvV, ⟨beq_false_of_ne hva, beq_false_of_ne hvb⟩, ?_⟩
      cases hc : A.contains v with
      | false => rfl
      | true => exact False.elim (hna (List.contains_iff_mem.mp hc))
  let Ba := B.filter (fun u => adj a u)
  have hBa_ge1 : 1 ≤ Ba.length := by
    apply Classical.byContradiction
    intro hlt
    have hBa0 : Ba.length = 0 := by omega
    have hNoEdgeB : ∀ u ∈ B, adj a u = false := by
      intro u hu
      cases hadj : adj a u with
      | false => rfl
      | true =>
        exfalso
        have hm : u ∈ Ba := List.mem_filter.mpr ⟨hu, hadj⟩
        have hpos := List.length_pos_of_mem hm
        omega
    let Vb := eraseNat b V
    have hBsubVb : ∀ v ∈ B, v ∈ Vb := fun v hv =>
      (mem_eraseNat_of_ne ((hBmem v).mp hv).2.2.1).mpr ((hBmem v).mp hv).1
    have hBclosedVb : ∀ u ∈ B, ∀ v ∈ Vb, adj u v = true → v ∈ B := by
      intro u hu v hv hadj
      have hvne : v ≠ b := fun h => not_mem_eraseNat_of_nodup hSimple.1 (h ▸ hv)
      have hvV := (mem_eraseNat_of_ne hvne).mp hv
      have huinfo := (hBmem u).mp hu
      have hv_notA : v ∉ A := by
        intro hvA
        have hadj' : adj v u = true := by rw [hSimple.2.2 v u]; exact hadj
        rcases hAclosed v hvA u huinfo.1 hadj' with huA | rfl | rfl
        · exact huinfo.2.2.2 huA
        · exact huinfo.2.1 rfl
        · exact huinfo.2.2.1 rfl
      have hva : v ≠ a := by
        intro h; subst h
        rw [hSimple.2.2, hNoEdgeB u hu] at hadj
        cases hadj
      exact (hBmem v).mpr ⟨hvV, hva, hvne, hv_notA⟩
    have hw0B : w0 ∈ B := (hBmem w0).mpr ⟨hw0V, hw0a, hw0b, hw0notA⟩
    have hu0ex : ∃ u0, u0 ∈ A := by
      cases hA_c : A with
      | nil => exact False.elim (hAne hA_c)
      | cons x0 _ => exact ⟨x0, List.mem_cons_self⟩
    rcases hu0ex with ⟨u0, hu0A⟩
    have hu0Vb : u0 ∈ Vb := (mem_eraseNat_of_ne (hAinfo u0 hu0A).2.2).mpr (hAinfo u0 hu0A).1
    have hu0reach := h2Conn b hb w0 (hBsubVb w0 hw0B) u0 hu0Vb
    exact (hBmem u0).mp (reach_subset_of_closed Vb adj B hBsubVb hBclosedVb hw0B u0 hu0reach) |>.2.2.2 hu0A
  have hDisjAB : ∀ x ∈ Aa, x ∉ Ba := by
    intro x hxAa hxBa
    have hxA := (List.mem_filter.mp hxAa).1
    have hxB := (List.mem_filter.mp hxBa).1
    exact ((hBmem x).mp hxB).2.2.2 hxA
  have hAaBaSub : ∀ x ∈ Aa ++ Ba, x ∈ V.filter (fun u => adj a u) := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx1 | hx2
    · have hflt := List.mem_filter.mp hx1
      exact List.mem_filter.mpr ⟨(hAinfo x hflt.1).1, hflt.2⟩
    · have hflt := List.mem_filter.mp hx2
      exact List.mem_filter.mpr ⟨((hBmem x).mp hflt.1).1, hflt.2⟩
  have hAaNd : Aa.Nodup := hAnd.filter _
  have hBaNd : Ba.Nodup := (hSimple.1.filter _).filter _
  have hABlen := length_nodup_le_of_sub _ _ (nodup_append_of_disjoint hAaNd hBaNd hDisjAB) hAaBaSub
  rw [List.length_append] at hABlen
  have hadeg := hReg a ha
  unfold degGraph at hadeg
  have hAa_eq2 : Aa.length = 2 := by omega
  have hBa_eq1 : Ba.length = 1 := by omega
  have hAa_pair : ∃ a1 a2, a1 ≠ a2 ∧ Aa = [a1, a2] := by
    rcases list_eq_pair_of_length_two Aa hAa_eq2 with ⟨x, y, hAa_m⟩
    have hnd := hAaNd
    rw [hAa_m] at hnd
    have hne : x ≠ y := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    exact ⟨x, y, hne, hAa_m⟩
  have hBa_single : ∃ aB, Ba = [aB] := list_eq_singleton_of_length_one Ba hBa_eq1
  rcases hAa_pair with ⟨a1, a2, ha12_ne, hAa_list⟩
  rcases hBa_single with ⟨aB, hBa_list⟩
  have ha1Aa : a1 ∈ Aa := by rw [hAa_list]; simp
  have ha2Aa : a2 ∈ Aa := by rw [hAa_list]; simp
  have haBBa : aB ∈ Ba := by rw [hBa_list]; simp
  have ha1A : a1 ∈ A := (List.mem_filter.mp ha1Aa).1
  have ha2A : a2 ∈ A := (List.mem_filter.mp ha2Aa).1
  have haBB : aB ∈ B := (List.mem_filter.mp haBBa).1
  have hadj_a_a1 : adj a a1 = true := (List.mem_filter.mp ha1Aa).2
  have hadj_a_a2 : adj a a2 = true := (List.mem_filter.mp ha2Aa).2
  have hadj_a_aB : adj a aB = true := (List.mem_filter.mp haBBa).2
  have ha1_info := hAinfo a1 ha1A
  have haB_info := (hBmem aB).mp haBB
  have ha1_aB_ne : a1 ≠ aB := fun h => haB_info.2.2.2 (h ▸ ha1A)
  have ha1_aB_no : adj a1 aB = false := by
    cases hadj : adj a1 aB with
    | false => rfl
    | true =>
      exfalso
      rcases hAclosed a1 ha1A aB haB_info.1 hadj with h1 | h2 | h3
      · exact haB_info.2.2.2 h1
      · exact haB_info.2.1 h2
      · exact haB_info.2.2.1 h3
  have ha_only_B : ∀ u ∈ B, adj a u = true → u = aB := by
    intro u hu hadj
    have hm : u ∈ Ba := List.mem_filter.mpr ⟨hu, hadj⟩
    rw [hBa_list, List.mem_singleton] at hm
    exact hm
  let W := eraseNat aB (eraseNat a1 V)
  have hWnd : W.Nodup := nodup_eraseNat (nodup_eraseNat hSimple.1)
  have hWmem : ∀ v, v ∈ W ↔ v ∈ V ∧ v ≠ a1 ∧ v ≠ aB := by
    intro v
    constructor
    · intro hv
      have hv1 : v ≠ aB := fun h => not_mem_eraseNat_of_nodup (nodup_eraseNat hSimple.1) (h ▸ hv)
      have hv2 := (mem_eraseNat_of_ne hv1).mp hv
      have hv3 : v ≠ a1 := fun h => not_mem_eraseNat_of_nodup hSimple.1 (h ▸ hv2)
      exact ⟨(mem_eraseNat_of_ne hv3).mp hv2, hv3, hv1⟩
    · rintro ⟨hvV, hv1, hv2⟩
      exact (mem_eraseNat_of_ne hv2).mpr ((mem_eraseNat_of_ne hv1).mpr hvV)
  have haW : a ∈ W := (hWmem a).mpr ⟨ha, ha1_info.2.1.symm, haB_info.2.1.symm⟩
  have hbW : b ∈ W := (hWmem b).mpr ⟨hb, ha1_info.2.2.symm, haB_info.2.2.1.symm⟩
  let R := reach W adj b
  have ha2_in_R : a2 ∈ R := by
    apply Classical.byContradiction
    intro ha2NotR
    let A1 := eraseNat a1 A
    have hA1nd : A1.Nodup := nodup_eraseNat hAnd
    have ha2A1 : a2 ∈ A1 := (mem_eraseNat_of_ne ha12_ne.symm).mpr ha2A
    have hA1subW : ∀ x ∈ A1, x ∈ W := by
      intro x hx
      have hx1 : x ≠ a1 := fun h => not_mem_eraseNat_of_nodup hAnd (h ▸ hx)
      have hxA := (mem_eraseNat_of_ne hx1).mp hx
      have hxB : x ≠ aB := fun h => haB_info.2.2.2 (h ▸ hxA)
      exact (hWmem x).mpr ⟨(hAinfo x hxA).1, hx1, hxB⟩
    let S1 := reach A1 adj a2
    have hS1subA1 : ∀ x ∈ S1, x ∈ A1 := reach_subset A1 adj a2
    have hS1nd : S1.Nodup := reach_nodup A1 hA1nd adj a2
    have hS1_lt : S1.length < A.length := by
      have hle := length_nodup_le_of_sub S1 A1 hS1nd hS1subA1
      have her : A1.length + 1 = A.length := length_eraseNat_of_mem ha1A
      omega
    have hS1ne : S1 ≠ [] := by
      intro hemp
      have h2 := reach_self A1 adj ha2A1
      dsimp only [S1] at hemp
      rw [hemp] at h2
      simp at h2
    have hCut1 : IsTwoCut V adj a a1 S1 := by
      refine ⟨ha, ha1_info.1, ha1_info.2.1.symm, hS1ne, hS1nd, ?_, ?_, ?_⟩
      · intro v hv
        have hvA1 := hS1subA1 v hv
        have hv1 : v ≠ a1 := fun h => not_mem_eraseNat_of_nodup hAnd (h ▸ hvA1)
        have hvA := (mem_eraseNat_of_ne hv1).mp hvA1
        exact ⟨(hAinfo v hvA).1, (hAinfo v hvA).2.1, hv1⟩
      · refine ⟨b, hb, hab.symm, ha1_info.2.2.symm, ?_⟩
        intro hbS1
        have hbA1 := hS1subA1 b hbS1
        have hb1 : b ≠ a1 := ha1_info.2.2.symm
        exact (hAinfo b ((mem_eraseNat_of_ne hb1).mp hbA1)).2.2 rfl
      · intro u hu v hv hadj
        have huA1 := hS1subA1 u hu
        have hu1 : u ≠ a1 := fun h => not_mem_eraseNat_of_nodup hAnd (h ▸ huA1)
        have huA := (mem_eraseNat_of_ne hu1).mp huA1
        rcases hAclosed u huA v hv hadj with hvA | rfl | rfl
        · by_cases hveq : v = a1
          · exact Or.inr (Or.inr hveq)
          · left
            have hvA1 : v ∈ A1 := (mem_eraseNat_of_ne hveq).mpr hvA
            exact reach_closed A1 hA1nd adj ha2A1 u hu v hvA1 hadj
        · exact Or.inr (Or.inl rfl)
        · exfalso
          have huW := hA1subW u huA1
          have hadj_bu : adj v u = true := by rw [hSimple.2.2 v u]; exact hadj
          have huR : u ∈ R := reach_closed W hWnd adj hbW v (reach_self W adj hbW) u huW hadj_bu
          have ha2_reach_u : a2 ∈ reach A1 adj u :=
            reach_symm A1 hA1nd adj hSimple.2.2 ha2A1 huA1 hu
          have ha2_W_u : a2 ∈ reach W adj u :=
            reach_mono_sub A1 W hWnd adj hA1subW huA1 a2 ha2_reach_u
          exact ha2NotR (reach_trans W hWnd adj hbW huR ha2_W_u)
    exact hMin S1.length (by omega) ⟨a, a1, S1, hCut1, rfl⟩
  have ha_in_R : a ∈ R := by
    have hadj2a : adj a2 a = true := by rw [hSimple.2.2 a2 a]; exact hadj_a_a2
    exact reach_closed W hWnd adj hbW a2 ha2_in_R a haW hadj2a
  have hA1_in_R : ∀ v ∈ eraseNat a1 A, v ∈ R := by
    intro v hv
    apply Classical.byContradiction
    intro hvNotR
    let A1 := eraseNat a1 A
    have hA1nd : A1.Nodup := nodup_eraseNat hAnd
    have hA1subW : ∀ x ∈ A1, x ∈ W := by
      intro x hx
      have hx1 : x ≠ a1 := fun h => not_mem_eraseNat_of_nodup hAnd (h ▸ hx)
      have hxA := (mem_eraseNat_of_ne hx1).mp hx
      have hxB : x ≠ aB := fun h => haB_info.2.2.2 (h ▸ hxA)
      exact (hWmem x).mpr ⟨(hAinfo x hxA).1, hx1, hxB⟩
    let Sv := reach A1 adj v
    let Va1 := eraseNat a1 V
    have hSvSubVa1 : ∀ x ∈ Sv, x ∈ Va1 := fun x hx => by
      have hxA1 := reach_subset A1 adj v x hx
      have hx1 : x ≠ a1 := fun h => not_mem_eraseNat_of_nodup hAnd (h ▸ hxA1)
      exact (mem_eraseNat_of_ne hx1).mpr (hAinfo x ((mem_eraseNat_of_ne hx1).mp hxA1)).1
    have hSvNotR : ∀ u ∈ Sv, u ∉ R := by
      intro u hu huR
      have huA1 := reach_subset A1 adj v u hu
      have hv_reach_u : v ∈ reach A1 adj u :=
        reach_symm A1 hA1nd adj hSimple.2.2 hv huA1 hu
      have hv_W_u : v ∈ reach W adj u :=
        reach_mono_sub A1 W hWnd adj hA1subW huA1 v hv_reach_u
      exact hvNotR (reach_trans W hWnd adj hbW huR hv_W_u)
    have hSvClosed : ∀ u ∈ Sv, ∀ y ∈ Va1, adj u y = true → y ∈ Sv := by
      intro u hu y hy hadj
      have huA1 := reach_subset A1 adj v u hu
      have hu1 : u ≠ a1 := fun h => not_mem_eraseNat_of_nodup hAnd (h ▸ huA1)
      have huA := (mem_eraseNat_of_ne hu1).mp huA1
      have hy1 : y ≠ a1 := fun h => not_mem_eraseNat_of_nodup hSimple.1 (h ▸ hy)
      have hyV := (mem_eraseNat_of_ne hy1).mp hy
      rcases hAclosed u huA y hyV hadj with hyA | rfl | rfl
      · have hyA1 : y ∈ A1 := (mem_eraseNat_of_ne hy1).mpr hyA
        exact reach_closed A1 hA1nd adj hv u hu y hyA1 hadj
      · exfalso
        have huW := hA1subW u huA1
        have hadj' : adj y u = true := by rw [hSimple.2.2 y u]; exact hadj
        exact hSvNotR u hu (reach_closed W hWnd adj hbW y ha_in_R u huW hadj')
      · exfalso
        have huW := hA1subW u huA1
        have hadj' : adj y u = true := by rw [hSimple.2.2 y u]; exact hadj
        exact hSvNotR u hu (reach_closed W hWnd adj hbW y (reach_self W adj hbW) u huW hadj')
    have hvVa1 : v ∈ Va1 := hSvSubVa1 v (reach_self A1 adj hv)
    have hbVa1 : b ∈ Va1 := (mem_eraseNat_of_ne ha1_info.2.2.symm).mpr hb
    have hbreach := h2Conn a1 ha1_info.1 v hvVa1 b hbVa1
    have hbSv := reach_subset_of_closed Va1 adj Sv hSvSubVa1 hSvClosed (reach_self A1 adj hv) b hbreach
    exact hSvNotR b hbSv (reach_self W adj hbW)
  have hBaB_in_R : ∀ v ∈ eraseNat aB B, v ∈ R := by
    intro v hv
    apply Classical.byContradiction
    intro hvNotR
    let B1 := eraseNat aB B
    have hBnd : B.Nodup := hSimple.1.filter _
    have hB1nd : B1.Nodup := nodup_eraseNat hBnd
    have hB1subW : ∀ x ∈ B1, x ∈ W := by
      intro x hx
      have hxB : x ≠ aB := fun h => not_mem_eraseNat_of_nodup hBnd (h ▸ hx)
      have hx_info := (hBmem x).mp ((mem_eraseNat_of_ne hxB).mp hx)
      have hx1 : x ≠ a1 := fun h => hx_info.2.2.2 (h ▸ ha1A)
      exact (hWmem x).mpr ⟨hx_info.1, hx1, hxB⟩
    let Tv := reach B1 adj v
    let VaB := eraseNat aB V
    have hTvSubVaB : ∀ x ∈ Tv, x ∈ VaB := fun x hx => by
      have hxB1 := reach_subset B1 adj v x hx
      have hxB : x ≠ aB := fun h => not_mem_eraseNat_of_nodup hBnd (h ▸ hxB1)
      exact (mem_eraseNat_of_ne hxB).mpr ((hBmem x).mp ((mem_eraseNat_of_ne hxB).mp hxB1)).1
    have hTvNotR : ∀ u ∈ Tv, u ∉ R := by
      intro u hu huR
      have huB1 := reach_subset B1 adj v u hu
      have hv_reach_u : v ∈ reach B1 adj u :=
        reach_symm B1 hB1nd adj hSimple.2.2 hv huB1 hu
      have hv_W_u : v ∈ reach W adj u :=
        reach_mono_sub B1 W hWnd adj hB1subW huB1 v hv_reach_u
      exact hvNotR (reach_trans W hWnd adj hbW huR hv_W_u)
    have hTvClosed : ∀ u ∈ Tv, ∀ y ∈ VaB, adj u y = true → y ∈ Tv := by
      intro u hu y hy hadj
      have huB1 := reach_subset B1 adj v u hu
      have hu_aB : u ≠ aB := fun h => not_mem_eraseNat_of_nodup hBnd (h ▸ huB1)
      have huB := (mem_eraseNat_of_ne hu_aB).mp huB1
      have huinfo := (hBmem u).mp huB
      have hy_aB : y ≠ aB := fun h => not_mem_eraseNat_of_nodup hSimple.1 (h ▸ hy)
      have hyV := (mem_eraseNat_of_ne hy_aB).mp hy
      by_cases hya : y = a
      · exfalso
        subst hya
        have hadj' : adj y u = true := by rw [hSimple.2.2 y u]; exact hadj
        exact hu_aB (ha_only_B u huB hadj')
      · by_cases hyb : y = b
        · exfalso
          subst hyb
          have huW := hB1subW u huB1
          have hadj' : adj y u = true := by rw [hSimple.2.2 y u]; exact hadj
          exact hTvNotR u hu (reach_closed W hWnd adj hbW y (reach_self W adj hbW) u huW hadj')
        · have hyNotA : y ∉ A := by
            intro hyA
            have hadj' : adj y u = true := by rw [hSimple.2.2 y u]; exact hadj
            rcases hAclosed y hyA u huinfo.1 hadj' with huA | h1 | h2
            · exact huinfo.2.2.2 huA
            · exact huinfo.2.1 h1
            · exact huinfo.2.2.1 h2
          have hyB1 : y ∈ B1 := (mem_eraseNat_of_ne hy_aB).mpr ((hBmem y).mpr ⟨hyV, hya, hyb, hyNotA⟩)
          exact reach_closed B1 hB1nd adj hv u hu y hyB1 hadj
    have hvVaB : v ∈ VaB := hTvSubVaB v (reach_self B1 adj hv)
    have hbVaB : b ∈ VaB := (mem_eraseNat_of_ne haB_info.2.2.1.symm).mpr hb
    have hbreach := h2Conn aB haB_info.1 v hvVaB b hbVaB
    have hbTv := reach_subset_of_closed VaB adj Tv hTvSubVaB hTvClosed (reach_self B1 adj hv) b hbreach
    exact hTvNotR b hbTv (reach_self W adj hbW)
  have hAllR : ∀ v ∈ W, v ∈ R := by
    intro v hvW
    have hvinfo := (hWmem v).mp hvW
    by_cases hva : v = a
    · subst hva; exact ha_in_R
    · by_cases hvb : v = b
      · subst hvb; exact reach_self W adj hbW
      · by_cases hvA : v ∈ A
        · exact hA1_in_R v ((mem_eraseNat_of_ne hvinfo.2.1).mpr hvA)
        · exact hBaB_in_R v ((mem_eraseNat_of_ne hvinfo.2.2).mpr ((hBmem v).mpr ⟨hvinfo.1, hva, hvb, hvA⟩))
  have hConnW : IsConnected W adj := by
    have hbaR : b ∈ reach W adj a := reach_symm W hWnd adj hSimple.2.2 hbW haW ha_in_R
    apply isConnected_of_reach_all W hWnd adj hSimple.2.2 haW
    intro v hvW
    exact reach_trans W hWnd adj haW hbaR (hAllR v hvW)
  exact ⟨a, a1, aB, ha, ha1_info.1, haB_info.1, ha1_aB_ne,
    hadj_a_a1, hadj_a_aB, ha1_aB_no, hConnW⟩

private theorem subcubic_no_k4_subgraph_three_colorable_aux :
    ∀ n : Nat, ∀ V : List Nat, V.length ≤ n →
      ∀ adj : Nat → Nat → Bool,
        IsSimpleGraph V adj →
        IsSubcubic V adj →
        NoK4Subgraph V adj →
        ∃ chi : Nat → Fin 3, ProperThreeColoring V adj chi := by
  intro n
  induction n with
  | zero =>
    intro V hlen adj _ _ _
    cases V with
    | nil => exact ⟨fun _ => 0, fun _ h => by simp at h⟩
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro V hlen adj hSimple hSub hNoK4
    cases V with
    | nil => exact ⟨fun _ => 0, fun _ h => by simp at h⟩
    | cons v0 vs =>
      let V := v0 :: vs
      change V.length ≤ m + 1 at hlen
      have hv0 : v0 ∈ V := List.mem_cons_self
      by_cases hConn : IsConnected V adj
      · by_cases hDegLe2 : ∃ r ∈ V, degGraph V adj r ≤ 2
        · rcases hDegLe2 with ⟨r, hr, hrdeg⟩
          exact bfs_greedy_deg_le_two V adj hSimple hSub hConn hr hrdeg
        · have hReg : ∀ v ∈ V, degGraph V adj v = 3 := by
            intro v hv
            have hle := hSub v hv
            have hgt : ¬ degGraph V adj v ≤ 2 := fun h => hDegLe2 ⟨v, hv, h⟩
            dsimp only [V] at hgt ⊢
            omega
          by_cases h2Conn : ∀ w ∈ V, IsConnected (eraseNat w V) adj
          · by_cases hHasCut : ∃ a b A, IsTwoCut V adj a b A
            · rcases two_cut_minimal_bfs_connected V adj hSimple hReg h2Conn hHasCut with
                ⟨r, x, z, hr, hx, hz, hxz, hrx, hrz, hxz_no, hConnW⟩
              exact bfs_greedy_two_seed V adj hSimple hSub hr hx hz hxz hrx hrz hxz_no hConnW
            · -- 3-connected case: pick non-adjacent neighbors x, z of v0
              let N := V.filter (fun u => adj v0 u)
              have hNlen : N.length = 3 := hReg v0 hv0
              have hN_triple : ∃ u1 u2 u3, N = [u1, u2, u3] :=
                list_eq_triple_of_length_three N hNlen
              rcases hN_triple with ⟨u1, u2, u3, hNeq⟩
              have hNnd : N.Nodup := hSimple.1.filter _
              rw [hNeq] at hNnd
              have hu12 : u1 ≠ u2 := fun h => (List.nodup_cons.mp hNnd).1 (by simp [h])
              have hu13 : u1 ≠ u3 := fun h => (List.nodup_cons.mp hNnd).1 (by simp [h])
              have hu23 : u2 ≠ u3 := fun h =>
                (List.nodup_cons.mp (List.nodup_cons.mp hNnd).2).1 (by simp [h])
              have hu1N : u1 ∈ N := by rw [hNeq]; simp
              have hu2N : u2 ∈ N := by rw [hNeq]; simp
              have hu3N : u3 ∈ N := by rw [hNeq]; simp
              have hu1V : u1 ∈ V := (List.mem_filter.mp hu1N).1
              have hu2V : u2 ∈ V := (List.mem_filter.mp hu2N).1
              have hu3V : u3 ∈ V := (List.mem_filter.mp hu3N).1
              have h01 : adj v0 u1 = true := (List.mem_filter.mp hu1N).2
              have h02 : adj v0 u2 = true := (List.mem_filter.mp hu2N).2
              have h03 : adj v0 u3 = true := (List.mem_filter.mp hu3N).2
              have hv01 : v0 ≠ u1 := fun h => by subst h; rw [hSimple.2.1] at h01; cases h01
              have hv02 : v0 ≠ u2 := fun h => by subst h; rw [hSimple.2.1] at h02; cases h02
              have hv03 : v0 ≠ u3 := fun h => by subst h; rw [hSimple.2.1] at h03; cases h03
              have hNonAdj : ∃ x ∈ N, ∃ z ∈ N, x ≠ z ∧ adj x z = false := by
                by_cases h12 : adj u1 u2 = false
                · exact ⟨u1, hu1N, u2, hu2N, hu12, h12⟩
                · by_cases h13 : adj u1 u3 = false
                  · exact ⟨u1, hu1N, u3, hu3N, hu13, h13⟩
                  · by_cases h23 : adj u2 u3 = false
                    · exact ⟨u2, hu2N, u3, hu3N, hu23, h23⟩
                    · exfalso
                      have h12t : adj u1 u2 = true := by
                        cases h12' : adj u1 u2 with
                        | true => rfl
                        | false => exact False.elim (h12 h12')
                      have h13t : adj u1 u3 = true := by
                        cases h13' : adj u1 u3 with
                        | true => rfl
                        | false => exact False.elim (h13 h13')
                      have h23t : adj u2 u3 = true := by
                        cases h23' : adj u2 u3 with
                        | true => rfl
                        | false => exact False.elim (h23 h23')
                      exact hNoK4 ⟨v0, u1, u2, u3, hv0, hu1V, hu2V, hu3V,
                        hv01, hv02, hv03, hu12, hu13, hu23, h01, h02, h03, h12t, h13t, h23t⟩
              rcases hNonAdj with ⟨x, hxN, z, hzN, hxz, hxz_no⟩
              have hxV : x ∈ V := (List.mem_filter.mp hxN).1
              have hzV : z ∈ V := (List.mem_filter.mp hzN).1
              have hrx : adj v0 x = true := (List.mem_filter.mp hxN).2
              have hrz : adj v0 z = true := (List.mem_filter.mp hzN).2
              have hConnW : IsConnected (eraseNat z (eraseNat x V)) adj := by
                apply Classical.byContradiction
                intro hNot
                rcases isTwoCut_of_not_connected hSimple.1 adj hxV hzV hxz hNot with ⟨A, hCut⟩
                exact hHasCut ⟨x, z, A, hCut⟩
              exact bfs_greedy_two_seed V adj hSimple hSub hv0 hxV hzV hxz hrx hrz hxz_no hConnW
          · -- Cut-vertex case: split across a 1-edge cut (bridge)
            have hexW : ∃ w ∈ V, ¬ IsConnected (eraseNat w V) adj := by
              apply Classical.byContradiction
              intro hnone
              exact h2Conn (fun w hw => Classical.byContradiction fun hn => hnone ⟨w, hw, hn⟩)
            rcases hexW with ⟨w, hwV, hNotConnW⟩
            let Vw := eraseNat w V
            have hVwnd : Vw.Nodup := nodup_eraseNat hSimple.1
            have hexDisj : ∃ u0 ∈ Vw, ∃ v1 ∈ Vw, v1 ∉ reach Vw adj u0 := by
              apply Classical.byContradiction
              intro hnone
              apply hNotConnW
              intro u hu v hv
              exact Classical.byContradiction fun hn => hnone ⟨u, hu, v, hv, hn⟩
            rcases hexDisj with ⟨u0, hu0Vw, v1, hv1Vw, hv1Not⟩
            let A0 := reach Vw adj u0
            let B0 := Vw.filter (fun x => !A0.contains x)
            have hA0nd : A0.Nodup := reach_nodup Vw hVwnd adj u0
            have hB0nd : B0.Nodup := hVwnd.filter _
            have hA0sub : ∀ x ∈ A0, x ∈ Vw := reach_subset Vw adj u0
            have hB0sub : ∀ x ∈ B0, x ∈ Vw := fun x hx => (List.mem_filter.mp hx).1
            have hDisj0 : ∀ x ∈ A0, x ∉ B0 := by
              intro x hxA hxB
              have hf := (List.mem_filter.mp hxB).2
              rw [List.contains_iff_mem.mpr hxA] at hf
              cases hf
            let A0w := A0.filter (fun u => adj w u)
            let B0w := B0.filter (fun u => adj w u)
            have hSubW : ∀ x ∈ A0w ++ B0w, x ∈ V.filter (fun u => adj w u) := by
              intro x hx
              rw [List.mem_append] at hx
              rcases hx with hx1 | hx2
              · have hflt := List.mem_filter.mp hx1
                have hxVw := hA0sub x hflt.1
                have hxw : x ≠ w := fun h => not_mem_eraseNat_of_nodup hSimple.1 (h ▸ hxVw)
                exact List.mem_filter.mpr ⟨(mem_eraseNat_of_ne hxw).mp hxVw, hflt.2⟩
              · have hflt := List.mem_filter.mp hx2
                have hxVw := hB0sub x hflt.1
                have hxw : x ≠ w := fun h => not_mem_eraseNat_of_nodup hSimple.1 (h ▸ hxVw)
                exact List.mem_filter.mpr ⟨(mem_eraseNat_of_ne hxw).mp hxVw, hflt.2⟩
            have hDisjW : ∀ x ∈ A0w, x ∉ B0w := fun x hx1 hx2 =>
              hDisj0 x (List.mem_filter.mp hx1).1 (List.mem_filter.mp hx2).1
            have hSumW := length_nodup_le_of_sub _ _
              (nodup_append_of_disjoint (hA0nd.filter _) (hB0nd.filter _) hDisjW) hSubW
            rw [List.length_append] at hSumW
            have hwdeg := hReg w hwV
            unfold degGraph at hwdeg
            have hChoice : (∃ A : List Nat, A ≠ [] ∧ A.Nodup ∧ (∀ x ∈ A, x ∈ Vw) ∧
                (∀ x ∈ A, ∀ y ∈ Vw, adj x y = true → y ∈ A) ∧
                (A.filter (fun u => adj w u)).length ≤ 1) := by
              by_cases hA0le : A0w.length ≤ 1
              · refine ⟨A0, ?_, hA0nd, hA0sub, ?_, hA0le⟩
                · intro hemp
                  have hu0A := reach_self Vw adj hu0Vw
                  dsimp only [A0] at hemp
                  rw [hemp] at hu0A
                  simp at hu0A
                · exact reach_closed Vw hVwnd adj hu0Vw
              · refine ⟨B0, ?_, hB0nd, hB0sub, ?_, by change B0w.length ≤ 1; dsimp only [A0w, B0w, V] at hSumW hwdeg hA0le ⊢; omega⟩
                · intro hemp
                  have hv1B : v1 ∈ B0 := by
                    refine List.mem_filter.mpr ⟨hv1Vw, ?_⟩
                    cases hc : A0.contains v1 with
                    | false => rfl
                    | true => exact False.elim (hv1Not (List.contains_iff_mem.mp hc))
                  rw [hemp] at hv1B
                  simp at hv1B
                · intro x hxB y hyVw hadj
                  have hxflt := List.mem_filter.mp hxB
                  refine List.mem_filter.mpr ⟨hyVw, ?_⟩
                  cases hc : A0.contains y with
                  | false => rfl
                  | true =>
                    exfalso
                    have hyA0 : y ∈ A0 := List.contains_iff_mem.mp hc
                    have hadj' : adj y x = true := by rw [hSimple.2.2 y x]; exact hadj
                    have hxA0 := reach_closed Vw hVwnd adj hu0Vw y hyA0 x hxflt.1 hadj'
                    have hxf := hxflt.2
                    rw [List.contains_iff_mem.mpr hxA0] at hxf
                    cases hxf
            rcases hChoice with ⟨A, hAne, hAnd, hAsubVw, hAclosedVw, hAwle⟩
            have hAsubV : ∀ x ∈ A, x ∈ V := fun x hx =>
              (mem_eraseNat_of_ne (fun h => not_mem_eraseNat_of_nodup hSimple.1 (h ▸ hAsubVw x hx))).mp
                (hAsubVw x hx)
            have hwNotA : w ∉ A := fun hwA => not_mem_eraseNat_of_nodup hSimple.1 (hAsubVw w hwA)
            let B := V.filter (fun x => !A.contains x)
            have hBnd : B.Nodup := hSimple.1.filter _
            have hBsubV : ∀ x ∈ B, x ∈ V := fun x hx => (List.mem_filter.mp hx).1
            have hDisjAB : ∀ x ∈ A, x ∉ B := by
              intro x hxA hxB
              have hf := (List.mem_filter.mp hxB).2
              rw [List.contains_iff_mem.mpr hxA] at hf
              cases hf
            have hAlen_lt : A.length < V.length := by
              have hsub : ∀ x ∈ w :: A, x ∈ V := by
                intro x hx
                rw [List.mem_cons] at hx
                rcases hx with rfl | hxA
                · exact hwV
                · exact hAsubV x hxA
              have hle := length_nodup_le_of_sub (w :: A) V (List.nodup_cons.mpr ⟨hwNotA, hAnd⟩) hsub
              simp only [List.length_cons] at hle
              omega
            have hBlen_lt : B.length < V.length := by
              have hu0ex : ∃ u0', u0' ∈ A := by
                cases hA_c : A with
                | nil => exact False.elim (hAne hA_c)
                | cons x0 _ => exact ⟨x0, List.mem_cons_self⟩
              rcases hu0ex with ⟨u0', hu0'A⟩
              have hsub : ∀ x ∈ u0' :: B, x ∈ V := by
                intro x hx
                rw [List.mem_cons] at hx
                rcases hx with rfl | hxB
                · exact hAsubV x hu0'A
                · exact hBsubV x hxB
              have hnd : (u0' :: B).Nodup := List.nodup_cons.mpr ⟨fun hm => hDisjAB u0' hu0'A hm, hBnd⟩
              have hle := length_nodup_le_of_sub (u0' :: B) V hnd hsub
              simp only [List.length_cons] at hle
              omega
            rcases ih A (by omega) adj (isSimpleGraph_sub hAnd hSimple)
              (isSubcubic_sub hAnd hAsubV hSub) (noK4Subgraph_sub hAsubV hNoK4) with ⟨chiA, hPropA⟩
            rcases ih B (by omega) adj (isSimpleGraph_sub hBnd hSimple)
              (isSubcubic_sub hBnd hBsubV hSub) (noK4Subgraph_sub hBsubV hNoK4) with ⟨chiB, hPropB⟩
            have hAw_eq1 : (A.filter (fun u => adj w u)).length = 1 := by
              apply Classical.byContradiction
              intro hne
              have hAw0 : (A.filter (fun u => adj w u)).length = 0 := by omega
              have hNoEdgeW : ∀ u ∈ A, adj u w = false := by
                intro u huA
                cases hadj : adj w u with
                | false => rw [hSimple.2.2 u w]; exact hadj
                | true =>
                  exfalso
                  have hm : u ∈ A.filter (fun x => adj w x) := List.mem_filter.mpr ⟨huA, hadj⟩
                  have hpos := List.length_pos_of_mem hm
                  omega
              have hAclosedV : ∀ x ∈ A, ∀ y ∈ V, adj x y = true → y ∈ A := by
                intro x hxA y hyV hadj
                by_cases hyw : y = w
                · subst hyw; rw [hNoEdgeW x hxA] at hadj; cases hadj
                · exact hAclosedVw x hxA y ((mem_eraseNat_of_ne hyw).mpr hyV) hadj
              have hu0ex : ∃ u0', u0' ∈ A := by
                cases hA_c : A with
                | nil => exact False.elim (hAne hA_c)
                | cons x0 _ => exact ⟨x0, List.mem_cons_self⟩
              rcases hu0ex with ⟨u0', hu0'A⟩
              have hwReach := hConn u0' (hAsubV u0' hu0'A) w hwV
              exact hwNotA (reach_subset_of_closed V adj A hAsubV hAclosedV hu0'A w hwReach)
            have hAw_single : ∃ uBridge, A.filter (fun u => adj w u) = [uBridge] :=
              list_eq_singleton_of_length_one _ hAw_eq1
            rcases hAw_single with ⟨uBridge, hAw_list⟩
            let chiB' : Nat → Fin 3 :=
              if chiA uBridge = chiB w then fun x => chiB x + 1 else chiB
            have hPropB' : ProperThreeColoring B adj chiB' := by
              by_cases heq : chiA uBridge = chiB w
              · dsimp [chiB']
                simp only [heq, ↓reduceIte]
                intro x hx y hy hadj
                exact fin3_add_one_ne (hPropB x hx y hy hadj)
              · dsimp [chiB']
                simp only [heq, ↓reduceIte]
                exact hPropB
            have hBridgeNe : chiA uBridge ≠ chiB' w := by
              by_cases heq : chiA uBridge = chiB w
              · dsimp only [chiB']
                simp only [heq, ↓reduceIte]
                exact (fin3_add_one_self_ne (chiB w)).symm
              · dsimp only [chiB']
                rw [ite_eq_right_iff.mpr (fun h => False.elim (heq h))]
                exact heq
            let chi : Nat → Fin 3 := fun x => if A.contains x then chiA x else chiB' x
            refine ⟨chi, ?_⟩
            have hCross : ∀ x ∈ A, ∀ y ∈ B, adj x y = true → x = uBridge ∧ y = w := by
              intro x hxA y hyB hadj
              have hyV := hBsubV y hyB
              have hyNotA := fun hm => hDisjAB y hm hyB
              have hyw : y = w := by
                apply Classical.byContradiction
                intro hyne
                have hyVw := (mem_eraseNat_of_ne hyne).mpr hyV
                exact hyNotA (hAclosedVw x hxA y hyVw hadj)
              subst hyw
              have hadj' : adj y x = true := by rw [hSimple.2.2 y x]; exact hadj
              have hxflt : x ∈ A.filter (fun u => adj y u) := List.mem_filter.mpr ⟨hxA, hadj'⟩
              rw [hAw_list, List.mem_singleton] at hxflt
              exact ⟨hxflt, rfl⟩
            intro x hxV y hyV hadj
            by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
            · have hcx : chi x = chiA x := by dsimp [chi]; simp [hxA]
              have hcy : chi y = chiA y := by dsimp [chi]; simp [hyA]
              rw [hcx, hcy]
              exact hPropA x hxA y hyA hadj
            · have hyB : y ∈ B := by
                refine List.mem_filter.mpr ⟨hyV, ?_⟩
                cases hc : A.contains y with
                | false => rfl
                | true => exact False.elim (hyA (List.contains_iff_mem.mp hc))
              rcases hCross x hxA y hyB hadj with ⟨rfl, rfl⟩
              have hcx : chi x = chiA x := by
                dsimp [chi]; simp [hxA]
              have hcy : chi y = chiB' y := by
                dsimp [chi]
                cases hc : A.contains y with
                | false => rfl
                | true => exact False.elim (hyA (List.contains_iff_mem.mp hc))
              rw [hcx, hcy]
              exact hBridgeNe
            · have hxB : x ∈ B := by
                refine List.mem_filter.mpr ⟨hxV, ?_⟩
                cases hc : A.contains x with
                | false => rfl
                | true => exact False.elim (hxA (List.contains_iff_mem.mp hc))
              have hadj' : adj y x = true := by rw [hSimple.2.2 y x]; exact hadj
              rcases hCross y hyA x hxB hadj' with ⟨rfl, rfl⟩
              have hcy : chi y = chiA y := by
                dsimp [chi]; simp [hyA]
              have hcx : chi x = chiB' x := by
                dsimp [chi]
                cases hc : A.contains x with
                | false => rfl
                | true => exact False.elim (hxA (List.contains_iff_mem.mp hc))
              rw [hcx, hcy]
              exact hBridgeNe.symm
            · have hxB : x ∈ B := by
                refine List.mem_filter.mpr ⟨hxV, ?_⟩
                cases hc : A.contains x with
                | false => rfl
                | true => exact False.elim (hxA (List.contains_iff_mem.mp hc))
              have hyB : y ∈ B := by
                refine List.mem_filter.mpr ⟨hyV, ?_⟩
                cases hc : A.contains y with
                | false => rfl
                | true => exact False.elim (hyA (List.contains_iff_mem.mp hc))
              have hcx : chi x = chiB' x := by
                dsimp [chi]
                cases hc : A.contains x with
                | false => rfl
                | true => exact False.elim (hxA (List.contains_iff_mem.mp hc))
              have hcy : chi y = chiB' y := by
                dsimp [chi]
                cases hc : A.contains y with
                | false => rfl
                | true => exact False.elim (hyA (List.contains_iff_mem.mp hc))
              rw [hcx, hcy]
              exact hPropB' x hxB y hyB hadj
      · -- Disconnected case: split into connected component C1 and complement C2
        let C1 := reach V adj v0
        let C2 := V.filter (fun x => !C1.contains x)
        have hC1nd : C1.Nodup := reach_nodup V hSimple.1 adj v0
        have hC2nd : C2.Nodup := hSimple.1.filter _
        have hC1sub : ∀ x ∈ C1, x ∈ V := reach_subset V adj v0
        have hC2sub : ∀ x ∈ C2, x ∈ V := fun x hx => (List.mem_filter.mp hx).1
        have hC1ne : C1 ≠ [] := by
          intro hemp
          have hv := reach_self V adj hv0
          dsimp only [C1] at hemp
          rw [hemp] at hv
          simp at hv
        have hC2ne : C2 ≠ [] := by
          intro hemp
          apply hConn
          have hall : ∀ v ∈ V, v ∈ C1 := by
            intro v hvV
            apply Classical.byContradiction
            intro hvNot
            have hvC2 : v ∈ C2 := by
              refine List.mem_filter.mpr ⟨hvV, ?_⟩
              cases hc : C1.contains v with
              | false => rfl
              | true => exact False.elim (hvNot (List.contains_iff_mem.mp hc))
            rw [hemp] at hvC2
            simp at hvC2
          exact isConnected_of_reach_all V hSimple.1 adj hSimple.2.2 hv0 hall
        have hDisjC : ∀ x ∈ C1, x ∉ C2 := by
          intro x hx1 hx2
          have hf := (List.mem_filter.mp hx2).2
          rw [List.contains_iff_mem.mpr hx1] at hf
          cases hf
        have hw1ex : ∃ w1, w1 ∈ C1 := by
          cases hC1_c : C1 with
          | nil => exact False.elim (hC1ne hC1_c)
          | cons x0 _ => exact ⟨x0, List.mem_cons_self⟩
        have hw2ex : ∃ w2, w2 ∈ C2 := by
          cases hC2_c : C2 with
          | nil => exact False.elim (hC2ne hC2_c)
          | cons x0 _ => exact ⟨x0, List.mem_cons_self⟩
        rcases hw1ex with ⟨w1, hw1⟩
        rcases hw2ex with ⟨w2, hw2⟩
        have hC1len_lt : C1.length < V.length := by
          have hsub : ∀ x ∈ w2 :: C1, x ∈ V := by
            intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx1
            · exact hC2sub x hw2
            · exact hC1sub x hx1
          have hnd : (w2 :: C1).Nodup := List.nodup_cons.mpr ⟨fun hm => hDisjC w2 hm hw2, hC1nd⟩
          have hle := length_nodup_le_of_sub (w2 :: C1) V hnd hsub
          simp only [List.length_cons] at hle
          omega
        have hC2len_lt : C2.length < V.length := by
          have hsub : ∀ x ∈ w1 :: C2, x ∈ V := by
            intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx2
            · exact hC1sub x hw1
            · exact hC2sub x hx2
          have hnd : (w1 :: C2).Nodup := List.nodup_cons.mpr ⟨fun hm => hDisjC w1 hw1 hm, hC2nd⟩
          have hle := length_nodup_le_of_sub (w1 :: C2) V hnd hsub
          simp only [List.length_cons] at hle
          omega
        rcases ih C1 (by omega) adj (isSimpleGraph_sub hC1nd hSimple)
          (isSubcubic_sub hC1nd hC1sub hSub) (noK4Subgraph_sub hC1sub hNoK4) with ⟨chi1, hProp1⟩
        rcases ih C2 (by omega) adj (isSimpleGraph_sub hC2nd hSimple)
          (isSubcubic_sub hC2nd hC2sub hSub) (noK4Subgraph_sub hC2sub hNoK4) with ⟨chi2, hProp2⟩
        let chi : Nat → Fin 3 := fun x => if C1.contains x then chi1 x else chi2 x
        refine ⟨chi, ?_⟩
        intro x hxV y hyV hadj
        by_cases hx1 : x ∈ C1 <;> by_cases hy1 : y ∈ C1
        · have hcx : chi x = chi1 x := by dsimp [chi]; simp [hx1]
          have hcy : chi y = chi1 y := by dsimp [chi]; simp [hy1]
          rw [hcx, hcy]
          exact hProp1 x hx1 y hy1 hadj
        · exfalso
          exact hy1 (reach_closed V hSimple.1 adj hv0 x hx1 y hyV hadj)
        · exfalso
          have hadj' : adj y x = true := by rw [hSimple.2.2 y x]; exact hadj
          exact hx1 (reach_closed V hSimple.1 adj hv0 y hy1 x hxV hadj')
        · have hx2 : x ∈ C2 := by
            refine List.mem_filter.mpr ⟨hxV, ?_⟩
            cases hc : C1.contains x with
            | false => rfl
            | true => exact False.elim (hx1 (List.contains_iff_mem.mp hc))
          have hy2 : y ∈ C2 := by
            refine List.mem_filter.mpr ⟨hyV, ?_⟩
            cases hc : C1.contains y with
            | false => rfl
            | true => exact False.elim (hy1 (List.contains_iff_mem.mp hc))
          have hcx : chi x = chi2 x := by
            dsimp [chi]
            cases hc : C1.contains x with
            | false => rfl
            | true => exact False.elim (hx1 (List.contains_iff_mem.mp hc))
          have hcy : chi y = chi2 y := by
            dsimp [chi]
            cases hc : C1.contains y with
            | false => rfl
            | true => exact False.elim (hy1 (List.contains_iff_mem.mp hc))
          rw [hcx, hcy]
          exact hProp2 x hx2 y hy2 hadj

/-- No `K_4` connected component in `(V, adj)`. -/
def NoK4Component (V : List Nat) (adj : Nat → Nat → Bool) : Prop :=
  ¬ ∃ a b c d : Nat,
    a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ d ∈ V ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    adj a b = true ∧ adj a c = true ∧ adj a d = true ∧
    adj b c = true ∧ adj b d = true ∧ adj c d = true ∧
    (∀ x ∈ [a, b, c, d], ∀ y ∈ V, adj x y = true → y ∈ [a, b, c, d])

private theorem noK4Component_implies_noK4Subgraph_of_subcubic
    (V : List Nat) (adj : Nat → Nat → Bool)
    (hSimple : IsSimpleGraph V adj) (hSub : IsSubcubic V adj)
    (hNoComp : NoK4Component V adj) : NoK4Subgraph V adj := by
  rintro ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd,
    e1, e2, e3, e4, e5, e6⟩
  apply hNoComp
  refine ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd,
    e1, e2, e3, e4, e5, e6, ?_⟩
  have hclosed3 : ∀ (x p q r : Nat), x ∈ V → p ∈ V → q ∈ V → r ∈ V →
      p ≠ q → p ≠ r → q ≠ r →
      adj x p = true → adj x q = true → adj x r = true →
      p ∈ [a, b, c, d] → q ∈ [a, b, c, d] → r ∈ [a, b, c, d] →
      ∀ y ∈ V, adj x y = true → y ∈ [a, b, c, d] := by
    intro x p q r hx hp hq hr hpq hpr hqr hxp hxq hxr hp4 hq4 hr4 y hy hxy
    apply Classical.byContradiction
    intro hyNot4
    have hyp : y ≠ p := fun h => hyNot4 (h ▸ hp4)
    have hyq : y ≠ q := fun h => hyNot4 (h ▸ hq4)
    have hyr : y ≠ r := fun h => hyNot4 (h ▸ hr4)
    have hsub : ∀ z ∈ [p, q, r, y], z ∈ V.filter (fun u => adj x u) := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact List.mem_filter.mpr ⟨hp, hxp⟩
      · exact List.mem_filter.mpr ⟨hq, hxq⟩
      · exact List.mem_filter.mpr ⟨hr, hxr⟩
      · exact List.mem_filter.mpr ⟨hy, hxy⟩
    have hnd : ([p, q, r, y] : List Nat).Nodup := by
      simp [hpq, hpr, hqr, hyp.symm, hyq.symm, hyr.symm]
    have hle := length_nodup_le_of_sub [p, q, r, y] (V.filter (fun u => adj x u)) hnd hsub
    have hdeg := hSub x hx
    unfold degGraph at hdeg
    simp only [List.length_cons, List.length_nil] at hle
    omega
  intro x hx4 y hyV hxy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx4
  rcases hx4 with rfl | rfl | rfl | rfl
  · exact hclosed3 x b c d ha hb hc hd hbc hbd hcd e1 e2 e3 (by simp) (by simp) (by simp) y hyV hxy
  · exact hclosed3 x a c d hb ha hc hd hac had hcd
      (by rw [hSimple.2.2 x a]; exact e1) e4 e5 (by simp) (by simp) (by simp) y hyV hxy
  · exact hclosed3 x a b d hc ha hb hd hab had hbd
      (by rw [hSimple.2.2 x a]; exact e2) (by rw [hSimple.2.2 x b]; exact e4) e6
      (by simp) (by simp) (by simp) y hyV hxy
  · exact hclosed3 x a b c hd ha hb hc hab hac hbc
      (by rw [hSimple.2.2 x a]; exact e3) (by rw [hSimple.2.2 x b]; exact e5)
      (by rw [hSimple.2.2 x c]; exact e6) (by simp) (by simp) (by simp) y hyV hxy

/-- **Subcubic $K_4$-Free 3-Colorability (Elementary Brooks' Theorem for $\Delta \le 3$):**
    Every finite simple graph `(V, adj)` with `deg(v) ≤ 3` and no `K_4` component
    admits a proper 3-coloring `chi : Nat → Fin 3`. -/
theorem subcubic_no_k4_three_colorable (V : List Nat) (adj : Nat → Nat → Bool)
    (hSimple : IsSimpleGraph V adj) (hSub : IsSubcubic V adj) (hNoK4 : NoK4Component V adj) :
    ∃ chi : Nat → Fin 3, ProperThreeColoring V adj chi :=
  subcubic_no_k4_subgraph_three_colorable_aux V.length V (Nat.le_refl _) adj
    hSimple hSub (noK4Component_implies_noK4Subgraph_of_subcubic V adj hSimple hSub hNoK4)

theorem subcubic_no_k4_subgraph_three_colorable (V : List Nat) (adj : Nat → Nat → Bool)
    (hSimple : IsSimpleGraph V adj) (hSub : IsSubcubic V adj) (hNoK4 : NoK4Subgraph V adj) :
    ∃ chi : Nat → Fin 3, ProperThreeColoring V adj chi :=
  subcubic_no_k4_subgraph_three_colorable_aux V.length V (Nat.le_refl _) adj
    hSimple hSub hNoK4

/-- Polychromatic (rainbow) 3-coloring of `S : Formula1in3`: every clause contains all 3 colors. -/
def IsRainbowThreeColoring (S : Formula1in3) (chi : Nat → Fin 3) : Prop :=
  ∀ cl ∈ S, ∀ c : Fin 3, ∃ v : Nat, inClause v cl ∧ chi v = c

private def thirdColorFin3 (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0
  else if a ≠ 1 ∧ b ≠ 1 then 1
  else 2

private theorem thirdColorFin3_spec (a b : Fin 3) (hab : a ≠ b) :
    thirdColorFin3 a b ≠ a ∧ thirdColorFin3 a b ≠ b := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  first | exact False.elim (hab rfl) | decide

private theorem fin3_cover_of_distinct {c0 c1 c2 : Fin 3}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) (c : Fin 3) :
    c = c0 ∨ c = c1 ∨ c = c2 := by
  rcases fin3_cases c0 with rfl | rfl | rfl <;>
  rcases fin3_cases c1 with rfl | rfl | rfl <;>
  rcases fin3_cases c2 with rfl | rfl | rfl <;>
  rcases fin3_cases c with rfl | rfl | rfl <;>
  first
  | exact False.elim (h01 rfl)
  | exact False.elim (h02 rfl)
  | exact False.elim (h12 rfl)
  | exact Or.inl rfl
  | exact Or.inr (Or.inl rfl)
  | exact Or.inr (Or.inr rfl)

private theorem exists_fin3_ne_two (a b : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

private def thirdVarDP (cl : Nat × Nat × Nat) (a b : Nat) : Nat :=
  if cl.1 != a && cl.1 != b then cl.1
  else if cl.2.1 != a && cl.2.1 != b then cl.2.1
  else cl.2.2

private theorem thirdVarDP_spec (cl : Nat × Nat × Nat) (hdist : DistinctVarsClause cl)
    {a b : Nat} (ha : inClause a cl) (hb : inClause b cl) (hab : a ≠ b) :
    inClause (thirdVarDP cl a b) cl ∧ thirdVarDP cl a b ≠ a ∧ thirdVarDP cl a b ≠ b := by
  rcases hdist with ⟨h12, h13, h23⟩
  rcases ha with rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl <;>
  simp [thirdVarDP, inClause, h12, h13, h23, h12.symm, h13.symm, h23.symm]

private def otherVarDP (cl : Nat × Nat × Nat) (v : Nat) : Nat :=
  if cl.1 != v then cl.1 else cl.2.1

private theorem otherVarDP_spec (cl : Nat × Nat × Nat) (hdist : DistinctVarsClause cl)
    {v : Nat} (hv : inClause v cl) :
    inClause (otherVarDP cl v) cl ∧ otherVarDP cl v ≠ v := by
  rcases hdist with ⟨h12, h13, h23⟩
  rcases hv with rfl | rfl | rfl <;>
  simp [otherVarDP, inClause, h12, h13, h23, h12.symm]

private theorem deg_one_unique_clause_DP {B : Formula1in3} {v : Nat}
    (hdeg : clauseDeg B v = 1) {cl1 cl2 : Nat × Nat × Nat}
    (h1 : cl1 ∈ B) (hv1 : inClause v cl1)
    (h2 : cl2 ∈ B) (hv2 : inClause v cl2) :
    cl1 = cl2 := by
  unfold clauseDeg at hdeg
  have hm1 : cl1 ∈ B.filter (fun c => inClauseB v c) :=
    List.mem_filter.mpr ⟨h1, (inClauseB_eq_true v cl1).mpr hv1⟩
  have hm2 : cl2 ∈ B.filter (fun c => inClauseB v c) :=
    List.mem_filter.mpr ⟨h2, (inClauseB_eq_true v cl2).mpr hv2⟩
  match hL : B.filter (fun c => inClauseB v c) with
  | [] => rw [hL] at hm1; simp at hm1
  | [_] =>
    rw [hL, List.mem_singleton] at hm1 hm2
    rw [hm1, hm2]
  | _ :: _ :: _ => rw [hL] at hdeg; simp at hdeg

private theorem sum_map_add_nat (l : List Nat) (f g : Nat → Nat) :
    (l.map (fun v => f v + g v)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]; omega

private theorem sum_map_indicator_nat (W : List Nat) (p : Nat → Bool) :
    (W.map (fun v => if p v then 1 else 0)).sum = (W.filter p).length := by
  induction W with
  | nil => simp
  | cons a as ih => cases hp : p a <;> simp [hp, ih] <;> omega

private theorem sum_map_le_nat (l : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_map_const_nat {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons _ as ih => simp [ih, Nat.mul_succ]; omega

private theorem length_filter_split_DP {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (fun a => !p a)).length := by
  induction l with
  | nil => simp
  | cons a as ih => cases hp : p a <;> simp [hp, ih] <;> omega

private theorem sum_map_filter_split_nat (l : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun v => !p v)).map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih => cases hp : p a <;> simp [hp, ih] <;> omega

private theorem double_count_incidences_DP (W : List Nat) (B : Formula1in3) :
    (W.map (fun v => clauseDeg B v)).sum =
    (B.map (fun cl => (W.filter (fun v => inClauseB v cl)).length)).sum := by
  induction B with
  | nil =>
    simp only [clauseDeg, List.filter_nil, List.length_nil, List.map_nil, List.sum_nil]
    rw [sum_map_const_nat]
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
    rw [hmap, sum_map_add_nat, sum_map_indicator_nat, ih]
    simp

private theorem filter_inClause_length_le_three_DP (W : List Nat) (hnd : W.Nodup)
    (cl : Nat × Nat × Nat) :
    (W.filter (fun v => inClauseB v cl)).length ≤ 3 := by
  have hsub : ∀ v ∈ W.filter (fun v => inClauseB v cl), v ∈ [cl.1, cl.2.1, cl.2.2] := by
    intro v hv
    have hmem := (List.mem_filter.mp hv).2
    have hin := (inClauseB_eq_true v cl).mp hmem
    rcases hin with rfl | rfl | rfl <;> simp
  have hle := length_nodup_le_of_sub _ [cl.1, cl.2.1, cl.2.2] (hnd.filter _) hsub
  simpa using hle

private theorem sum_deg_le_three_mul_DP (W : List Nat) (hnd : W.Nodup) (B : Formula1in3) :
    (W.map (fun v => clauseDeg B v)).sum ≤ 3 * B.length := by
  rw [double_count_incidences_DP]
  have hle2 : (B.map (fun cl => (W.filter (fun v => inClauseB v cl)).length)).sum ≤
      (B.map (fun _ => 3)).sum := by
    induction B with
    | nil => simp
    | cons cl Bs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := filter_inClause_length_le_three_DP W hnd cl
      omega
  rw [sum_map_const_nat] at hle2
  exact hle2

private theorem deg_pos_of_mem_formulaVars (B : Formula1in3) (v : Nat) (hv : v ∈ formulaVars B) :
    1 ≤ clauseDeg B v := by
  have ⟨cl, hclB, hvin⟩ := (mem_formulaVars v B).mp hv
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hclB, (inClauseB_eq_true v cl).mpr hvin⟩)

private theorem eq_const_of_sum_eq_mul_of_le (l : List Nat) (f : Nat → Nat) (c : Nat)
    (hle : ∀ x ∈ l, c ≤ f x) (hsum : (l.map f).sum = c * l.length) :
    ∀ x ∈ l, f x = c := by
  induction l with
  | nil => intro _ hx; simp at hx
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    rw [Nat.mul_succ] at hsum
    have ha := hle a List.mem_cons_self
    have hle_as : c * as.length ≤ (as.map f).sum := by
      have h1 := sum_map_le_nat as (fun _ => c) f (fun x hx => hle x (List.mem_cons_of_mem _ hx))
      rw [sum_map_const_nat] at h1
      exact h1
    have ha_eq : f a = c := by omega
    have hsum_as : (as.map f).sum = c * as.length := by omega
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hxas
    · exact ha_eq
    · exact ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) hsum_as x hxas

private theorem filter_comm_length_clause (S : Formula1in3) (p q : (Nat × Nat × Nat) → Bool) :
    ((S.filter p).filter q).length = ((S.filter q).filter p).length := by
  simp only [List.filter_filter]
  congr 2
  funext cl
  exact Bool.and_comm (q cl) (p cl)

private theorem flatMap_nodup_unique_clause :
    ∀ (B : Formula1in3),
      (B.flatMap (fun cl => [cl.1, cl.2.1, cl.2.2])).Nodup →
      ∀ {c1 c2 : Nat × Nat × Nat} {v : Nat},
        c1 ∈ B → c2 ∈ B → inClause v c1 → inClause v c2 → c1 = c2 := by
  intro B
  induction B with
  | nil => intro _ _ _ _ h; simp at h
  | cons cl Bs ih =>
    intro hnd c1 c2 v h1 h2 hv1 hv2
    have hflat : cl.1 :: cl.2.1 :: cl.2.2 :: Bs.flatMap (fun c => [c.1, c.2.1, c.2.2]) =
        (cl :: Bs).flatMap (fun c => [c.1, c.2.1, c.2.2]) := rfl
    rw [← hflat] at hnd
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hnd3 := List.nodup_cons.mp hnd2.2
    have hnotin : ∀ {c : Nat × Nat × Nat} {w : Nat}, c ∈ Bs → inClause w c → ¬ inClause w cl := by
      intro c w hc hwc hwcl
      have hwflat : w ∈ Bs.flatMap (fun x => [x.1, x.2.1, x.2.2]) := by
        rw [mem_flatMap_iff]
        refine ⟨c, hc, ?_⟩
        rcases hwc with rfl | rfl | rfl <;> simp
      rcases hwcl with rfl | rfl | rfl
      · exact hnd1.1 (by simp [hwflat])
      · exact hnd2.1 (by simp [hwflat])
      · exact hnd3.1 hwflat
    rw [List.mem_cons] at h1 h2
    rcases h1 with rfl | h1B <;> rcases h2 with rfl | h2B
    · rfl
    · exact False.elim (hnotin h2B hv2 hv1)
    · exact False.elim (hnotin h1B hv1 hv2)
    · exact ih hnd3.2 h1B h2B hv1 hv2

private theorem clause_three_vars_cover (cl : Nat × Nat × Nat) {a p q u : Nat}
    (ha : inClause a cl) (hp : inClause p cl) (hq : inClause q cl)
    (hap : a ≠ p) (haq : a ≠ q) (hpq : p ≠ q)
    (hu : inClause u cl) : u = a ∨ u = p ∨ u = q := by
  rcases ha with rfl | rfl | rfl <;>
  rcases hp with h_p | h_p | h_p <;>
  rcases hq with h_q | h_q | h_q <;>
  rcases hu with h_u | h_u | h_u <;>
  omega

private theorem rainbow_three_coloring_case3 (S : Formula1in3)
    (hSnd : S.Nodup) (hDist : AllDistinctVars S) (hNo2 : NoBerge2Cycle S)
    (B1 B0 : Formula1in3)
    (hB1def : B1 = S.filter (fun cl => ((formulaVars S).filter (fun v => clauseDeg S v == 1) |>.filter
      (fun v => inClauseB v cl)).length == 1))
    (hB0def : B0 = S.filter (fun cl => !(((formulaVars S).filter (fun v => clauseDeg S v == 1) |>.filter
      (fun v => inClauseB v cl)).length == 1)))
    (W20 : List Nat) (hW20nd : W20.Nodup)
    (hW20_mem : ∀ w, w ∈ W20 ↔ w ∈ formulaVars S ∧ clauseDeg S w ≠ 1 ∧ ∃ cl ∈ B0, inClause w cl)
    (hW2free_empty : ∀ w ∈ formulaVars S, clauseDeg S w ≠ 1 → w ∈ W20)
    (hW20_deg2 : ∀ w ∈ W20, clauseDeg S w = 2)
    (hB0_flat_nd : (B0.flatMap (fun cl => [cl.1, cl.2.1, cl.2.2])).Nodup)
    (hB0_vars_in_W20 : ∀ w ∈ formulaVars B0, w ∈ W20) :
    ∃ chi : Nat → Fin 3, IsRainbowThreeColoring S chi := by
  have hB1sub : ∀ cl ∈ B1, cl ∈ S := fun cl h => by rw [hB1def] at h; exact (List.mem_filter.mp h).1
  have hB0sub : ∀ cl ∈ B0, cl ∈ S := fun cl h => by rw [hB0def] at h; exact (List.mem_filter.mp h).1
  have hB0nd : B0.Nodup := by rw [hB0def]; exact hSnd.filter _
  have hB1B0_disj : ∀ cl ∈ B0, cl ∉ B1 := by
    intro cl h0 h1
    rw [hB0def] at h0; rw [hB1def] at h1
    have h0f := (List.mem_filter.mp h0).2
    have h1f := (List.mem_filter.mp h1).2
    rw [h1f] at h0f
    cases h0f
  have hS_split_mem : ∀ cl ∈ S, cl ∈ B1 ∨ cl ∈ B0 := by
    intro cl hcl
    by_cases hp : ((formulaVars S).filter (fun v => clauseDeg S v == 1) |>.filter
        (fun v => inClauseB v cl)).length == 1
    · left; rw [hB1def]; exact List.mem_filter.mpr ⟨hcl, hp⟩
    · right; rw [hB0def]; refine List.mem_filter.mpr ⟨hcl, ?_⟩
      cases hb : ((formulaVars S).filter (fun v => clauseDeg S v == 1) |>.filter
          (fun v => inClauseB v cl)).length == 1 with
      | false => rfl
      | true => exact False.elim (hp hb)
  have hDegSplit : ∀ w : Nat, clauseDeg S w = clauseDeg B1 w + clauseDeg B0 w := by
    intro w
    unfold clauseDeg
    rw [hB1def, hB0def]
    let p : (Nat × Nat × Nat) → Bool := fun cl =>
      ((formulaVars S).filter (fun v => clauseDeg S v == 1) |>.filter
        (fun v => inClauseB v cl)).length == 1
    rw [filter_comm_length_clause S p (inClauseB w),
      filter_comm_length_clause S (fun cl => !p cl) (inClauseB w)]
    exact length_filter_split_DP (S.filter (inClauseB w)) p
  have hDegB0_W20 : ∀ w ∈ W20, clauseDeg B0 w = 1 := by
    intro w hw
    have hw_ex := (hW20_mem w).mp hw |>.2.2
    rcases hw_ex with ⟨c0, hc0, hwc0⟩
    unfold clauseDeg
    have hm : c0 ∈ B0.filter (fun cl => inClauseB w cl) :=
      List.mem_filter.mpr ⟨hc0, (inClauseB_eq_true w c0).mpr hwc0⟩
    have huniq : ∀ cl ∈ B0.filter (fun c => inClauseB w c), cl = c0 := by
      intro cl hcl
      have hflt := List.mem_filter.mp hcl
      exact flatMap_nodup_unique_clause B0 hB0_flat_nd hflt.1 hc0
        ((inClauseB_eq_true w cl).mp hflt.2) hwc0
    have hB0f_nd : (B0.filter (fun c => inClauseB w c)).Nodup := hB0nd.filter _
    match hL : B0.filter (fun c => inClauseB w c) with
    | [] => rw [hL] at hm; simp at hm
    | [_] => simp
    | x :: y :: _ =>
      exfalso
      rw [hL] at hB0f_nd
      have hx := huniq x (by rw [hL]; simp)
      have hy := huniq y (by rw [hL]; simp)
      exact (List.nodup_cons.mp hB0f_nd).1 (by rw [hx, hy]; simp)
  have hDegB1_W20 : ∀ w ∈ W20, clauseDeg B1 w = 1 := by
    intro w hw
    have h2 := hW20_deg2 w hw
    have h1 := hDegB0_W20 w hw
    have hsp := hDegSplit w
    omega
  have hW1_B1 : ∀ cl ∈ B1, ∃ l, clauseDeg S l = 1 ∧ inClause l cl ∧
      ∀ v, inClause v cl → v ≠ l → v ∈ W20 := by
    intro cl hcl
    have hclS := hB1sub cl hcl
    have hlen1 : ((formulaVars S).filter (fun v => clauseDeg S v == 1) |>.filter
        (fun v => inClauseB v cl)).length = 1 := by
      rw [hB1def] at hcl
      exact beq_iff_eq.mp (List.mem_filter.mp hcl).2
    have hSingle : ∃ l, List.filter (fun v => inClauseB v cl)
        ((formulaVars S).filter (fun v => clauseDeg S v == 1)) = [l] :=
      list_eq_singleton_of_length_one _ hlen1
    rcases hSingle with ⟨l, hl_eq⟩
    have hl_flt : l ∈ List.filter (fun v => inClauseB v cl)
        ((formulaVars S).filter (fun v => clauseDeg S v == 1)) := by rw [hl_eq]; simp
    have hl_W1 := (List.mem_filter.mp hl_flt).1
    have hl_deg : clauseDeg S l = 1 := beq_iff_eq.mp (List.mem_filter.mp hl_W1).2
    have hl_cl : inClause l cl := (inClauseB_eq_true l cl).mp (List.mem_filter.mp hl_flt).2
    refine ⟨l, hl_deg, hl_cl, ?_⟩
    intro v hv hvl
    have hvW : v ∈ formulaVars S := (mem_formulaVars v S).mpr ⟨cl, hclS, hv⟩
    have hv_deg_ne1 : clauseDeg S v ≠ 1 := by
      intro hdeg1
      have hvW1 : v ∈ (formulaVars S).filter (fun u => clauseDeg S u == 1) :=
        List.mem_filter.mpr ⟨hvW, beq_iff_eq.mpr hdeg1⟩
      have hv_flt : v ∈ List.filter (fun u => inClauseB u cl)
          ((formulaVars S).filter (fun u => clauseDeg S u == 1)) :=
        List.mem_filter.mpr ⟨hvW1, (inClauseB_eq_true v cl).mpr hv⟩
      rw [hl_eq, List.mem_singleton] at hv_flt
      exact hvl hv_flt
    exact hW2free_empty v hvW hv_deg_ne1
  let adjG : Nat → Nat → Bool := fun u v =>
    (u != v) && S.any (fun cl => inClauseB u cl && inClauseB v cl)
  have hSimpleG : IsSimpleGraph W20 adjG := by
    refine ⟨hW20nd, ?_, ?_⟩
    · intro v; simp [adjG]
    · intro u v
      by_cases huv : u = v
      · subst huv; rfl
      · have h1 : (u != v) = true := bne_iff_ne.mpr huv
        have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm huv)
        have hcomm : S.any (fun cl => inClauseB u cl && inClauseB v cl) =
            S.any (fun cl => inClauseB v cl && inClauseB u cl) := by
          congr 1; funext cl
          cases inClauseB u cl <;> cases inClauseB v cl <;> rfl
        dsimp [adjG]
        rw [h1, h2, hcomm]
  have hW20_clauses : ∀ a ∈ W20, ∃ c0 ∈ B0, ∃ c1 ∈ B1,
      inClause a c0 ∧ inClause a c1 ∧ c0 ≠ c1 ∧
      (∀ cl ∈ S, inClause a cl → cl = c0 ∨ cl = c1) := by
    intro a ha
    have hc0_ex := (hW20_mem a).mp ha |>.2.2
    rcases hc0_ex with ⟨c0, hc0, hac0⟩
    have hdeg1 := hDegB1_W20 a ha
    have hc1_ex : ∃ c1 ∈ B1, inClause a c1 := by
      unfold clauseDeg at hdeg1
      match hm : B1.filter (fun cl => inClauseB a cl) with
      | [] => simp [hm] at hdeg1
      | x :: _ =>
        have hx : x ∈ B1.filter (fun cl => inClauseB a cl) := by rw [hm]; simp
        exact ⟨x, (List.mem_filter.mp hx).1, (inClauseB_eq_true a x).mp (List.mem_filter.mp hx).2⟩
    rcases hc1_ex with ⟨c1, hc1, hac1⟩
    have hne01 : c0 ≠ c1 := fun h => hB1B0_disj c0 hc0 (h ▸ hc1)
    refine ⟨c0, hc0, c1, hc1, hac0, hac1, hne01, ?_⟩
    intro cl hclS hacl
    rcases hS_split_mem cl hclS with hclB1 | hclB0
    · right
      exact deg_one_unique_clause_DP hdeg1 hclB1 hacl hc1 hac1
    · left
      exact flatMap_nodup_unique_clause B0 hB0_flat_nd hclB0 hc0 hacl hac0
  have hW20_nbr_triple : ∀ a ∈ W20, ∃ c0 ∈ B0, ∃ c1 ∈ B1, ∃ p q m l : Nat,
      inClause a c0 ∧ inClause p c0 ∧ inClause q c0 ∧ p ≠ q ∧ a ≠ p ∧ a ≠ q ∧
      inClause a c1 ∧ inClause m c1 ∧ inClause l c1 ∧
      clauseDeg S l = 1 ∧ l ∉ W20 ∧ m ∈ W20 ∧ m ∉ [a, p, q] ∧
      (∀ u ∈ W20, adjG a u = true → u ∈ [p, q, m]) := by
    intro a ha
    rcases hW20_clauses a ha with ⟨c0, hc0, c1, hc1, hac0, hac1, hne01, huniv⟩
    have hdist0 := hDist c0 (hB0sub c0 hc0)
    have hdist1 := hDist c1 (hB1sub c1 hc1)
    let p := otherVarDP c0 a
    have ⟨hpc0, hpa⟩ := otherVarDP_spec c0 hdist0 hac0
    let q := thirdVarDP c0 a p
    have ⟨hqc0, hqa, hqp⟩ := thirdVarDP_spec c0 hdist0 hac0 hpc0 hpa.symm
    rcases hW1_B1 c1 hc1 with ⟨l, hldeg, hlc1, hl_other⟩
    have hal : a ≠ l := fun h => by
      have ha_ne1 := (hW20_mem a).mp ha |>.2.1
      exact ha_ne1 (h ▸ hldeg)
    let m := thirdVarDP c1 a l
    have ⟨hmc1, hma, hml⟩ := thirdVarDP_spec c1 hdist1 hac1 hlc1 hal
    have hmW20 : m ∈ W20 := hl_other m hmc1 hml
    have hlNotW20 : l ∉ W20 := fun hlW => ((hW20_mem l).mp hlW).2.1 hldeg
    have hmNotC0 : ¬ inClause m c0 := by
      intro hmc0
      exact hne01 (hNo2 c0 (hB0sub c0 hc0) c1 (hB1sub c1 hc1) a m hma.symm hac0 hmc0 hac1 hmc1)
    have hmNot3 : m ∉ [a, p, q] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact hma h
      · exact hmNotC0 (h ▸ hpc0)
      · exact hmNotC0 (h ▸ hqc0)
    refine ⟨c0, hc0, c1, hc1, p, q, m, l, hac0, hpc0, hqc0, hqp.symm, hpa.symm, hqa.symm,
      hac1, hmc1, hlc1, hldeg, hlNotW20, hmW20, hmNot3, ?_⟩
    intro u hu hadj
    simp only [adjG, Bool.and_eq_true, any_eq_true_iff] at hadj
    have hau : a ≠ u := by
      intro h; subst h
      have h1 := hadj.1
      simp at h1
    rcases hadj.2 with ⟨cl, hclS, hpair⟩
    have hacl := (inClauseB_eq_true a cl).mp hpair.1
    have hucl := (inClauseB_eq_true u cl).mp hpair.2
    rcases huniv cl hclS hacl with rfl | rfl
    · have hcov := clause_three_vars_cover cl hac0 hpc0 hqc0 hpa.symm hqa.symm hqp.symm hucl
      rcases hcov with h | h | h
      · exact False.elim (hau h.symm)
      · rw [h]; simp [p]
      · rw [h]; simp [q, p]
    · have hul : u ≠ l := fun h => hlNotW20 (h ▸ hu)
      have hcov := clause_three_vars_cover cl hac1 hlc1 hmc1 hal hma.symm hml.symm hucl
      rcases hcov with h | h | h
      · exact False.elim (hau h.symm)
      · exact False.elim (hul h)
      · rw [h]; simp [m]
  have hSubG : IsSubcubic W20 adjG := by
    intro a ha
    rcases hW20_nbr_triple a ha with
      ⟨_, _, _, _, p, q, m, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsub⟩
    have hle := length_nodup_le_of_sub (W20.filter (fun u => adjG a u)) [p, q, m]
      (hW20nd.filter _) (fun u hu => hsub u (List.mem_filter.mp hu).1 (List.mem_filter.mp hu).2)
    unfold degGraph
    simp only [List.length_cons, List.length_nil] at hle
    exact hle
  have hNoK4G : NoK4Subgraph W20 adjG := by
    rintro ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd,
      eab, eac, ead, ebc, ebd, _⟩
    rcases hW20_nbr_triple a ha with
      ⟨c0, hc0, c1, hc1, p, q, m, l, hac0, hpc0, hqc0, hqp, hpa, hqa,
        hac1, hmc1, hlc1, _, hlNotW20, _, hmNot3, hnbrs⟩
    have hb3 : b ∈ [p, q, m] := hnbrs b hb eab
    have hc3 : c ∈ [p, q, m] := hnbrs c hc eac
    have hd3 : d ∈ [p, q, m] := hnbrs d hd ead
    have hm_in_bcd : m ∈ [b, c, d] := by
      apply Classical.byContradiction
      intro hmNot
      have hsub2 : ∀ x ∈ [b, c, d], x ∈ [p, q] := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hb3 hc3 hd3 ⊢
        rcases hx with rfl | rfl | rfl
        · rcases hb3 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (hmNot (by simp [h]))
        · rcases hc3 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (hmNot (by simp [h]))
        · rcases hd3 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (hmNot (by simp [h]))
      have hnd3 : ([b, c, d] : List Nat).Nodup := by simp [hbc, hbd, hcd]
      have hle := length_nodup_le_of_sub [b, c, d] [p, q] hnd3 hsub2
      simp only [List.length_cons, List.length_nil] at hle
      omega
    have hk4_helper : ∀ (x : Nat), x ∈ W20 → x ≠ a → x ≠ m →
        x ∈ [p, q, m] → adjG m x = true → False := by
      intro x hxW hxa hxm hx3 hexm
      have hx_c0 : inClause x c0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx3
        rcases hx3 with rfl | rfl | rfl
        · exact hpc0
        · exact hqc0
        · exact False.elim (hxm rfl)
      simp only [adjG, Bool.and_eq_true, any_eq_true_iff] at hexm
      rcases hexm.2 with ⟨cl, hclS, hpair⟩
      have hmcl := (inClauseB_eq_true m cl).mp hpair.1
      have hxcl := (inClauseB_eq_true x cl).mp hpair.2
      rcases hS_split_mem cl hclS with hclB1 | hclB0
      · have hmW : m ∈ W20 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_in_bcd
          rcases hm_in_bcd with rfl | rfl | rfl <;> assumption
        have hcleq : cl = c1 := deg_one_unique_clause_DP (hDegB1_W20 m hmW) hclB1 hmcl hc1 hmc1
        subst hcleq
        have hal : a ≠ l := fun h => hlNotW20 (h ▸ ha)
        have hma : m ≠ a := fun h => hmNot3 (by simp [h])
        have hml : m ≠ l := fun h => hlNotW20 (h ▸ hmW)
        have hcov := clause_three_vars_cover cl hac1 hlc1 hmc1 hal hma.symm hml.symm hxcl
        rcases hcov with rfl | rfl | rfl
        · exact hxa rfl
        · exact hlNotW20 hxW
        · exact hxm rfl
      · have hcleq : cl = c0 := flatMap_nodup_unique_clause B0 hB0_flat_nd hclB0 hc0 hxcl hx_c0
        subst hcleq
        have hcov := clause_three_vars_cover cl hac0 hpc0 hqc0 hpa hqa hqp hmcl
        rcases hcov with rfl | rfl | rfl <;> exact hmNot3 (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_in_bcd
    rcases hm_in_bcd with rfl | rfl | rfl
    · exact hk4_helper c hc hac.symm hbc.symm hc3 ebc
    · exact hk4_helper b hb hab.symm hbc hb3 (by rw [hSimpleG.2.2]; exact ebc)
    · exact hk4_helper b hb hab.symm hbd hb3 (by rw [hSimpleG.2.2]; exact ebd)
  rcases subcubic_no_k4_subgraph_three_colorable W20 adjG hSimpleG hSubG hNoK4G with ⟨chiG, hPropG⟩
  let chi : Nat → Fin 3 := fun v =>
    if clauseDeg S v == 1 then
      match S.find? (fun cl => inClauseB v cl) with
      | some cl =>
        let x1 := otherVarDP cl v
        let x2 := thirdVarDP cl v x1
        thirdColorFin3 (chiG x1) (chiG x2)
      | none => 0
    else chiG v
  refine ⟨chi, ?_⟩
  intro cl hclS
  rcases hS_split_mem cl hclS with hclB1 | hclB0
  · rcases hW1_B1 cl hclB1 with ⟨l, hldeg, hlc, hl_other⟩
    have hdist := hDist cl hclS
    let x1 := otherVarDP cl l
    have ⟨hx1_cl, hx1_l⟩ := otherVarDP_spec cl hdist hlc
    let x2 := thirdVarDP cl l x1
    have ⟨hx2_cl, hx2_l, hx2_1⟩ := thirdVarDP_spec cl hdist hlc hx1_cl hx1_l.symm
    have hx1_W20 : x1 ∈ W20 := hl_other x1 hx1_cl hx1_l
    have hx2_W20 : x2 ∈ W20 := hl_other x2 hx2_cl hx2_l
    have hx1_deg : clauseDeg S x1 ≠ 1 := ((hW20_mem x1).mp hx1_W20).2.1
    have hx2_deg : clauseDeg S x2 ≠ 1 := ((hW20_mem x2).mp hx2_W20).2.1
    have hadj12 : adjG x1 x2 = true := by
      simp only [adjG, Bool.and_eq_true, any_eq_true_iff]
      refine ⟨bne_iff_ne.mpr hx2_1.symm, cl, hclS,
        (inClauseB_eq_true x1 cl).mpr hx1_cl, (inClauseB_eq_true x2 cl).mpr hx2_cl⟩
    have hcol12 : chiG x1 ≠ chiG x2 := hPropG x1 hx1_W20 x2 hx2_W20 hadj12
    have hfind_l : S.find? (fun c => inClauseB l c) = some cl := by
      cases hf : S.find? (fun c => inClauseB l c) with
      | none =>
        exfalso
        exact List.find?_eq_none.mp hf cl hclS ((inClauseB_eq_true l cl).mpr hlc)
      | some cl' =>
        have hcl'S : cl' ∈ S := List.mem_of_find?_eq_some hf
        have hlc' : inClause l cl' := (inClauseB_eq_true l cl').mp (List.find?_some hf)
        rw [deg_one_unique_clause_DP hldeg hcl'S hlc' hclS hlc]
    have hchi_l : chi l = thirdColorFin3 (chiG x1) (chiG x2) := by
      dsimp [chi]
      rw [hldeg, hfind_l]
      rfl
    have hchi_x1 : chi x1 = chiG x1 := by
      dsimp [chi]
      simp [beq_false_of_ne hx1_deg]
    have hchi_x2 : chi x2 = chiG x2 := by
      dsimp [chi]
      simp [beq_false_of_ne hx2_deg]
    have htc := thirdColorFin3_spec (chiG x1) (chiG x2) hcol12
    intro c
    rcases fin3_cover_of_distinct hcol12 htc.1.symm htc.2.symm c with rfl | rfl | rfl
    · exact ⟨x1, hx1_cl, hchi_x1⟩
    · exact ⟨x2, hx2_cl, hchi_x2⟩
    · exact ⟨l, hlc, hchi_l⟩
  · have hdist := hDist cl hclS
    rcases hdist with ⟨h12, h13, h23⟩
    have hv1W : cl.1 ∈ W20 := hB0_vars_in_W20 cl.1 ((mem_formulaVars cl.1 B0).mpr ⟨cl, hclB0, Or.inl rfl⟩)
    have hv2W : cl.2.1 ∈ W20 := hB0_vars_in_W20 cl.2.1 ((mem_formulaVars cl.2.1 B0).mpr ⟨cl, hclB0, Or.inr (Or.inl rfl)⟩)
    have hv3W : cl.2.2 ∈ W20 := hB0_vars_in_W20 cl.2.2 ((mem_formulaVars cl.2.2 B0).mpr ⟨cl, hclB0, Or.inr (Or.inr rfl)⟩)
    have hd1 : clauseDeg S cl.1 ≠ 1 := ((hW20_mem cl.1).mp hv1W).2.1
    have hd2 : clauseDeg S cl.2.1 ≠ 1 := ((hW20_mem cl.2.1).mp hv2W).2.1
    have hd3 : clauseDeg S cl.2.2 ≠ 1 := ((hW20_mem cl.2.2).mp hv3W).2.1
    have hc1 : chi cl.1 = chiG cl.1 := by dsimp [chi]; simp [beq_false_of_ne hd1]
    have hc2 : chi cl.2.1 = chiG cl.2.1 := by dsimp [chi]; simp [beq_false_of_ne hd2]
    have hc3 : chi cl.2.2 = chiG cl.2.2 := by dsimp [chi]; simp [beq_false_of_ne hd3]
    have ha12 : adjG cl.1 cl.2.1 = true := by
      simp only [adjG, Bool.and_eq_true, any_eq_true_iff]
      exact ⟨bne_iff_ne.mpr h12, cl, hclS,
        (inClauseB_eq_true cl.1 cl).mpr (Or.inl rfl),
        (inClauseB_eq_true cl.2.1 cl).mpr (Or.inr (Or.inl rfl))⟩
    have ha13 : adjG cl.1 cl.2.2 = true := by
      simp only [adjG, Bool.and_eq_true, any_eq_true_iff]
      exact ⟨bne_iff_ne.mpr h13, cl, hclS,
        (inClauseB_eq_true cl.1 cl).mpr (Or.inl rfl),
        (inClauseB_eq_true cl.2.2 cl).mpr (Or.inr (Or.inr rfl))⟩
    have ha23 : adjG cl.2.1 cl.2.2 = true := by
      simp only [adjG, Bool.and_eq_true, any_eq_true_iff]
      exact ⟨bne_iff_ne.mpr h23, cl, hclS,
        (inClauseB_eq_true cl.2.1 cl).mpr (Or.inr (Or.inl rfl)),
        (inClauseB_eq_true cl.2.2 cl).mpr (Or.inr (Or.inr rfl))⟩
    have h01 := hPropG cl.1 hv1W cl.2.1 hv2W ha12
    have h02 := hPropG cl.1 hv1W cl.2.2 hv3W ha13
    have h12c := hPropG cl.2.1 hv2W cl.2.2 hv3W ha23
    intro c
    rcases fin3_cover_of_distinct h01 h02 h12c c with rfl | rfl | rfl
    · exact ⟨cl.1, Or.inl rfl, hc1⟩
    · exact ⟨cl.2.1, Or.inr (Or.inl rfl), hc2⟩
    · exact ⟨cl.2.2, Or.inr (Or.inr rfl), hc3⟩

private theorem flatMap_triple_length (B : Formula1in3) :
    (B.flatMap (fun cl => [cl.1, cl.2.1, cl.2.2])).length = 3 * B.length := by
  induction B with
  | nil => simp
  | cons cl Bs ih =>
    change ([cl.1, cl.2.1, cl.2.2] ++ Bs.flatMap (fun c => [c.1, c.2.1, c.2.2])).length =
      3 * (Bs.length + 1)
    rw [List.length_append, ih]
    simp; omega

private theorem rainbow_three_coloring_18_aux :
    ∀ n : Nat, ∀ S : Formula1in3, S.length ≤ n →
      S.Nodup →
      AllDistinctVars S →
      NoBerge2Cycle S →
      (∀ S' : Formula1in3, S'.Nodup → (∀ cl ∈ S', cl ∈ S) → S' ≠ [] →
        9 * S'.length ≤ 5 * (formulaVars S').length) →
      ∃ chi : Nat → Fin 3, IsRainbowThreeColoring S chi := by
  intro n
  induction n with
  | zero =>
    intro S hlen _ _ _ _
    cases S with
    | nil => exact ⟨fun _ => 0, fun _ h => by simp at h⟩
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro S hlen hNodup hDist hNo2 hExp
    cases S with
    | nil => exact ⟨fun _ => 0, fun _ h => by simp at h⟩
    | cons c0 cs =>
      let S := c0 :: cs
      change S.length ≤ m + 1 at hlen
      have hSne : S ≠ [] := by simp [S]
      let W := formulaVars S
      have hWnd : W.Nodup := nodup_formulaVars S
      let W1 := W.filter (fun v => clauseDeg S v == 1)
      let W2 := W.filter (fun v => !(clauseDeg S v == 1))
      have hW1nd : W1.Nodup := hWnd.filter _
      have hW2nd : W2.Nodup := hWnd.filter _
      by_cases hCase1 : ∃ cl ∈ S, 2 ≤ (W1.filter (fun v => inClauseB v cl)).length
      · rcases hCase1 with ⟨cl, hclS, h2⟩
        have hnd_sub : (W1.filter (fun v => inClauseB v cl)).Nodup := hW1nd.filter _
        match hflt : W1.filter (fun v => inClauseB v cl) with
        | [] => rw [hflt] at h2; simp at h2
        | [_] => rw [hflt] at h2; simp at h2
        | a :: b :: _ =>
          rw [hflt] at hnd_sub
          have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd_sub).1 (by simp [h])
          have ha_flt : a ∈ W1.filter (fun v => inClauseB v cl) := by rw [hflt]; simp
          have hb_flt : b ∈ W1.filter (fun v => inClauseB v cl) := by rw [hflt]; simp
          have haW1 : a ∈ W1 := (List.mem_filter.mp ha_flt).1
          have hbW1 : b ∈ W1 := (List.mem_filter.mp hb_flt).1
          have ha_cl : inClause a cl := (inClauseB_eq_true a cl).mp (List.mem_filter.mp ha_flt).2
          have hb_cl : inClause b cl := (inClauseB_eq_true b cl).mp (List.mem_filter.mp hb_flt).2
          have ha_deg : clauseDeg S a = 1 := beq_iff_eq.mp (List.mem_filter.mp haW1).2
          have hb_deg : clauseDeg S b = 1 := beq_iff_eq.mp (List.mem_filter.mp hbW1).2
          let S' := S.erase cl
          have hS'len : S'.length ≤ m := by
            have he := List.length_erase_of_mem hclS
            have hpos : 0 < S.length := List.length_pos_of_mem hclS
            simp only [S']
            omega
          have hS'nd : S'.Nodup := hNodup.erase cl
          have hS'sub : ∀ c ∈ S', c ∈ S := fun c hc => List.mem_of_mem_erase hc
          have hS'dist : AllDistinctVars S' := fun c hc => hDist c (hS'sub c hc)
          have hS'no2 : NoBerge2Cycle S' := fun c1 hc1 c2 hc2 u v huv hu1 hv1 hu2 hv2 =>
            hNo2 c1 (hS'sub c1 hc1) c2 (hS'sub c2 hc2) u v huv hu1 hv1 hu2 hv2
          have hS'exp : ∀ S'' : Formula1in3, S''.Nodup → (∀ c ∈ S'', c ∈ S') → S'' ≠ [] →
              9 * S''.length ≤ 5 * (formulaVars S'').length := fun S'' hnd'' hsub'' hne'' =>
            hExp S'' hnd'' (fun c hc => hS'sub c (hsub'' c hc)) hne''
          rcases ih S' hS'len hS'nd hS'dist hS'no2 hS'exp with ⟨chi', hCol'⟩
          let z := thirdVarDP cl a b
          have ⟨hz_cl, hza, hzb⟩ := thirdVarDP_spec cl (hDist cl hclS) ha_cl hb_cl hab
          let chi : Nat → Fin 3 := fun v =>
            if v == a then chi' z + 1
            else if v == b then chi' z + 2
            else chi' v
          refine ⟨chi, ?_⟩
          intro c hcS
          by_cases hceq : c = cl
          · subst hceq
            have hca : chi a = chi' z + 1 := by dsimp [chi]; simp
            have hcb : chi b = chi' z + 2 := by
              dsimp [chi]; simp only [beq_false_of_ne hab.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            have hcz : chi z = chi' z := by
              dsimp only [chi, z]
              simp only [beq_false_of_ne hza, beq_false_of_ne hzb, Bool.false_eq_true, ↓reduceIte]
            have h01 : chi' z ≠ chi' z + 1 := by
              rcases fin3_cases (chi' z) with h0 | h0 | h0 <;> rw [h0] <;> decide
            have h02 : chi' z ≠ chi' z + 2 := by
              rcases fin3_cases (chi' z) with h0 | h0 | h0 <;> rw [h0] <;> decide
            have h12 : chi' z + 1 ≠ chi' z + 2 := by
              rcases fin3_cases (chi' z) with h0 | h0 | h0 <;> rw [h0] <;> decide
            intro col
            rcases fin3_cover_of_distinct h01 h02 h12 col with rfl | rfl | rfl
            · exact ⟨z, hz_cl, hcz⟩
            · exact ⟨a, ha_cl, hca⟩
            · exact ⟨b, hb_cl, hcb⟩
          · have hcS' : c ∈ S' := (List.mem_erase_of_ne hceq).mpr hcS
            have hna : ¬ inClause a c := fun hin =>
              hceq (deg_one_unique_clause_DP ha_deg hcS hin hclS ha_cl)
            have hnb : ¬ inClause b c := fun hin =>
              hceq (deg_one_unique_clause_DP hb_deg hcS hin hclS hb_cl)
            intro col
            rcases hCol' c hcS' col with ⟨v, hvc, hvcol⟩
            have hva : v ≠ a := fun h => hna (h ▸ hvc)
            have hvb : v ≠ b := fun h => hnb (h ▸ hvc)
            refine ⟨v, hvc, ?_⟩
            dsimp [chi]
            simp [beq_false_of_ne hva, beq_false_of_ne hvb, hvcol]
      · have hLe1 : ∀ cl ∈ S, (W1.filter (fun v => inClauseB v cl)).length ≤ 1 := fun cl hclS =>
          Nat.le_of_not_lt (fun hgt => hCase1 ⟨cl, hclS, hgt⟩)
        let B1 := S.filter (fun cl => (W1.filter (fun v => inClauseB v cl)).length == 1)
        let B0 := S.filter (fun cl => !((W1.filter (fun v => inClauseB v cl)).length == 1))
        let W20 := W2.filter (fun w => B0.any (fun cl => inClauseB w cl))
        let W2free := W2.filter (fun w => !(B0.any (fun cl => inClauseB w cl)))
        by_cases hCase2 : ∃ w ∈ W2free, clauseDeg S w = 2
        · rcases hCase2 with ⟨w, hwFree, hwDeg2⟩
          have hwW2 : w ∈ W2 := (List.mem_filter.mp hwFree).1
          have hw_not_B0 : ∀ cl ∈ B0, ¬ inClause w cl := by
            intro cl hclB0 hwcl
            have hf := (List.mem_filter.mp hwFree).2
            have hany : B0.any (fun c => inClauseB w c) = true :=
              (any_eq_true_iff B0 (fun c => inClauseB w c)).mpr
                ⟨cl, hclB0, (inClauseB_eq_true w cl).mpr hwcl⟩
            rw [hany] at hf
            cases hf
          let Sw := S.filter (fun cl => inClauseB w cl)
          let S' := S.filter (fun cl => !inClauseB w cl)
          have hSlen_split : S.length = Sw.length + S'.length :=
            length_filter_split_DP S (fun cl => inClauseB w cl)
          have hSw2 : Sw.length = 2 := hwDeg2
          have hS'len : S'.length ≤ m := by omega
          have hS'nd : S'.Nodup := hNodup.filter _
          have hS'sub : ∀ c ∈ S', c ∈ S := fun c hc => (List.mem_filter.mp hc).1
          have hS'dist : AllDistinctVars S' := fun c hc => hDist c (hS'sub c hc)
          have hS'no2 : NoBerge2Cycle S' := fun c1 hc1 c2 hc2 u v huv hu1 hv1 hu2 hv2 =>
            hNo2 c1 (hS'sub c1 hc1) c2 (hS'sub c2 hc2) u v huv hu1 hv1 hu2 hv2
          have hS'exp : ∀ S'' : Formula1in3, S''.Nodup → (∀ c ∈ S'', c ∈ S') → S'' ≠ [] →
              9 * S''.length ≤ 5 * (formulaVars S'').length := fun S'' hnd'' hsub'' hne'' =>
            hExp S'' hnd'' (fun c hc => hS'sub c (hsub'' c hc)) hne''
          rcases ih S' hS'len hS'nd hS'dist hS'no2 hS'exp with ⟨chi', hCol'⟩
          have hSw_pair : ∃ c1 c2, c1 ≠ c2 ∧ Sw = [c1, c2] := by
            rcases list_eq_pair_of_length_two Sw hSw2 with ⟨x, y, hSwm⟩
            have hnd : Sw.Nodup := hNodup.filter _
            rw [hSwm] at hnd
            have hne : x ≠ y := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
            exact ⟨x, y, hne, hSwm⟩
          rcases hSw_pair with ⟨c1, c2, hc12, hSw_eq⟩
          have hc1Sw : c1 ∈ Sw := by rw [hSw_eq]; simp
          have hc2Sw : c2 ∈ Sw := by rw [hSw_eq]; simp
          have hc1S : c1 ∈ S := (List.mem_filter.mp hc1Sw).1
          have hc2S : c2 ∈ S := (List.mem_filter.mp hc2Sw).1
          have hwc1 : inClause w c1 := (inClauseB_eq_true w c1).mp (List.mem_filter.mp hc1Sw).2
          have hwc2 : inClause w c2 := (inClauseB_eq_true w c2).mp (List.mem_filter.mp hc2Sw).2
          have hSw_in_B1 : ∀ cl ∈ Sw, (W1.filter (fun v => inClauseB v cl)).length = 1 := by
            intro cl hclSw
            have hclS := (List.mem_filter.mp hclSw).1
            have hwcl := (inClauseB_eq_true w cl).mp (List.mem_filter.mp hclSw).2
            exact Classical.byContradiction fun hne1 =>
              hw_not_B0 cl (List.mem_filter.mpr ⟨hclS, by rw [beq_false_of_ne hne1]; rfl⟩) hwcl
          have hleaf_ex : ∀ cl ∈ Sw, ∃ l, l ∈ W1 ∧ clauseDeg S l = 1 ∧ inClause l cl ∧ l ≠ w := by
            intro cl hclSw
            have hlen1 := hSw_in_B1 cl hclSw
            match hflt : W1.filter (fun v => inClauseB v cl) with
            | [] => rw [hflt] at hlen1; simp at hlen1
            | _ :: _ :: _ => rw [hflt] at hlen1; simp at hlen1
            | [l] =>
              have hl_flt : l ∈ W1.filter (fun v => inClauseB v cl) := by rw [hflt]; simp
              have hlW1 := (List.mem_filter.mp hl_flt).1
              have hl_deg : clauseDeg S l = 1 := beq_iff_eq.mp (List.mem_filter.mp hlW1).2
              have hl_cl := (inClauseB_eq_true l cl).mp (List.mem_filter.mp hl_flt).2
              have hlw : l ≠ w := by
                intro h; subst h
                have hwne1 := (List.mem_filter.mp hwW2).2
                simp [hl_deg] at hwne1
              exact ⟨l, hlW1, hl_deg, hl_cl, hlw⟩
          rcases hleaf_ex c1 hc1Sw with ⟨l1, _, hl1_deg, hl1_cl, hl1w⟩
          rcases hleaf_ex c2 hc2Sw with ⟨l2, _, hl2_deg, hl2_cl, hl2w⟩
          have hl12 : l1 ≠ l2 := fun h =>
            hc12 (deg_one_unique_clause_DP hl1_deg hc1S hl1_cl hc2S (h ▸ hl2_cl))
          let u1 := thirdVarDP c1 w l1
          have ⟨hu1_cl, hu1w, hu1l1⟩ := thirdVarDP_spec c1 (hDist c1 hc1S) hwc1 hl1_cl hl1w.symm
          let u2 := thirdVarDP c2 w l2
          have ⟨hu2_cl, hu2w, hu2l2⟩ := thirdVarDP_spec c2 (hDist c2 hc2S) hwc2 hl2_cl hl2w.symm
          have hu1l2 : u1 ≠ l2 := fun h =>
            hc12 (deg_one_unique_clause_DP hl2_deg hc1S (h ▸ hu1_cl) hc2S hl2_cl)
          have hu2l1 : u2 ≠ l1 := fun h =>
            hc12.symm (deg_one_unique_clause_DP hl1_deg hc2S (h ▸ hu2_cl) hc1S hl1_cl)
          rcases exists_fin3_ne_two (chi' u1) (chi' u2) with ⟨cw, hcw1, hcw2⟩
          let chi : Nat → Fin 3 := fun v =>
            if v == w then cw
            else if v == l1 then thirdColorFin3 cw (chi' u1)
            else if v == l2 then thirdColorFin3 cw (chi' u2)
            else chi' v
          refine ⟨chi, ?_⟩
          intro cl hclS
          by_cases hcl1 : cl = c1
          · subst hcl1
            have hcw : chi w = cw := by dsimp [chi]; simp
            have hcl1v : chi l1 = thirdColorFin3 cw (chi' u1) := by
              dsimp [chi]; simp only [beq_false_of_ne hl1w, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            have hcu1v : chi u1 = chi' u1 := by
              dsimp only [chi]
              have h1 : (u1 == w) = false := beq_false_of_ne hu1w
              have h2 : (u1 == l1) = false := beq_false_of_ne hu1l1
              have h3 : (u1 == l2) = false := beq_false_of_ne hu1l2
              simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
            have htc := thirdColorFin3_spec cw (chi' u1) hcw1
            intro col
            rcases fin3_cover_of_distinct hcw1 htc.1.symm htc.2.symm col with rfl | rfl | rfl
            · exact ⟨w, hwc1, hcw⟩
            · exact ⟨u1, hu1_cl, hcu1v⟩
            · exact ⟨l1, hl1_cl, hcl1v⟩
          · by_cases hcl2 : cl = c2
            · subst hcl2
              have hcw : chi w = cw := by dsimp [chi]; simp
              have hcl2v : chi l2 = thirdColorFin3 cw (chi' u2) := by
                dsimp [chi]; simp only [beq_false_of_ne hl2w, beq_false_of_ne hl12.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
              have hcu2v : chi u2 = chi' u2 := by
                dsimp only [chi]
                have h1 : (u2 == w) = false := beq_false_of_ne hu2w
                have h2 : (u2 == l1) = false := beq_false_of_ne hu2l1
                have h3 : (u2 == l2) = false := beq_false_of_ne hu2l2
                simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
              have htc := thirdColorFin3_spec cw (chi' u2) hcw2
              intro col
              rcases fin3_cover_of_distinct hcw2 htc.1.symm htc.2.symm col with rfl | rfl | rfl
              · exact ⟨w, hwc2, hcw⟩
              · exact ⟨u2, hu2_cl, hcu2v⟩
              · exact ⟨l2, hl2_cl, hcl2v⟩
            · have hw_not_cl : ¬ inClause w cl := by
                intro hwin
                have hclSw : cl ∈ Sw := List.mem_filter.mpr ⟨hclS, (inClauseB_eq_true w cl).mpr hwin⟩
                rw [hSw_eq, List.mem_cons, List.mem_singleton] at hclSw
                rcases hclSw with h | h
                · exact hcl1 h
                · exact hcl2 h
              have hclS' : cl ∈ S' := List.mem_filter.mpr ⟨hclS, by simp [(inClauseB_eq_false w cl).mpr hw_not_cl]⟩
              have hl1_not_cl : ¬ inClause l1 cl := fun h =>
                hcl1 (deg_one_unique_clause_DP hl1_deg hclS h hc1S hl1_cl)
              have hl2_not_cl : ¬ inClause l2 cl := fun h =>
                hcl2 (deg_one_unique_clause_DP hl2_deg hclS h hc2S hl2_cl)
              intro col
              rcases hCol' cl hclS' col with ⟨v, hvc, hvcol⟩
              have hvw : v ≠ w := fun h => hw_not_cl (h ▸ hvc)
              have hvl1 : v ≠ l1 := fun h => hl1_not_cl (h ▸ hvc)
              have hvl2 : v ≠ l2 := fun h => hl2_not_cl (h ▸ hvc)
              refine ⟨v, hvc, ?_⟩
              dsimp [chi]
              simp [beq_false_of_ne hvw, beq_false_of_ne hvl1, beq_false_of_ne hvl2, hvcol]
        · -- Case 3: tight triangles + matching core
          have hExpS := hExp S hNodup (fun _ h => h) hSne
          change 9 * S.length ≤ 5 * W.length at hExpS
          have hW_split : W.length = W1.length + W2.length :=
            length_filter_split_DP W (fun v => clauseDeg S v == 1)
          have hW2_split : W2.length = W20.length + W2free.length :=
            length_filter_split_DP W2 (fun w => B0.any (fun cl => inClauseB w cl))
          have hS_split : S.length = B1.length + B0.length :=
            length_filter_split_DP S (fun cl => (W1.filter (fun v => inClauseB v cl)).length == 1)
          have hSum_le : (W.map (fun v => clauseDeg S v)).sum ≤ 3 * S.length :=
            sum_deg_le_three_mul_DP W hWnd S
          have hSum_split1 : (W.map (fun v => clauseDeg S v)).sum =
              (W1.map (fun v => clauseDeg S v)).sum + (W2.map (fun v => clauseDeg S v)).sum :=
            sum_map_filter_split_nat W (fun v => clauseDeg S v == 1) (fun v => clauseDeg S v)
          have hSum_split2 : (W2.map (fun v => clauseDeg S v)).sum =
              (W20.map (fun v => clauseDeg S v)).sum + (W2free.map (fun v => clauseDeg S v)).sum :=
            sum_map_filter_split_nat W2 (fun w => B0.any (fun cl => inClauseB w cl)) (fun v => clauseDeg S v)
          have hW1_sum : (W1.map (fun v => clauseDeg S v)).sum = W1.length := by
            have heq : W1.map (fun v => clauseDeg S v) = W1.map (fun _ => 1) := by
              apply List.map_congr_left
              intro v hv
              exact beq_iff_eq.mp (List.mem_filter.mp hv).2
            rw [heq, sum_map_const_nat]
            omega
          have hW20_ge2 : ∀ w ∈ W20, 2 ≤ clauseDeg S w := by
            intro w hw
            have hwW2 := (List.mem_filter.mp hw).1
            have hwW := (List.mem_filter.mp hwW2).1
            have hne1 : clauseDeg S w ≠ 1 := by
              have h := (List.mem_filter.mp hwW2).2
              intro heq
              rw [beq_iff_eq.mpr heq] at h
              cases h
            have hge1 := deg_pos_of_mem_formulaVars S w hwW
            omega
          have hW20_sum : 2 * W20.length ≤ (W20.map (fun v => clauseDeg S v)).sum := by
            have hle := sum_map_le_nat W20 (fun _ => 2) (fun v => clauseDeg S v) hW20_ge2
            rw [sum_map_const_nat] at hle
            exact hle
          have hW2free_ge3 : ∀ w ∈ W2free, 3 ≤ clauseDeg S w := by
            intro w hw
            have hwW2 := (List.mem_filter.mp hw).1
            have hwW := (List.mem_filter.mp hwW2).1
            have hne1 : clauseDeg S w ≠ 1 := by
              have h := (List.mem_filter.mp hwW2).2
              intro heq
              rw [beq_iff_eq.mpr heq] at h
              cases h
            have hne2 : clauseDeg S w ≠ 2 := fun h2 => hCase2 ⟨w, hw, h2⟩
            have hge1 := deg_pos_of_mem_formulaVars S w hwW
            omega
          have hW2free_sum : 3 * W2free.length ≤ (W2free.map (fun v => clauseDeg S v)).sum := by
            have hle := sum_map_le_nat W2free (fun _ => 3) (fun v => clauseDeg S v) hW2free_ge3
            rw [sum_map_const_nat] at hle
            exact hle
          have hBound2 : W1.length = B1.length := by
            have hdc := double_count_incidences_DP W1 S
            rw [hW1_sum] at hdc
            have hB1_sum : (B1.map (fun cl => (W1.filter (fun v => inClauseB v cl)).length)).sum = B1.length := by
              have heq : B1.map (fun cl => (W1.filter (fun v => inClauseB v cl)).length) =
                  B1.map (fun _ => 1) := by
                apply List.map_congr_left
                intro cl hcl
                exact beq_iff_eq.mp (List.mem_filter.mp hcl).2
              rw [heq, sum_map_const_nat]
              omega
            have hB0_sum : (B0.map (fun cl => (W1.filter (fun v => inClauseB v cl)).length)).sum = 0 := by
              have heq : B0.map (fun cl => (W1.filter (fun v => inClauseB v cl)).length) =
                  B0.map (fun _ => 0) := by
                apply List.map_congr_left
                intro cl hcl
                have hclS : cl ∈ S := (List.mem_filter.mp hcl).1
                have hne1 : (W1.filter (fun v => inClauseB v cl)).length ≠ 1 := by
                  have h := (List.mem_filter.mp hcl).2
                  intro heq
                  rw [beq_iff_eq.mpr heq] at h
                  cases h
                have hle1 := hLe1 cl hclS
                omega
              rw [heq, sum_map_const_nat]
              omega
            have hsplit_any : ∀ (l : Formula1in3) (p : Nat × Nat × Nat → Bool) (f : Nat × Nat × Nat → Nat),
                (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun a => !p a)).map f).sum := by
              intro l p f
              induction l with
              | nil => simp
              | cons a as ihl => cases hp : p a <;> simp [hp, ihl] <;> omega
            have hdc_split : (S.map (fun cl => (W1.filter (fun v => inClauseB v cl)).length)).sum =
                (B1.map (fun cl => (W1.filter (fun v => inClauseB v cl)).length)).sum +
                (B0.map (fun cl => (W1.filter (fun v => inClauseB v cl)).length)).sum :=
              hsplit_any S (fun cl => (W1.filter (fun v => inClauseB v cl)).length == 1)
                (fun cl => (W1.filter (fun v => inClauseB v cl)).length)
            rw [hdc_split, hB1_sum, hB0_sum] at hdc
            omega
          have hW20nd : W20.Nodup := hW2nd.filter _
          have hW20_sub_B0 : ∀ w ∈ W20, w ∈ formulaVars B0 := by
            intro w hw
            have hf := (List.mem_filter.mp hw).2
            have ⟨cl, hclB0, hwcl⟩ := (any_eq_true_iff B0 (fun cl => inClauseB w cl)).mp hf
            exact (mem_formulaVars w B0).mpr ⟨cl, hclB0, (inClauseB_eq_true w cl).mp hwcl⟩
          have hW20_le_B0 : W20.length ≤ (formulaVars B0).length :=
            length_nodup_le_of_sub W20 (formulaVars B0) hW20nd hW20_sub_B0
          have hB0_vars_le := length_formulaVars_le B0
          have hW2free_0 : W2free.length = 0 := by omega
          have hW20_eq_3B0 : W20.length = 3 * B0.length := by omega
          have hW20_sum_eq : (W20.map (fun v => clauseDeg S v)).sum = 2 * W20.length := by omega
          have hW20_deg2 : ∀ w ∈ W20, clauseDeg S w = 2 :=
            eq_const_of_sum_eq_mul_of_le W20 (fun v => clauseDeg S v) 2 hW20_ge2 hW20_sum_eq
          have hW20_mem : ∀ w, w ∈ W20 ↔ w ∈ formulaVars S ∧ clauseDeg S w ≠ 1 ∧ ∃ cl ∈ B0, inClause w cl := by
            intro w
            simp only [W20, W2, List.mem_filter, Bool.not_eq_true', any_eq_true_iff]
            constructor
            · rintro ⟨⟨hwW, hne1⟩, cl, hclB0, hwcl⟩
              refine ⟨hwW, ?_, cl, hclB0, (inClauseB_eq_true w cl).mp hwcl⟩
              intro heq
              rw [beq_iff_eq.mpr heq] at hne1
              cases hne1
            · rintro ⟨hwW, hne1, cl, hclB0, hwcl⟩
              exact ⟨⟨hwW, beq_false_of_ne hne1⟩, cl, hclB0, (inClauseB_eq_true w cl).mpr hwcl⟩
          have hW2free_empty : ∀ w ∈ formulaVars S, clauseDeg S w ≠ 1 → w ∈ W20 := by
            intro w hwW hne1
            apply Classical.byContradiction
            intro hwNot20
            have hwW2 : w ∈ W2 := List.mem_filter.mpr ⟨hwW, by rw [beq_false_of_ne hne1]; rfl⟩
            have hwFree : w ∈ W2free := by
              refine List.mem_filter.mpr ⟨hwW2, ?_⟩
              cases hc : B0.any (fun cl => inClauseB w cl) with
              | false => rfl
              | true =>
                exfalso
                exact hwNot20 (List.mem_filter.mpr ⟨hwW2, hc⟩)
            have hpos := List.length_pos_of_mem hwFree
            omega
          have hFlat_len := flatMap_triple_length B0
          have hB0_flat_nd : (B0.flatMap (fun cl => [cl.1, cl.2.1, cl.2.2])).Nodup := by
            apply length_dedupList_eq_iff_nodup
            change (formulaVars B0).length = (B0.flatMap (fun cl => [cl.1, cl.2.1, cl.2.2])).length
            omega
          have hB0_vars_in_W20 : ∀ w ∈ formulaVars B0, w ∈ W20 := by
            intro w hwB0
            apply Classical.byContradiction
            intro hwNot
            have hle := length_nodup_le_of_sub (w :: W20) (formulaVars B0)
              (List.nodup_cons.mpr ⟨hwNot, hW20nd⟩)
              (fun x hx => by
                rw [List.mem_cons] at hx
                rcases hx with rfl | hx20
                · exact hwB0
                · exact hW20_sub_B0 x hx20)
            simp only [List.length_cons] at hle
            omega
          exact rainbow_three_coloring_case3 S hNodup hDist hNo2 B1 B0 rfl rfl
            W20 hW20nd hW20_mem hW2free_empty hW20_deg2 hB0_flat_nd hB0_vars_in_W20

/-- **Polychromatic (Rainbow) 3-Coloring Theorem at `β = 9/5` (`g ≥ 3`):**
    Every duplicate-free `Formula1in3` `S` satisfying `AllDistinctVars S`, `NoBerge2Cycle S`,
    and all-subsets expansion `9 * |S'| ≤ 5 * |V(S')|` admits a coloring `chi : Nat → Fin 3`
    such that every clause of `S` contains all three colors `0, 1, 2`. -/
theorem rainbow_three_coloring_18 (S : Formula1in3)
    (hNodup : S.Nodup)
    (hDist : AllDistinctVars S)
    (hNo2 : NoBerge2Cycle S)
    (hExp : ∀ S' : Formula1in3, S'.Nodup → (∀ cl ∈ S', cl ∈ S) → S' ≠ [] →
      9 * S'.length ≤ 5 * (formulaVars S').length) :
    ∃ chi : Nat → Fin 3, IsRainbowThreeColoring S chi :=
  rainbow_three_coloring_18_aux S.length S (Nat.le_refl _) hNodup hDist hNo2 hExp


/-! ## Section 10: Exact Local Lemma D2(a) Threshold Theorems (`rem = 1` & `rem = 2`) -/

private theorem rainbow_triple_distinct (a b c : Fin 3)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0)
    (h1 : a = 1 ∨ b = 1 ∨ c = 1)
    (h2 : a = 2 ∨ b = 2 ∨ c = 2) :
    ∀ k : Fin 3, bit (decide (a = k)) + bit (decide (b = k)) + bit (decide (c = k)) = 1 := by
  intro k
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  rcases fin3_cases c with rfl | rfl | rfl <;>
  first
  | exact absurd h0 (by decide)
  | exact absurd h1 (by decide)
  | exact absurd h2 (by decide)
  | (rcases fin3_cases k with rfl | rfl | rfl <;> decide)

private theorem clause1in3_of_rainbow (cl : Nat × Nat × Nat) (chi : Nat → Fin 3)
    (hrain : ∀ c : Fin 3, ∃ v : Nat, inClause v cl ∧ chi v = c) (k : Fin 3) :
    Clause1in3 (fun i => decide (chi i = k)) cl.1 cl.2.1 cl.2.2 := by
  unfold Clause1in3
  have h0 : chi cl.1 = 0 ∨ chi cl.2.1 = 0 ∨ chi cl.2.2 = 0 := by
    rcases hrain 0 with ⟨v, hv, hc⟩
    rcases hv with rfl | rfl | rfl <;> simp [hc]
  have h1 : chi cl.1 = 1 ∨ chi cl.2.1 = 1 ∨ chi cl.2.2 = 1 := by
    rcases hrain 1 with ⟨v, hv, hc⟩
    rcases hv with rfl | rfl | rfl <;> simp [hc]
  have h2 : chi cl.1 = 2 ∨ chi cl.2.1 = 2 ∨ chi cl.2.2 = 2 := by
    rcases hrain 2 with ⟨v, hv, hc⟩
    rcases hv with rfl | rfl | rfl <;> simp [hc]
  exact rainbow_triple_distinct (chi cl.1) (chi cl.2.1) (chi cl.2.2) h0 h1 h2 k

private theorem sum_range_ATu_mul_bitInt_active (F : Formula1in3) (n : Nat) (U : List Int)
    (x : Nat → Bool)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hU : U.length = F.length)
    (hActive : ∀ c : Nat, c < F.length → getInt U c ≠ 0 →
      Clause1in3 x (getClause F c).1 (getClause F c).2.1 (getClause F c).2.2) :
    ((List.range n).map (fun i => ATu F U i * bitInt (x i))).sum = U.sum := by
  induction F generalizing U with
  | nil =>
    cases U with
    | nil => simp [ATu, sum_map_const_int]
    | cons _ _ => simp at hU
  | cons cl Fs ih =>
    cases U with
    | nil => simp at hU
    | cons u Us =>
      simp only [List.length_cons] at hU
      have hU' : Us.length = Fs.length := by omega
      have hcl_vars := hVars cl List.mem_cons_self
      have hFs_vars : ∀ c ∈ Fs, c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n :=
        fun c hc => hVars c (List.mem_cons_of_mem _ hc)
      have hFs_active : ∀ c : Nat, c < Fs.length → getInt Us c ≠ 0 →
          Clause1in3 x (getClause Fs c).1 (getClause Fs c).2.1 (getClause Fs c).2.2 := by
        intro c hc hnz
        exact hActive (c + 1) (by simp; omega) hnz
      have hcongr : (List.range n).map (fun i => ATu (cl :: Fs) (u :: Us) i * bitInt (x i)) =
          (List.range n).map (fun i =>
            u * (clauseVarMult cl i * bitInt (x i)) + ATu Fs Us i * bitInt (x i)) := by
        apply List.map_congr_left
        intro i _
        rw [ATu_cons, Int.add_mul, Int.mul_assoc]
      rw [hcongr, sum_map_add_int, sum_map_mul_left_int,
        sum_range_clauseVarMult_mul_bitInt x n cl hcl_vars.1 hcl_vars.2.1 hcl_vars.2.2,
        ih Us hFs_vars hU' hFs_active]
      simp only [List.sum_cons]
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have hcl_sat := hActive 0 (by simp) hu0
        have hcl_sum : bitInt (x cl.1) + bitInt (x cl.2.1) + bitInt (x cl.2.2) = 1 := by
          unfold Clause1in3 at hcl_sat
          dsimp only [getClause] at hcl_sat
          cases h1 : x cl.1 <;> cases h2 : x cl.2.1 <;> cases h3 : x cl.2.2 <;>
            simp [h1, h2, h3, bitInt] at hcl_sat ⊢
        rw [hcl_sum, Int.mul_one]

private theorem rank1_cg_D_evalLin_le_preRHS_of_active {F : Formula1in3} {n : Nat}
    (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (x : Nat → Bool)
    (hActive : ∀ c : Nat, c < F.length → getInt cut.U c ≠ 0 →
      Clause1in3 x (getClause F c).1 (getClause F c).2.1 (getClause F c).2.2) :
    cut.D * evalLin x cut.ineq.coeffs ≤ cut.preRHS := by
  unfold Rank1CGCut.ineq
  have hlhs : cut.D * evalLin x ((List.range n).map (fun i => (getInt cut.a i, i))) =
      ((List.range n).map (fun i => (cut.D * getInt cut.a i) * bitInt (x i))).sum := by
    rw [evalLin_range_int, ← sum_map_mul_left_int]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [Int.mul_assoc]
  have hle : ((List.range n).map (fun i => (cut.D * getInt cut.a i) * bitInt (x i))).sum ≤
      ((List.range n).map (fun i => ATu F cut.U i * bitInt (x i) +
        Int.ofNat (getNat cut.muHi i))).sum := by
    apply sum_range_le_int
    intro i hi
    have hc := cut.hCoeff i hi
    rw [hc]
    have hx0 := bitInt_nonneg (x i)
    have hx1 := bitInt_le_one (x i)
    have hhi0 : 0 ≤ Int.ofNat (getNat cut.muHi i) := Int.natCast_nonneg _
    have hlo0 : 0 ≤ Int.ofNat (getNat cut.muLo i) := Int.natCast_nonneg _
    have hbox_hi : Int.ofNat (getNat cut.muHi i) * bitInt (x i) ≤
        Int.ofNat (getNat cut.muHi i) := by
      have hm := Int.mul_le_mul_of_nonneg_left hx1 hhi0
      rw [Int.mul_one] at hm
      exact hm
    have hbox_lo : 0 ≤ Int.ofNat (getNat cut.muLo i) * bitInt (x i) := by
      have hm := Int.mul_le_mul_of_nonneg_left hx0 hlo0
      rw [Int.mul_zero] at hm
      exact hm
    rw [int_sub_mul, Int.add_mul]
    omega
  rw [sum_map_add_int, sum_range_ATu_mul_bitInt_active F n cut.U x hVars cut.hU hActive] at hle
  have hhi_sum : ((List.range n).map (fun i => Int.ofNat (getNat cut.muHi i))).sum =
      Int.ofNat cut.muHi.sum := by
    have h := sum_range_getNat_ofNat cut.muHi
    rw [cut.hHi] at h
    exact h
  rw [hhi_sum, ← hlhs] at hle
  exact hle

private theorem evalLin_partition_three {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (chi : Nat → Fin 3) :
    evalLin (fun i => decide (chi i = 0)) cut.ineq.coeffs +
    evalLin (fun i => decide (chi i = 1)) cut.ineq.coeffs +
    evalLin (fun i => decide (chi i = 2)) cut.ineq.coeffs = cut.a.sum := by
  unfold Rank1CGCut.ineq
  rw [evalLin_range_int, evalLin_range_int, evalLin_range_int,
    ← sum_map_add_int, ← sum_map_add_int]
  have hpart : ∀ c : Fin 3,
      bitInt (decide (c = 0)) + bitInt (decide (c = 1)) + bitInt (decide (c = 2)) = 1 :=
    fun c => by rcases fin3_cases c with rfl | rfl | rfl <;> decide
  have hcongr : (List.range n).map (fun i =>
      getInt cut.a i * bitInt (decide (chi i = 0)) +
      getInt cut.a i * bitInt (decide (chi i = 1)) +
      getInt cut.a i * bitInt (decide (chi i = 2))) =
      (List.range n).map (fun i => getInt cut.a i) := by
    apply List.map_congr_left
    intro i _
    rw [← Int.mul_add (getInt cut.a i), ← Int.mul_add (getInt cut.a i), hpart (chi i), Int.mul_one]
  rw [hcongr]
  have h := sum_range_getInt cut.a
  rw [cut.ha] at h
  exact h

private theorem rainbow_to_exact_threshold {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hNodup : F.Nodup) (hDist : AllDistinctVars F) (hNo2 : NoBerge2Cycle F)
    (hExp : SubsetExpansion F n cut.U 9 5) :
    (cut.a.sum % 3 = 1 → 2 * cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧
    (cut.a.sum % 3 = 2 → cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧
    ¬ cut.separatesOneThird := by
  have hBridge := subsetExpansion_to_formulaVars hNodup hExp
  let S := ((List.range F.length).filter (fun c => getInt cut.U c != 0)).map (getClause F)
  have hSnd : S.Nodup := hBridge.1
  have hSsub : ∀ cl ∈ S, cl ∈ F := hBridge.2.1
  have hSexp : ∀ B' : Formula1in3, B'.Nodup → (∀ cl ∈ B', cl ∈ S) → B' ≠ [] →
      9 * B'.length ≤ 5 * (formulaVars B').length := hBridge.2.2
  have hSdist : AllDistinctVars S := fun cl hcl => hDist cl (hSsub cl hcl)
  have hSno2 : NoBerge2Cycle S := fun c1 hc1 c2 hc2 u v huv hu1 hv1 hu2 hv2 =>
    hNo2 c1 (hSsub c1 hc1) c2 (hSsub c2 hc2) u v huv hu1 hv1 hu2 hv2
  rcases rainbow_three_coloring_18 S hSnd hSdist hSno2 hSexp with ⟨chi, hRain⟩
  have hActiveSat : ∀ k : Fin 3, ∀ c : Nat, c < F.length → getInt cut.U c ≠ 0 →
      Clause1in3 (fun i => decide (chi i = k))
        (getClause F c).1 (getClause F c).2.1 (getClause F c).2.2 := by
    intro k c hc hnz
    have hcS : getClause F c ∈ S := by
      refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨mem_range_of_lt hc, ?_⟩, rfl⟩
      exact bne_iff_ne.mpr hnz
    exact clause1in3_of_rainbow (getClause F c) chi (hRain (getClause F c) hcS) k
  let e0 := evalLin (fun i => decide (chi i = 0)) cut.ineq.coeffs
  let e1 := evalLin (fun i => decide (chi i = 1)) cut.ineq.coeffs
  let e2 := evalLin (fun i => decide (chi i = 2)) cut.ineq.coeffs
  have he0 : cut.D * e0 ≤ cut.preRHS :=
    rank1_cg_D_evalLin_le_preRHS_of_active cut hVars _ (hActiveSat 0)
  have he1 : cut.D * e1 ≤ cut.preRHS :=
    rank1_cg_D_evalLin_le_preRHS_of_active cut hVars _ (hActiveSat 1)
  have he2 : cut.D * e2 ≤ cut.preRHS :=
    rank1_cg_D_evalLin_le_preRHS_of_active cut hVars _ (hActiveSat 2)
  have he_sum : e0 + e1 + e2 = cut.a.sum := evalLin_partition_three cut chi
  let M : Int := if e1 ≤ e0 then (if e2 ≤ e0 then e0 else e2) else (if e2 ≤ e1 then e1 else e2)
  have hM_ge : e0 ≤ M ∧ e1 ≤ M ∧ e2 ≤ M := by
    dsimp [M]
    by_cases h10 : e1 ≤ e0 <;> by_cases h20 : e2 ≤ e0 <;> by_cases h21 : e2 ≤ e1 <;>
      simp [h10, h20, h21] <;> omega
  have hM_mem : M = e0 ∨ M = e1 ∨ M = e2 := by
    dsimp [M]
    by_cases h10 : e1 ≤ e0 <;> by_cases h20 : e2 ≤ e0 <;> by_cases h21 : e2 ≤ e1 <;>
      simp [h10, h20, h21]
  have hDM : cut.D * M ≤ cut.preRHS := by
    rcases hM_mem with h | h | h <;> rw [h] <;> assumption
  have h3M : cut.a.sum ≤ 3 * M := by omega
  have hdiv : 3 * (cut.a.sum / 3) + cut.a.sum % 3 = cut.a.sum := by
    have h := int_mul_ediv_add_emod cut.a.sum 3
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro hrem1
    have hq1 : cut.a.sum + 2 ≤ 3 * M := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hq1 (Int.le_of_lt cut.hD)
    rw [Int.mul_add] at hmul
    have hassoc : cut.D * (3 * M) = 3 * (cut.D * M) := by
      rw [← Int.mul_assoc, Int.mul_comm cut.D 3, Int.mul_assoc]
    rw [Int.mul_comm cut.D 2, hassoc] at hmul
    omega
  · intro hrem2
    have hq1 : cut.a.sum + 1 ≤ 3 * M := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hq1 (Int.le_of_lt cut.hD)
    rw [Int.mul_add, Int.mul_one] at hmul
    have hassoc : cut.D * (3 * M) = 3 * (cut.D * M) := by
      rw [← Int.mul_assoc, Int.mul_comm cut.D 3, Int.mul_assoc]
    rw [hassoc] at hmul
    omega
  · intro hSep
    have hMb : M ≤ cut.bFloor := int_le_ediv_of_mul_le cut.D M cut.preRHS cut.hD hDM
    unfold Rank1CGCut.separatesOneThird at hSep
    omega

/-- **Exact Local Lemma D2(a) Threshold Theorem (Subset Expansion `β = 9/5`, `g ≥ 3`):**
    Under `F.Nodup`, `AllDistinctVars F`, `NoBerge2Cycle F`, and `SubsetExpansion F n cut.U 9 5`:
    - If `cut.a.sum % 3 = 1`, then `2 * cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum` (`G ≥ 2/3`).
    - If `cut.a.sum % 3 = 2`, then `cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum` (`G ≥ 1/3`).
    - Unconditionally, `¬ cut.separatesOneThird`. -/
theorem subset_expansion_18_exact_threshold {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hNodup : F.Nodup) (hDist : AllDistinctVars F) (hNo2 : NoBerge2Cycle F)
    (hExp : SubsetExpansion F n cut.U 9 5) :
    (cut.a.sum % 3 = 1 → 2 * cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧
    (cut.a.sum % 3 = 2 → cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧
    ¬ cut.separatesOneThird :=
  rainbow_to_exact_threshold cut hVars hNodup hDist hNo2 hExp

/-- **Exact Local Lemma D2(a) Threshold Theorem (Hall-Flow `β = 9/5`, `g ≥ 3`):**
    Upgrades `hall_flow_18_expansion_bound` (`G ≥ 1/8`) to the exact case-split thresholds
    `G ≥ 2/3` (`a.sum % 3 = 1`) and `G ≥ 1/3` (`a.sum % 3 = 2`) under `F.Nodup`,
    `AllDistinctVars F`, and `NoBerge2Cycle F` (`g_hyp ≥ 3`). -/
theorem hall_flow_18_exact_threshold {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hNodup : F.Nodup) (hDist : AllDistinctVars F) (hNo2 : NoBerge2Cycle F)
    (hf : HallFlowCertificate F n cut.U)
    (hNum : hf.betaNum = 9) (hDen : hf.betaDen = 5) :
    (cut.a.sum % 3 = 1 → 2 * cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧
    (cut.a.sum % 3 = 2 → cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) := by
  have hSub := hallFlow_implies_subset_expansion hf
  rw [hNum, hDen] at hSub
  have h := rainbow_to_exact_threshold cut hVars hNodup hDist hNo2 hSub
  exact ⟨h.1, h.2.1⟩

/-- **Unconditional No-Separation Theorem (Hall-Flow `β = 9/5`, `g ≥ 3`):**
    No rank-1 Gomory–Chvátal cut supported on a `g ≥ 3` formula with `β = 9/5` Hall-flow
    expansion can separate `x^* = 1/3`. -/
theorem hall_flow_18_no_separation {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hNodup : F.Nodup) (hDist : AllDistinctVars F) (hNo2 : NoBerge2Cycle F)
    (hf : HallFlowCertificate F n cut.U)
    (hNum : hf.betaNum = 9) (hDen : hf.betaDen = 5) :
    ¬ cut.separatesOneThird := by
  have hSub := hallFlow_implies_subset_expansion hf
  rw [hNum, hDen] at hSub
  exact (rainbow_to_exact_threshold cut hVars hNodup hDist hNo2 hSub).2.2

/-- **`g ≥ 4` Corollary (`AllDistinctVars + NoBerge2Cycle + NoBerge3Cycle`, `β = 9/5`):**
    Direct Paper 2 form of Local Lemma D2(a) for `g_hyp ≥ 4` expanding supports. -/
theorem hall_flow_18_exact_threshold_g4 {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hNodup : F.Nodup) (hDist : AllDistinctVars F)
    (hNo2 : NoBerge2Cycle F) (_hNo3 : NoBerge3Cycle F)
    (hf : HallFlowCertificate F n cut.U)
    (hNum : hf.betaNum = 9) (hDen : hf.betaDen = 5) :
    (cut.a.sum % 3 = 1 → 2 * cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧
    (cut.a.sum % 3 = 2 → cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧
    ¬ cut.separatesOneThird := by
  have hSub := hallFlow_implies_subset_expansion hf
  rw [hNum, hDen] at hSub
  exact rainbow_to_exact_threshold cut hVars hNodup hDist hNo2 hSub

/-- **`Expansion18` Corollary:**
    Directly connects `BlindnessLemmas.Expansion18 F []` (`g ≥ 3`) to the exact D2(a)
    case-split separation thresholds and unconditional non-separation of `x^* = 1/3`. -/
theorem expansion18_exact_threshold {F : Formula1in3} {n : Nat} (cut : Rank1CGCut F n)
    (hVars : ∀ cl ∈ F, cl.1 < n ∧ cl.2.1 < n ∧ cl.2.2 < n)
    (hNodup : F.Nodup) (hDist : AllDistinctVars F) (hNo2 : NoBerge2Cycle F)
    (hExp : Expansion18 F []) :
    (cut.a.sum % 3 = 1 → 2 * cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧
    (cut.a.sum % 3 = 2 → cut.D ≤ 3 * cut.preRHS - cut.D * cut.a.sum) ∧
    ¬ cut.separatesOneThird :=
  rainbow_to_exact_threshold cut hVars hNodup hDist hNo2
    (expansion18_implies_subset_expansion cut.U hNodup hVars hExp)


/-! ## Section 11: Local Rank-$\infty$ Cutting Planes Immunity via Rainbow 3-Coloring (`β = 9/5`, `g ≥ 3`) -/

/-- **Generic Balanced-Ensemble Rank-$\infty$ Cutting Planes Immunity:**
    Any formula `F` admitting a nonempty `1/3`-balanced ensemble `xs` of 1-in-3 solutions
    is immune to separation of `x^* = 1/3` at every Cutting Planes rank. -/
theorem balanced_ensemble_rank_inf_immunity {F : Formula1in3} {n : Nat}
    (xs : List (Nat → Bool)) (hne : xs ≠ [])
    (hSat : ∀ x ∈ xs, SatisfiesFormula F x)
    (hBal : ∀ v : Nat, 3 * (xs.map (fun x => bitInt (x v))).sum = Int.ofNat xs.length)
    {ineq : IntLinearIneq} (hDer : CPDerivable F n ineq) :
    evalOneThirdScaled ineq.coeffs ≤ 3 * ineq.rhs := by
  have hxs_le : (xs.map (fun x => evalLin x ineq.coeffs)).sum ≤
      (xs.map (fun _ => ineq.rhs)).sum := by
    apply sum_map_le_int
    intro x hx
    exact cpDerivable_sound hDer x (hSat x hx)
  rw [sum_map_const_int] at hxs_le
  have hmul3 : 3 * (xs.map (fun x => evalLin x ineq.coeffs)).sum ≤
      3 * (Int.ofNat xs.length * ineq.rhs) :=
    Int.mul_le_mul_of_nonneg_left hxs_le (by omega)
  rw [evalLin_sum_of_balanced xs hBal ineq.coeffs] at hmul3
  have hcomm : 3 * (Int.ofNat xs.length * ineq.rhs) =
      Int.ofNat xs.length * (3 * ineq.rhs) := by
    rw [← Int.mul_assoc, Int.mul_comm 3 (Int.ofNat xs.length), Int.mul_assoc]
  rw [hcomm] at hmul3
  have hpos : 0 < Int.ofNat xs.length := by
    cases xs with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp
  exact int_le_of_mul_le_mul_left hpos hmul3

/-- **Rainbow 3-Coloring $\implies$ Balanced 3-Solution Ensemble:**
    Any rainbow 3-colorable formula `S` admits a 3-element ensemble `xs = [χ₀, χ₁, χ₂]`
    of 1-in-3 satisfying assignments whose coordinate averages are all `1/3`. -/
theorem rainbow_balanced_ensemble {S : Formula1in3} {chi : Nat → Fin 3}
    (hRain : IsRainbowThreeColoring S chi) :
    ∃ xs : List (Nat → Bool),
      xs ≠ [] ∧
      xs.length = 3 ∧
      (∀ x ∈ xs, SatisfiesFormula S x) ∧
      (∀ v : Nat, 3 * (xs.map (fun x => bitInt (x v))).sum = Int.ofNat xs.length) := by
  let xs : List (Nat → Bool) :=
    [fun i => decide (chi i = 0),
     fun i => decide (chi i = 1),
     fun i => decide (chi i = 2)]
  refine ⟨xs, ?_, rfl, ?_, ?_⟩
  · simp [xs]
  · intro x hx cl hcl
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact clause1in3_of_rainbow cl chi (hRain cl hcl) 0
    · exact clause1in3_of_rainbow cl chi (hRain cl hcl) 1
    · exact clause1in3_of_rainbow cl chi (hRain cl hcl) 2
  · intro v
    have hsum : (xs.map (fun x => bitInt (x v))).sum = 1 := by
      simp only [xs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rcases fin3_cases (chi v) with h | h | h <;> rw [h] <;> decide
    rw [hsum]
    simp [xs]

/-- Any rainbow 3-colorable formula `S` has Rank-$\infty$ Cutting Planes immunity at `x^* = 1/3`. -/
theorem rainbow_rank_inf_immunity {S : Formula1in3} {n : Nat} {chi : Nat → Fin 3}
    (hRain : IsRainbowThreeColoring S chi)
    {ineq : IntLinearIneq} (hDer : CPDerivable S n ineq) :
    evalOneThirdScaled ineq.coeffs ≤ 3 * ineq.rhs := by
  rcases rainbow_balanced_ensemble hRain with ⟨xs, hne, _, hSat, hBal⟩
  exact balanced_ensemble_rank_inf_immunity xs hne hSat hBal hDer

/-- **Local Rank-$\infty$ Cutting Planes Immunity (`β = 9/5`, `g_hyp ≥ 3`):**
    Under `S.Nodup`, `AllDistinctVars S`, `NoBerge2Cycle S`, and all-subsets expansion
    `9 * |S'| ≤ 5 * |V(S')|`, no `CPDerivable S n ineq` of arbitrary Chvátal rank
    can separate `x^* = 1/3`. -/
theorem expansion18_rank_inf_immunity {S : Formula1in3} {n : Nat}
    (hNodup : S.Nodup)
    (hDist : AllDistinctVars S)
    (hNo2 : NoBerge2Cycle S)
    (hExp : ∀ S' : Formula1in3, S'.Nodup → (∀ cl ∈ S', cl ∈ S) → S' ≠ [] →
      9 * S'.length ≤ 5 * (formulaVars S').length)
    {ineq : IntLinearIneq} (hDer : CPDerivable S n ineq) :
    evalOneThirdScaled ineq.coeffs ≤ 3 * ineq.rhs := by
  rcases rainbow_three_coloring_18 S hNodup hDist hNo2 hExp with ⟨chi, hRain⟩
  exact rainbow_rank_inf_immunity hRain hDer

/-- No `CPDerivable` inequality of any rank over a `(9/5)`-expanding `g ≥ 3` sub-hypergraph
    can separate `x^* = 1/3`. -/
theorem expansion18_no_one_third_separation {S : Formula1in3} {n : Nat}
    (hNodup : S.Nodup) (hDist : AllDistinctVars S) (hNo2 : NoBerge2Cycle S)
    (hExp : ∀ S' : Formula1in3, S'.Nodup → (∀ cl ∈ S', cl ∈ S) → S' ≠ [] →
      9 * S'.length ≤ 5 * (formulaVars S').length)
    {ineq : IntLinearIneq} (hDer : CPDerivable S n ineq) :
    ¬ (3 * ineq.rhs < evalOneThirdScaled ineq.coeffs) := by
  have h := expansion18_rank_inf_immunity hNodup hDist hNo2 hExp hDer
  omega

/-- No `CPDerivable` derivation of any rank over a `(9/5)`-expanding `g ≥ 3` sub-hypergraph
    can derive `0 ≤ rhs` with `rhs < 0` (including `0 ≤ -1`). -/
theorem expansion18_no_integer_contradiction {S : Formula1in3} {n : Nat}
    (hNodup : S.Nodup) (hDist : AllDistinctVars S) (hNo2 : NoBerge2Cycle S)
    (hExp : ∀ S' : Formula1in3, S'.Nodup → (∀ cl ∈ S', cl ∈ S) → S' ≠ [] →
      9 * S'.length ≤ 5 * (formulaVars S').length)
    {rhs : Int} (hrhs : rhs < 0) :
    ¬ CPDerivable S n ⟨[], rhs⟩ := by
  intro hDer
  have h := expansion18_rank_inf_immunity hNodup hDist hNo2 hExp hDer
  simp [evalOneThirdScaled] at h
  omega

/-- Special case: `0 ≤ -1` is not `CPDerivable` over any `(9/5)`-expanding `g ≥ 3` sub-hypergraph. -/
theorem expansion18_no_zero_le_neg_one {S : Formula1in3} {n : Nat}
    (hNodup : S.Nodup) (hDist : AllDistinctVars S) (hNo2 : NoBerge2Cycle S)
    (hExp : ∀ S' : Formula1in3, S'.Nodup → (∀ cl ∈ S', cl ∈ S) → S' ≠ [] →
      9 * S'.length ≤ 5 * (formulaVars S').length) :
    ¬ CPDerivable S n ⟨[], -1⟩ :=
  expansion18_no_integer_contradiction hNodup hDist hNo2 hExp (by omega)

/-- **`BlindnessLemmas.Expansion18` Bridge:**
    Connects `Expansion18 S []` (`5 * |V(S')| > 9 * |S'|`) directly to Rank-$\infty$
    Cutting Planes immunity at `x^* = 1/3`. -/
theorem expansion18_pred_rank_inf_immunity {S : Formula1in3} {n : Nat}
    (hNodup : S.Nodup) (hDist : AllDistinctVars S) (hNo2 : NoBerge2Cycle S)
    (hExp : Expansion18 S [])
    {ineq : IntLinearIneq} (hDer : CPDerivable S n ineq) :
    evalOneThirdScaled ineq.coeffs ≤ 3 * ineq.rhs := by
  apply expansion18_rank_inf_immunity hNodup hDist hNo2
  · intro S' hS'nd hS'sub hS'ne
    have h1 := hExp S' hS'nd hS'sub hS'ne
    have h2 : (freeVars S' []).length ≤ (formulaVars S').length :=
      length_nodup_le_of_sub (freeVars S' []) (formulaVars S') (nodup_freeVars S' [])
        (fun v hv => (mem_formulaVars v S').mpr ((mem_freeVars v S' []).mp hv).1)
    omega
  · exact hDer

end Monotone1in3
