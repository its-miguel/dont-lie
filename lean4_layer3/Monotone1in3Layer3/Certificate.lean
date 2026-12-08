import Monotone1in3Layer3.Semantics
import Monotone1in3Layer3.F2AndGadgets
import Monotone1in3Layer3.CuttingPlanes

/-!
# End-to-End Unified Proof-Certificate Soundness (`verifyCertificate`)

Defines `UnifiedProofStep` mirroring `rust_layer2/src/verifier.rs` (including
`localClusterF2` and `integerConstLift`), uses a verified O(log N) persistent
binary trie (`PosMap`) so large Rust-exported proofs (n ≥ 610, ~2,000 steps)
reduce cleanly inside Lean 4's kernel, and proves:
  `unified_certificate_sound : verifyCertificate F cert = true → ¬ ∃ x, SatisfiesFormula F x`.
Zero `sorry` placeholders.
-/

namespace Monotone1in3

/-! ## Verified O(log N) Persistent Binary Trie (`PosMap`) -/

inductive PosMap (α : Type) where
  | leaf
  | node (val : Option α) (left right : PosMap α)

namespace PosMap

def get {α : Type} : PosMap α → Nat → Option α
  | .leaf, _ => none
  | .node vo l r, k =>
    if k == 0 then vo
    else if k % 2 == 0 then get l (k / 2)
    else get r (k / 2)

def setAux {α : Type} : Nat → PosMap α → Nat → α → PosMap α
  | 0, m, _, _ => m
  | fuel + 1, .leaf, k, v =>
    if k == 0 then .node (some v) .leaf .leaf
    else if k % 2 == 0 then .node none (setAux fuel .leaf (k / 2) v) .leaf
    else .node none .leaf (setAux fuel .leaf (k / 2) v)
  | fuel + 1, .node vo l r, k, v =>
    if k == 0 then .node (some v) l r
    else if k % 2 == 0 then .node vo (setAux fuel l (k / 2) v) r
    else .node vo l (setAux fuel r (k / 2) v)

def set {α : Type} (m : PosMap α) (k : Nat) (v : α) : PosMap α :=
  setAux 20 m k v

def All {α : Type} (P : α → Prop) : PosMap α → Prop
  | .leaf => True
  | .node vo l r => (∀ a, vo = some a → P a) ∧ All P l ∧ All P r

theorem All_get {α : Type} {P : α → Prop} {m : PosMap α} {k : Nat} {a : α}
    (hAll : All P m) (hGet : m.get k = some a) : P a := by
  induction m generalizing k with
  | leaf => simp [get] at hGet
  | node vo l r ihl ihr =>
    rcases hAll with ⟨hvo, hl, hr⟩
    unfold get at hGet
    by_cases hk : k = 0
    · subst hk
      simp at hGet
      exact hvo a hGet
    · have hk0 : (k == 0) = false := beq_false_of_ne hk
      simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hGet
      by_cases hmod : k % 2 = 0
      · have hm : (k % 2 == 0) = true := beq_iff_eq.mpr hmod
        simp only [hm, ↓reduceIte] at hGet
        exact ihl hl hGet
      · have hm : (k % 2 == 0) = false := beq_false_of_ne hmod
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at hGet
        exact ihr hr hGet

theorem All_setAux {α : Type} {P : α → Prop} (fuel : Nat) {m : PosMap α} {k : Nat} {v : α}
    (hAll : All P m) (hv : P v) : All P (setAux fuel m k v) := by
  induction fuel generalizing m k with
  | zero => exact hAll
  | succ f ih =>
    cases m with
    | leaf =>
      simp only [setAux]
      by_cases hk : k = 0
      · subst hk; simp [All]; exact hv
      · have hk0 : (k == 0) = false := beq_false_of_ne hk
        simp only [hk0, Bool.false_eq_true, ↓reduceIte]
        by_cases hmod : k % 2 = 0
        · have hm : (k % 2 == 0) = true := beq_iff_eq.mpr hmod
          simp only [hm, ↓reduceIte, All]
          refine ⟨?_, ih (m := PosMap.leaf) trivial, trivial⟩
          intro _ h; cases h
        · have hm : (k % 2 == 0) = false := beq_false_of_ne hmod
          simp only [hm, Bool.false_eq_true, ↓reduceIte, All]
          refine ⟨?_, trivial, ih (m := PosMap.leaf) trivial⟩
          intro _ h; cases h
    | node vo l r =>
      rcases hAll with ⟨hvo, hl, hr⟩
      simp only [setAux]
      by_cases hk : k = 0
      · subst hk; simp [All]; exact ⟨hv, hl, hr⟩
      · have hk0 : (k == 0) = false := beq_false_of_ne hk
        simp only [hk0, Bool.false_eq_true, ↓reduceIte]
        by_cases hmod : k % 2 = 0
        · have hm : (k % 2 == 0) = true := beq_iff_eq.mpr hmod
          simp only [hm, ↓reduceIte, All]
          exact ⟨hvo, ih hl, hr⟩
        · have hm : (k % 2 == 0) = false := beq_false_of_ne hmod
          simp only [hm, Bool.false_eq_true, ↓reduceIte, All]
          exact ⟨hvo, hl, ih hr⟩

theorem All_set {α : Type} {P : α → Prop} {m : PosMap α} {k : Nat} {v : α}
    (hAll : All P m) (hv : P v) : All P (m.set k v) :=
  All_setAux 20 hAll hv

def fromListAux {α : Type} (idx : Nat) (acc : PosMap α) : List α → PosMap α
  | [] => acc
  | a :: rest => fromListAux (idx + 1) (acc.set idx a) rest

theorem All_fromListAux {α : Type} {P : α → Prop} (idx : Nat) (acc : PosMap α) (l : List α)
    (hAcc : All P acc) (hL : ∀ a ∈ l, P a) :
    All P (fromListAux idx acc l) := by
  induction l generalizing idx acc with
  | nil => exact hAcc
  | cons hd tl ih =>
    apply ih (idx + 1) (acc.set idx hd)
    · exact All_set hAcc (hL hd List.mem_cons_self)
    · intro a ha; exact hL a (List.mem_cons_of_mem _ ha)

def fromList {α : Type} (l : List α) : PosMap α :=
  fromListAux 0 .leaf l

theorem All_fromList {α : Type} {P : α → Prop} (l : List α) (hL : ∀ a ∈ l, P a) :
    All P (fromList l) :=
  All_fromListAux 0 .leaf l trivial hL

end PosMap

/-! ## Local Cluster Truth-Table Checker (Executable & Sound) -/

def setAssign (assign : Nat → Bool) (v : Nat) (b : Bool) : Nat → Bool :=
  fun u => if u == v then b else assign u

def clauseHoldsBool (assign : Nat → Bool) (a b c : Nat) : Bool :=
  bit (assign a) + bit (assign b) + bit (assign c) == 1

def allClausesHold (fMap : PosMap (Nat × Nat × Nat)) (assign : Nat → Bool) : List Nat → Bool
  | [] => true
  | cid :: rest =>
    match fMap.get cid with
    | none => false
    | some (a, b, c) => clauseHoldsBool assign a b c && allClausesHold fMap assign rest

def existsAuxSat (fMap : PosMap (Nat × Nat × Nat)) (cids : List Nat) :
    List Nat → (Nat → Bool) → Bool
  | [], assign => allClausesHold fMap assign cids
  | av :: rest, assign =>
    existsAuxSat fMap cids rest (setAssign assign av false) ||
    existsAuxSat fMap cids rest (setAssign assign av true)

def allSubclustersSat (fMap : PosMap (Nat × Nat × Nat)) (assign : Nat → Bool) :
    List (List Nat × List Nat) → Bool
  | [] => true
  | (cids, aux) :: rest =>
    existsAuxSat fMap cids aux assign && allSubclustersSat fMap assign rest

def checkCoreAll (fMap : PosMap (Nat × Nat × Nat))
    (subclusters : List (List Nat × List Nat))
    (eqVars : List Nat) (rhs : Bool) :
    List Nat → (Nat → Bool) → Bool
  | [], assign =>
    if allSubclustersSat fMap assign subclusters then
      evalF2 assign eqVars == rhs
    else
      true
  | cv :: rest, assign =>
    checkCoreAll fMap subclusters eqVars rhs rest (setAssign assign cv false) &&
    checkCoreAll fMap subclusters eqVars rhs rest (setAssign assign cv true)

def applyConstRefs : List (Nat × Bool × Nat) → (Nat → Bool) → (Nat → Bool)
  | [], assign => assign
  | (v, val, _) :: rest, assign => applyConstRefs rest (setAssign assign v val)

def checkConstRefs (f2Map : PosMap F2Constraint) : List (Nat × Bool × Nat) → Bool
  | [] => true
  | (v, val, lid) :: rest =>
    match f2Map.get lid with
    | some c => (c.vars == [v] && c.rhs == val) && checkConstRefs f2Map rest
    | none => false

def clauseVarsCovered (fMap : PosMap (Nat × Nat × Nat)) (allowed : List Nat) : List Nat → Bool
  | [] => true
  | cid :: rest =>
    match fMap.get cid with
    | none => false
    | some (a, b, c) =>
      allowed.contains a && allowed.contains b && allowed.contains c &&
      clauseVarsCovered fMap allowed rest

def subclustersCovered (fMap : PosMap (Nat × Nat × Nat)) (baseVars : List Nat) :
    List (List Nat × List Nat) → Bool
  | [] => true
  | (cids, aux) :: rest =>
    clauseVarsCovered fMap (aux ++ baseVars) cids && subclustersCovered fMap baseVars rest

def varsSubset (sub sup : List Nat) : Bool :=
  sub.all (fun v => sup.contains v)

/-! ## Soundness Lemmas for Local Cluster Truth-Table Checking -/

private theorem mem_of_contains_true {l : List Nat} {v : Nat} (h : l.contains v = true) : v ∈ l := by
  simpa [List.contains_eq_mem] using h

private theorem evalF2_eq_of_agrees (x assign : Nat → Bool) (vars : List Nat)
    (h : ∀ v ∈ vars, assign v = x v) :
    evalF2 assign vars = evalF2 x vars := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    simp only [evalF2]
    rw [h v List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

private theorem clauseVarsCovered_mono (fMap : PosMap (Nat × Nat × Nat)) (l1 l2 : List Nat)
    (hsub : ∀ u, u ∈ l1 → u ∈ l2) (cids : List Nat)
    (h : clauseVarsCovered fMap l1 cids = true) :
    clauseVarsCovered fMap l2 cids = true := by
  induction cids with
  | nil => rfl
  | cons cid rest ih =>
    simp only [clauseVarsCovered] at h ⊢
    cases hg : fMap.get cid with
    | none => simp [hg] at h
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      simp [hg] at h ⊢
      rcases h with ⟨⟨⟨ha, hb⟩, hc⟩, hr⟩
      exact ⟨⟨⟨hsub a ha, hsub b hb⟩, hsub c hc⟩, ih hr⟩

private theorem allClausesHold_of_agrees (fMap : PosMap (Nat × Nat × Nat))
    (x assign : Nat → Bool)
    (hF : PosMap.All (fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) fMap)
    (allowed : List Nat) (cids : List Nat)
    (hCov : clauseVarsCovered fMap allowed cids = true)
    (hAg : ∀ v ∈ allowed, assign v = x v) :
    allClausesHold fMap assign cids = true := by
  induction cids with
  | nil => rfl
  | cons cid rest ih =>
    simp only [clauseVarsCovered, allClausesHold] at hCov ⊢
    cases hget : fMap.get cid with
    | none => simp [hget] at hCov
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      simp [hget] at hCov
      rcases hCov with ⟨⟨⟨ha, hb⟩, hc⟩, hrest⟩
      have hcl : Clause1in3 x a b c :=
        PosMap.All_get (P := fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) hF hget
      have hhold : clauseHoldsBool assign a b c = true := by
        unfold clauseHoldsBool
        rw [hAg a ha, hAg b hb, hAg c hc]
        exact beq_iff_eq.mpr hcl
      simp [hhold, ih hrest]

private theorem existsAuxSat_of_agrees (fMap : PosMap (Nat × Nat × Nat))
    (x assign : Nat → Bool)
    (hF : PosMap.All (fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) fMap)
    (baseVars aux : List Nat) (cids : List Nat)
    (hCov : clauseVarsCovered fMap (aux ++ baseVars) cids = true)
    (hAg : ∀ v ∈ baseVars, assign v = x v) :
    existsAuxSat fMap cids aux assign = true := by
  induction aux generalizing assign baseVars with
  | nil =>
    exact allClausesHold_of_agrees fMap x assign hF baseVars cids hCov hAg
  | cons av rest ih =>
    simp only [existsAuxSat, Bool.or_eq_true]
    have hCov' : clauseVarsCovered fMap (rest ++ (av :: baseVars)) cids = true := by
      apply clauseVarsCovered_mono fMap ((av :: rest) ++ baseVars) (rest ++ (av :: baseVars)) _ cids hCov
      intro u hu
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hu ⊢
      rcases hu with rfl | hr | hb
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hr
      · exact Or.inr (Or.inr hb)
    have hAgNext : ∀ v ∈ av :: baseVars, setAssign assign av (x av) v = x v := by
      intro v hv
      unfold setAssign
      by_cases hveq : v = av
      · subst hveq; simp
      · have hb : (v == av) = false := beq_false_of_ne hveq
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        cases hv with
        | head => exact absurd rfl hveq
        | tail _ hmem => exact hAg v hmem
    have hSat := ih (setAssign assign av (x av)) (av :: baseVars) hCov' hAgNext
    cases hx : x av
    · rw [hx] at hSat; exact Or.inl hSat
    · rw [hx] at hSat; exact Or.inr hSat

private theorem allSubclustersSat_of_agrees (fMap : PosMap (Nat × Nat × Nat))
    (x assign : Nat → Bool)
    (hF : PosMap.All (fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) fMap)
    (baseVars : List Nat) (subs : List (List Nat × List Nat))
    (hCov : subclustersCovered fMap baseVars subs = true)
    (hAg : ∀ v ∈ baseVars, assign v = x v) :
    allSubclustersSat fMap assign subs = true := by
  induction subs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨cids, aux⟩
    simp only [subclustersCovered, allSubclustersSat, Bool.and_eq_true] at hCov ⊢
    exact ⟨existsAuxSat_of_agrees fMap x assign hF baseVars aux cids hCov.1 hAg, ih hCov.2⟩

private theorem subclustersCovered_mono (fMap : PosMap (Nat × Nat × Nat)) (l1 l2 : List Nat)
    (hsub : ∀ u, u ∈ l1 → u ∈ l2) (subs : List (List Nat × List Nat))
    (h : subclustersCovered fMap l1 subs = true) :
    subclustersCovered fMap l2 subs = true := by
  induction subs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨cids, aux⟩
    simp only [subclustersCovered, Bool.and_eq_true] at h ⊢
    refine ⟨clauseVarsCovered_mono fMap (aux ++ l1) (aux ++ l2) ?_ cids h.1, ih h.2⟩
    intro u hu
    simp only [List.mem_append] at hu ⊢
    rcases hu with ha | hl
    · exact Or.inl ha
    · exact Or.inr (hsub u hl)

private theorem checkCoreAll_sound (fMap : PosMap (Nat × Nat × Nat))
    (x : Nat → Bool)
    (hF : PosMap.All (fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) fMap)
    (subs : List (List Nat × List Nat))
    (eqVars : List Nat) (rhs : Bool)
    (constVars coreVars : List Nat) (assign : Nat → Bool)
    (hCheck : checkCoreAll fMap subs eqVars rhs coreVars assign = true)
    (hCov : subclustersCovered fMap (coreVars ++ constVars) subs = true)
    (hEqSub : varsSubset eqVars (coreVars ++ constVars) = true)
    (hAg : ∀ v ∈ constVars, assign v = x v) :
    evalF2 x eqVars = rhs := by
  induction coreVars generalizing constVars assign with
  | nil =>
    simp only [checkCoreAll] at hCheck
    have hSubSat := allSubclustersSat_of_agrees fMap x assign hF constVars subs hCov hAg
    rw [hSubSat] at hCheck
    simp only [↓reduceIte, beq_iff_eq] at hCheck
    have hEqAg : ∀ v ∈ eqVars, assign v = x v := by
      intro v hv
      have hmem := List.all_eq_true.mp hEqSub v hv
      exact hAg v (mem_of_contains_true hmem)
    rw [← evalF2_eq_of_agrees x assign eqVars hEqAg]
    exact hCheck
  | cons cv rest ih =>
    simp only [checkCoreAll, Bool.and_eq_true] at hCheck
    have hNext : checkCoreAll fMap subs eqVars rhs rest (setAssign assign cv (x cv)) = true := by
      cases x cv
      · exact hCheck.1
      · exact hCheck.2
    have hAgNext : ∀ v ∈ cv :: constVars, setAssign assign cv (x cv) v = x v := by
      intro v hv
      unfold setAssign
      by_cases hveq : v = cv
      · subst hveq; simp
      · have hb : (v == cv) = false := beq_false_of_ne hveq
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        cases hv with
        | head => exact absurd rfl hveq
        | tail _ hm => exact hAg v hm
    have hSubList : ∀ u, u ∈ (cv :: rest) ++ constVars → u ∈ rest ++ (cv :: constVars) := by
      intro u hu
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hu ⊢
      rcases hu with rfl | hr | hc
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hr
      · exact Or.inr (Or.inr hc)
    have hCovNext : subclustersCovered fMap (rest ++ cv :: constVars) subs = true :=
      subclustersCovered_mono fMap ((cv :: rest) ++ constVars) (rest ++ cv :: constVars) hSubList subs hCov
    have hEqNext : varsSubset eqVars (rest ++ cv :: constVars) = true := by
      unfold varsSubset at hEqSub ⊢
      rw [List.all_eq_true] at hEqSub ⊢
      intro u hu
      have hm := mem_of_contains_true (hEqSub u hu)
      simp only [List.contains_eq_mem, decide_eq_true_eq]
      exact hSubList u hm
    exact ih (cv :: constVars) (setAssign assign cv (x cv)) hNext hCovNext hEqNext hAgNext

private theorem applyConstRefs_agrees (f2Map : PosMap F2Constraint) (x assign : Nat → Bool)
    (hF2 : PosMap.All (SatisfiesF2 x) f2Map)
    (refs : List (Nat × Bool × Nat))
    (hCheck : checkConstRefs f2Map refs = true)
    (prev : List Nat) (hPrev : ∀ v ∈ prev, assign v = x v) :
    ∀ v ∈ (refs.map (fun r => r.1)) ++ prev, applyConstRefs refs assign v = x v := by
  induction refs generalizing assign prev with
  | nil => exact hPrev
  | cons hd tl ih =>
    rcases hd with ⟨u, val, lid⟩
    simp only [checkConstRefs] at hCheck
    cases hget : f2Map.get lid with
    | none => simp [hget] at hCheck
    | some c =>
      simp [hget] at hCheck
      rcases hCheck with ⟨⟨hvars, hrhs⟩, hrest⟩
      have hsat : SatisfiesF2 x c := PosMap.All_get hF2 hget
      have hxu : x u = val := by
        unfold SatisfiesF2 at hsat
        rw [hvars, hrhs] at hsat
        simpa [evalF2] using hsat
      have hAgNext : ∀ v ∈ u :: prev, setAssign assign u val v = x v := by
        intro v hv
        unfold setAssign
        by_cases hvu : v = u
        · subst hvu; simp [hxu]
        · have hb : (v == u) = false := beq_false_of_ne hvu
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          cases hv with
          | head => exact absurd rfl hvu
          | tail _ hm => exact hPrev v hm
      have hRec := ih (setAssign assign u val) hrest (u :: prev) hAgNext
      intro v hv
      apply hRec v
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hv ⊢
      rcases hv with rfl | htl | hp
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl htl
      · exact Or.inr (Or.inr hp)

/-! ## Quadratic Annihilator Map (`PosMap (PosMap (Nat × Nat))`) -/

def AnnihilatorHolds (x : Nat → Bool) (p : Nat × Nat) : Prop :=
  (x p.1 && x p.2) = false

def canonPair (u v : Nat) : Nat × Nat :=
  if u ≤ v then (u, v) else (v, u)

def hasAnn (annMap : PosMap (PosMap (Nat × Nat))) (u v : Nat) : Bool :=
  let p := canonPair u v
  match annMap.get p.1 with
  | some inner =>
    match inner.get p.2 with
    | some q => q == p
    | none => false
  | none => false

def setAnn (annMap : PosMap (PosMap (Nat × Nat))) (u v : Nat) : PosMap (PosMap (Nat × Nat)) :=
  let p := canonPair u v
  let inner := match annMap.get p.1 with | some m => m | none => .leaf
  annMap.set p.1 (inner.set p.2 p)

private theorem canonPair_comm_ann (x : Nat → Bool) (u v : Nat) :
    AnnihilatorHolds x (canonPair u v) ↔ (x u && x v) = false := by
  unfold canonPair AnnihilatorHolds
  split
  · simp
  · simp [Bool.and_comm]

theorem hasAnn_sound {x : Nat → Bool} {annMap : PosMap (PosMap (Nat × Nat))}
    (hAnn : PosMap.All (PosMap.All (AnnihilatorHolds x)) annMap)
    {u v : Nat} (hHas : hasAnn annMap u v = true) :
    (x u && x v) = false := by
  unfold hasAnn at hHas
  cases h1 : annMap.get (canonPair u v).1 with
  | none => simp [h1] at hHas
  | some inner =>
    simp only [h1] at hHas
    cases h2 : inner.get (canonPair u v).2 with
    | none => simp [h2] at hHas
    | some q =>
      simp only [h2, beq_iff_eq] at hHas
      have hInner : PosMap.All (AnnihilatorHolds x) inner := PosMap.All_get hAnn h1
      have hQ : AnnihilatorHolds x q := PosMap.All_get hInner h2
      rw [hHas] at hQ
      exact (canonPair_comm_ann x u v).mp hQ

theorem All_setAnn {x : Nat → Bool} {annMap : PosMap (PosMap (Nat × Nat))}
    (hAnn : PosMap.All (PosMap.All (AnnihilatorHolds x)) annMap)
    {u v : Nat} (hHold : (x u && x v) = false) :
    PosMap.All (PosMap.All (AnnihilatorHolds x)) (setAnn annMap u v) := by
  unfold setAnn
  have hP : AnnihilatorHolds x (canonPair u v) := (canonPair_comm_ann x u v).mpr hHold
  apply PosMap.All_set hAnn
  cases h1 : annMap.get (canonPair u v).1 with
  | none =>
    dsimp only
    exact PosMap.All_set trivial hP
  | some inner =>
    dsimp only
    exact PosMap.All_set (PosMap.All_get hAnn h1) hP

def isConstF2 (f2Map : PosMap F2Constraint) (id v : Nat) (val : Bool) : Bool :=
  match f2Map.get id with
  | some c => c.vars == [v] && c.rhs == val
  | none => false

def isPairEqF2 (f2Map : PosMap F2Constraint) (id u v : Nat) (rhs : Bool) : Bool :=
  match f2Map.get id with
  | some c => u != v && (c.vars == [u, v] || c.vars == [v, u]) && c.rhs == rhs
  | none => false

private theorem isConstF2_sound {x : Nat → Bool} {f2Map : PosMap F2Constraint}
    (hF2 : PosMap.All (SatisfiesF2 x) f2Map) {id v : Nat} {val : Bool}
    (h : isConstF2 f2Map id v val = true) :
    x v = val := by
  unfold isConstF2 at h
  cases hget : f2Map.get id with
  | none => simp [hget] at h
  | some c =>
    simp only [hget, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hvars, hrhs⟩
    have hsat := PosMap.All_get hF2 hget
    unfold SatisfiesF2 at hsat
    rw [hvars, hrhs] at hsat
    simpa [evalF2] using hsat

private theorem isPairEqF2_sound {x : Nat → Bool} {f2Map : PosMap F2Constraint}
    (hF2 : PosMap.All (SatisfiesF2 x) f2Map) {id u v : Nat} {rhs : Bool}
    (h : isPairEqF2 f2Map id u v rhs = true) :
    u ≠ v ∧ xor (x u) (x v) = rhs := by
  unfold isPairEqF2 at h
  cases hget : f2Map.get id with
  | none => simp [hget] at h
  | some c =>
    simp only [hget, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases h with ⟨⟨hne, hvars⟩, hrhs⟩
    have hsat := PosMap.All_get hF2 hget
    unfold SatisfiesF2 at hsat
    refine ⟨hne, ?_⟩
    rcases hvars with h1 | h2
    · rw [h1, hrhs] at hsat
      simpa [evalF2] using hsat
    · rw [h2, hrhs] at hsat
      have h' : xor (x v) (x u) = rhs := by simpa [evalF2] using hsat
      rwa [Bool.xor_comm] at h'

/-! ## Unified Proof Steps & Executable Verifier -/

/-- Unified proof steps mirroring all 24 `ProofStep` variants in `rust_layer2/src/verifier.rs`
    plus `.f2Contradiction`. -/
inductive UnifiedProofStep where
  | clauseF2Axiom (cIdx : Nat)
  | f2Xor (lhs rhs : Nat)
  | clauseAnnihilator (cIdx u v : Nat)
  | dupLiteralZero (cIdx v : Nat)
  | tripleLiteralContradiction (cIdx : Nat)
  | equivAnnihilatorZero (eqId u v : Nat)
  | constOneAnnihilator (constId u v : Nat)
  | constZeroAnnihilator (constId u v : Nat)
  | substAnnihilator (eqId u v w : Nat)
  | clauseMulAllZero (cIdx w : Nat)
  | deg3TransitivityAnnihilator (cIdx w cLit z : Nat)
  | negEquivClauseZero (cIdx eqId cLit : Nat)
  | localClusterF2
      (subclusters : List (List Nat × List Nat))
      (coreVars : List Nat)
      (constRefs : List (Nat × Bool × Nat))
      (eqVars : List Nat)
      (rhs : Bool)
  | integerClauseLift (cIdx : Nat) (isUpper : Bool)
  | integerBoxBound (v : Nat) (isUpper : Bool)
  | integerConstLift (constId v : Nat) (val : Bool) (isUpper : Bool)
  | integerEquivLift (eqId u v : Nat) (uMinusV : Bool)
  | unitOneForcesZero (cIdx constId u target : Nat)
  | unitTwoZerosForceOne (cIdx z1Id z2Id target : Nat)
  | unitAllZeroContradiction (cIdx z1Id z2Id z3Id : Nat)
  | unitTwoOnesContradiction (cIdx o1Id o2Id : Nat)
  | integerCut (parents : List (Nat × Int)) (divisor : Int)
  | f2Contradiction (lemmaId : Nat)
  | integerContradiction (rowId : Nat)
  | failedLiteralElim
      (v : Nat)
      (forcedVal : Bool)
      (rootConstRefs : List (Nat × Bool × Nat))
      (subSteps : List UnifiedProofStep)
  | integerAntiEquivLift (eqId u v : Nat) (isUpper : Bool)
  | integerAnnLift (u v : Nat)
  | integerCliqueLift (vars : List Nat)
  | zImpliedConstToF2 (parents : List (Nat × Int)) (v : Nat) (val : Bool)
  | zImpliedAnnToF2 (parents : List (Nat × Int)) (u v : Nat)
  | zImpliedEquivToF2
      (upParents loParents : List (Nat × Int))
      (u v : Nat) (rhs : Bool) (dUp dLo : Int)
  | zImpliedEqualityToF2
      (upParents loParents : List (Nat × Int))
      (coeffs : List (Int × Nat)) (k dUp dLo : Int)

mutual
  private def reprUnifiedProofStep : UnifiedProofStep → Nat → Std.Format
    | .clauseF2Axiom cIdx, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.clauseF2Axiom " ++ reprArg cIdx) prec
    | .f2Xor lhs rhs, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.f2Xor " ++ reprArg lhs ++ Std.Format.text " " ++ reprArg rhs) prec
    | .clauseAnnihilator cIdx u v, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.clauseAnnihilator " ++ reprArg cIdx ++ Std.Format.text " " ++ reprArg u ++ Std.Format.text " " ++ reprArg v) prec
    | .dupLiteralZero cIdx v, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.dupLiteralZero " ++ reprArg cIdx ++ Std.Format.text " " ++ reprArg v) prec
    | .tripleLiteralContradiction cIdx, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.tripleLiteralContradiction " ++ reprArg cIdx) prec
    | .equivAnnihilatorZero eqId u v, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.equivAnnihilatorZero " ++ reprArg eqId ++ Std.Format.text " " ++ reprArg u ++ Std.Format.text " " ++ reprArg v) prec
    | .constOneAnnihilator constId u v, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.constOneAnnihilator " ++ reprArg constId ++ Std.Format.text " " ++ reprArg u ++ Std.Format.text " " ++ reprArg v) prec
    | .constZeroAnnihilator constId u v, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.constZeroAnnihilator " ++ reprArg constId ++ Std.Format.text " " ++ reprArg u ++ Std.Format.text " " ++ reprArg v) prec
    | .substAnnihilator eqId u v w, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.substAnnihilator " ++ reprArg eqId ++ Std.Format.text " " ++ reprArg u ++ Std.Format.text " " ++ reprArg v ++ Std.Format.text " " ++ reprArg w) prec
    | .clauseMulAllZero cIdx w, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.clauseMulAllZero " ++ reprArg cIdx ++ Std.Format.text " " ++ reprArg w) prec
    | .deg3TransitivityAnnihilator cIdx w cLit z, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.deg3TransitivityAnnihilator " ++ reprArg cIdx ++ Std.Format.text " " ++ reprArg w ++ Std.Format.text " " ++ reprArg cLit ++ Std.Format.text " " ++ reprArg z) prec
    | .negEquivClauseZero cIdx eqId cLit, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.negEquivClauseZero " ++ reprArg cIdx ++ Std.Format.text " " ++ reprArg eqId ++ Std.Format.text " " ++ reprArg cLit) prec
    | .localClusterF2 subclusters coreVars constRefs eqVars rhs, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.localClusterF2 " ++ reprArg subclusters ++ Std.Format.text " " ++ reprArg coreVars ++ Std.Format.text " " ++ reprArg constRefs ++ Std.Format.text " " ++ reprArg eqVars ++ Std.Format.text " " ++ reprArg rhs) prec
    | .integerClauseLift cIdx isUpper, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.integerClauseLift " ++ reprArg cIdx ++ Std.Format.text " " ++ reprArg isUpper) prec
    | .integerBoxBound v isUpper, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.integerBoxBound " ++ reprArg v ++ Std.Format.text " " ++ reprArg isUpper) prec
    | .integerConstLift constId v val isUpper, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.integerConstLift " ++ reprArg constId ++ Std.Format.text " " ++ reprArg v ++ Std.Format.text " " ++ reprArg val ++ Std.Format.text " " ++ reprArg isUpper) prec
    | .integerEquivLift eqId u v uMinusV, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.integerEquivLift " ++ reprArg eqId ++ Std.Format.text " " ++ reprArg u ++ Std.Format.text " " ++ reprArg v ++ Std.Format.text " " ++ reprArg uMinusV) prec
    | .unitOneForcesZero cIdx constId u target, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.unitOneForcesZero " ++ reprArg cIdx ++ Std.Format.text " " ++ reprArg constId ++ Std.Format.text " " ++ reprArg u ++ Std.Format.text " " ++ reprArg target) prec
    | .unitTwoZerosForceOne cIdx z1Id z2Id target, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.unitTwoZerosForceOne " ++ reprArg cIdx ++ Std.Format.text " " ++ reprArg z1Id ++ Std.Format.text " " ++ reprArg z2Id ++ Std.Format.text " " ++ reprArg target) prec
    | .unitAllZeroContradiction cIdx z1Id z2Id z3Id, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.unitAllZeroContradiction " ++ reprArg cIdx ++ Std.Format.text " " ++ reprArg z1Id ++ Std.Format.text " " ++ reprArg z2Id ++ Std.Format.text " " ++ reprArg z3Id) prec
    | .unitTwoOnesContradiction cIdx o1Id o2Id, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.unitTwoOnesContradiction " ++ reprArg cIdx ++ Std.Format.text " " ++ reprArg o1Id ++ Std.Format.text " " ++ reprArg o2Id) prec
    | .integerCut parents divisor, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.integerCut " ++ reprArg parents ++ Std.Format.text " " ++ reprArg divisor) prec
    | .f2Contradiction lemmaId, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.f2Contradiction " ++ reprArg lemmaId) prec
    | .integerContradiction rowId, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.integerContradiction " ++ reprArg rowId) prec
    | .failedLiteralElim v forcedVal rootConstRefs subSteps, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.failedLiteralElim " ++ reprArg v ++ Std.Format.text " " ++ reprArg forcedVal ++ Std.Format.text " " ++ reprArg rootConstRefs ++ Std.Format.text " [" ++ reprUnifiedProofStepListAux subSteps ++ Std.Format.text "]") prec
    | .integerAntiEquivLift eqId u v isUpper, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.integerAntiEquivLift " ++ reprArg eqId ++ Std.Format.text " " ++ reprArg u ++ Std.Format.text " " ++ reprArg v ++ Std.Format.text " " ++ reprArg isUpper) prec
    | .integerAnnLift u v, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.integerAnnLift " ++ reprArg u ++ Std.Format.text " " ++ reprArg v) prec
    | .integerCliqueLift vars, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.integerCliqueLift " ++ reprArg vars) prec
    | .zImpliedConstToF2 parents v val, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.zImpliedConstToF2 " ++ reprArg parents ++ Std.Format.text " " ++ reprArg v ++ Std.Format.text " " ++ reprArg val) prec
    | .zImpliedAnnToF2 parents u v, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.zImpliedAnnToF2 " ++ reprArg parents ++ Std.Format.text " " ++ reprArg u ++ Std.Format.text " " ++ reprArg v) prec
    | .zImpliedEquivToF2 upParents loParents u v rhs dUp dLo, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.zImpliedEquivToF2 " ++ reprArg upParents ++ Std.Format.text " " ++ reprArg loParents ++ Std.Format.text " " ++ reprArg u ++ Std.Format.text " " ++ reprArg v ++ Std.Format.text " " ++ reprArg rhs ++ Std.Format.text " " ++ reprArg dUp ++ Std.Format.text " " ++ reprArg dLo) prec
    | .zImpliedEqualityToF2 upParents loParents coeffs k dUp dLo, prec =>
      Repr.addAppParen (Std.Format.text "Monotone1in3.UnifiedProofStep.zImpliedEqualityToF2 " ++ reprArg upParents ++ Std.Format.text " " ++ reprArg loParents ++ Std.Format.text " " ++ reprArg coeffs ++ Std.Format.text " " ++ reprArg k ++ Std.Format.text " " ++ reprArg dUp ++ Std.Format.text " " ++ reprArg dLo) prec
  termination_by step _ => sizeOf step

  private def reprUnifiedProofStepListAux : List UnifiedProofStep → Std.Format
    | [] => .nil
    | s :: [] => reprUnifiedProofStep s 0
    | s :: ss => reprUnifiedProofStep s 0 ++ Std.Format.text ", " ++ reprUnifiedProofStepListAux ss
  termination_by xs => sizeOf xs
end

instance : Repr UnifiedProofStep where
  reprPrec := reprUnifiedProofStep

/-- Checker state using O(log N) `PosMap` stores for F_2 lemmas, Z-linear inequalities,
    and quadratic annihilators `x_u * x_v = 0`. -/
structure VerifierState where
  f2Map : PosMap F2Constraint := .leaf
  f2Count : Nat := 0
  intMap : PosMap IntLinearIneq := .leaf
  intCount : Nat := 0
  annMap : PosMap (PosMap (Nat × Nat)) := .leaf
  refuted : Bool := false

def VerifierState.pushF2 (st : VerifierState) (c : F2Constraint) : VerifierState :=
  { st with f2Map := st.f2Map.set st.f2Count c, f2Count := st.f2Count + 1 }

def VerifierState.pushInt (st : VerifierState) (r : IntLinearIneq) : VerifierState :=
  { st with intMap := st.intMap.set st.intCount r, intCount := st.intCount + 1 }

def VerifierState.pushAnn (st : VerifierState) (u v : Nat) : VerifierState :=
  { st with annMap := setAnn st.annMap u v }

def pushConstRefs : VerifierState → List (Nat × Bool × Nat) → VerifierState
  | st, [] => st
  | st, (rv, rval, _) :: rest => pushConstRefs (st.pushF2 ⟨[rv], rval⟩) rest

/-- Resolve parent `(rowId, multiplier)` references against `intMap`, verifying `mult ≥ 0`. -/
def resolveParents (intMap : PosMap IntLinearIneq) :
    List (Nat × Int) → Option (List (Int × IntLinearIneq))
  | [] => some []
  | (rid, mult) :: rest =>
    if mult < 0 then
      none
    else
      match intMap.get rid, resolveParents intMap rest with
      | some row, some tail => some ((mult, row) :: tail)
      | _, _ => none

theorem resolveParents_sound (x : Nat → Bool) (intMap : PosMap IntLinearIneq)
    (hRows : PosMap.All (SatisfiesIntIneq x) intMap)
    (parents : List (Nat × Int)) (resolved : List (Int × IntLinearIneq))
    (hRes : resolveParents intMap parents = some resolved) :
    (∀ t ∈ resolved, 0 ≤ t.1) ∧ (∀ t ∈ resolved, SatisfiesIntIneq x t.2) := by
  induction parents generalizing resolved with
  | nil =>
    simp [resolveParents] at hRes
    subst hRes
    constructor <;> (intro _ h; cases h)
  | cons hd tl ih =>
    rcases hd with ⟨rid, mult⟩
    simp only [resolveParents] at hRes
    split at hRes
    · cases hRes
    · rename_i hge
      cases hget : intMap.get rid with
      | none => simp [hget] at hRes
      | some row =>
        cases htail : resolveParents intMap tl with
        | none => simp [hget, htail] at hRes
        | some restRes =>
          simp [hget, htail] at hRes
          subst hRes
          have h_ih := ih restRes htail
          refine ⟨?_, ?_⟩
          · intro t ht
            cases ht with
            | head => omega
            | tail _ hmem => exact h_ih.1 t hmem
          · intro t ht
            cases ht with
            | head => exact PosMap.All_get hRows hget
            | tail _ hmem => exact h_ih.2 t hmem

/-- Check pairwise distinctness and verified quadratic annihilators for all pairs in `vars`. -/
def allPairsAnn (annMap : PosMap (PosMap (Nat × Nat))) : List Nat → Bool
  | [] => true
  | u :: rest =>
    rest.all (fun v => u != v && hasAnn annMap u v) && allPairsAnn annMap rest

private theorem allPairsAnn_sound {x : Nat → Bool} {annMap : PosMap (PosMap (Nat × Nat))}
    (hAnn : PosMap.All (PosMap.All (AnnihilatorHolds x)) annMap)
    (vars : List Nat) (hClique : allPairsAnn annMap vars = true) :
    evalLin x (vars.map (fun v => (1, v))) ≤ 1 := by
  induction vars with
  | nil => simp [evalLin]
  | cons u rest ih =>
    simp only [allPairsAnn, Bool.and_eq_true] at hClique
    rcases hClique with ⟨hHead, hTail⟩
    have ihRest := ih hTail
    simp only [List.map_cons, evalLin]
    cases hxu : x u with
    | false =>
      simp
      omega
    | true =>
      have hAllFalse : ∀ w ∈ rest, x w = false := by
        intro w hw
        have hpair := List.all_eq_true.mp hHead w hw
        simp only [Bool.and_eq_true] at hpair
        have hHold := hasAnn_sound hAnn hpair.2
        cases hxw : x w <;> simp_all
      have hRestZero : ∀ l : List Nat, (∀ w ∈ l, x w = false) →
          evalLin x (l.map (fun v => (1, v))) = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons w ws ihw =>
          have hxw := hl w List.mem_cons_self
          simp [evalLin, hxw, bitInt]
          exact ihw (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      rw [hRestZero rest hAllFalse]
      simp

theorem evalLin_neg (x : Nat → Bool) (l : List (Int × Nat)) :
    evalLin x (l.map (fun (c, v) => (-c, v))) = -evalLin x l := by
  induction l with
  | nil => simp [evalLin]
  | cons hd rest ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.map_cons, evalLin, ih]
    cases hxv : x v <;> simp <;> omega

/-- Order-independent exact linear-form equality via coefficient cancellation. -/
def coeffsEq (a b : List (Int × Nat)) : Bool :=
  (simplifyCoeffs (a ++ b.map (fun (c, v) => (-c, v)))).isEmpty

theorem coeffsEq_sound (x : Nat → Bool) {a b : List (Int × Nat)}
    (h : coeffsEq a b = true) :
    evalLin x a = evalLin x b := by
  unfold coeffsEq at h
  cases hsim : simplifyCoeffs (a ++ b.map (fun (c, v) => (-c, v))) with
  | nil =>
    have hev := evalLin_simplifyCoeffs x (a ++ b.map (fun (c, v) => (-c, v)))
    rw [hsim, evalLin, evalLin_append, evalLin_neg] at hev
    omega
  | cons _ _ =>
    simp [hsim] at h

private theorem int_lt_of_mul_lt_left {d a b : Int} (hd : 0 < d) (h : d * a < d * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := by omega
    have hmul : d * b ≤ d * a := Int.mul_le_mul_of_nonneg_left hle (by omega)
    omega

private theorem int_mul_neg_eq (a b : Int) : (-a) * b = a * (-b) := by
  have h1 : a * b + (-a) * b = 0 := by
    rw [← Int.add_mul]
    have hz : a + -a = 0 := by omega
    rw [hz, Int.mul_comm 0 b, Int.mul_zero]
  have h2 : a * b + a * (-b) = 0 := by
    rw [← Int.mul_add]
    have hz : b + -b = 0 := by omega
    rw [hz, Int.mul_zero]
  omega

/-- Extract odd-coefficient variable support (mod 2) for `ZImpliedEqualityToF2`. -/
def oddParityVars : List (Int × Nat) → List Nat
  | [] => []
  | (c, v) :: rest =>
    if c % 2 == 0 then oddParityVars rest
    else toggleVar v (oddParityVars rest)

theorem evalF2_oddParityVars (x : Nat → Bool) (l : List (Int × Nat)) :
    bitInt (evalF2 x (oddParityVars l)) = evalLin x l % 2 := by
  induction l with
  | nil => simp [oddParityVars, evalF2, evalLin]
  | cons hd rest ih =>
    rcases hd with ⟨c, v⟩
    simp only [oddParityVars, evalLin]
    by_cases hcz : c % 2 = 0
    · have hbeq : (c % 2 == 0) = true := beq_iff_eq.mpr hcz
      simp only [hbeq, ↓reduceIte]
      rw [ih]
      cases hxv : x v
      · simp
      · simp; omega
    · have hbeq : (c % 2 == 0) = false := beq_false_of_ne hcz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [evalF2_toggleVar]
      cases hxv : x v
      · simpa [bitInt] using ih
      · cases hev : evalF2 x (oddParityVars rest)
        · simp [hev] at ih ⊢; omega
        · simp [hev] at ih ⊢; omega

/-- Check a single depth-1 Module-1 proof step (or `.f2Contradiction`), returning updated
    `VerifierState` or `none` on error or disallowed nested/integer/cluster/const-zero step. -/
def checkSubStep (fMap : PosMap (Nat × Nat × Nat)) (st : VerifierState) (step : UnifiedProofStep) :
    Option VerifierState :=
  match step with
  | .clauseF2Axiom cIdx =>
    match fMap.get cIdx with
    | none => none
    | some (a, b, c) =>
      some (st.pushF2 ⟨f2XorReduce [a, b] [c], true⟩)
  | .f2Xor lhs rhs =>
    match st.f2Map.get lhs, st.f2Map.get rhs with
    | some c1, some c2 =>
      some (st.pushF2 ⟨f2XorReduce c1.vars c2.vars, xor c1.rhs c2.rhs⟩)
    | _, _ => none
  | .clauseAnnihilator cIdx u v =>
    match fMap.get cIdx with
    | some (a, b, c) =>
      if u != v && (a == u || b == u || c == u) && (a == v || b == v || c == v) then
        some (st.pushAnn u v)
      else none
    | none => none
  | .dupLiteralZero cIdx v =>
    match fMap.get cIdx with
    | some (a, b, c) =>
      if (a == v && b == v) || (a == v && c == v) || (b == v && c == v) then
        some (st.pushF2 ⟨[v], false⟩)
      else none
    | none => none
  | .tripleLiteralContradiction cIdx =>
    match fMap.get cIdx with
    | some (a, b, c) =>
      if a == b && b == c then
        some { st.pushF2 ⟨[], true⟩ with refuted := true }
      else none
    | none => none
  | .equivAnnihilatorZero eqId u v =>
    if isPairEqF2 st.f2Map eqId u v false && hasAnn st.annMap u v then
      some (st.pushF2 ⟨[u], false⟩)
    else none
  | .constOneAnnihilator constId u v =>
    if isConstF2 st.f2Map constId u true && hasAnn st.annMap u v then
      some (st.pushF2 ⟨[v], false⟩)
    else none
  | .substAnnihilator eqId u v w =>
    if isPairEqF2 st.f2Map eqId u v false && hasAnn st.annMap u w then
      some (st.pushAnn v w)
    else none
  | .clauseMulAllZero cIdx w =>
    match fMap.get cIdx with
    | some (a, b, c) =>
      if hasAnn st.annMap w a && hasAnn st.annMap w b && hasAnn st.annMap w c then
        some (st.pushF2 ⟨[w], false⟩)
      else none
    | none => none
  | .deg3TransitivityAnnihilator cIdx w cLit z =>
    match fMap.get cIdx with
    | some (a, b, c) =>
      if (a == cLit || b == cLit || c == cLit) &&
         (a == cLit || hasAnn st.annMap w a) &&
         (b == cLit || hasAnn st.annMap w b) &&
         (c == cLit || hasAnn st.annMap w c) &&
         hasAnn st.annMap cLit z then
        some (st.pushAnn w z)
      else none
    | none => none
  | .negEquivClauseZero cIdx eqId cLit =>
    match fMap.get cIdx with
    | some (a, b, c) =>
      let ok :=
        if a == cLit then isPairEqF2 st.f2Map eqId b c true
        else if b == cLit then isPairEqF2 st.f2Map eqId a c true
        else if c == cLit then isPairEqF2 st.f2Map eqId a b true
        else false
      if ok then some (st.pushF2 ⟨[cLit], false⟩) else none
    | none => none
  | .unitOneForcesZero cIdx constId u target =>
    match fMap.get cIdx, st.f2Map.get constId with
    | some (a, b, c), some lc =>
      if lc.vars == [u] && lc.rhs == true && u != target &&
         (a == u || b == u || c == u) && (a == target || b == target || c == target) then
        some (st.pushF2 ⟨[target], false⟩)
      else none
    | _, _ => none
  | .unitTwoZerosForceOne cIdx z1Id z2Id target =>
    match fMap.get cIdx, st.f2Map.get z1Id, st.f2Map.get z2Id with
    | some (a, b, c), some l1, some l2 =>
      let ok :=
        (a == target && ((l1.vars == [b] && l2.vars == [c]) || (l1.vars == [c] && l2.vars == [b]))) ||
        (b == target && ((l1.vars == [a] && l2.vars == [c]) || (l1.vars == [c] && l2.vars == [a]))) ||
        (c == target && ((l1.vars == [a] && l2.vars == [b]) || (l1.vars == [b] && l2.vars == [a])))
      if ok && l1.rhs == false && l2.rhs == false then
        some (st.pushF2 ⟨[target], true⟩)
      else none
    | _, _, _ => none
  | .unitAllZeroContradiction cIdx z1Id z2Id z3Id =>
    match fMap.get cIdx with
    | some (a, b, c) =>
      if isConstF2 st.f2Map z1Id a false &&
         isConstF2 st.f2Map z2Id b false &&
         isConstF2 st.f2Map z3Id c false then
        some { st.pushF2 ⟨[], true⟩ with refuted := true }
      else none
    | none => none
  | .unitTwoOnesContradiction cIdx o1Id o2Id =>
    match fMap.get cIdx with
    | some (a, b, c) =>
      let isOne (v : Nat) : Bool :=
        isConstF2 st.f2Map o1Id v true || isConstF2 st.f2Map o2Id v true
      if 2 ≤ bit (isOne a) + bit (isOne b) + bit (isOne c) then
        some { st.pushF2 ⟨[], true⟩ with refuted := true }
      else none
    | none => none
  | .f2Contradiction lemmaId =>
    match st.f2Map.get lemmaId with
    | some c =>
      if c.vars.isEmpty && c.rhs == true then
        some { st with refuted := true }
      else none
    | none => none
  | _ => none

/-- Run the depth-1 subproof checker over a sequence of steps. -/
def checkSubSteps (fMap : PosMap (Nat × Nat × Nat)) :
    VerifierState → List UnifiedProofStep → Option VerifierState
  | st, [] => some st
  | st, s :: rest =>
    match checkSubStep fMap st s with
    | none => none
    | some st' => checkSubSteps fMap st' rest

/-- Check a single root `UnifiedProofStep`, returning updated `VerifierState` or `none` on error. -/
def checkStep (fMap : PosMap (Nat × Nat × Nat)) (st : VerifierState) (step : UnifiedProofStep) :
    Option VerifierState :=
  match step with
  | .constZeroAnnihilator constId u v =>
    if isConstF2 st.f2Map constId u false then
      some (st.pushAnn u v)
    else none
  | .localClusterF2 subclusters coreVars constRefs eqVars rhs =>
    let constVars := constRefs.map (fun r => r.1)
    let initAssign := applyConstRefs constRefs (fun _ => false)
    if checkConstRefs st.f2Map constRefs
        && subclustersCovered fMap (coreVars ++ constVars) subclusters
        && varsSubset eqVars (coreVars ++ constVars)
        && checkCoreAll fMap subclusters eqVars rhs coreVars initAssign then
      some (st.pushF2 ⟨eqVars, rhs⟩)
    else
      none
  | .integerClauseLift cIdx isUpper =>
    match fMap.get cIdx with
    | none => none
    | some (a, b, c) =>
      let row : IntLinearIneq :=
        if isUpper then ⟨[(1, a), (1, b), (1, c)], 1⟩
        else ⟨[(-1, a), (-1, b), (-1, c)], -1⟩
      some (st.pushInt row)
  | .integerBoxBound v isUpper =>
    let row : IntLinearIneq :=
      if isUpper then ⟨[(1, v)], 1⟩ else ⟨[(-1, v)], 0⟩
    some (st.pushInt row)
  | .integerConstLift constId v val isUpper =>
    match st.f2Map.get constId with
    | some c =>
      if c.vars == [v] && c.rhs == val then
        let row : IntLinearIneq :=
          if isUpper then ⟨[(1, v)], bitInt val⟩
          else ⟨[(-1, v)], -(bitInt val)⟩
        some (st.pushInt row)
      else none
    | none => none
  | .integerEquivLift eqId u v uMinusV =>
    match st.f2Map.get eqId with
    | some c =>
      if (c.vars == [u, v] || c.vars == [v, u]) && c.rhs == false then
        let row : IntLinearIneq :=
          if uMinusV then ⟨[(1, u), (-1, v)], 0⟩
          else ⟨[(1, v), (-1, u)], 0⟩
        some (st.pushInt row)
      else none
    | none => none
  | .integerCut parents divisor =>
    if divisor ≤ 0 then
      none
    else
      match resolveParents st.intMap parents with
      | none => none
      | some terms =>
        let raw := linComb terms
        let simpCoeffs := simplifyCoeffs raw.coeffs
        if simpCoeffs.all (fun p => p.1 % divisor == 0) then
          let cutRow : IntLinearIneq :=
            ⟨simpCoeffs.map (fun (c, v) => (c / divisor, v)), raw.rhs / divisor⟩
          some (st.pushInt cutRow)
        else
          none
  | .integerContradiction rowId =>
    match st.intMap.get rowId with
    | some row =>
      if row.coeffs.isEmpty && row.rhs < 0 then
        some { st with refuted := true }
      else none
    | none => none
  | .failedLiteralElim v forcedVal rootConstRefs subSteps =>
    if checkConstRefs st.f2Map rootConstRefs then
      let subInit := pushConstRefs (({} : VerifierState).pushF2 ⟨[v], !forcedVal⟩) rootConstRefs
      match checkSubSteps fMap subInit subSteps with
      | some subEnd =>
        if subEnd.refuted then
          some (st.pushF2 ⟨[v], forcedVal⟩)
        else
          none
      | none => none
    else
      none
  | .integerAntiEquivLift eqId u v isUpper =>
    if isPairEqF2 st.f2Map eqId u v true then
      let row : IntLinearIneq :=
        if isUpper then ⟨[(1, u), (1, v)], 1⟩
        else ⟨[(-1, u), (-1, v)], -1⟩
      some (st.pushInt row)
    else none
  | .integerAnnLift u v =>
    if u != v && hasAnn st.annMap u v then
      some (st.pushInt ⟨[(1, u), (1, v)], 1⟩)
    else none
  | .integerCliqueLift vars =>
    if !vars.isEmpty && allPairsAnn st.annMap vars then
      some (st.pushInt ⟨vars.map (fun v => (1, v)), 1⟩)
    else none
  | .zImpliedConstToF2 parents v val =>
    if parents.isEmpty then none
    else
      match resolveParents st.intMap parents with
      | none => none
      | some terms =>
        match simplifyCoeffs (linComb terms).coeffs with
        | [(c, w)] =>
          if w == v then
            if val then
              if c < 0 ∧ (linComb terms).rhs < 0 then some (st.pushF2 ⟨[v], true⟩) else none
            else
              if 0 < c ∧ (linComb terms).rhs < c then some (st.pushF2 ⟨[v], false⟩) else none
          else none
        | _ => none
  | .zImpliedAnnToF2 parents u v =>
    if u == v || parents.isEmpty then none
    else
      match resolveParents st.intMap parents with
      | none => none
      | some terms =>
        match simplifyCoeffs (linComb terms).coeffs with
        | [(c1, w1), (c2, w2)] =>
          if (w1 == u && w2 == v) || (w1 == v && w2 == u) then
            if 0 < c1 ∧ 0 < c2 ∧ (linComb terms).rhs < c1 + c2 then
              some (st.pushAnn u v)
            else none
          else none
        | _ => none
  | .zImpliedEquivToF2 upParents loParents u v rhs dUp dLo =>
    if u == v || upParents.isEmpty || loParents.isEmpty then none
    else if dUp ≤ 0 ∨ dLo ≤ 0 then none
    else
      match resolveParents st.intMap upParents, resolveParents st.intMap loParents with
      | some upTerms, some loTerms =>
        if rhs then
          if coeffsEq (linComb upTerms).coeffs [(dUp, u), (dUp, v)] &&
             coeffsEq (linComb loTerms).coeffs [(-dLo, u), (-dLo, v)] then
            if (linComb upTerms).rhs < 2 * dUp ∧ (linComb loTerms).rhs < 0 then
              some (st.pushF2 ⟨[u, v], true⟩)
            else none
          else none
        else
          if coeffsEq (linComb upTerms).coeffs [(dUp, u), (-dUp, v)] &&
             coeffsEq (linComb loTerms).coeffs [(-dLo, u), (dLo, v)] then
            if (linComb upTerms).rhs < dUp ∧ (linComb loTerms).rhs < dLo then
              some (st.pushF2 ⟨[u, v], false⟩)
            else none
          else none
      | _, _ => none
  | .zImpliedEqualityToF2 upParents loParents coeffs k dUp dLo =>
    if dUp ≤ 0 ∨ dLo ≤ 0 then none
    else
      match resolveParents st.intMap upParents, resolveParents st.intMap loParents with
      | some upTerms, some loTerms =>
        if coeffsEq (linComb upTerms).coeffs (coeffs.map (fun (c, v) => (dUp * c, v))) &&
           coeffsEq (linComb loTerms).coeffs (coeffs.map (fun (c, v) => ((-dLo) * c, v))) then
          if (linComb upTerms).rhs < dUp * (k + 1) ∧ (linComb loTerms).rhs < dLo * (-k + 1) then
            some (st.pushF2 ⟨oddParityVars coeffs, k % 2 == 1⟩)
          else none
        else none
      | _, _ => none
  | _ => checkSubStep fMap st step

/-- Run the verifier over a sequence of proof steps. -/
def checkSteps (fMap : PosMap (Nat × Nat × Nat)) :
    VerifierState → List UnifiedProofStep → Option VerifierState
  | st, [] => some st
  | st, s :: rest =>
    match checkStep fMap st s with
    | none => none
    | some st' => checkSteps fMap st' rest

/-- Top-level executable certificate verifier mirroring `rust_layer2::verifier::verify_unsat_certificate`. -/
def verifyCertificate (F : Formula1in3) (cert : List UnifiedProofStep) : Bool :=
  match checkSteps (PosMap.fromList F) {} cert with
  | some st => st.refuted
  | none => false

/-- Semantic invariant preserved across every step of `checkSubStep` and `checkStep`. -/
def StateSound (x : Nat → Bool) (st : VerifierState) : Prop :=
  PosMap.All (SatisfiesF2 x) st.f2Map ∧
  PosMap.All (SatisfiesIntIneq x) st.intMap ∧
  PosMap.All (PosMap.All (AnnihilatorHolds x)) st.annMap ∧
  (st.refuted = true → False)

theorem checkSubStep_sound (fMap : PosMap (Nat × Nat × Nat)) (x : Nat → Bool)
    (hF : PosMap.All (fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) fMap)
    (st st' : VerifierState) (step : UnifiedProofStep)
    (hInv : StateSound x st)
    (hStep : checkSubStep fMap st step = some st') :
    StateSound x st' := by
  rcases hInv with ⟨hF2, hInt, hAnn, hRef⟩
  cases step with
  | clauseF2Axiom cIdx =>
    simp only [checkSubStep] at hStep
    cases hget : fMap.get cIdx with
    | none => simp [hget] at hStep
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      simp [hget] at hStep
      subst hStep
      refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
      have hcl : Clause1in3 x a b c := PosMap.All_get (P := fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) hF hget
      exact clause_to_f2_sound x a b c hcl
  | f2Xor lhs rhs =>
    simp only [checkSubStep] at hStep
    cases h1 : st.f2Map.get lhs with
    | none => simp [h1] at hStep
    | some c1 =>
      cases h2 : st.f2Map.get rhs with
      | none => simp [h1, h2] at hStep
      | some c2 =>
        simp [h1, h2] at hStep
        subst hStep
        refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
        exact f2_xor_reduce_sound x c1 c2 (PosMap.All_get hF2 h1) (PosMap.All_get hF2 h2)
  | clauseAnnihilator cIdx u v =>
    simp only [checkSubStep] at hStep
    cases hget : fMap.get cIdx with
    | none => simp [hget] at hStep
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      simp only [hget] at hStep
      split at hStep
      · rename_i hcond
        simp only [Option.some.injEq] at hStep
        subst hStep
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hcond
        rcases hcond with ⟨⟨hne, hu⟩, hv⟩
        have hcl : Clause1in3 x a b c :=
          PosMap.All_get (P := fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) hF hget
        refine ⟨hF2, hInt, All_setAnn hAnn ?_, hRef⟩
        unfold Clause1in3 bit at hcl
        cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
          rcases hu with (rfl | rfl) | rfl <;> rcases hv with (rfl | rfl) | rfl <;>
          simp_all
      · cases hStep
  | dupLiteralZero cIdx v =>
    simp only [checkSubStep] at hStep
    cases hget : fMap.get cIdx with
    | none => simp [hget] at hStep
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      simp [hget] at hStep
      rcases hStep with ⟨hdup, rfl⟩
      refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
      have hcl : Clause1in3 x a b c := PosMap.All_get (P := fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) hF hget
      unfold SatisfiesF2 evalF2
      unfold Clause1in3 at hcl
      rcases hdup with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · cases hb : x b <;> cases hc : x c <;> simp [evalF2, hb, hc] at hcl ⊢
      · cases hc : x c <;> cases hb : x b <;> simp [evalF2, hc, hb] at hcl ⊢
      · cases hc : x c <;> cases ha : x a <;> simp [evalF2, hc, ha] at hcl ⊢
  | tripleLiteralContradiction cIdx =>
    simp only [checkSubStep] at hStep
    cases hget : fMap.get cIdx with
    | none => simp [hget] at hStep
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      simp [hget] at hStep
      rcases hStep with ⟨⟨rfl, rfl⟩, _⟩
      have hcl : Clause1in3 x a a a := PosMap.All_get (P := fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) hF hget
      exact False.elim (clause_triple_literal_false x a hcl)
  | equivAnnihilatorZero eqId u v =>
    simp only [checkSubStep] at hStep
    split at hStep
    · rename_i hcond
      simp only [Option.some.injEq] at hStep
      subst hStep
      simp only [Bool.and_eq_true] at hcond
      have ⟨_, heq⟩ := isPairEqF2_sound hF2 hcond.1
      have hann := hasAnn_sound hAnn hcond.2
      refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
      unfold SatisfiesF2
      simp only [evalF2, Bool.xor_false]
      cases hxu : x u <;> cases hxv : x v <;> simp_all
    · cases hStep
  | constOneAnnihilator constId u v =>
    simp only [checkSubStep] at hStep
    split at hStep
    · rename_i hcond
      simp only [Option.some.injEq] at hStep
      subst hStep
      simp only [Bool.and_eq_true] at hcond
      have hxu := isConstF2_sound hF2 hcond.1
      have hann := hasAnn_sound hAnn hcond.2
      refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
      unfold SatisfiesF2
      simp only [evalF2, Bool.xor_false]
      cases hxv : x v <;> simp_all
    · cases hStep
  | substAnnihilator eqId u v w =>
    simp only [checkSubStep] at hStep
    split at hStep
    · rename_i hcond
      simp only [Option.some.injEq] at hStep
      subst hStep
      simp only [Bool.and_eq_true] at hcond
      have ⟨_, heq⟩ := isPairEqF2_sound hF2 hcond.1
      have hann := hasAnn_sound hAnn hcond.2
      refine ⟨hF2, hInt, All_setAnn hAnn ?_, hRef⟩
      cases hxu : x u <;> cases hxv : x v <;> cases hxw : x w <;> simp_all
    · cases hStep
  | clauseMulAllZero cIdx w =>
    simp only [checkSubStep] at hStep
    cases hget : fMap.get cIdx with
    | none => simp [hget] at hStep
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      simp only [hget] at hStep
      split at hStep
      · rename_i hcond
        simp only [Option.some.injEq] at hStep
        subst hStep
        simp only [Bool.and_eq_true] at hcond
        have ha := hasAnn_sound hAnn hcond.1.1
        have hb := hasAnn_sound hAnn hcond.1.2
        have hc := hasAnn_sound hAnn hcond.2
        have hcl : Clause1in3 x a b c :=
          PosMap.All_get (P := fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) hF hget
        refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
        unfold SatisfiesF2
        simp only [evalF2, Bool.xor_false]
        unfold Clause1in3 bit at hcl
        cases hxw : x w <;> cases hxa : x a <;> cases hxb : x b <;> cases hxc : x c <;> simp_all
      · cases hStep
  | deg3TransitivityAnnihilator cIdx w cLit z =>
    simp only [checkSubStep] at hStep
    cases hget : fMap.get cIdx with
    | none => simp [hget] at hStep
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      simp only [hget] at hStep
      split at hStep
      · rename_i hcond
        simp only [Option.some.injEq] at hStep
        subst hStep
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨_, ha⟩, hb⟩, hc⟩, hz⟩
        have hcl : Clause1in3 x a b c :=
          PosMap.All_get (P := fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) hF hget
        have hcz := hasAnn_sound hAnn hz
        refine ⟨hF2, hInt, All_setAnn hAnn ?_, hRef⟩
        cases hxw : x w with
        | false => simp
        | true =>
          cases hxz : x z with
          | false => simp
          | true =>
            have hxc : x cLit = false := by cases h1 : x cLit <;> simp_all
            have hxa : x a = false := by
              rcases ha with rfl | ha'
              · exact hxc
              · have hwa := hasAnn_sound hAnn ha'
                cases h1 : x a <;> simp_all
            have hxb : x b = false := by
              rcases hb with rfl | hb'
              · exact hxc
              · have hwb := hasAnn_sound hAnn hb'
                cases h1 : x b <;> simp_all
            have hxc3 : x c = false := by
              rcases hc with rfl | hc'
              · exact hxc
              · have hwc := hasAnn_sound hAnn hc'
                cases h1 : x c <;> simp_all
            exact False.elim (unit_all_false_contradiction x a b c hcl hxa hxb hxc3)
      · cases hStep
  | negEquivClauseZero cIdx eqId cLit =>
    simp only [checkSubStep] at hStep
    cases hget : fMap.get cIdx with
    | none => simp [hget] at hStep
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      simp only [hget] at hStep
      have hcl : Clause1in3 x a b c :=
        PosMap.All_get (P := fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) hF hget
      by_cases ha : a = cLit
      · subst ha
        simp only [beq_self_eq_true, ↓reduceIte] at hStep
        cases hpair : isPairEqF2 st.f2Map eqId b c true with
        | false => simp [hpair] at hStep
        | true =>
          simp only [hpair, ↓reduceIte, Option.some.injEq] at hStep
          subst hStep
          have ⟨_, heq⟩ := isPairEqF2_sound hF2 hpair
          refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
          unfold SatisfiesF2; simp only [evalF2, Bool.xor_false]
          unfold Clause1in3 bit at hcl
          cases hxa : x a <;> cases hxb : x b <;> cases hxc : x c <;> simp_all
      · have ha_f : (a == cLit) = false := beq_false_of_ne ha
        simp only [ha_f, Bool.false_eq_true, ↓reduceIte] at hStep
        by_cases hb : b = cLit
        · subst hb
          simp only [beq_self_eq_true, ↓reduceIte] at hStep
          cases hpair : isPairEqF2 st.f2Map eqId a c true with
          | false => simp [hpair] at hStep
          | true =>
            simp only [hpair, ↓reduceIte, Option.some.injEq] at hStep
            subst hStep
            have ⟨_, heq⟩ := isPairEqF2_sound hF2 hpair
            refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
            unfold SatisfiesF2; simp only [evalF2, Bool.xor_false]
            unfold Clause1in3 bit at hcl
            cases hxa : x a <;> cases hxb : x b <;> cases hxc : x c <;> simp_all
        · have hb_f : (b == cLit) = false := beq_false_of_ne hb
          simp only [hb_f, Bool.false_eq_true, ↓reduceIte] at hStep
          by_cases hc : c = cLit
          · subst hc
            simp only [beq_self_eq_true, ↓reduceIte] at hStep
            cases hpair : isPairEqF2 st.f2Map eqId a b true with
            | false => simp [hpair] at hStep
            | true =>
              simp only [hpair, ↓reduceIte, Option.some.injEq] at hStep
              subst hStep
              have ⟨_, heq⟩ := isPairEqF2_sound hF2 hpair
              refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
              unfold SatisfiesF2; simp only [evalF2, Bool.xor_false]
              unfold Clause1in3 bit at hcl
              cases hxa : x a <;> cases hxb : x b <;> cases hxc : x c <;> simp_all
          · have hc_f : (c == cLit) = false := beq_false_of_ne hc
            simp [hc_f] at hStep
  | unitOneForcesZero cIdx constId u target =>
    simp only [checkSubStep] at hStep
    cases hget : fMap.get cIdx with
    | none => simp [hget] at hStep
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      cases hl : st.f2Map.get constId with
      | none => simp [hget, hl] at hStep
      | some lc =>
        simp [hget, hl] at hStep
        rcases hStep with ⟨⟨⟨⟨⟨hvars, hrhs⟩, hne⟩, huin⟩, htin⟩, rfl⟩
        have hcl : Clause1in3 x a b c :=
          PosMap.All_get (P := fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) hF hget
        have hsat : SatisfiesF2 x lc := PosMap.All_get hF2 hl
        have hxu : x u = true := by
          unfold SatisfiesF2 at hsat
          rw [hvars, hrhs] at hsat
          simpa [evalF2] using hsat
        refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
        have hxt : x target = false := by
          unfold Clause1in3 bit at hcl
          cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
            rcases huin with (rfl | rfl) | rfl <;> rcases htin with (rfl | rfl) | rfl <;>
            simp_all
        simp [SatisfiesF2, evalF2, hxt]
  | unitTwoZerosForceOne cIdx z1Id z2Id target =>
    simp only [checkSubStep] at hStep
    cases hget : fMap.get cIdx with
    | none => simp [hget] at hStep
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      cases hl1 : st.f2Map.get z1Id with
      | none => simp [hget, hl1] at hStep
      | some l1 =>
        cases hl2 : st.f2Map.get z2Id with
        | none => simp [hget, hl1, hl2] at hStep
        | some l2 =>
          simp [hget, hl1, hl2] at hStep
          rcases hStep with ⟨⟨⟨hok, hr1⟩, hr2⟩, rfl⟩
          have hcl : Clause1in3 x a b c :=
            PosMap.All_get (P := fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) hF hget
          have hs1 : SatisfiesF2 x l1 := PosMap.All_get hF2 hl1
          have hs2 : SatisfiesF2 x l2 := PosMap.All_get hF2 hl2
          refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
          have hxt : x target = true := by
            unfold Clause1in3 bit at hcl
            unfold SatisfiesF2 at hs1 hs2
            rcases hok with (⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) | ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
              (rw [h1, hr1] at hs1; rw [h2, hr2] at hs2; simp [evalF2] at hs1 hs2;
               cases ha : x a <;> cases hb : x b <;> cases hc : x c <;> simp_all)
          simp [SatisfiesF2, evalF2, hxt]
  | unitAllZeroContradiction cIdx z1Id z2Id z3Id =>
    simp only [checkSubStep] at hStep
    cases hget : fMap.get cIdx with
    | none => simp [hget] at hStep
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      simp only [hget] at hStep
      split at hStep
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        have hcl : Clause1in3 x a b c :=
          PosMap.All_get (P := fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) hF hget
        have hxa := isConstF2_sound hF2 hcond.1.1
        have hxb := isConstF2_sound hF2 hcond.1.2
        have hxc := isConstF2_sound hF2 hcond.2
        exact False.elim (unit_all_false_contradiction x a b c hcl hxa hxb hxc)
      · cases hStep
  | unitTwoOnesContradiction cIdx o1Id o2Id =>
    simp only [checkSubStep] at hStep
    cases hget : fMap.get cIdx with
    | none => simp [hget] at hStep
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      simp only [hget] at hStep
      split at hStep
      · rename_i hge
        have hcl : Clause1in3 x a b c :=
          PosMap.All_get (P := fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) hF hget
        have hle : ∀ v, bit (isConstF2 st.f2Map o1Id v true || isConstF2 st.f2Map o2Id v true) ≤ bit (x v) := by
          intro v
          cases h1 : isConstF2 st.f2Map o1Id v true with
          | true =>
            have hxv := isConstF2_sound hF2 h1
            simp [hxv]
          | false =>
            cases h2 : isConstF2 st.f2Map o2Id v true with
            | true =>
              have hxv := isConstF2_sound hF2 h2
              simp [hxv]
            | false =>
              simp
        have hsum := Nat.add_le_add (Nat.add_le_add (hle a) (hle b)) (hle c)
        unfold Clause1in3 at hcl
        omega
      · cases hStep
  | f2Contradiction lemmaId =>
    simp only [checkSubStep] at hStep
    cases hget : st.f2Map.get lemmaId with
    | none => simp [hget] at hStep
    | some c =>
      simp [hget] at hStep
      rcases hStep with ⟨⟨hvars, hrhs⟩, _⟩
      have hc := PosMap.All_get hF2 hget
      rcases c with ⟨vars, rhs⟩
      simp at hvars hrhs
      subst hvars; subst hrhs
      exact False.elim (f2_contradiction_sound x hc)
  | constZeroAnnihilator _ _ _ => simp [checkSubStep] at hStep
  | localClusterF2 _ _ _ _ _ => simp [checkSubStep] at hStep
  | integerClauseLift _ _ => simp [checkSubStep] at hStep
  | integerBoxBound _ _ => simp [checkSubStep] at hStep
  | integerConstLift _ _ _ _ => simp [checkSubStep] at hStep
  | integerEquivLift _ _ _ _ => simp [checkSubStep] at hStep
  | integerCut _ _ => simp [checkSubStep] at hStep
  | integerContradiction _ => simp [checkSubStep] at hStep
  | failedLiteralElim _ _ _ _ => simp [checkSubStep] at hStep
  | integerAntiEquivLift _ _ _ _ => simp [checkSubStep] at hStep
  | integerAnnLift _ _ => simp [checkSubStep] at hStep
  | integerCliqueLift _ => simp [checkSubStep] at hStep
  | zImpliedConstToF2 _ _ _ => simp [checkSubStep] at hStep
  | zImpliedAnnToF2 _ _ _ => simp [checkSubStep] at hStep
  | zImpliedEquivToF2 _ _ _ _ _ _ _ => simp [checkSubStep] at hStep
  | zImpliedEqualityToF2 _ _ _ _ _ _ => simp [checkSubStep] at hStep

theorem checkSubSteps_sound (fMap : PosMap (Nat × Nat × Nat)) (x : Nat → Bool)
    (hF : PosMap.All (fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) fMap)
    (subSteps : List UnifiedProofStep) (st st' : VerifierState)
    (hInv : StateSound x st)
    (hRun : checkSubSteps fMap st subSteps = some st') :
    StateSound x st' := by
  induction subSteps generalizing st with
  | nil =>
    simp [checkSubSteps] at hRun
    subst hRun
    exact hInv
  | cons s rest ih =>
    simp only [checkSubSteps] at hRun
    cases hs : checkSubStep fMap st s with
    | none => simp [hs] at hRun
    | some st1 =>
      simp [hs] at hRun
      exact ih st1 (checkSubStep_sound fMap x hF st st1 s hInv hs) hRun

private theorem pushConstRefs_sound (rootF2Map : PosMap F2Constraint) (x : Nat → Bool)
    (hRootF2 : PosMap.All (SatisfiesF2 x) rootF2Map)
    (refs : List (Nat × Bool × Nat)) (st : VerifierState)
    (hInv : StateSound x st)
    (hCheck : checkConstRefs rootF2Map refs = true) :
    StateSound x (pushConstRefs st refs) := by
  induction refs generalizing st with
  | nil => exact hInv
  | cons hd tl ih =>
    rcases hd with ⟨rv, rval, lid⟩
    simp only [checkConstRefs] at hCheck
    cases hget : rootF2Map.get lid with
    | none => simp [hget] at hCheck
    | some c =>
      simp [hget] at hCheck
      rcases hCheck with ⟨⟨hvars, hrhs⟩, hrest⟩
      have hsat : SatisfiesF2 x c := PosMap.All_get hRootF2 hget
      have hrv : SatisfiesF2 x ⟨[rv], rval⟩ := by
        unfold SatisfiesF2 at hsat ⊢
        rw [hvars, hrhs] at hsat
        exact hsat
      rcases hInv with ⟨hF2, hInt, hAnn, hRef⟩
      have hNext : StateSound x (st.pushF2 ⟨[rv], rval⟩) :=
        ⟨PosMap.All_set hF2 hrv, hInt, hAnn, hRef⟩
      exact ih (st.pushF2 ⟨[rv], rval⟩) hNext hrest

theorem checkStep_sound (fMap : PosMap (Nat × Nat × Nat)) (x : Nat → Bool)
    (hF : PosMap.All (fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) fMap)
    (st st' : VerifierState) (step : UnifiedProofStep)
    (hInv : StateSound x st)
    (hStep : checkStep fMap st step = some st') :
    StateSound x st' := by
  have hInvCopy := hInv
  rcases hInv with ⟨hF2, hInt, hAnn, hRef⟩
  cases step with
  | constZeroAnnihilator constId u v =>
    simp only [checkStep] at hStep
    split at hStep
    · rename_i hcond
      simp only [Option.some.injEq] at hStep
      subst hStep
      have hxu := isConstF2_sound hF2 hcond
      refine ⟨hF2, hInt, All_setAnn hAnn ?_, hRef⟩
      simp [hxu]
    · cases hStep
  | localClusterF2 subclusters coreVars constRefs eqVars rhs =>
    simp only [checkStep] at hStep
    split at hStep
    · rename_i hcond
      simp only [Option.some.injEq] at hStep
      subst hStep
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨hRefs, hCov⟩, hEqSub⟩, hCore⟩
      refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
      have hAg : ∀ v ∈ constRefs.map (fun r => r.1),
          applyConstRefs constRefs (fun _ => false) v = x v := by
        have h := applyConstRefs_agrees st.f2Map x (fun _ => false) hF2 constRefs hRefs []
          (fun _ hm => nomatch hm)
        simpa using h
      exact checkCoreAll_sound fMap x hF subclusters eqVars rhs
        (constRefs.map (fun r => r.1)) coreVars
        (applyConstRefs constRefs (fun _ => false))
        hCore hCov hEqSub hAg
    · cases hStep
  | integerClauseLift cIdx isUpper =>
    simp only [checkStep] at hStep
    cases hget : fMap.get cIdx with
    | none => simp [hget] at hStep
    | some cl =>
      rcases cl with ⟨a, b, c⟩
      simp [hget] at hStep
      subst hStep
      refine ⟨hF2, PosMap.All_set hInt ?_, hAnn, hRef⟩
      have hcl : Clause1in3 x a b c := PosMap.All_get (P := fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) hF hget
      cases isUpper
      · exact clause_lift_lower_sound x a b c hcl
      · exact clause_lift_upper_sound x a b c hcl
  | integerBoxBound v isUpper =>
    simp only [checkStep] at hStep
    simp at hStep
    subst hStep
    refine ⟨hF2, PosMap.All_set hInt ?_, hAnn, hRef⟩
    cases isUpper
    · exact box_lower_sound x v
    · exact box_upper_sound x v
  | integerConstLift constId v val isUpper =>
    simp only [checkStep] at hStep
    cases hget : st.f2Map.get constId with
    | none => simp [hget] at hStep
    | some c =>
      simp [hget] at hStep
      rcases hStep with ⟨⟨hvars, hrhs⟩, rfl⟩
      have hsat : SatisfiesF2 x c := PosMap.All_get hF2 hget
      have hxv : x v = val := by
        unfold SatisfiesF2 at hsat
        rw [hvars, hrhs] at hsat
        simpa [evalF2] using hsat
      refine ⟨hF2, PosMap.All_set hInt ?_, hAnn, hRef⟩
      cases isUpper
      · simp [SatisfiesIntIneq, evalLin, hxv]
      · simp [SatisfiesIntIneq, evalLin, hxv]
  | integerEquivLift eqId u v uMinusV =>
    simp only [checkStep] at hStep
    cases hget : st.f2Map.get eqId with
    | none => simp [hget] at hStep
    | some c =>
      simp [hget] at hStep
      rcases hStep with ⟨⟨hvars, hrhs⟩, rfl⟩
      have hsat : SatisfiesF2 x c := PosMap.All_get hF2 hget
      have hxeq : x u = x v := by
        unfold SatisfiesF2 at hsat
        rcases hvars with h1 | h2
        · rw [h1, hrhs] at hsat
          cases hxu : x u <;> cases hxv : x v <;> simp [evalF2, hxu, hxv] at hsat ⊢
        · rw [h2, hrhs] at hsat
          cases hxu : x u <;> cases hxv : x v <;> simp [evalF2, hxu, hxv] at hsat ⊢
      refine ⟨hF2, PosMap.All_set hInt ?_, hAnn, hRef⟩
      cases uMinusV
      · simp [SatisfiesIntIneq, evalLin, hxeq]; omega
      · simp [SatisfiesIntIneq, evalLin, hxeq]; omega
  | integerCut parents divisor =>
    simp only [checkStep] at hStep
    split at hStep
    · cases hStep
    · rename_i hpos
      have hd : 0 < divisor := by omega
      cases hres : resolveParents st.intMap parents with
      | none => simp [hres] at hStep
      | some terms =>
        simp [hres] at hStep
        rcases hStep with ⟨hall, rfl⟩
        refine ⟨hF2, PosMap.All_set hInt ?_, hAnn, hRef⟩
        have ⟨hnn, hsat⟩ := resolveParents_sound x st.intMap hInt parents terms hres
        have hcomb := lin_comb_sound x terms hnn hsat
        have hsimp := simplify_ineq_sound x (linComb terms) hcomb
        have hdiv : ∀ p ∈ simplifyCoeffs (linComb terms).coeffs, p.1 % divisor = 0 := by
          intro p hp
          rcases p with ⟨c, v⟩
          exact hall c v hp
        exact gomory_chvatal_cut_sound x divisor
          ⟨simplifyCoeffs (linComb terms).coeffs, (linComb terms).rhs⟩ hd hdiv hsimp
  | integerContradiction rowId =>
    simp only [checkStep] at hStep
    cases hget : st.intMap.get rowId with
    | none => simp [hget] at hStep
    | some row =>
      simp [hget] at hStep
      rcases hStep with ⟨⟨hcoeffs, hrhs⟩, _⟩
      have hr := PosMap.All_get hInt hget
      rcases row with ⟨coeffs, rhs⟩
      simp at hcoeffs hrhs
      subst hcoeffs
      exact False.elim (integer_contradiction_sound x rhs hr hrhs)
  | failedLiteralElim v forcedVal rootConstRefs subSteps =>
    simp only [checkStep] at hStep
    split at hStep
    · rename_i hRefs
      cases hSub : checkSubSteps fMap
          (pushConstRefs (({} : VerifierState).pushF2 ⟨[v], !forcedVal⟩) rootConstRefs)
          subSteps with
      | none => simp [hSub] at hStep
      | some subEnd =>
        simp only [hSub] at hStep
        split at hStep
        · rename_i hSubRef
          simp only [Option.some.injEq] at hStep
          subst hStep
          refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
          have hxv : x v = forcedVal := by
            by_cases heq : x v = forcedVal
            · exact heq
            · have hneg : x v = !forcedVal := by
                cases hx : x v <;> cases hf : forcedVal <;> simp_all
              have hAssumed : SatisfiesF2 x ⟨[v], !forcedVal⟩ := by
                simp [SatisfiesF2, evalF2, hneg]
              have hBase : StateSound x (({} : VerifierState).pushF2 ⟨[v], !forcedVal⟩) :=
                ⟨PosMap.All_set trivial hAssumed, trivial, trivial, fun h => by cases h⟩
              have hInit := pushConstRefs_sound st.f2Map x hF2 rootConstRefs
                (({} : VerifierState).pushF2 ⟨[v], !forcedVal⟩) hBase hRefs
              have hEnd := checkSubSteps_sound fMap x hF subSteps _ subEnd hInit hSub
              exact False.elim (hEnd.2.2.2 hSubRef)
          simp [SatisfiesF2, evalF2, hxv]
        · cases hStep
    · cases hStep
  | integerAntiEquivLift eqId u v isUpper =>
    simp only [checkStep] at hStep
    split at hStep
    · rename_i hcond
      simp only [Option.some.injEq] at hStep
      subst hStep
      have ⟨_, heq⟩ := isPairEqF2_sound hF2 hcond
      refine ⟨hF2, PosMap.All_set hInt ?_, hAnn, hRef⟩
      cases isUpper <;> simp only [SatisfiesIntIneq, Bool.false_eq_true, ↓reduceIte, evalLin] <;>
        (cases hxu : x u <;> cases hxv : x v <;> simp [hxu, hxv] at heq ⊢ <;> omega)
    · cases hStep
  | integerAnnLift u v =>
    simp only [checkStep] at hStep
    split at hStep
    · rename_i hcond
      simp only [Option.some.injEq] at hStep
      subst hStep
      simp only [Bool.and_eq_true] at hcond
      have hann := hasAnn_sound hAnn hcond.2
      refine ⟨hF2, PosMap.All_set hInt ?_, hAnn, hRef⟩
      simp only [SatisfiesIntIneq, evalLin]
      cases hxu : x u <;> cases hxv : x v <;> simp [hxu, hxv] at hann ⊢ <;> omega
    · cases hStep
  | integerCliqueLift vars =>
    simp only [checkStep] at hStep
    split at hStep
    · rename_i hcond
      simp only [Option.some.injEq] at hStep
      subst hStep
      simp only [Bool.and_eq_true] at hcond
      refine ⟨hF2, PosMap.All_set hInt ?_, hAnn, hRef⟩
      exact allPairsAnn_sound hAnn vars hcond.2
    · cases hStep
  | zImpliedConstToF2 parents v val =>
    simp only [checkStep] at hStep
    split at hStep
    · cases hStep
    · cases hres : resolveParents st.intMap parents with
      | none => simp [hres] at hStep
      | some terms =>
        simp only [hres] at hStep
        cases hsimpEq : simplifyCoeffs (linComb terms).coeffs with
        | nil => simp [hsimpEq] at hStep
        | cons hd tl =>
          cases tl with
          | cons _ _ => simp [hsimpEq] at hStep
          | nil =>
            rcases hd with ⟨c, w⟩
            simp only [hsimpEq] at hStep
            split at hStep
            · rename_i hwv
              simp only [beq_iff_eq] at hwv
              subst w
              have ⟨hnn, hsat⟩ := resolveParents_sound x st.intMap hInt parents terms hres
              have hcomb := lin_comb_sound x terms hnn hsat
              have hsimp := simplify_ineq_sound x (linComb terms) hcomb
              rw [hsimpEq] at hsimp
              simp only [SatisfiesIntIneq, evalLin] at hsimp
              cases val with
              | true =>
                simp only [↓reduceIte] at hStep
                split at hStep
                · rename_i hc
                  rcases hc with ⟨hcNeg, hrhsNeg⟩
                  simp only [Option.some.injEq] at hStep
                  subst hStep
                  refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
                  cases hxv : x v with
                  | false => simp [hxv] at hsimp; omega
                  | true => simp [SatisfiesF2, evalF2, hxv]
                · cases hStep
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hStep
                split at hStep
                · rename_i hc
                  rcases hc with ⟨hcPos, hrhsLt⟩
                  simp only [Option.some.injEq] at hStep
                  subst hStep
                  refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
                  cases hxv : x v with
                  | true => simp [hxv] at hsimp; omega
                  | false => simp [SatisfiesF2, evalF2, hxv]
                · cases hStep
            · cases hStep
  | zImpliedAnnToF2 parents u v =>
    simp only [checkStep] at hStep
    split at hStep
    · cases hStep
    · cases hres : resolveParents st.intMap parents with
      | none => simp [hres] at hStep
      | some terms =>
        simp only [hres] at hStep
        cases hsimpEq : simplifyCoeffs (linComb terms).coeffs with
        | nil => simp [hsimpEq] at hStep
        | cons hd1 tl1 =>
          cases tl1 with
          | nil => simp [hsimpEq] at hStep
          | cons hd2 tl2 =>
            cases tl2 with
            | cons _ _ => simp [hsimpEq] at hStep
            | nil =>
              rcases hd1 with ⟨c1, w1⟩
              rcases hd2 with ⟨c2, w2⟩
              simp only [hsimpEq] at hStep
              split at hStep
              · rename_i hvars
                split at hStep
                · rename_i hc
                  rcases hc with ⟨hc1, hc2, hrhsLt⟩
                  simp only [Option.some.injEq] at hStep
                  subst hStep
                  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hvars
                  have ⟨hnn, hsat⟩ := resolveParents_sound x st.intMap hInt parents terms hres
                  have hcomb := lin_comb_sound x terms hnn hsat
                  have hsimp := simplify_ineq_sound x (linComb terms) hcomb
                  rw [hsimpEq] at hsimp
                  simp only [SatisfiesIntIneq, evalLin] at hsimp
                  refine ⟨hF2, hInt, All_setAnn hAnn ?_, hRef⟩
                  cases hxu : x u <;> cases hxv : x v
                  · simp
                  · simp
                  · simp
                  · rcases hvars with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                      (simp [hxu, hxv] at hsimp; omega)
                · cases hStep
              · cases hStep
  | zImpliedEquivToF2 upParents loParents u v rhs dUp dLo =>
    simp only [checkStep] at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hUp : resolveParents st.intMap upParents with
        | none => simp [hUp] at hStep
        | some upTerms =>
          cases hLo : resolveParents st.intMap loParents with
          | none => simp [hUp, hLo] at hStep
          | some loTerms =>
            simp only [hUp, hLo] at hStep
            have ⟨hnnU, hsatU⟩ := resolveParents_sound x st.intMap hInt upParents upTerms hUp
            have ⟨hnnL, hsatL⟩ := resolveParents_sound x st.intMap hInt loParents loTerms hLo
            have hcombU : evalLin x (linComb upTerms).coeffs ≤ (linComb upTerms).rhs :=
              lin_comb_sound x upTerms hnnU hsatU
            have hcombL : evalLin x (linComb loTerms).coeffs ≤ (linComb loTerms).rhs :=
              lin_comb_sound x loTerms hnnL hsatL
            cases rhs with
            | true =>
              simp only [↓reduceIte] at hStep
              split at hStep
              · rename_i hEqs
                simp only [Bool.and_eq_true] at hEqs
                split at hStep
                · rename_i hBnds
                  rcases hBnds with ⟨hUpBnd, hLoBnd⟩
                  simp only [Option.some.injEq] at hStep
                  subst hStep
                  have hUEq := coeffsEq_sound x hEqs.1
                  have hLEq := coeffsEq_sound x hEqs.2
                  rw [hUEq] at hcombU
                  rw [hLEq] at hcombL
                  simp only [evalLin] at hcombU hcombL
                  refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
                  unfold SatisfiesF2
                  simp only [evalF2, Bool.xor_false]
                  cases hxu : x u <;> cases hxv : x v
                  · simp [hxu, hxv] at hcombL; omega
                  · simp
                  · simp
                  · simp [hxu, hxv] at hcombU; omega
                · cases hStep
              · cases hStep
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hStep
              split at hStep
              · rename_i hEqs
                simp only [Bool.and_eq_true] at hEqs
                split at hStep
                · rename_i hBnds
                  rcases hBnds with ⟨hUpBnd, hLoBnd⟩
                  simp only [Option.some.injEq] at hStep
                  subst hStep
                  have hUEq := coeffsEq_sound x hEqs.1
                  have hLEq := coeffsEq_sound x hEqs.2
                  rw [hUEq] at hcombU
                  rw [hLEq] at hcombL
                  simp only [evalLin] at hcombU hcombL
                  refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
                  unfold SatisfiesF2
                  simp only [evalF2, Bool.xor_false]
                  cases hxu : x u <;> cases hxv : x v
                  · simp
                  · simp [hxu, hxv] at hcombL; omega
                  · simp [hxu, hxv] at hcombU; omega
                  · simp
                · cases hStep
              · cases hStep
  | zImpliedEqualityToF2 upParents loParents coeffs k dUp dLo =>
    simp only [checkStep] at hStep
    split at hStep
    · cases hStep
    · rename_i hpos
      have hdUp : 0 < dUp := by omega
      have hdLo : 0 < dLo := by omega
      cases hUp : resolveParents st.intMap upParents with
      | none => simp [hUp] at hStep
      | some upTerms =>
        cases hLo : resolveParents st.intMap loParents with
        | none => simp [hUp, hLo] at hStep
        | some loTerms =>
          simp only [hUp, hLo] at hStep
          split at hStep
          · rename_i hEqs
            simp only [Bool.and_eq_true] at hEqs
            split at hStep
            · rename_i hBnds
              rcases hBnds with ⟨hUpBnd, hLoBnd⟩
              simp only [Option.some.injEq] at hStep
              subst hStep
              have ⟨hnnU, hsatU⟩ := resolveParents_sound x st.intMap hInt upParents upTerms hUp
              have ⟨hnnL, hsatL⟩ := resolveParents_sound x st.intMap hInt loParents loTerms hLo
              have hcombU : evalLin x (linComb upTerms).coeffs ≤ (linComb upTerms).rhs :=
                lin_comb_sound x upTerms hnnU hsatU
              have hcombL : evalLin x (linComb loTerms).coeffs ≤ (linComb loTerms).rhs :=
                lin_comb_sound x loTerms hnnL hsatL
              have hUEq := coeffsEq_sound x hEqs.1
              have hLEq := coeffsEq_sound x hEqs.2
              rw [hUEq, evalLin_scale] at hcombU
              rw [hLEq, evalLin_scale, int_mul_neg_eq] at hcombL
              have hlt1 : evalLin x coeffs < k + 1 :=
                int_lt_of_mul_lt_left hdUp (by omega)
              have hlt2 : -evalLin x coeffs < -k + 1 :=
                int_lt_of_mul_lt_left hdLo (by omega)
              have heq : evalLin x coeffs = k := by omega
              refine ⟨PosMap.All_set hF2 ?_, hInt, hAnn, hRef⟩
              unfold SatisfiesF2
              have hevMod := evalF2_oddParityVars x coeffs
              rw [heq] at hevMod
              cases hev : evalF2 x (oddParityVars coeffs)
              · simp [hev] at hevMod
                have hk0 : k % 2 = 0 := by omega
                simp [hk0]
              · simp [hev] at hevMod
                have hk1 : k % 2 = 1 := by omega
                simp [hk1]
            · cases hStep
          · cases hStep
  | clauseF2Axiom _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | f2Xor _ _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | clauseAnnihilator _ _ _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | dupLiteralZero _ _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | tripleLiteralContradiction _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | equivAnnihilatorZero _ _ _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | constOneAnnihilator _ _ _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | substAnnihilator _ _ _ _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | clauseMulAllZero _ _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | deg3TransitivityAnnihilator _ _ _ _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | negEquivClauseZero _ _ _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | unitOneForcesZero _ _ _ _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | unitTwoZerosForceOne _ _ _ _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | unitAllZeroContradiction _ _ _ _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | unitTwoOnesContradiction _ _ _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep
  | f2Contradiction _ => dsimp only [checkStep] at hStep; exact checkSubStep_sound fMap x hF st st' _ hInvCopy hStep

theorem checkSteps_sound (fMap : PosMap (Nat × Nat × Nat)) (x : Nat → Bool)
    (hF : PosMap.All (fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) fMap)
    (cert : List UnifiedProofStep) (st st' : VerifierState)
    (hInv : StateSound x st)
    (hRun : checkSteps fMap st cert = some st') :
    StateSound x st' := by
  induction cert generalizing st with
  | nil =>
    simp [checkSteps] at hRun
    subst hRun
    exact hInv
  | cons s rest ih =>
    simp only [checkSteps] at hRun
    cases hs : checkStep fMap st s with
    | none => simp [hs] at hRun
    | some st1 =>
      simp [hs] at hRun
      exact ih st1 (checkStep_sound fMap x hF st st1 s hInv hs) hRun

/-- **End-to-End Unified Certificate Soundness Theorem**:
    If `verifyCertificate F cert = true`, then `F` has NO satisfying Monotone 1-in-3 assignment. -/
theorem unified_certificate_sound (F : Formula1in3) (cert : List UnifiedProofStep)
    (hCert : verifyCertificate F cert = true) :
    ¬ ∃ x : Nat → Bool, SatisfiesFormula F x := by
  rintro ⟨x, hF⟩
  unfold verifyCertificate at hCert
  cases hrun : checkSteps (PosMap.fromList F) {} cert with
  | none => simp [hrun] at hCert
  | some st =>
    simp [hrun] at hCert
    have hFMap : PosMap.All (fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) (PosMap.fromList F) :=
      PosMap.All_fromList F hF
    have hInit : StateSound x {} := ⟨trivial, trivial, trivial, fun h => by cases h⟩
    have hFinal := checkSteps_sound (PosMap.fromList F) x hFMap cert {} st hInit hrun
    exact hFinal.2.2.2 hCert

/-! ## Layer 3.0 Stabbing Planes `ProofTree` & Soundness -/

/-- Recursive Stabbing Planes proof tree (`Leaf` or integer dichotomy `a^T x ≤ leRhs ∨ a^T x ≥ geRhs`
    with `geRhs ≤ leRhs + 1`). Reuses flat `UnifiedProofStep` sequences at prefixes and leaves. -/
inductive ProofTree where
  | leaf (steps : List UnifiedProofStep)
  | split
      (prefixSteps : List UnifiedProofStep)
      (coeffs : List (Int × Nat))
      (leRhs geRhs : Int)
      (leBranch geBranch : ProofTree)
  deriving Repr

/-- Executable `ProofTree` checker parameterized by formula map `fMap` and current `VerifierState`. -/
def checkProofTree (fMap : PosMap (Nat × Nat × Nat)) (st : VerifierState) : ProofTree → Bool
  | .leaf steps =>
    match checkSteps fMap st steps with
    | some st' => st'.refuted
    | none => false
  | .split prefixSteps coeffs leRhs geRhs leBranch geBranch =>
    if !coeffs.isEmpty && decide (geRhs ≤ leRhs + 1) then
      match checkSteps fMap st prefixSteps with
      | none => false
      | some stPre =>
        let leIneq : IntLinearIneq := ⟨coeffs, leRhs⟩
        let geIneq : IntLinearIneq := ⟨coeffs.map (fun (c, v) => (-c, v)), -geRhs⟩
        checkProofTree fMap (stPre.pushInt leIneq) leBranch &&
        checkProofTree fMap (stPre.pushInt geIneq) geBranch
    else
      false

/-- Top-level executable Layer 3.0 `ProofTree` verifier matching `rust_layer2::verifier::verify_proof_tree`. -/
def verifyProofTree (F : Formula1in3) (tree : ProofTree) : Bool :=
  checkProofTree (PosMap.fromList F) {} tree

theorem proof_tree_sound_aux (fMap : PosMap (Nat × Nat × Nat)) (x : Nat → Bool)
    (hF : PosMap.All (fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) fMap)
    (tree : ProofTree) (st : VerifierState)
    (hInv : StateSound x st)
    (hCheck : checkProofTree fMap st tree = true) :
    False := by
  induction tree generalizing st with
  | leaf steps =>
    simp only [checkProofTree] at hCheck
    cases hrun : checkSteps fMap st steps with
    | none => simp [hrun] at hCheck
    | some st' =>
      simp [hrun] at hCheck
      have hEnd := checkSteps_sound fMap x hF steps st st' hInv hrun
      exact hEnd.2.2.2 hCheck
  | split prefixSteps coeffs leRhs geRhs leBranch geBranch ihLe ihGe =>
    simp only [checkProofTree] at hCheck
    split at hCheck
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases hrun : checkSteps fMap st prefixSteps with
      | none => simp [hrun] at hCheck
      | some stPre =>
        simp only [hrun, Bool.and_eq_true] at hCheck
        have hPre := checkSteps_sound fMap x hF prefixSteps st stPre hInv hrun
        rcases hPre with ⟨hF2, hInt, hAnn, hRef⟩
        by_cases hLe : evalLin x coeffs ≤ leRhs
        · have hLeSat : SatisfiesIntIneq x ⟨coeffs, leRhs⟩ := hLe
          have hLeState : StateSound x (stPre.pushInt ⟨coeffs, leRhs⟩) :=
            ⟨hF2, PosMap.All_set hInt hLeSat, hAnn, hRef⟩
          exact ihLe (stPre.pushInt ⟨coeffs, leRhs⟩) hLeState hCheck.1
        · have hGeSat : SatisfiesIntIneq x ⟨coeffs.map (fun (c, v) => (-c, v)), -geRhs⟩ := by
            dsimp only [SatisfiesIntIneq]
            rw [evalLin_neg]
            have hGap := hcond.2
            omega
          have hGeState : StateSound x (stPre.pushInt ⟨coeffs.map (fun (c, v) => (-c, v)), -geRhs⟩) :=
            ⟨hF2, PosMap.All_set hInt hGeSat, hAnn, hRef⟩
          exact ihGe (stPre.pushInt ⟨coeffs.map (fun (c, v) => (-c, v)), -geRhs⟩) hGeState hCheck.2
    · cases hCheck

/-- **End-to-End Layer 3.0 `ProofTree` Soundness Theorem**:
    If `verifyProofTree F tree = true`, then `F` has NO satisfying Monotone 1-in-3 assignment. -/
theorem proof_tree_sound (F : Formula1in3) (tree : ProofTree)
    (hTree : verifyProofTree F tree = true) :
    ¬ ∃ x : Nat → Bool, SatisfiesFormula F x := by
  rintro ⟨x, hF⟩
  unfold verifyProofTree at hTree
  have hFMap : PosMap.All (fun cl => Clause1in3 x cl.1 cl.2.1 cl.2.2) (PosMap.fromList F) :=
    PosMap.All_fromList F hF
  have hInit : StateSound x {} := ⟨trivial, trivial, trivial, fun h => by cases h⟩
  exact proof_tree_sound_aux (PosMap.fromList F) x hFMap tree {} hInit hTree

theorem proof_tree_sound_forall (F : Formula1in3) (tree : ProofTree)
    (hTree : verifyProofTree F tree = true) :
    ∀ x : Nat → Bool, SatisfiesFormula F x → False :=
  fun x hF => proof_tree_sound F tree hTree ⟨x, hF⟩

end Monotone1in3
