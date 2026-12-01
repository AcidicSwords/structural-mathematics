import SpectralCertificates.ContextualObservation
import SpectralCertificates.ResearchCalculus

/-! Finite conditional interfaces for a monotone consequence predicate, and
cost-preserving reuse through the existing contextual observation contract.
These are finite-support statements, not a decision procedure for arbitrary
mathematical truth or optimal discovery. -/

namespace SpectralCertificates.ResearchBoundary

universe u v w
variable {F : Type u} [DecidableEq F]

/-- No proper subset of a sufficient condition is sufficient. -/
def MinimalSupport (Good : Finset F → Prop) (A : Finset F) : Prop :=
  Good A ∧ ∀ D, D ⊂ A → ¬ Good D

/-- The exact conditional boundary inside a fixed finite premise palette. -/
def supports (P : Finset F) (Good : Finset F → Prop) : Set (Finset F) :=
  {A | A ⊆ P ∧ MinimalSupport Good A}

/-- A family answers a query when one retained sufficient condition is met. -/
def accepts (S : Set (Finset F)) (B : Finset F) : Prop :=
  ∃ A ∈ S, A ⊆ B

omit [DecidableEq F] in
theorem minimal_support_exists (Good : Finset F → Prop) (B : Finset F)
    (hB : Good B) : ∃ A, A ⊆ B ∧ MinimalSupport Good A := by
  classical
  have hex : ∃ n : ℕ, ∃ A : Finset F, A ⊆ B ∧ Good A ∧ A.card = n :=
    ⟨B.card, B, Finset.Subset.refl _, hB, rfl⟩
  obtain ⟨A, hAB, hA, hcard⟩ := Nat.find_spec hex
  refine ⟨A, hAB, hA, ?_⟩
  intro D hDA hD
  have hmin := Nat.find_min' hex ⟨D, (Finset.ssubset_iff_subset_ne.mp hDA).1.trans hAB, hD, rfl⟩
  have hlt := Finset.card_lt_card hDA
  omega

omit [DecidableEq F] in
/-- The antichain preserves every possible future assumption query in P. -/
theorem supports_correct (P : Finset F) (Good : Finset F → Prop)
    (hmono : Monotone Good) {B : Finset F} (hBP : B ⊆ P) :
    accepts (supports P Good) B ↔ Good B := by
  constructor
  · rintro ⟨A, ⟨_, hA, _⟩, hAB⟩
    exact hmono hAB hA
  · intro hB
    obtain ⟨A, hAB, hA⟩ := minimal_support_exists Good B hB
    exact ⟨A, ⟨hAB.trans hBP, hA⟩, hAB⟩

def consequence (rules : Set (ResearchCalculus.Rule F)) (corpus : Set F) (q : F)
    (A : Finset F) : Prop := ResearchCalculus.Derives rules (corpus ∪ ↑A) q

omit [DecidableEq F] in
theorem consequence_monotone (rules : Set (ResearchCalculus.Rule F))
    (corpus : Set F) (q : F) : Monotone (consequence rules corpus q) := by
  intro A B hAB hA
  exact ResearchCalculus.seeds_mono (Set.union_subset_union_right _ hAB) hA

omit [DecidableEq F] in
/-- The boundary representation specializes to the checked capability calculus. -/
theorem consequence_supports (rules : Set (ResearchCalculus.Rule F))
    (corpus : Set F) (q : F) (P : Finset F) {B : Finset F} (hB : B ⊆ P) :
    accepts (supports P (consequence rules corpus q)) B ↔
      ResearchCalculus.Derives rules (corpus ∪ ↑B) q :=
  supports_correct P _ (consequence_monotone rules corpus q) hB

omit [DecidableEq F] in
theorem supports_antichain (P : Finset F) (Good : Finset F → Prop)
    {A B : Finset F} (hA : A ∈ supports P Good) (hB : B ∈ supports P Good)
    (hAB : A ⊆ B) : A = B := by
  by_contra hne
  exact hB.2.2 A (Finset.ssubset_iff_subset_ne.mpr ⟨hAB, hne⟩) hA.2.1

omit [DecidableEq F] in
theorem empty_support_iff (P : Finset F) (Good : Finset F → Prop) :
    ∅ ∈ supports P Good ↔ Good ∅ := by
  constructor
  · exact fun h => h.2.1
  · intro h
    refine ⟨Finset.empty_subset _, h, ?_⟩
    intro D hD
    have := Finset.card_lt_card hD
    simp at this

omit [DecidableEq F] in
theorem supports_finite (P : Finset F) (Good : Finset F → Prop) :
    (supports P Good).Finite := by
  apply P.powerset.finite_toSet.subset
  intro A hA
  exact Finset.mem_powerset.mpr hA.1

omit [DecidableEq F] in
/-- Canonicality among inclusion-antichains with the same query answers. -/
theorem antichain_unique (P : Finset F) (S T : Set (Finset F))
    (hSP : ∀ A ∈ S, A ⊆ P) (hTP : ∀ A ∈ T, A ⊆ P)
    (hS : ∀ A ∈ S, ∀ B ∈ S, A ⊆ B → A = B)
    (hT : ∀ A ∈ T, ∀ B ∈ T, A ⊆ B → A = B)
    (hEq : ∀ B, B ⊆ P → (accepts S B ↔ accepts T B)) : S = T := by
  have forward : ∀ (U V : Set (Finset F)),
      (∀ A ∈ U, A ⊆ P) → (∀ A ∈ V, A ⊆ P) →
      (∀ A ∈ U, ∀ B ∈ U, A ⊆ B → A = B) →
      (∀ B, B ⊆ P → (accepts U B ↔ accepts V B)) → U ⊆ V := by
    intro U V hUP hVP hU hUV A hA
    obtain ⟨B, hB, hBA⟩ := (hUV A (hUP A hA)).1 ⟨A, hA, Finset.Subset.refl _⟩
    obtain ⟨D, hD, hDB⟩ := (hUV B (hVP B hB)).2 ⟨B, hB, Finset.Subset.refl _⟩
    have hDA := hU D hD A hA (hDB.trans hBA)
    have hAB : A ⊆ B := hDA ▸ hDB
    exact (Finset.Subset.antisymm hAB hBA) ▸ hB
  exact Set.Subset.antisymm (forward S T hSP hTP hS hEq)
    (forward T S hTP hSP hT (fun B hB => (hEq B hB).symm))

omit [DecidableEq F] in
/-- OR of sufficient interfaces. Minimization may follow without changing answers. -/
theorem accepts_union (S T : Set (Finset F)) (B : Finset F) :
    accepts (S ∪ T) B ↔ accepts S B ∨ accepts T B := by
  constructor
  · rintro ⟨A, hA | hA, hAB⟩
    · exact Or.inl ⟨A, hA, hAB⟩
    · exact Or.inr ⟨A, hA, hAB⟩
  · rintro (⟨A, hA, hAB⟩ | ⟨A, hA, hAB⟩)
    · exact ⟨A, Or.inl hA, hAB⟩
    · exact ⟨A, Or.inr hA, hAB⟩

def product (S T : Set (Finset F)) : Set (Finset F) :=
  {D | ∃ A ∈ S, ∃ B ∈ T, A ∪ B = D}

/-- AND combines requirements by set union, retaining shared premises once. -/
theorem accepts_product (S T : Set (Finset F)) (D : Finset F) :
    accepts (product S T) D ↔ accepts S D ∧ accepts T D := by
  constructor
  · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, hAB⟩
    exact ⟨⟨A, hA, (Finset.subset_union_left).trans hAB⟩,
      ⟨B, hB, (Finset.subset_union_right).trans hAB⟩⟩
  · rintro ⟨⟨A, hA, hAD⟩, ⟨B, hB, hBD⟩⟩
    exact ⟨A ∪ B, ⟨A, hA, B, hB, rfl⟩, Finset.union_subset hAD hBD⟩

/-- Removing newly established conditions from an interface is exact. -/
def residual (S : Set (Finset F)) (K : Finset F) : Set (Finset F) :=
  {D | ∃ A ∈ S, A \ K = D}

theorem accepts_residual (S : Set (Finset F)) (K B : Finset F) :
    accepts (residual S K) B ↔ accepts S (K ∪ B) := by
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hsub⟩
    refine ⟨A, hA, ?_⟩
    intro a ha
    by_cases hK : a ∈ K
    · exact Finset.mem_union_left _ hK
    · exact Finset.mem_union_right _ (hsub (Finset.mem_sdiff.mpr ⟨ha, hK⟩))
  · rintro ⟨A, hA, hsub⟩
    refine ⟨A \ K, ⟨A, hA, rfl⟩, ?_⟩
    intro a ha
    rcases Finset.mem_sdiff.mp ha with ⟨hA', hK⟩
    exact (Finset.mem_union.mp (hsub hA')).resolve_left hK

/-- Every new established condition updates all remaining assumption queries. -/
theorem residual_supports_correct (P : Finset F) (Good : Finset F → Prop)
    (hmono : Monotone Good) {K B : Finset F} (hK : K ⊆ P) (hB : B ⊆ P) :
    accepts (residual (supports P Good) K) B ↔ Good (K ∪ B) := by
  rw [accepts_residual]
  exact supports_correct P Good hmono (Finset.union_subset hK hB)

/-- The target fails after revocation exactly when every sufficient support is hit. -/
theorem revocation_iff_hits (P : Finset F) (Good : Finset F → Prop)
    (hmono : Monotone Good) (D : Finset F) :
    ¬ Good (P \ D) ↔ ∀ A ∈ supports P Good, ∃ a ∈ A, a ∈ D := by
  classical
  rw [← supports_correct P Good hmono Finset.sdiff_subset]
  constructor
  · intro h A hA
    by_contra hnone
    apply h
    refine ⟨A, hA, ?_⟩
    intro a ha
    refine Finset.mem_sdiff.mpr ⟨hA.1 ha, ?_⟩
    exact fun hD => hnone ⟨a, ha, hD⟩
  · intro h ⟨A, hA, hsub⟩
    obtain ⟨a, ha, hD⟩ := h A hA
    exact (Finset.mem_sdiff.mp (hsub ha)).2 hD

/-- A research action acquires a batch from the finite allowed alphabet. -/
def batchStep (P : Finset F) (batch : {B : Finset F // B ⊆ P}) (K : Finset F) :
    Finset F := K ∪ batch.val

def gathered (P : Finset F) (word : List {B : Finset F // B ⊆ P}) : Finset F :=
  word.foldr (fun batch acc => batch.val ∪ acc) ∅

theorem gathered_subset (P : Finset F) (word : List {B : Finset F // B ⊆ P}) :
    gathered P word ⊆ P := by
  induction word with
  | nil => exact Finset.empty_subset _
  | cons b word ih => exact Finset.union_subset b.property ih

theorem run_batches (P : Finset F) (K : Finset F)
    (word : List {B : Finset F // B ⊆ P}) :
    Observation.run (batchStep P) K word = K ∪ gathered P word := by
  induction word generalizing K with
  | nil => simp [Observation.run, gathered]
  | cons b word ih =>
    change Observation.run (batchStep P) (K ∪ b.val) word =
      K ∪ (b.val ∪ gathered P word)
    rw [ih, Finset.union_assoc]

/-- Contextual equality is equality of all possible remaining-condition queries. -/
theorem batch_equivalent_iff (P : Finset F) (Good : Finset F → Prop) (K L : Finset F) :
    Observation.Equivalent (batchStep P) Good K L ↔
      ∀ B, B ⊆ P → (Good (K ∪ B) ↔ Good (L ∪ B)) := by
  constructor
  · intro h B hB
    have heq := h [⟨B, hB⟩]
    exact heq.to_iff
  · intro h word
    change Good (Observation.run (batchStep P) K word) =
      Good (Observation.run (batchStep P) L word)
    rw [run_batches, run_batches]
    exact propext (h (gathered P word) (gathered_subset P word))

/-- The normalized residual is a canonical interface for a research state. -/
def futureBoundary (P : Finset F) (Good : Finset F → Prop) (K : Finset F) :
    Set (Finset F) := supports P (fun B => Good (K ∪ B))

theorem future_boundary_characterizes (P : Finset F) (Good : Finset F → Prop)
    (hmono : Monotone Good) (K L : Finset F) :
    futureBoundary P Good K = futureBoundary P Good L ↔
      Observation.Equivalent (batchStep P) Good K L := by
  have hm (S : Finset F) : Monotone (fun B => Good (S ∪ B)) := by
    intro A B hAB
    exact hmono (Finset.union_subset_union (Finset.Subset.refl _) hAB)
  rw [batch_equivalent_iff]
  constructor
  · intro heq B hB
    have hK := supports_correct P (fun B => Good (K ∪ B)) (hm K) hB
    have hL := supports_correct P (fun B => Good (L ∪ B)) (hm L) hB
    change futureBoundary P Good K = futureBoundary P Good L at heq
    have hAccept : accepts (futureBoundary P Good K) B ↔
        accepts (futureBoundary P Good L) B := by rw [heq]
    exact hK.symm.trans (hAccept.trans hL)
  · intro h
    apply antichain_unique P
    · exact fun A hA => hA.1
    · exact fun A hA => hA.1
    · exact fun A hA B hB hAB => supports_antichain P _ hA hB hAB
    · exact fun A hA B hB hAB => supports_antichain P _ hA hB hAB
    · intro B hB
      exact (supports_correct P _ (hm K) hB).trans
        ((h B hB).trans (supports_correct P _ (hm L) hB).symm)

/-- Independent existence certificates cannot manufacture a common witness. -/
theorem independent_witness_breaker :
    (∃ x : Bool, x = false) ∧ (∃ x : Bool, x = true) ∧
      ¬ (∃ x : Bool, x = false ∧ x = true) := by
  decide

section Planning
variable {X : Type u} {Act : Type v} {Y : Type w}

def successful (T : Act → X → X) (q : X → Y) (goal : Y → Prop)
    (x : X) (word : List Act) : Prop := goal (q (Observation.run T x word))

def wordCost (cost : Act → ℕ) (word : List Act) : ℕ := (word.map cost).sum

def attainableCosts (T : Act → X → X) (q : X → Y) (goal : Y → Prop)
    (cost : Act → ℕ) (x : X) : Set ℕ :=
  {n | ∃ word, successful T q goal x word ∧ wordCost cost word = n}

def optimal (T : Act → X → X) (q : X → Y) (goal : Y → Prop)
    (cost : Act → ℕ) (x : X) (word : List Act) : Prop :=
  successful T q goal x word ∧
    ∀ other, successful T q goal x other → wordCost cost word ≤ wordCost cost other

theorem equivalent_success (T : Act → X → X) (q : X → Y) (goal : Y → Prop)
    {x y : X} (h : Observation.Equivalent T q x y) (word : List Act) :
    successful T q goal x word ↔ successful T q goal y word := by
  unfold successful
  exact (congrArg goal (h word)).to_iff

/-- State-independent action costs must be preserved as part of this interface. -/
theorem equivalent_attainable_costs (T : Act → X → X) (q : X → Y)
    (goal : Y → Prop) (cost : Act → ℕ) {x y : X}
    (h : Observation.Equivalent T q x y) :
    attainableCosts T q goal cost x = attainableCosts T q goal cost y := by
  ext n
  constructor
  · rintro ⟨word, hw, hc⟩
    exact ⟨word, (equivalent_success T q goal h word).1 hw, hc⟩
  · rintro ⟨word, hw, hc⟩
    exact ⟨word, (equivalent_success T q goal h word).2 hw, hc⟩

theorem equivalent_optimal (T : Act → X → X) (q : X → Y)
    (goal : Y → Prop) (cost : Act → ℕ) {x y : X}
    (h : Observation.Equivalent T q x y) (word : List Act) :
    optimal T q goal cost x word ↔ optimal T q goal cost y word := by
  constructor
  · rintro ⟨hw, hmin⟩
    exact ⟨(equivalent_success T q goal h word).1 hw,
      fun other ho => hmin other ((equivalent_success T q goal h other).2 ho)⟩
  · rintro ⟨hw, hmin⟩
    exact ⟨(equivalent_success T q goal h word).2 hw,
      fun other ho => hmin other ((equivalent_success T q goal h other).1 ho)⟩

end Planning
end SpectralCertificates.ResearchBoundary
