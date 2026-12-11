import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Pi
import Lean.Elab.Tactic.Omega

/-!
All actual k-subset prefix states are necessary for preserving every fixed
suffix completion in a complete matching source. The result concerns this
receiver family; it is not a lower bound on deciding the matching source.
-/

namespace MatchingExtension.ContinuationSeparation

def family (n k : Nat) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

def complement {n : Nat} (s : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ s

theorem mem_family {n k : Nat} {s : Finset (Fin n)} : s ∈ family n k ↔ s.card = k := by
  simp [family]

theorem family_card (n k : Nat) : (family n k).card = Nat.choose n k := by
  simp [family, Finset.card_powersetCard]

theorem complement_card {n k : Nat} {s : Finset (Fin n)} (hs : s ∈ family n k) :
    (complement s).card = n - k := by
  rw [complement, Finset.card_sdiff_of_subset (Finset.subset_univ s)]
  simp [mem_family.mp hs]

theorem disjoint_complement_iff_subset {n : Nat} (r s : Finset (Fin n)) :
    Disjoint r (complement s) ↔ r ⊆ s := by
  constructor
  · intro h x hx
    by_contra hn
    have hc : x ∈ complement s := by simp [complement, hn]
    exact (Finset.disjoint_left.mp h hx hc)
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hc
    exact (Finset.mem_sdiff.mp hc).2 (h hx)

/-- Each complementary completion isolates exactly one equal-size source row. -/
theorem isolating_completion {n k : Nat} {r s : Finset (Fin n)}
    (hr : r ∈ family n k) (hs : s ∈ family n k) :
    Disjoint r (complement s) ↔ r = s := by
  rw [disjoint_complement_iff_subset]
  constructor
  · intro h
    exact Finset.eq_of_subset_of_card_le h (by rw [mem_family.mp hr, mem_family.mp hs])
  · rintro rfl
    exact Finset.Subset.refl _

theorem balanced_complement_member {k : Nat} {s : Finset (Fin (2*k))}
    (hs : s ∈ family (2*k) k) : complement s ∈ family (2*k) k := by
  rw [mem_family, complement_card hs]
  omega

/-- Even an arbitrary non-linear choice of actual representatives must retain every row. -/
theorem every_actual_representative_required {n k : Nat}
    (retained : Finset (Finset (Fin n)))
    (hsub : retained ⊆ family n k)
    (hpreserve : ∀ s ∈ family n k, ∃ r ∈ retained, Disjoint r (complement s)) :
    retained = family n k := by
  apply Finset.Subset.antisymm hsub
  intro s hs
  obtain ⟨r, hr, hdis⟩ := hpreserve s hs
  have hrs := (isolating_completion (hsub hr) hs).mp hdis
  simpa [hrs] using hr

theorem actual_representative_exact_card {n k : Nat}
    (retained : Finset (Finset (Fin n)))
    (hsub : retained ⊆ family n k)
    (hpreserve : ∀ s ∈ family n k, ∃ r ∈ retained, Disjoint r (complement s)) :
    retained.card = Nat.choose n k := by
  rw [every_actual_representative_required retained hsub hpreserve]
  exact family_card n k

abbrev State (n k : Nat) := {s : Finset (Fin n) // s ∈ family n k}

/-- Enumerate actual, distinct source colors rather than supply a formal row label. -/
def actualChoice {n k : Nat} (s : State n k) : Fin k → Fin n :=
  s.val.orderEmbOfFin (mem_family.mp s.property)

theorem actualChoice_injective {n k : Nat} (s : State n k) :
    Function.Injective (actualChoice s) :=
  (s.val.orderEmbOfFin (mem_family.mp s.property)).injective

theorem actualChoice_image {n k : Nat} (s : State n k) :
    Finset.univ.image (actualChoice s) = s.val :=
  s.val.image_orderEmbOfFin_univ (mem_family.mp s.property)

def CompatibleChoices {n k l : Nat} (p : Fin k → Fin n) (q : Fin l → Fin n) : Prop :=
  ∀ i j, p i ≠ q j

theorem compatibleChoices_iff_disjoint {n k l : Nat}
    (p : Fin k → Fin n) (q : Fin l → Fin n) :
    CompatibleChoices p q ↔ Disjoint (Finset.univ.image p) (Finset.univ.image q) := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hp hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hq
    exact h i j heq.symm
  · intro h i j heq
    have hp : p i ∈ Finset.univ.image p := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hq : p i ∈ Finset.univ.image q := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩
    exact Finset.disjoint_left.mp h hp hq

theorem actual_choices_isolate {n k : Nat} (r s : State n k) :
    CompatibleChoices (actualChoice r)
      ((complement s.val).orderEmbOfFin (complement_card s.property)) ↔ r = s := by
  rw [compatibleChoices_iff_disjoint, actualChoice_image,
      Finset.image_orderEmbOfFin_univ, isolating_completion r.property s.property]
  exact Subtype.ext_iff.symm

/-- Columns are actual complementary completions, ordered by their excluded prefix. -/
def compatibilityMatrix (K : Type*) [Zero K] [One K] (n k : Nat) :
    State n k → State n k → K :=
  fun r s => if Disjoint r.val (complement s.val) then 1 else 0

theorem compatibilityMatrix_eq_delta (K : Type*) [Zero K] [One K] (n k : Nat)
    (r s : State n k) :
    compatibilityMatrix K n k r s = if r = s then 1 else 0 := by
  have h : (r.val = s.val) ↔ r = s := Subtype.ext_iff.symm
  simp only [compatibilityMatrix, isolating_completion r.property s.property, h]

theorem compatibilityRows_independent (K : Type*) [Field K] (n k : Nat) :
    LinearIndependent K (compatibilityMatrix K n k) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hi := congrFun hc i
  simpa [Finset.sum_apply, Pi.smul_apply, compatibilityMatrix_eq_delta] using hi

/-- The source compatibility rank is exactly binomial over every field. -/
theorem compatibilityMatrix_rank (K : Type*) [Field K] (n k : Nat) :
    Module.finrank K (Submodule.span K (Set.range (compatibilityMatrix K n k))) =
      Nat.choose n k := by
  rw [finrank_span_eq_card (compatibilityRows_independent K n k)]
  exact (Fintype.card_coe (family n k)).trans (family_card n k)

end MatchingExtension.ContinuationSeparation
