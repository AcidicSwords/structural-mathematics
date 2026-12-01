import Mathlib

/-! RS.01. A fixed parent word permits independent choices at each occurrence.
The algebraic span lemma precedes the ultrametric argument. A unit variant
chooses either the nominal letter or exactly one error with coefficient one. -/

namespace SpectralCertificates.Switching

open scoped Pointwise
open Submodule

section Letters

variable {X J : Type*} [Ring X]

def augmented (A : X) (E : J → X) : Set X := insert A (Set.range E)

def variants (A : X) (E : J → X) : Set X := insert A (Set.range fun j => A + E j)

def actual (O : Type*) [CommRing O] [Algebra O X] [Fintype J] (A : X) (E : J → X) : Set X :=
  Set.range fun z : J → O => A + ∑ j, z j • E j

theorem variants_subset_actual (O : Type*) [CommRing O] [Algebra O X] [Fintype J]
    (A : X) (E : J → X) : variants A E ⊆ actual O A E := by
  classical
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact ⟨fun _ => 0, by simp⟩
  · exact ⟨fun i => if i = j then 1 else 0, by simp [ite_smul]⟩

/-- Arbitrary integral affine choices, nominal-or-one-error variants, and
augmented letters all generate exactly the same O-module. -/
theorem letter_spans (O : Type*) [CommRing O] [Algebra O X] [Fintype J]
    (A : X) (E : J → X) :
    span O (actual O A E) = span O (augmented A E) ∧
    span O (variants A E) = span O (augmented A E) := by
  have hVA := span_mono (R := O) (variants_subset_actual O A E)
  have hAG : span O (actual O A E) ≤ span O (augmented A E) := by
    apply span_le.mpr
    rintro _ ⟨z, rfl⟩
    apply (span O (augmented A E)).add_mem (subset_span (show A ∈ augmented A E from Or.inl rfl))
    exact (span O (augmented A E)).sum_mem fun j _ =>
      smul_mem _ _ (subset_span (Or.inr ⟨j, rfl⟩))
  have hGV : span O (augmented A E) ≤ span O (variants A E) := by
    apply span_le.mpr
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact subset_span (Or.inl rfl)
    · have h₁ : A + E j ∈ span O (variants A E) := subset_span (Or.inr ⟨j, rfl⟩)
      have h₀ : A ∈ span O (variants A E) := subset_span (Or.inl rfl)
      simpa using (span O (variants A E)).sub_mem h₁ h₀
  exact ⟨hAG.antisymm (hGV.trans hVA), (hVA.trans hAG).antisymm hGV⟩

end Letters

section Words

variable {α X : Type*} [Monoid X]

/-- Pointwise multiplication chooses a fresh factor at every position.
The empty word has the single product one. -/
def products (L : α → Set X) : List α → Set X
  | [] => {1}
  | a :: w => L a * products L w

theorem products_mono {L L' : α → Set X} (h : ∀ a, L a ⊆ L' a) (w : List α) :
    products L w ⊆ products L' w := by
  induction w with
  | nil => exact Set.Subset.rfl
  | cons a w ih => exact Set.mul_subset_mul (h a) ih

theorem products_finite (L : α → Set X) (h : ∀ a, (L a).Finite) (w : List α) :
    (products L w).Finite := by
  induction w with
  | nil => exact Set.finite_singleton _
  | cons a w ih => exact (h a).mul ih

theorem products_nonempty (L : α → Set X) (h : ∀ a, (L a).Nonempty) (w : List α) :
    (products L w).Nonempty := by
  induction w with
  | nil => exact Set.singleton_nonempty _
  | cons a w ih => exact (h a).mul ih

end Words

theorem word_span_congr {α X : Type*} [Ring X] (O : Type*) [CommRing O] [Algebra O X]
    {L L' : α → Set X} (h : ∀ a, span O (L a) = span O (L' a)) (w : List α) :
    span O (products L w) = span O (products L' w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [products, ← Submodule.span_mul_span, h a, ih]

section Valued

variable {K d α : Type*} [Field K]

/-- All coefficients with nonnegative additive valuation, with the inherited ring operations. -/
abbrev integers (v : AddValuation K (WithTop ℚ)) := v.toValuation.valuationSubring

theorem mem_integers (v : AddValuation K (WithTop ℚ)) (x : K) :
    x ∈ integers v ↔ 0 ≤ v x := Iff.rfl

variable [Fintype d]

/-- Minimum entry valuation; the all-zero matrix has value top. -/
def entryOrder (v : AddValuation K (WithTop ℚ)) (M : Matrix d d K) : WithTop ℚ :=
  Finset.univ.inf fun ij : d × d => v (M ij.1 ij.2)

theorem le_entryOrder_iff (v : AddValuation K (WithTop ℚ)) (t : WithTop ℚ) (M : Matrix d d K) :
    t ≤ entryOrder v M ↔ ∀ i j, t ≤ v (M i j) := by
  simp [entryOrder, Finset.le_inf_iff]

/-- The ultrametric inequality and integrality make each entrywise lower bound a submodule. -/
def entryBall (v : AddValuation K (WithTop ℚ)) (t : WithTop ℚ) :
    Submodule (integers v) (Matrix d d K) where
  carrier := {M | ∀ i j, t ≤ v (M i j)}
  zero_mem' := by simp
  add_mem' {A B} hA hB i j := (le_min (hA i j) (hB i j)).trans (v.map_add _ _)
  smul_mem' z A hA i j := by
    change t ≤ v ((z : K) * A i j)
    rw [v.map_mul]
    have hz : 0 ≤ v (z : K) := z.property
    exact (hA i j).trans (by simpa using add_le_add_right hz (v (A i j)))

theorem bounds_of_equal_spans (v : AddValuation K (WithTop ℚ))
    {S T : Set (Matrix d d K)} (h : span (integers v) S = span (integers v) T) (t : WithTop ℚ) :
    (∀ A ∈ S, t ≤ entryOrder v A) ↔ (∀ A ∈ T, t ≤ entryOrder v A) := by
  have bridge (U : Set (Matrix d d K)) :
      (∀ A ∈ U, t ≤ entryOrder v A) ↔ span (integers v) U ≤ entryBall v t := by
    rw [Submodule.span_le]
    exact forall_congr' fun A => forall_congr' fun _ => le_entryOrder_iff v t A
  rw [bridge, bridge, h]

variable [DecidableEq d]

/-- RS.01 for already-normalized matrices. The witness u is an actual
nominal-or-unit variant; g is an augmented witness at the same minimum. -/
theorem switching_minimum (v : AddValuation K (WithTop ℚ))
    {J : α → Type*} [∀ a, Fintype (J a)] (A : α → Matrix d d K)
    (E : (a : α) → J a → Matrix d d K) (w : List α) :
    let G := products (fun a => augmented (A a) (E a)) w
    let U := products (fun a => variants (A a) (E a)) w
    let S := products (fun a => actual (integers v) (A a) (E a)) w
    ∃ g ∈ G, ∃ u ∈ U, u ∈ S ∧ entryOrder v g = entryOrder v u ∧
      (∀ x ∈ G, entryOrder v g ≤ entryOrder v x) ∧
      (∀ x ∈ S, entryOrder v u ≤ entryOrder v x) := by
  classical
  dsimp only
  let L := fun a => augmented (A a) (E a)
  let V := fun a => variants (A a) (E a)
  let C := fun a => actual (integers v) (A a) (E a)
  have gfin : ∀ a, (L a).Finite := fun a => (Set.finite_range (E a)).insert _
  have vfin : ∀ a, (V a).Finite := fun a => (Set.finite_range (fun j => A a + E a j)).insert _
  obtain ⟨g, hg, hminG⟩ := Set.exists_min_image (products L w) (entryOrder v)
    (products_finite L gfin w) (products_nonempty L (fun a => ⟨A a, Or.inl rfl⟩) w)
  obtain ⟨u, hu, hminU⟩ := Set.exists_min_image (products V w) (entryOrder v)
    (products_finite V vfin w) (products_nonempty V (fun a => ⟨A a, Or.inl rfl⟩) w)
  have hVG := word_span_congr (integers v) (L := V) (L' := L)
    (fun a => (letter_spans (integers v) (A a) (E a)).2) w
  have hCG := word_span_congr (integers v) (L := C) (L' := L)
    (fun a => (letter_spans (integers v) (A a) (E a)).1) w
  have gu := (bounds_of_equal_spans v hVG _).2 hminG u hu
  have hOnG := (bounds_of_equal_spans v hVG _).1 hminU
  exact ⟨g, hg, u, hu, products_mono (fun a => variants_subset_actual (integers v) (A a) (E a)) w hu,
    gu.antisymm (hOnG g hg), hminG, (bounds_of_equal_spans v hCG _).2 hOnG⟩

end Valued

/-- With p = π^D, multiplying an error by its parent's normalization gives
the exact integral uniformizer exponent D*M-n, also for negative M or n. -/
theorem tag_normalization {G : Type*} [Group G] (π p : G) (D : ℕ)
    (hp : π ^ D = p) (M n : ℤ) :
    π ^ (-n) * p ^ M = π ^ ((D : ℤ) * M - n) := by
  rw [← hp, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  ring

end SpectralCertificates.Switching
