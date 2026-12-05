import Mathlib

/-! Source-bound acquisition of an operator-closed dual observation grammar.
Actual word tags and whole source operators, not independently invented wave terms.
Finite-ring Hermite acquisition is in src/discriminator_compiler.py. -/

namespace SpectralCertificates.DiscriminatorClosure
universe u v w
variable {R : Type u} [CommRing R]
variable {V : Type v} [AddCommGroup V] [Module R V]
variable {α : Type w}

abbrev Detector (R : Type u) (V : Type v) [CommRing R]
    [AddCommGroup V] [Module R V] := V →ₗ[R] R

def pull (T : α → V →ₗ[R] V) (a : α) (f : Detector R V) : Detector R V :=
  f.comp (T a)

def future (T : α → V →ₗ[R] V) (f : Detector R V) :
    List α → Detector R V
  | [] => f
  | a :: w => pull T a (future T f w)

def full (T : α → V →ₗ[R] V) (f : Detector R V) :
    Submodule R (Detector R V) :=
  Submodule.span R (Set.range (future T f))

def chart (T : α → V →ₗ[R] V) (f : Detector R V)
    (tags : Set (List α)) : Submodule R (Detector R V) :=
  Submodule.span R ((future T f) '' tags)

def Stable (T : α → V →ₗ[R] V) (D : Submodule R (Detector R V)) : Prop :=
  ∀ a g, g ∈ D → pull T a g ∈ D

theorem future_mem_of_stable (T : α → V →ₗ[R] V) (f : Detector R V)
    (D : Submodule R (Detector R V)) (hseed : f ∈ D)
    (hclosed : Stable T D) (w : List α) : future T f w ∈ D := by
  induction w with
  | nil => exact hseed
  | cons a w ih => exact hclosed a _ ih

theorem full_le_of_stable (T : α → V →ₗ[R] V) (f : Detector R V)
    (D : Submodule R (Detector R V)) (hseed : f ∈ D)
    (hclosed : Stable T D) : full T f ≤ D := by
  apply Submodule.span_le.mpr
  rintro g ⟨w, rfl⟩
  exact future_mem_of_stable T f D hseed hclosed w

theorem chart_le_full (T : α → V →ₗ[R] V) (f : Detector R V)
    (tags : Set (List α)) : chart T f tags ≤ full T f := by
  apply Submodule.span_le.mpr
  rintro g ⟨w, hw, rfl⟩
  exact Submodule.subset_span ⟨w, rfl⟩

theorem chart_eq_full_of_stable (T : α → V →ₗ[R] V) (f : Detector R V)
    (tags : Set (List α)) (hseed : f ∈ chart T f tags)
    (hclosed : Stable T (chart T f tags)) :
    chart T f tags = full T f := by
  apply le_antisymm
  · exact chart_le_full T f tags
  · exact full_le_of_stable T f (chart T f tags) hseed hclosed

def pullLinear (T : α → V →ₗ[R] V) (a : α) :
    Detector R V →ₗ[R] Detector R V where
  toFun g := pull T a g
  map_add' := by
    intro g h
    ext v
    rfl
  map_smul' := by
    intro t g
    ext v
    rfl

theorem stable_of_generators (T : α → V →ₗ[R] V) (f : Detector R V)
    (tags : Set (List α))
    (hstep : ∀ (a : α) (w : List α), w ∈ tags →
       pull T a (future T f w) ∈ chart T f tags) :
    Stable T (chart T f tags) := by
  intro a g hg
  change pullLinear T a g ∈ chart T f tags
  refine Submodule.span_induction (p := fun x _ => pullLinear T a x ∈ chart T f tags)
    ?_ ?_ ?_ ?_ hg
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hstep a w hw
  · simpa using (chart T f tags).zero_mem
  · intro x y hx hy hxp hyp
    simpa using (chart T f tags).add_mem hxp hyp
  · intro t x hx hxp
    simpa using (chart T f tags).smul_mem t hxp

theorem complete_generator_certificate (T : α → V →ₗ[R] V)
    (f : Detector R V) (tags : Set (List α))
    (hseed : f ∈ chart T f tags)
    (hstep : ∀ (a : α) (w : List α), w ∈ tags →
       pull T a (future T f w) ∈ chart T f tags) :
    chart T f tags = full T f := by
  exact chart_eq_full_of_stable T f tags hseed
    (stable_of_generators T f tags hstep)

def zeroTests (x : V) : Submodule R (Detector R V) where
  carrier := {g | g x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change a x = 0 at ha
    change b x = 0 at hb
    change (a + b) x = 0
    simp [ha, hb]
  smul_mem' := by
    intro c a ha
    change a x = 0 at ha
    change (c • a) x = 0
    simp [ha]

theorem finite_zero_tests_iff_all (T : α → V →ₗ[R] V)
    (f : Detector R V) (tags : Set (List α)) (x : V)
    (hseed : f ∈ chart T f tags)
    (hstep : ∀ (a : α) (w : List α), w ∈ tags →
       pull T a (future T f w) ∈ chart T f tags) :
    (∀ w ∈ tags, (future T f w) x = 0) ↔
    (∀ w : List α, (future T f w) x = 0) := by
  constructor
  · intro h w
    have hsubset : chart T f tags ≤ zeroTests x := by
      apply Submodule.span_le.mpr
      rintro g ⟨t, ht, rfl⟩
      exact h t ht
    have hw : future T f w ∈ chart T f tags := by
      rw [complete_generator_certificate T f tags hseed hstep]
      exact Submodule.subset_span ⟨w, rfl⟩
    exact hsubset hw
  · intro h w _
    exact h w

end SpectralCertificates.DiscriminatorClosure
