import SpectralCertificates.DetectorLattice

/-! Select a basis from the actual bounded-length source tags by local-ring lifting. -/

namespace SpectralCertificates.TaggedDetectors

open DetectorLattice
open scoped Matrix

variable {R d m ι : Type*} [CommRing R] [Fintype d]
variable (A : ι → Matrix d d R) (B : Matrix d m R)

abbrev Tag (ι m : Type*) (n : ℕ) := {p : List ι × m // p.1.length < n}

/-- A tag records a word in state order and a particular source output column. -/
def tagged (n : ℕ) (t : Tag ι m n) : lattice A B :=
  run (action A B) (seed A B t.val.2) t.val.1.reverse

theorem replay_tag [DecidableEq d] (n : ℕ) (t : Tag ι m n) :
    (tagged A B n t).val = (((t.val.1.map A).prod * B).col t.val.2) :=
  (coe_run A B _ _).trans (run_eq_product_column A B t.val.2 t.val.1)

variable [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R]

/-- A source basis can be selected among actual tagged words strictly shorter than the
intrinsic rank. The empty index type handles rank zero. -/
theorem exists_short_basis :
    ∃ (tags : Fin (Module.finrank R (lattice A B)) → Tag ι m (Module.finrank R (lattice A B)))
      (b : Basis (Fin (Module.finrank R (lattice A B))) R (lattice A B)),
      ∀ i, b i = tagged A B _ (tags i) := by
  classical
  let n := Module.finrank R (lattice A B)
  have values : Horizon.wordValues (action A B) (Set.range (seed A B)) (fun w => w.length < n) =
      Set.range (tagged A B n) := by
    ext v
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, w, hw, rfl⟩
      refine ⟨⟨(w.reverse, j), by simpa using hw⟩, ?_⟩
      simp [tagged]
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t.val.2, rfl⟩, t.val.1.reverse, by simpa using t.property, rfl⟩
  have hspan : Submodule.span R (Set.range (tagged A B n)) = ⊤ := by
    rw [← values]
    exact Horizon.local_horizon (action A B) _ (generated A B)
  letI : Module.FinitePresentation R (lattice A B) := Module.finitePresentation_of_finite R _
  obtain ⟨κ, pick, basis, htag⟩ := Module.exists_basis_of_span_of_flat (tagged A B n) hspan
  letI : Finite κ := Module.Finite.finite_basis basis
  letI := Fintype.ofFinite κ
  let e : κ ≃ Fin n := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis basis).symm
  refine ⟨fun i => pick (e.symm i), basis.reindex e, fun i => ?_⟩
  simpa only [Basis.reindex_apply] using htag (e.symm i)

omit [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R] in
/-- Completeness of a finite candidate follows from actual tags, seed inclusion
and one-step closure on its integral span. -/
theorem tagged_span_certificate [DecidableEq d] (tags : Finset (List ι × m)) :
    let P := Submodule.span R ((fun p : List ι × m => (((p.1.map A).prod * B).col p.2)) '' (tags : Set _))
    P = lattice A B ↔
      (∀ j, B.col j ∈ P) ∧ (∀ a v, v ∈ P → (A a).mulVecLin v ∈ P) := by
  intro P
  constructor
  · intro hP
    rw [hP]
    exact ⟨fun j => (seed A B j).property, invariant A B⟩
  · rintro ⟨hSeed, hStep⟩
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨w,j⟩, _, rfl⟩
      change (((w.map A).prod * B).col j) ∈ lattice A B
      rw [← run_eq_product_column A B j w]
      exact Submodule.subset_span ⟨_, ⟨j, rfl⟩, w.reverse, trivial, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨j,rfl⟩, w, _, rfl⟩
      exact run_mem _ P hStep w _ (hSeed j)

end SpectralCertificates.TaggedDetectors
