import SpectralCertificates.ValuedSeparation

/-! Rank-bounded rectangular trace tests for FI.05. The middle dimension is the
number of rows of a shared probe. Its index type, and either outer index type,
may be empty. -/

namespace SpectralCertificates.RankTests

open Matrix

variable {K a b : Type*} [Field K] [Fintype a] [Fintype b]
variable (k : Type*) [Fintype k]

omit [Fintype b] in
/-- A rectangular matrix factors through the prescribed row space exactly when
its field rank fits there. The construction first factors through the actual
image, then includes its coordinates into the target and fills the rest by zero. -/
theorem rank_le_iff_factor (Z : Matrix b a K) :
    Z.rank ≤ Fintype.card k ↔ ∃ (Y : Matrix b k K) (X : Matrix k a K), Y * X = Z := by
  classical
  constructor
  · intro hRank
    let f := Z.mulVecLin
    let image := LinearMap.range f
    let coordinates : image ≃ₗ[K] (Fin Z.rank → K) := (Module.finBasis K image).equivFun
    let fromImage := image.subtype.comp coordinates.symm.toLinearMap
    let toImage := coordinates.toLinearMap.comp f.rangeRestrict
    have comp_eq : fromImage.comp toImage = f := by
      apply LinearMap.ext
      intro x
      change ((coordinates.symm (coordinates (f.rangeRestrict x))) : b → K) = f x
      rw [LinearEquiv.symm_apply_apply]
      rfl
    let left := LinearMap.toMatrix' fromImage
    let right := LinearMap.toMatrix' toImage
    have hFactor : left * right = Z := by
      calc
        left * right = LinearMap.toMatrix' (fromImage.comp toImage) :=
          (LinearMap.toMatrix'_comp _ _).symm
        _ = LinearMap.toMatrix' f := congrArg LinearMap.toMatrix' comp_eq
        _ = Z := LinearMap.toMatrix'_toLin' Z
    let e : Fin Z.rank ↪ k := (Fin.castLEEmb hRank).trans (Fintype.equivFin k).symm.toEmbedding
    let cut := (1 : Matrix k k K).submatrix e id
    let pad := (1 : Matrix k k K).submatrix id e
    have hPad : cut * pad = 1 := by
      change (1 : Matrix k k K).submatrix e id * (1 : Matrix k k K).submatrix id e = 1
      rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, one_mul]
      exact Matrix.submatrix_one _ e.injective
    refine ⟨left * cut, pad * right, ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc cut pad right, hPad, Matrix.one_mul, hFactor]
  · rintro ⟨Y, X, rfl⟩
    exact (Matrix.rank_mul_le_left Y X).trans Y.rank_le_card_width

omit [Fintype b] in
/-- The empty middle dimension admits exactly zero, of any rectangular shape. -/
theorem zero_probe_rank_test (Z : Matrix b a K) :
    Z.rank ≤ Fintype.card (Fin 0) ↔ Z = 0 := by
  rw [rank_le_iff_factor (Fin 0)]
  constructor
  · rintro ⟨Y, X, rfl⟩
    ext i j
    simp [Matrix.mul_apply]
  · rintro rfl
    exact ⟨0, 0, Matrix.zero_mul _⟩

-- The two-dimensional identity is an exact obstruction to admitting a
-- one-row decomposition. Both factors must share the prescribed inner type.
example : ¬ ∃ (Y : Matrix (Fin 2) (Fin 1) K) (X : Matrix (Fin 1) (Fin 2) K), Y * X = 1 := by
  intro h
  have hRank := (rank_le_iff_factor (Fin 1) (1 : Matrix (Fin 2) (Fin 2) K)).2 h
  simp at hRank

omit [Fintype b] in
private theorem forall_rank_iff_factored (P : Matrix b a K → Prop) :
    (∀ Z : Matrix b a K, Z.rank ≤ Fintype.card k → P Z) ↔
      ∀ (X : Matrix k a K) (Y : Matrix b k K), P (Y * X) := by
  constructor
  · intro h X Y
    exact h _ ((rank_le_iff_factor k _).2 ⟨Y, X, rfl⟩)
  · intro h Z hRank
    obtain ⟨Y, X, rfl⟩ := (rank_le_iff_factor k Z).1 hRank
    exact h X Y

section Principal

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable [Algebra R K] [IsFractionRing R K]

/-- Every rank-at-most-k field test has a matching trace from one actual
source operator. Finite generation suffices even for a deficient source. -/
theorem mem_probeHull_iff_rank_trace (S : Submodule R (Matrix a b K)) (hS : S.FG)
    (A : Matrix a b K) :
    A ∈ Compression.probeHull k S ↔ ∀ Z : Matrix b a K, Z.rank ≤ Fintype.card k →
      ∃ B ∈ S, Matrix.trace (Z * B) = Matrix.trace (Z * A) := by
  rw [forall_rank_iff_factored k]
  exact Separation.mem_probeHull_iff_factored_trace S hS A

/-- Equality of all shared-probe images is equality of scalar trace images for
the entire rank-bounded test family. -/
theorem probeEquiv_iff_rank_trace_images (S T : Submodule R (Matrix a b K))
    (hS : S.FG) (hT : T.FG) :
    Compression.ModuleProbeEquiv k S T ↔ ∀ Z : Matrix b a K, Z.rank ≤ Fintype.card k →
      ∀ z : K, (∃ A ∈ S, Matrix.trace (Z * A) = z) ↔ (∃ A ∈ T, Matrix.trace (Z * A) = z) := by
  rw [forall_rank_iff_factored k]
  exact Separation.probeEquiv_iff_factored_trace_images S T hS hT

/-- As soon as all opposite-shaped rectangular matrices are visible, the
shared-probe hull recovers the complete integral source. -/
theorem probeHull_eq_of_full_rank_tests (S : Submodule R (Matrix a b K)) (hS : S.FG)
    (hk : min (Fintype.card a) (Fintype.card b) ≤ Fintype.card k) :
    Compression.probeHull k S = S := by
  apply le_antisymm _ (Compression.le_probeHull S)
  intro A hA
  apply (Separation.mem_iff_scalar_images (K := K) S hS A).2
  intro f
  obtain ⟨Z, hf⟩ := Separation.exists_matrix_trace f
  have hRank : Z.rank ≤ Fintype.card k :=
    (le_min Z.rank_le_card_width Z.rank_le_card_height).trans hk
  obtain ⟨B, hB, heq⟩ := (mem_probeHull_iff_rank_trace k S hS A).1 hA Z hRank
  exact ⟨B, hB, by simpa only [hf] using heq⟩

end Principal

section Valuation

variable (v : AddValuation K (WithTop ℚ))
variable [IsPrincipalIdealRing v.toValuation.valuationSubring]

/-- Additive valuation domination by an actual element of the finitely
generated lattice, for every field matrix of rank at most the probe row count. -/
theorem mem_probeHull_iff_rank_valuation
    (S : Submodule v.toValuation.valuationSubring (Matrix a b K)) (hS : S.FG)
    (A : Matrix a b K) :
    A ∈ Compression.probeHull k S ↔ ∀ Z : Matrix b a K, Z.rank ≤ Fintype.card k →
      ∃ B ∈ S, v (Matrix.trace (Z * B)) ≤ v (Matrix.trace (Z * A)) := by
  rw [forall_rank_iff_factored k]
  exact Separation.mem_probeHull_iff_factored_valuation v S hS A

/-- Equality of every additive-valuation threshold profile, including the
infinite threshold, exactly characterizes shared-probe equivalence. -/
theorem probeEquiv_iff_rank_valuation_profiles
    (S T : Submodule v.toValuation.valuationSubring (Matrix a b K))
    (hS : S.FG) (hT : T.FG) :
    Compression.ModuleProbeEquiv k S T ↔ ∀ Z : Matrix b a K, Z.rank ≤ Fintype.card k →
      ∀ t : WithTop ℚ, (∃ A ∈ S, v (Matrix.trace (Z * A)) ≤ t) ↔
        (∃ A ∈ T, v (Matrix.trace (Z * A)) ≤ t) := by
  rw [forall_rank_iff_factored k]
  exact Separation.probeEquiv_iff_factored_valuation_profiles v S T hS hT

omit [Fintype b] [Fintype k] [IsPrincipalIdealRing v.toValuation.valuationSubring] in
/-- With at least one probe row, every entrywise lower valuation bound on
the source passes to its entire hull. Bounds may differ across entries.
This uses one actual source witness for each requested row. -/
theorem probeHull_entry_bounds_iff [Nonempty k]
    (S : Submodule v.toValuation.valuationSubring (Matrix a b K))
    (bound : a → b → WithTop ℚ) :
    (∀ A ∈ Compression.probeHull k S, ∀ i j, bound i j ≤ v (A i j)) ↔
      ∀ A ∈ S, ∀ i j, bound i j ≤ v (A i j) := by
  classical
  constructor
  · intro h A hA
    exact h A (Compression.le_probeHull S hA)
  · intro h A hA i j
    obtain ⟨r⟩ := (inferInstance : Nonempty k)
    let X : Matrix k a K := fun _ t => if t = i then 1 else 0
    have extract (U : Matrix a b K) : (X * U) r j = U i j := by
      simp [X, Matrix.mul_apply]
    obtain ⟨B, hB, hBA⟩ := Compression.mem_probeHull.mp hA X
    have heq : B i j = A i j := by
      simpa only [extract] using congrArg (fun M : Matrix k b K => M r j) hBA
    rw [← heq]
    exact h B hB i j

end Valuation

end SpectralCertificates.RankTests

