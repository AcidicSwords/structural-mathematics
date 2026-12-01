import SpectralCertificates.ProbeModules

/-! FI.01 uses rectangular products: the span of all compatible products
over the coefficient ring. The entry algebra may be a larger field. -/

namespace SpectralCertificates.Compression
open Submodule
open scoped Pointwise

variable {O K a b c d : Type*} [CommRing O] [CommRing K] [Algebra O K]

theorem spanProduct_eq_map₂ [Fintype b] (S : Submodule O (Matrix a b K))
    (T : Submodule O (Matrix b c K)) :
    spanProduct S T = Submodule.map₂ (mulLinearMap O) S T :=
  (Submodule.map₂_eq_span_image2 (mulLinearMap O) S T).symm

/-- Taking spans before multiplication gives exactly the span of the original pairs. -/
theorem spanProduct_span [Fintype b] (S : Set (Matrix a b K)) (T : Set (Matrix b c K)) :
    spanProduct (span O S) (span O T) = span O (rawProd S T) := by
  rw [spanProduct_eq_map₂]
  exact Submodule.map₂_span_span O (mulLinearMap O) S T

theorem rawProd_assoc [Fintype b] [Fintype c] (S : Set (Matrix a b K))
    (T : Set (Matrix b c K)) (U : Set (Matrix c d K)) :
    rawProd (rawProd S T) U = rawProd S (rawProd T U) := by
  ext Z
  constructor
  · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, C, hC, rfl⟩
    exact ⟨A, hA, B * C, ⟨B, hB, C, hC, rfl⟩, (Matrix.mul_assoc A B C).symm⟩
  · rintro ⟨A, hA, _, ⟨B, hB, C, hC, rfl⟩, rfl⟩
    exact ⟨A * B, ⟨A, hA, B, hB, rfl⟩, C, hC, Matrix.mul_assoc A B C⟩

theorem spanProduct_assoc [Fintype b] [Fintype c] (S : Submodule O (Matrix a b K))
    (T : Submodule O (Matrix b c K)) (U : Submodule O (Matrix c d K)) :
    spanProduct (spanProduct S T) U = spanProduct S (spanProduct T U) := by
  have onSets (s : Set (Matrix a b K)) (t : Set (Matrix b c K)) (u : Set (Matrix c d K)) :
      spanProduct (spanProduct (span O s) (span O t)) (span O u) =
        spanProduct (span O s) (spanProduct (span O t) (span O u)) := by
    simp only [spanProduct_span, rawProd_assoc]
  simpa only [span_eq] using onSets S T U

theorem spanProduct_iSup_left [Fintype b] {ι : Type*} (S : ι → Submodule O (Matrix a b K))
    (T : Submodule O (Matrix b c K)) :
    spanProduct (⨆ i, S i) T = ⨆ i, spanProduct (S i) T := by
  simp only [spanProduct_eq_map₂, Submodule.map₂_iSup_left]

theorem spanProduct_iSup_right [Fintype b] {ι : Type*} (S : Submodule O (Matrix a b K))
    (T : ι → Submodule O (Matrix b c K)) :
    spanProduct S (⨆ i, T i) = ⨆ i, spanProduct S (T i) := by
  simp only [spanProduct_eq_map₂, Submodule.map₂_iSup_right]

theorem spanProduct_one_left [Fintype a] [DecidableEq a] (T : Submodule O (Matrix a b K)) :
    spanProduct (1 : Submodule O (Matrix a a K)) T = T := by
  have h (s : Set (Matrix a b K)) : rawProd ({1} : Set (Matrix a a K)) s = s := by
    ext Z
    simp [rawProd]
  have hs := spanProduct_span (O := O) ({1} : Set (Matrix a a K)) (T : Set (Matrix a b K))
  simp only [h, span_eq] at hs
  simpa only [Submodule.one_eq_span] using hs

theorem spanProduct_square [Fintype a] [DecidableEq a] (S T : Submodule O (Matrix a a K)) :
    spanProduct S T = S * T := (Submodule.mul_def O S T).symm

end SpectralCertificates.Compression
