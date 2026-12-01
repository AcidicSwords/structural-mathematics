import Mathlib

/-! Uncompiled candidate local lemmas for OC.01–07. No general DVR theorem is
    represented by these declarations. See Blueprint.md for exact obligations. -/
namespace SpectralCertificates.Compression

section Probe
variable {a b c k : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype k]
variable {K : Type*} [CommRing K]

/-- Equality of actual images of a set of operators under every shared probe. -/
def ProbeEquiv (S T : Set (Matrix a b K)) : Prop :=
  ∀ X : Matrix k a K, ∀ Y : Matrix k b K,
    (∃ A ∈ S, X * A = Y) ↔ (∃ A ∈ T, X * A = Y)

/-- Raw compatible product set, prior to taking additive span. -/
def rawProd (S : Set (Matrix a b K)) (T : Set (Matrix b c K)) :
    Set (Matrix a c K) := {Z | ∃ A ∈ S, ∃ B ∈ T, A * B = Z}

/-- The forward direction of the product congruence on raw operator sets. -/
theorem product_forward (S S' : Set (Matrix a b K))
    (T T' : Set (Matrix b c K))
    (hS : ProbeEquiv (k := k) S S') (hT : ProbeEquiv (k := k) T T')
    (X : Matrix k a K) (Y : Matrix k c K)
    (h : ∃ Z ∈ rawProd S T, X * Z = Y) :
    ∃ Z ∈ rawProd S' T', X * Z = Y := by
  rcases h with ⟨Z, hZ, hXY⟩
  rcases hZ with ⟨A, hA, B, hB, hAB⟩
  obtain ⟨A', hA', eA⟩ := (hS X (X * A)).mp ⟨A, hA, rfl⟩
  obtain ⟨B', hB', eB⟩ := (hT (X * A) ((X * A) * B)).mp ⟨B, hB, rfl⟩
  refine ⟨A' * B', ⟨A', hA', B', hB', rfl⟩, ?_⟩
  rw [← Matrix.mul_assoc, eA, eB, Matrix.mul_assoc, hAB, hXY]

/-- Raw product equivalence; the submodule product theorem additionally needs
    image of span = span of image. -/
theorem product_equiv (S S' : Set (Matrix a b K))
    (T T' : Set (Matrix b c K))
    (hS : ProbeEquiv (k := k) S S') (hT : ProbeEquiv (k := k) T T') :
    ProbeEquiv (k := k) (rawProd S T) (rawProd S' T') := by
  intro X Y
  constructor
  · exact product_forward S S' T T' hS hT X Y
  · exact product_forward S' S T' T
      (fun X Y => (hS X Y).symm) (fun X Y => (hT X Y).symm) X Y
end Probe

section Hankel
variable {F : Type*} [Field F]
/-- Core zero-divisor exclusion for the all-prime anti-diagonal construction.
    A separate coefficient-convolution lemma must identify this with the
    actual matrix test. -/
theorem nonzero_convolution (u v : Polynomial F) (hu : u ≠ 0) (hv : v ≠ 0) :
    u * v ≠ 0 := mul_ne_zero hu hv
end Hankel
end SpectralCertificates.Compression
