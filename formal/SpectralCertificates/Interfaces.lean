import Mathlib

/-! Candidate local lemmas for FI.01–08, uncompiled. They do not establish
    the full valued-lattice or source-bound checker theorems. -/
namespace SpectralCertificates

section Return
variable {d r : Type*} [Fintype d] [Fintype r]
variable {K : Type*} [CommRing K]

/-- Two low-rank errors with arbitrary nominal operator between them. -/
theorem return_factor (B : Matrix d r K) (C D : Matrix r d K)
    (A : Matrix d d K) :
    ((B * C) * A) * (B * D) = B * ((C * A) * B) * D := by
  simp only [Matrix.mul_assoc]

/-- Correlated endpoint observation reduces to a port trace. -/
theorem port_trace (L : Matrix d d K) (P : Matrix d r K)
    (H : Matrix r r K) (Q : Matrix r d K) :
    Matrix.trace ((L * P * H) * Q) = Matrix.trace (Q * L * P * H) := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Return

section Probe
variable {a b c k : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype k]
variable {K : Type*} [CommRing K]

/-- Local substitution of one operator on a shared probe, then composition. -/
theorem probe_postcompose (X : Matrix k a K) (A A' : Matrix a b K)
    (B : Matrix b c K) (h : X * A = X * A') :
    X * (A * B) = X * (A' * B) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h]

end Probe
end SpectralCertificates
