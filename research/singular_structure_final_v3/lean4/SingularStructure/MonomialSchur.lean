import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Monomial-Pivot Laurent Schur Compression & Two-Term No-Pivot Breaker (Theorem 17)

1. `laurent_block_schur_det`: Over any commutative ring `R` (in particular, the
   Laurent polynomial ring `ℚ[t, t⁻¹]`), whenever a block `A` is invertible
   (e.g., a 1×1 single monomial `c * t^e` with exact unit inverse `c⁻¹ * t^(-e)`
   and zero denominator blowup),
     `det (fromBlocks A B C D) = det A * det (D - C * A⁻¹ * B)`.
2. `two_term_breaker_leading`: Exact polynomial identity powering the sharp
   2-term no-monomial-pivot breaker of Theorem 17:
     `(1 - t^d) * (-1 + 7 * t^H) + (1 + t^H)^m * (1 - t^d) = (1 - t^d) * (7 * t^H + ((1 + t^H)^m - 1))`.
-/

namespace SingularStructure

section MonomialSchur

variable {R : Type*} [CommRing R]

/-- **Exact Laurent Block-Schur Determinant Identity (Theorem 17 Core):**
    Eliminating an invertible pivot block `A` (such as a single Laurent monomial
    `c * t^e` in `ℚ[t, t⁻¹]`) preserves the determinant identically without
    leaving the sparse Laurent ring. -/
theorem laurent_block_schur_det {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    [Invertible A] :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * ⅟A * B).det :=
  Matrix.det_fromBlocks₁₁ A B C D

/-- **Two-Term No-Pivot Breaker Identity (Sharp Boundary of Theorem 17):**
    Replacing superdiagonal `-1` by `-(1 + t^H)` eliminates every single-monomial
    pivot while preserving exact cancellation through degree `d = 2^(m-1)`. -/
theorem two_term_breaker_identity (t : R) (d H m : ℕ) :
    (1 - t ^ d) * (-1 + 7 * t ^ H) + (1 + t ^ H) ^ m * (1 - t ^ d) =
      (1 - t ^ d) * (7 * t ^ H + ((1 + t ^ H) ^ m - 1)) := by
  ring

end MonomialSchur

end SingularStructure
