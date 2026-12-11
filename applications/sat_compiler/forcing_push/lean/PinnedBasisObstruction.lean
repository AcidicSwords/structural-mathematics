import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unary pins constrain a common matching basis

This file proves algebraic statements, not an unrestricted lower bound.
`pinParity` is the necessary unary parity condition for a perfect-matching
signature.  The same matrix is used on all four ports of equality.  Equality
uses the dual matrix; `dual_contraction` records the gluing law explicitly.

Connecting the nonzero support below to an unweighted matching graph requires
support faithfulness.  In particular, that connection is not automatic for
signed weighted gadgets: different matchings can cancel.
-/

namespace PinnedBasisObstruction

variable {K : Type*} [Field K]

def det2 (a b c d : K) : K := a * d - b * c

/-- A unary signature has support in one parity class. -/
def pinParity (x y : K) : Prop := x = 0 ∨ y = 0

/-- Both columns of an invertible 2 by 2 matrix can be parity-pure only when
the matrix is diagonal or antidiagonal.  All displayed nonzero entries are
proved nonzero, rather than silently inferred from the word "basis". -/
theorem pins_force_monomial (a b c d : K)
    (hinv : det2 a b c d ≠ 0)
    (hp0 : pinParity a c) (hp1 : pinParity b d) :
    (b = 0 ∧ c = 0 ∧ a ≠ 0 ∧ d ≠ 0) ∨
    (a = 0 ∧ d = 0 ∧ b ≠ 0 ∧ c ≠ 0) := by
  rcases hp0 with ha | hc
  · rcases hp1 with hb | hd
    · exact False.elim (hinv (by simp [det2, ha, hb]))
    · right
      refine ⟨ha, hd, ?_, ?_⟩
      · intro hb
        exact hinv (by simp [det2, ha, hb])
      · intro hc
        exact hinv (by simp [det2, ha, hc])
  · rcases hp1 with hb | hd
    · left
      refine ⟨hb, hc, ?_, ?_⟩
      · intro ha
        exact hinv (by simp [det2, ha, hb])
      · intro hd
        exact hinv (by simp [det2, hb, hd])
    · exact False.elim (hinv (by simp [det2, hc, hd]))

/-- If B = [[a,b],[c,d]], the dual, up to nonzero scalar, is
C = adj(B)^T = [[d,-c],[-b,a]].  Applying C and B on the two sides of an
edge multiplies its contraction by det(B).  Applying B to both sides would
not in general preserve the contraction. -/
theorem dual_contraction (a b c d x₀ x₁ y₀ y₁ : K) :
    (d * x₀ - c * x₁) * (a * y₀ + b * y₁) +
      (-b * x₀ + a * x₁) * (c * y₀ + d * y₁) =
    det2 a b c d * (x₀ * y₀ + x₁ * y₁) := by
  unfold det2
  ring

/-- The transformed EQ4 tensor at an output of Hamming weight k, using the
same dual matrix C on every port.  EQ4 has precisely its all-zero and
all-one input entries equal to one.  Only k in {0,1,2,3,4} is used below. -/
def dualEq4 (a b c d : K) (k : Nat) : K :=
  d ^ (4 - k) * (-b) ^ k + (-c) ^ (4 - k) * a ^ k

/-- Preserving both unary pins under one invertible common basis leaves the
dual transformed EQ4 with exactly its original two support points.  This
is stronger than parity: its weight-two entries also vanish. -/
theorem pins_preserve_dual_eq4_support (a b c d : K)
    (hinv : det2 a b c d ≠ 0)
    (hp0 : pinParity a c) (hp1 : pinParity b d) :
    dualEq4 a b c d 0 ≠ 0 ∧
    dualEq4 a b c d 1 = 0 ∧
    dualEq4 a b c d 2 = 0 ∧
    dualEq4 a b c d 3 = 0 ∧
    dualEq4 a b c d 4 ≠ 0 := by
  rcases pins_force_monomial a b c d hinv hp0 hp1 with
    ⟨hb, hc, ha, hd⟩ | ⟨ha, hd, hb, hc⟩
  · simp [dualEq4, hb, hc, ha, hd]
  · simp [dualEq4, ha, hd, hb, hc]

/-- Hadamard is invertible over the rationals. -/
theorem hadamard_invertible : det2 (1 : ℚ) 1 1 (-1) ≠ 0 := by
  norm_num [det2]

/-- Hadamard really does escape the two-point EQ4 support: its dual transform
has nonzero values at every even weight, including weight two. -/
theorem hadamard_eq4_is_even :
    dualEq4 (1 : ℚ) 1 1 (-1) 0 = 2 ∧
    dualEq4 (1 : ℚ) 1 1 (-1) 1 = 0 ∧
    dualEq4 (1 : ℚ) 1 1 (-1) 2 = 2 ∧
    dualEq4 (1 : ℚ) 1 1 (-1) 3 = 0 ∧
    dualEq4 (1 : ℚ) 1 1 (-1) 4 = 2 := by
  norm_num [dualEq4]

/-- The same Hadamard basis sends both pins to mixed-parity unary vectors.
Thus the support escape does not preserve the unary matching requirement. -/
theorem hadamard_pins_have_mixed_parity :
    ¬ pinParity (1 : ℚ) 1 ∧ ¬ pinParity (1 : ℚ) (-1) := by
  norm_num [pinParity]

end PinnedBasisObstruction

#print axioms PinnedBasisObstruction.pins_force_monomial
#print axioms PinnedBasisObstruction.dual_contraction
#print axioms PinnedBasisObstruction.pins_preserve_dual_eq4_support
#print axioms PinnedBasisObstruction.hadamard_invertible
#print axioms PinnedBasisObstruction.hadamard_eq4_is_even
#print axioms PinnedBasisObstruction.hadamard_pins_have_mixed_parity
