import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! Rootwise observations preserved by a derivative quotient in characteristic two. -/
namespace QuantumCompetition.DerivativeShift

open Polynomial

variable {K : Type*} [Field K] [CharP K 2]

/-- Includes arbitrary division remainders and arbitrary multiplicity of the observed root. -/
theorem derivative_response (G D H R : K[X]) (b : K) (k : ℕ)
    (division : G ^ 2 + X ^ (2 * k + 1) = D * H + R) (root : D.eval b = 0) :
    b ^ (2 * k) = D.derivative.eval b * H.eval b + R.derivative.eval b := by
  have h := congrArg (fun P : K[X] => P.derivative.eval b) division
  simpa [derivative_add, derivative_sq, derivative_X_pow, derivative_mul,
    (CharTwo.two_eq_zero : (2 : K) = 0), Nat.cast_add, Nat.cast_mul, root] using h

/-- A zero derivative of the remainder suffices at this one nonzero observed root. -/
theorem recover_at_root (G D H R : K[X]) (b B V : K) (k : ℕ)
    (division : G ^ 2 + X ^ (2 * k + 1) = D * H + R) (root : D.eval b = 0)
    (nonzero : b ≠ 0) (remainder : R.derivative.eval b = 0)
    (observation : D.derivative.eval b * V = B) :
    B * H.eval b / b ^ (2 * k) = V := by
  apply (div_eq_iff (pow_ne_zero _ nonzero)).2
  have h := derivative_response G D H R b k division root
  rw [remainder, add_zero] at h
  rw [← observation, h]
  ring

/-- One residual division repairs repeated padding where U evaluates to one.
The conclusion factors the inverse derivative without a site-dependent inversion. -/
theorem repaired_inverse (G D H R U L : K[X]) (b : K)
    (division : G ^ 2 + X = D * H + R)
    (repair : R * U = D * L)
    (root : D.eval b = 0) (vanish : R.eval b = 0) (unit : U.eval b = 1) :
    D.derivative.eval b * (H.eval b + L.eval b) = 1 := by
  have first : 1 = D.derivative.eval b * H.eval b + R.derivative.eval b := by
    apply Eq.symm
    have eq := derivative_response G D H R b 0 (by simpa using division) root
    simpa using eq.symm
  have eq := congrArg (fun P : K[X] => P.derivative.eval b) repair
  have second : R.derivative.eval b = D.derivative.eval b * L.eval b := by
    simpa [derivative_mul, root, vanish, unit] using eq
  rw [mul_add, ← second, ← first]

end QuantumCompetition.DerivativeShift
