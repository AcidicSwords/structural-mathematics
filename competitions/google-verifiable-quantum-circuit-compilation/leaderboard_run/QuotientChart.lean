import Mathlib

/-! Exact change of polynomial representative for the DQI phase observed at a locator root. -/

namespace QuantumCompetition.DQI

open Polynomial

variable {K : Type*} [Field K]

/-- Multiplying the public modulus and its argument by the same monic factor
multiplies the Euclidean remainder by that factor. Repeated factors are allowed. -/
theorem scaled_remainder (x Q J : K[X]) (hQ : Q.Monic) (hJ : J.Monic) :
    (Q*x) %ₘ (Q*J) = Q*(x %ₘ J) := by
  apply (div_modByMonic_unique (x /ₘ J) (Q*(x %ₘ J)) (hQ.mul hJ) ?_).2
  constructor
  · calc
      Q*(x %ₘ J) + (Q*J)*(x /ₘ J) = Q*((x %ₘ J) + J*(x /ₘ J)) := by ring
      _ = Q*x := by rw [modByMonic_add_div x hJ]
  · rw [degree_mul, degree_mul, degree_eq_natDegree hQ.ne_zero]
    exact WithBot.add_lt_add_left (by simp) (degree_modByMonic_lt x hJ)

/-- Z = Q*T + L. A degree-reduced representative for the scan modulo the
locator uses a finite remainder modulo J and a quotient of d*L at infinity. -/
theorem mixed_quotient (d Q J T L B : K[X]) (hQ : Q.Monic) (hJ : J.Monic) :
    (d*(Q*T+L)) %ₘ (Q*J) + (Q*J)*B =
      Q*((d*T) %ₘ J + J*(B-(d*L /ₘ (Q*J)))) + d*L := by
  rw [show d*(Q*T+L) = Q*(d*T) + d*L by ring, add_modByMonic,
      scaled_remainder (d*T) Q J hQ hJ,
      modByMonic_eq_sub_mul_div (d*L) (hQ.mul hJ)]
  ring

/-- At every physical root the public factor Q transports the scan value. -/
theorem physical_readout (d Q J T L B : K[X]) (hQ : Q.Monic) (hJ : J.Monic)
    (s : K) (root : d.eval s = 0) :
    ((d*(Q*T+L)) %ₘ (Q*J) + (Q*J)*B).eval s =
      Q.eval s * ((d*T) %ₘ J + J*(B-(d*L /ₘ (Q*J)))).eval s := by
  rw [mixed_quotient d Q J T L B hQ hJ, eval_add, eval_mul, eval_mul, root,
      zero_mul, add_zero]

#print axioms scaled_remainder
#print axioms mixed_quotient
#print axioms physical_readout

end QuantumCompetition.DQI
