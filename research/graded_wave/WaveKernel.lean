import SpectralCertificates.ContextualDegree

/-!
# A certified wave observation kernel using the repository's existing Möbius theorem

The new weighted wave response is a Boolean zeta transform of the diagonal
interaction grades. No inverse of 2, Walsh matrix, or integer modulus is used.
This connects the new observer theory to the checked RR.03 contextual-degree
calculus without modifying the historical workbench.
-/

namespace SpectralCertificates.WaveKernel

open ContextualDegree

variable {R : Type*} [CommRing R]

/-- The Walsh-response chart after the integer Boolean-zeta factorization. -/
def response (f : Finset ℕ → R) (s : Finset ℕ) : R :=
  zeta (fun t => (-2 : R) ^ t.card * f t) s

/-- A weighted Walsh response vanishes in every possible continuation exactly
when the weighted interaction in every degree vanishes. -/
theorem zero_iff_diagonal (f : Finset ℕ → R) :
    (∀ s, response f s = 0) ↔
      (∀ s, (-2 : R) ^ s.card * f s = 0) := by
  constructor
  · intro h s
    have all_zero : (zeta (fun t => (-2 : R) ^ t.card * f t) :
        Finset ℕ → R) = (fun _ => 0) := by
      funext t
      exact h t
    calc
      (-2 : R) ^ s.card * f s =
          mobius (zeta (fun t => (-2 : R) ^ t.card * f t)) s := by
            exact (mobius_zeta (G := R) (fun t : Finset ℕ => (-2 : R) ^ t.card * f t) s).symm
      _ = 0 := by
        rw [all_zero]
        simp [mobius]
  · intro h s
    unfold response zeta
    apply Finset.sum_eq_zero
    intro t ht
    exact h t

/-- Equality of every future response can be tested by separate, degree-weighted
coordinates. It does NOT imply equality of the unweighted physical moments. -/
theorem response_eq_iff (f g : Finset ℕ → R) :
    (∀ s, response f s = response g s) ↔
      (∀ s, (-2 : R) ^ s.card * f s = (-2 : R) ^ s.card * g s) := by
  have subtract (s : Finset ℕ) :
      response (fun t => f t - g t) s = response f s - response g s := by
    unfold response zeta
    simp only [mul_sub, Finset.sum_sub_distrib]
  constructor
  · intro h s
    have hz : ∀ t, response (fun u => f u - g u) t = 0 := by
      intro t
      rw [subtract, h t, sub_self]
    have hf := (zero_iff_diagonal (fun t => f t - g t)).mp hz s
    exact sub_eq_zero.mp (by simpa only [mul_sub] using hf)
  · intro h s
    unfold response zeta
    apply Finset.sum_congr rfl
    intro t ht
    exact h t

end SpectralCertificates.WaveKernel
