import Mathlib

/-!
# Boolean zeta and signed wave cancellation

The exact integer identity behind the graded modular observer. No Fourier
matrix inversion is assumed. The substrate is a finite Boolean subset lattice.
The high-grade cutoff theorem is over arbitrary commutative rings.
-/

namespace SpectralCertificates.WaveMoment

variable {ι : Type*} [DecidableEq ι]

/-- Signed subset interference: every present bit contributes either 1 or -2. -/
theorem signed_subset_sum (s : Finset ι) :
    (∑ t ∈ s.powerset, (-2 : ℤ) ^ t.card) = (-1 : ℤ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hdouble :
          (∑ t ∈ s.powerset, (-2 : ℤ) ^ (insert a t).card) =
            (∑ t ∈ s.powerset, (-2 : ℤ) ^ t.card) * (-2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t ht
        have hat : a ∉ t := by
          intro h
          exact ha ((Finset.mem_powerset.mp ht) h)
        rw [Finset.card_insert_of_not_mem hat, pow_succ]
      calc
        (∑ t ∈ (insert a s).powerset, (-2 : ℤ) ^ t.card)
            = (∑ t ∈ s.powerset, (-2 : ℤ) ^ t.card) +
                (∑ t ∈ s.powerset, (-2 : ℤ) ^ (insert a t).card) := by
                  exact Finset.sum_powerset_insert ha _
        _ = (∑ t ∈ s.powerset, (-2 : ℤ) ^ t.card) +
              (∑ t ∈ s.powerset, (-2 : ℤ) ^ t.card) * (-2) := by
                rw [hdouble]
        _ = (-1 : ℤ) ^ s.card + (-1 : ℤ) ^ s.card * (-2) := by rw [ih]
        _ = (-1 : ℤ) ^ (insert a s).card := by
              rw [Finset.card_insert_of_not_mem ha, pow_succ]
              ring

/-- The Walsh character on an intersection is a sum of signed subset
interactions. This is the entrywise integral Walsh/zeta factorization. -/
theorem walsh_zeta_entry (a y : Finset ι) :
    (-1 : ℤ) ^ (a ∩ y).card =
      ∑ s ∈ (a ∩ y).powerset, (-2 : ℤ) ^ s.card :=
  (signed_subset_sum (a ∩ y)).symm

/-- Any grade at or above a nilpotent precision bound is annihilated. -/
theorem graded_zero {R : Type*} [CommRing R]
    (b d : ℕ) (hb : (-2 : R) ^ b = 0) (h : b ≤ d) :
    (-2 : R) ^ d = 0 := by
  have hd : d = b + (d - b) := by omega
  rw [hd, pow_add, hb, zero_mul]

end SpectralCertificates.WaveMoment
