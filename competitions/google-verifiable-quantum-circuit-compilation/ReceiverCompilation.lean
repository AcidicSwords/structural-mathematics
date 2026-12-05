import Mathlib

namespace QuantumCompetition.ReceiverCompilation
open scoped BigOperators

/-- Two mixed rank-one terms use one product and pure-coordinate corrections. -/
theorem mixed_expand {R : Type*} [CommSemiring R] (a b c d : R) :
    (a+d)*(c+b) = a*b+c*d+a*c+b*d := by ring

/-- The target is arbitrary, not initialized to zero. -/
theorem broadcast_cancel {R : Type*} [AddCommMonoid R]
    (z p u : R) (hp : p+p=0) :
    (z+p)+(p+u)=z+u := by
  calc
    _ = z+(p+p)+u := by ac_rfl
    _ = _ := by rw [hp, add_zero]

/-- The original syndrome register suffices for a locator-reduced receiver.
The hypothesis is evaluation agreement at every actual location. -/
theorem syndrome_pairing {F J K : Type*} [CommSemiring F]
    [Fintype J] [Fintype K] (e a : J → F) (r : K → F)
    (p : K → ℕ) (m : J → F)
    (h : ∀ j, ∑ k, r k * a j ^ p k = m j) :
    (∑ k, r k * (∑ j, e j * a j * a j ^ p k)) =
      ∑ j, e j * a j * m j := by
  calc
    _ = ∑ k, ∑ j, r k * (e j * a j * a j ^ p k) := by
      simp_rw [Finset.mul_sum]
    _ = ∑ j, ∑ k, r k * (e j * a j * a j ^ p k) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑ k, (e j * a j) * (r k * a j ^ p k) := by
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = (e j * a j) * (∑ k, r k * a j ^ p k) := by
          rw [Finset.mul_sum]
        _ = _ := by rw [h j]

/-- A checked separating moment map converts recurrence zeros into actual
root coverage. The full Vandermonde independence theorem is not hidden:
hSep is the explicit premise discharged by distinct nonzero locations
and enough consecutive moments in the written DQI argument. -/
theorem coverage_of_separating_moments {F J K : Type*} [Field F]
    [Fintype J] (e a : J → F) (p : K → ℕ) (B : F → F)
    (he : ∀ j, e j ≠ 0) (ha : ∀ j, a j ≠ 0)
    (hSep : ∀ v : J → F, (∀ k, ∑ j, v j * a j ^ p k = 0) →
      ∀ j, v j = 0)
    (h : ∀ k, ∑ j, (e j * a j * B (a j)) * a j ^ p k = 0) :
    ∀ j, B (a j) = 0 := by
  intro j
  exact (mul_eq_zero.mp (hSep (fun i => e i * a i * B (a i)) h j)).resolve_left
    (mul_ne_zero (he j) (ha j))

#print axioms mixed_expand
#print axioms broadcast_cancel
#print axioms syndrome_pairing
#print axioms coverage_of_separating_moments
end QuantumCompetition.ReceiverCompilation
