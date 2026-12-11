import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Independent factors compose by conjunction. The factorization hypothesis is
the full source incidence factorization, not just disconnected exclusions.
Conditioning budgets add across factors. The polynomial corollary exposes
each hypothesis instead of supplying a bound for arbitrary SAT sources.
-/

namespace MatchingExtension.IndependentComposition

theorem existence_product {J : Type*} {V : J → Type*}
    (P : ∀ j, V j → Prop) :
    (∃ x : ∀ j, V j, ∀ j, P j (x j)) ↔ ∀ j, ∃ x, P j x := by
  constructor
  · rintro ⟨x, hx⟩ j
    exact ⟨x j, hx j⟩
  · intro h
    exact ⟨fun j => Classical.choose (h j), fun j => Classical.choose_spec (h j)⟩

theorem independent_fiber_product {J : Type*} [Fintype J] [DecidableEq J]
    {V : J → Type*} [∀ j, Fintype (V j)] (P : ∀ j, V j → Prop)
    [∀ j, DecidablePred (P j)] :
    Fintype.card (∀ j, {x : V j // P j x}) =
      ∏ j, Fintype.card {x : V j // P j x} := Fintype.card_pi

def conditioningBudget {J : Type*} [Fintype J] (width localWork : J → Nat) : Nat :=
  ∑ j, 2 ^ width j * localWork j

theorem largest_width_budget {J : Type*} [Fintype J]
    (width localWork : J → Nat) (w p : Nat)
    (hw : ∀ j, width j ≤ w) (hp : ∀ j, localWork j ≤ p) :
    conditioningBudget width localWork ≤ Fintype.card J * (2 ^ w * p) := by
  calc
    conditioningBudget width localWork ≤ ∑ _j : J, 2 ^ w * p := by
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hw j)) (hp j)
    _ = _ := by simp

/-- Source-acquired sufficient conditions for a fixed polynomial total budget. -/
theorem polynomial_budget_of_local_bounds {J : Type*} [Fintype J]
    (width localWork : J → Nat) (N c d : Nat)
    (hcount : Fintype.card J ≤ N)
    (hbranch : ∀ j, 2 ^ width j ≤ N ^ c)
    (hwork : ∀ j, localWork j ≤ N ^ d) :
    conditioningBudget width localWork ≤ N ^ (c + d + 1) := by
  calc
    conditioningBudget width localWork ≤ ∑ _j : J, N ^ c * N ^ d := by
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul (hbranch j) (hwork j)
    _ = Fintype.card J * (N ^ c * N ^ d) := by simp
    _ ≤ N * (N ^ c * N ^ d) := Nat.mul_le_mul_right _ hcount
    _ = N ^ (c + d + 1) := by simp [pow_add, Nat.mul_comm]

end MatchingExtension.IndependentComposition
