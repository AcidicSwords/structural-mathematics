import SourceProfileDistinction

/-! Restricting exact linear interface answers to zero/nonzero does not remove
the dimension forced by an isolating continuation family. This is deliberately
a linear-interface theorem, not a lower bound on arbitrary algorithms. -/
namespace ResolutionNext.ZeroOnlyLinearInterface

open scoped BigOperators

universe u v w
variable {K : Type u} [Field K]
variable {A : Type v} [Fintype A] [DecidableEq A]
variable {M : Type w} [AddCommGroup M] [Module K M]

/-- A support diagonal can be normalized without changing the represented
states, proving independence even if nonzero response magnitudes vary. -/
theorem independent_of_zero_only_readout (encode : A → M) (read : A → M →ₗ[K] K)
    (hread : ∀ a b, read b (encode a) = 0 ↔ a ≠ b) :
    LinearIndependent K encode := by
  classical
  let normalized (b : A) : M →ₗ[K] K := (read b (encode b))⁻¹ • read b
  apply ZeroPush.EqualityResidual.independent_of_delta_readout encode normalized
  intro a b
  by_cases hab : a = b
  · subst b
    have hn : read a (encode a) ≠ 0 := by
      intro hz
      exact ((hread a a).mp hz) rfl
    simp [normalized, hn]
  · have hz : read b (encode a) = 0 := (hread a b).mpr hab
    simp [normalized, hab, hz]

theorem dimension_of_zero_only_readout [Module.Finite K M]
    (encode : A → M) (read : A → M →ₗ[K] K)
    (hread : ∀ a b, read b (encode a) = 0 ↔ a ≠ b) :
    Fintype.card A ≤ Module.finrank K M :=
  (independent_of_zero_only_readout encode read hread).fintype_card_le_finrank

/-- The repository's actual equality source has 2^n isolated residuals. Even
zero-only linear replies to every fixed suffix require dimension at least 2^n.
The same source still has the previously proved n-factor nonlinear description. -/
theorem equality_zero_only_dimension [Module.Finite K M] (n : Nat)
    (encode : ZeroPush.EqualityResidual.Bits n → M)
    (read : ZeroPush.EqualityResidual.Bits n → M →ₗ[K] K)
    (hread : ∀ s t, read t (encode s) ≠ 0 ↔
      ZeroPush.EqualityResidual.Satisfies n (s,t)) :
    2^n ≤ Module.finrank K M := by
  have hzero : ∀ s t, read t (encode s) = 0 ↔ s ≠ t := by
    intro s t
    have h := hread s t
    rw [ZeroPush.EqualityResidual.satisfies_iff_equal] at h
    simpa only [not_not] using not_congr h
  have hd := dimension_of_zero_only_readout encode read hzero
  simpa [ZeroPush.EqualityResidual.Bits, Fintype.card_fun] using hd

end ResolutionNext.ZeroOnlyLinearInterface
