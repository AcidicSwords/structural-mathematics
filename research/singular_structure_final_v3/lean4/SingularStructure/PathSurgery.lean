import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import SingularStructure.MatrixTree

/-!
# High-Dimensional Graph Path-Surgery Domination (Theorem 13)

1. `path_surgery_acyclic`: Replacing outgoing edges on `onP` by a sink-reaching
   path `nextP` always produces a valid sink-rooted spanning arborescence.
2. `path_surgery_exponent_domination`: Componentwise in arbitrary dimension `d`,
   the exponent difference `α(b_i T_i) - β(T_n)` is lower-bounded by the
   reduced-cost path budget.
-/

open scoped BigOperators

namespace SingularStructure

def spliceExit {n : ℕ} (f nextP : ExitMap n) (onP : Fin n → Prop) [DecidablePred onP] :
    ExitMap n :=
  fun u => if onP u then nextP u else f u

theorem path_surgery_acyclic {n : ℕ} (f nextP : ExitMap n)
    (onP : Fin n → Prop) [DecidablePred onP]
    (hP_closed : ∀ u, onP u → ∀ v, nextP u = some v → onP v)
    (hP_reach : ∀ u, onP u → ∃ k, (exitStep nextP)^[k] (some u) = none)
    (hf_reach : ∀ u, ∃ k, (exitStep f)^[k] (some u) = none ∨
                          ∃ v, onP v ∧ (exitStep f)^[k] (some u) = some v) :
    IsArborescence (spliceExit f nextP onP) := by
  have hP_splice : ∀ u, onP u → ∃ k, (exitStep (spliceExit f nextP onP))^[k] (some u) = none := by
    intro u hu
    obtain ⟨k, hk⟩ := hP_reach u hu
    refine ⟨k, ?_⟩
    revert u
    induction k with
    | zero => intro u _ hk; exact Option.noConfusion hk
    | succ m ih =>
      intro u hu hk
      rw [Function.iterate_succ_apply] at hk ⊢
      change (exitStep nextP)^[m] (nextP u) = none at hk
      change (exitStep (spliceExit f nextP onP))^[m] (if onP u then nextP u else f u) = none
      rw [if_pos hu]
      cases hnu : nextP u with
      | none =>
        clear hk ih
        induction m with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply]; exact ihr
      | some v =>
        rw [hnu] at hk
        exact ih v (hP_closed u hu v hnu) hk
  intro u
  obtain ⟨k, hk⟩ := hf_reach u
  revert u
  induction k with
  | zero =>
    intro u hk
    simp only [Function.iterate_zero, id_eq] at hk
    rcases hk with hnone | ⟨v, hv, hsome⟩
    · exact Option.noConfusion hnone
    · cases hsome
      exact hP_splice u hv
  | succ m ih =>
    intro u hk
    by_cases hu : onP u
    · exact hP_splice u hu
    · rw [Function.iterate_succ_apply] at hk
      change (exitStep f)^[m] (f u) = none ∨ ∃ v, onP v ∧ (exitStep f)^[m] (f u) = some v at hk
      cases hfu : f u with
      | none =>
        refine ⟨1, ?_⟩
        simp [exitStep, spliceExit, hu, hfu]
      | some w =>
        rw [hfu] at hk
        obtain ⟨r, hr⟩ := ih w hk
        refine ⟨r + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        change (exitStep (spliceExit f nextP onP))^[r] (if onP u then nextP u else f u) = none
        rw [if_neg hu, hfu]
        exact hr

theorem path_surgery_exponent_domination {n d : ℕ} {K : Type*} [LinearOrderedAddCommGroup K]
    (i₀ : Fin n) (onP : Finset (Fin n)) (hi₀ : i₀ ∈ onP)
    (w_old w_new : Fin n → Fin d → K) (m_min : Fin n → Fin d → K)
    (γ η : Fin d → K)
    (hm : ∀ u ∈ onP.erase i₀, ∀ s : Fin d, m_min u s ≤ w_old u s)
    (hbudget : ∀ s : Fin d,
      w_new i₀ s + ∑ u ∈ onP.erase i₀, (w_new u s - m_min u s) ≤ γ s + η s) :
    ∀ s : Fin d,
      (w_new i₀ s + ∑ u ∈ onP.erase i₀, w_new u s + ∑ u ∈ Finset.univ \ onP, w_old u s) ≤
      (γ s + η s + ∑ u ∈ onP.erase i₀, w_old u s + ∑ u ∈ Finset.univ \ onP, w_old u s) := by
  intro s
  have hsum : ∑ u ∈ onP.erase i₀, (w_new u s - w_old u s) ≤
      ∑ u ∈ onP.erase i₀, (w_new u s - m_min u s) := by
    refine Finset.sum_le_sum fun u hu => ?_
    exact sub_le_sub_left (hm u hu s) (w_new u s)
  have h1 : w_new i₀ s + ∑ u ∈ onP.erase i₀, (w_new u s - w_old u s) ≤ γ s + η s :=
    le_trans (add_le_add_left hsum _) (hbudget s)
  rw [Finset.sum_sub_distrib] at h1
  have h2 : w_new i₀ s + ∑ u ∈ onP.erase i₀, w_new u s ≤
      γ s + η s + ∑ u ∈ onP.erase i₀, w_old u s := by
    have := add_le_add_right h1 (∑ u ∈ onP.erase i₀, w_old u s)
    simpa [add_assoc, sub_add_cancel] using this
  exact add_le_add_right h2 _

end SingularStructure
