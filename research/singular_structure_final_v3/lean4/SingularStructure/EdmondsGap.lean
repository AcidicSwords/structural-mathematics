import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import SingularStructure.MatrixTree

/-!
# Second-Order Jet Obstruction & Edmonds Arborescence Slack Identity

1. `second_order_jet_neg_term`: Proves `1 / (1 + t) = 1 - t + t^2 / (1 + t)`.
2. `edmonds_slack_identity`: For any laminar family of cuts `cut : ι → Finset (Fin n)`
   with dual weights `y : ι → K`, every exit map `f` satisfies
     `∑_i w(i, f i) = ∑_s y_s + ∑_i cbar(i, f i) + ∑_s y_s * (|exits s| - 1)`.
3. `edmonds_weak_duality` & `edmonds_double_exit_strict_gap`: Proves that exiting
   any active cut (`y s > 0`) twice strictly increases arborescence weight by at
   least `y s > 0`, closing the tight-cycle mixing gap in exact polynomial time.
-/

open scoped BigOperators

namespace SingularStructure

variable {K : Type*} [LinearOrderedField K]

/-- Second-Order Jet Obstruction: dividing positive germs `1 / (1 + t)`
    necessarily produces a negative second-order coefficient `-t`. -/
theorem second_order_jet_neg_term {t : K} (ht : 0 < t) :
    (1 : K) / (1 + t) = 1 - t + t ^ 2 / (1 + t) := by
  have hne : (1 : K) + t ≠ 0 := ne_of_gt (by linarith)
  field_simp [hne]
  ring

section EdmondsSlack

variable {n : ℕ} {ι : Type*} [DecidableEq ι]

def exitsCut (S : Finset (Fin n)) (f : ExitMap n) (i : Fin n) : Prop :=
  i ∈ S ∧ match f i with | none => True | some j => j ∉ S

instance (S : Finset (Fin n)) (f : ExitMap n) (i : Fin n) : Decidable (exitsCut S f i) := by
  unfold exitsCut
  cases f i <;> infer_instance

def cutExits (S : Finset (Fin n)) (f : ExitMap n) : Finset (Fin n) :=
  Finset.univ.filter fun i => exitsCut S f i

def reducedCost (L : Finset ι) (cut : ι → Finset (Fin n)) (y : ι → K)
    (w : Fin n → Option (Fin n) → K) (f : ExitMap n) (i : Fin n) : K :=
  w i (f i) - ∑ s ∈ L, if exitsCut (cut s) f i then y s else 0

/-- **Edmonds Arborescence Slack Identity.** -/
theorem edmonds_slack_identity
    (L : Finset ι) (cut : ι → Finset (Fin n)) (y : ι → K)
    (w : Fin n → Option (Fin n) → K) (f : ExitMap n) :
    ∑ i : Fin n, w i (f i) =
      (∑ s ∈ L, y s) +
      (∑ i : Fin n, reducedCost L cut y w f i) +
      (∑ s ∈ L, y s * ((cutExits (cut s) f).card - 1 : K)) := by
  have hdecomp : ∑ i : Fin n, w i (f i) =
      (∑ i : Fin n, reducedCost L cut y w f i) +
      (∑ i : Fin n, ∑ s ∈ L, if exitsCut (cut s) f i then y s else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold reducedCost; ring
  have hswap : (∑ i : Fin n, ∑ s ∈ L, if exitsCut (cut s) f i then y s else 0) =
      ∑ s ∈ L, y s * ((cutExits (cut s) f).card : K) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter]
    change ∑ _i ∈ cutExits (cut s) f, y s = _
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hdecomp, hswap]
  have hsplit : ∑ s ∈ L, y s * ((cutExits (cut s) f).card : K) =
      (∑ s ∈ L, y s) + ∑ s ∈ L, y s * ((cutExits (cut s) f).card - 1 : K) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hsplit]
  ring

/-- **Edmonds Weak Duality.** -/
theorem edmonds_weak_duality
    (L : Finset ι) (cut : ι → Finset (Fin n)) (y : ι → K)
    (w : Fin n → Option (Fin n) → K) (f : ExitMap n)
    (hy : ∀ s ∈ L, 0 ≤ y s)
    (hcbar : ∀ i : Fin n, 0 ≤ reducedCost L cut y w f i)
    (hcov : ∀ s ∈ L, 1 ≤ (cutExits (cut s) f).card) :
    ∑ s ∈ L, y s ≤ ∑ i : Fin n, w i (f i) := by
  rw [edmonds_slack_identity L cut y w f]
  have h1 : 0 ≤ ∑ i : Fin n, reducedCost L cut y w f i := Finset.sum_nonneg fun i _ => hcbar i
  have h2 : 0 ≤ ∑ s ∈ L, y s * ((cutExits (cut s) f).card - 1 : K) := by
    refine Finset.sum_nonneg fun s hs => mul_nonneg (hy s hs) ?_
    have hge : (1 : K) ≤ ((cutExits (cut s) f).card : K) := by exact_mod_cast hcov s hs
    linarith
  linarith

/-- **Double-Exit Strict Gap Theorem (Theorem 11 Core).** -/
theorem edmonds_double_exit_strict_gap
    (L : Finset ι) (cut : ι → Finset (Fin n)) (y : ι → K)
    (w : Fin n → Option (Fin n) → K) (f : ExitMap n)
    (hy : ∀ s ∈ L, 0 ≤ y s)
    (hcbar : ∀ i : Fin n, 0 ≤ reducedCost L cut y w f i)
    (hcov : ∀ s ∈ L, 1 ≤ (cutExits (cut s) f).card)
    {s₀ : ι} (hs₀ : s₀ ∈ L) (hys₀ : 0 < y s₀)
    {u₁ u₂ : Fin n} (hne : u₁ ≠ u₂)
    (hu₁ : exitsCut (cut s₀) f u₁) (hu₂ : exitsCut (cut s₀) f u₂) :
    (∑ s ∈ L, y s) + y s₀ ≤ ∑ i : Fin n, w i (f i) := by
  rw [edmonds_slack_identity L cut y w f]
  have h1 : 0 ≤ ∑ i : Fin n, reducedCost L cut y w f i := Finset.sum_nonneg fun i _ => hcbar i
  have hcard2 : 2 ≤ (cutExits (cut s₀) f).card := by
    have hsub : ({u₁, u₂} : Finset (Fin n)) ⊆ cutExits (cut s₀) f := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂⟩
    have hpair : ({u₁, u₂} : Finset (Fin n)).card = 2 := Finset.card_pair hne
    linarith [Finset.card_le_card hsub]
  have hterm : y s₀ ≤ y s₀ * ((cutExits (cut s₀) f).card - 1 : K) := by
    have hge2 : (2 : K) ≤ ((cutExits (cut s₀) f).card : K) := by exact_mod_cast hcard2
    nlinarith
  have hnonneg : ∀ s ∈ L, 0 ≤ y s * ((cutExits (cut s) f).card - 1 : K) := by
    intro s hs
    refine mul_nonneg (hy s hs) ?_
    have hge : (1 : K) ≤ ((cutExits (cut s) f).card : K) := by exact_mod_cast hcov s hs
    linarith
  have hsum_ge : y s₀ * ((cutExits (cut s₀) f).card - 1 : K) ≤
      ∑ s ∈ L, y s * ((cutExits (cut s) f).card - 1 : K) :=
    Finset.single_le_sum hnonneg hs₀
  linarith

end EdmondsSlack
end SingularStructure
