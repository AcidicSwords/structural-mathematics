import Mathlib
import Lean.Replay

/-!
Exact, finite algebra used by the latent-structure experiments. These are
elementary consequences of triangle inequality and linearity, not claims of
new general mathematical results. No imported project theorem is strengthened.

The covariance bound allows arbitrary finite column cardinality. The final
span lemma is the coherent lift of equality on reachable basis states; the
premise must include phases, and is stronger than equal classical output bits.
-/

namespace LatentCompilation

open scoped BigOperators

section Covariance

variable {I C D : Type*} [Fintype I] [Fintype C] [Fintype D]

def gram (a : I → C → ℝ) (i j : I) : ℝ := ∑ c, a i c * a j c

/-- Four times the source's two-body normalization. -/
def costFour (a : I → C → ℝ) : ℝ := ∑ c, (∑ i, |a i c|) ^ 2

def floorFour (g : I → I → ℝ) : ℝ := ∑ i, ∑ j, |g i j|

theorem cost_expansion (a : I → C → ℝ) :
    costFour a = ∑ i, ∑ j, ∑ c, |a i c * a j c| := by
  unfold costFour
  calc
    (∑ c, (∑ i, |a i c|) ^ 2) = ∑ c, ∑ i, ∑ j, |a i c| * |a j c| := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [pow_two, Fintype.sum_mul_sum]
    _ = ∑ i, ∑ j, ∑ c, |a i c * a j c| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [abs_mul]

/-- Every finite real factorization obeys the same covariance floor. -/
theorem covariance_floor (a : I → C → ℝ) : floorFour (gram a) ≤ costFour a := by
  rw [cost_expansion]
  unfold floorFour gram
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact Finset.abs_sum_le_sum_abs _ _

/-- A source attaining the bound is globally optimal among all finite
factorizations of the same covariance, including a different column count. -/
theorem global_optimum_of_attainment (a : I → C → ℝ) (b : I → D → ℝ)
    (same : gram b = gram a) (attains : costFour a = floorFour (gram a)) :
    costFour a ≤ costFour b := by
  rw [attains, ← same]
  exact covariance_floor b

/-- Even without attainment, the exact current gap bounds every possible gain. -/
theorem improvement_le_gap (a : I → C → ℝ) (b : I → D → ℝ)
    (same : gram b = gram a) :
    costFour a - costFour b ≤ costFour a - floorFour (gram a) := by
  have lower := covariance_floor b
  rw [same] at lower
  linarith

/-- A no-cancellation witness supplies exact global optimality. It need not
make all coefficients positive: row-pair signs may differ. -/
theorem attains_of_no_cancellation (a : I → C → ℝ)
    (h : ∀ i j, |∑ c, a i c * a j c| = ∑ c, |a i c * a j c|) :
    costFour a = floorFour (gram a) := by
  rw [cost_expansion]
  unfold floorFour gram
  simp only [h]

end Covariance

section Reachability

variable {X K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
  [AddCommMonoid W] [Module K W]

/-- Constraints reverse the inclusion of possible states. This is an exact
order-reversing relation; it does not equip the state set with probabilities. -/
def vanishesOn (s : Set X) : Set (X → K) := {f | ∀ x ∈ s, f x = 0}

theorem vanishing_antitone {s t : Set X} (h : s ⊆ t) :
    vanishesOn (K := K) t ⊆ vanishesOn s := by
  intro f hf x hx
  exact hf x (h hx)

/-- Equality on each attained basis vector extends to coherent superpositions
by linearity. Equal probabilities alone would not establish this premise. -/
theorem equality_on_reachable_span (f g : V →ₗ[K] W) (s : Set V)
    (same : ∀ x ∈ s, f x = g x) :
    ∀ x ∈ Submodule.span K s, f x = g x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact same x hx
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul k x _ hx => simp only [map_smul, hx]

/-- Intermediate values may differ on an exceptional fiber if the actual
receiver annihilates that entire fiber. The receiver is allowed to depend on
the original input, so this is stronger than replacing a globally equal map. -/
theorem receiver_ignores_exceptional_fiber {Y : Type*} (n : X → Y)
    (exceptional : Set Y) (f g : Y → V) (receiver : X → V →ₗ[K] W)
    (same : ∀ y ∉ exceptional, f y = g y)
    (zero : ∀ x, n x ∈ exceptional → receiver x = 0) :
    ∀ x, receiver x (f (n x)) = receiver x (g (n x)) := by
  intro x
  by_cases h : n x ∈ exceptional
  · rw [zero x h]
    rfl
  · rw [same (n x) h]

/-- A norm with a trivial zero fiber makes the chosen value of the internal
reciprocal at zero irrelevant to a scalar-times-input consumer. -/
theorem zero_fiber_scaling (n : V → K) (f g : K → K)
    (same : ∀ k, k ≠ 0 → f k = g k)
    (zero : ∀ x, n x = 0 → x = 0) :
    ∀ x, f (n x) • x = g (n x) • x := by
  intro x
  by_cases h : n x = 0
  · rw [zero x h]
    simp
  · rw [same (n x) h]

end Reachability

end LatentCompilation

#check LatentCompilation.covariance_floor
#check LatentCompilation.global_optimum_of_attainment
#check LatentCompilation.improvement_le_gap
#check LatentCompilation.equality_on_reachable_span
#print axioms LatentCompilation.cost_expansion
#print axioms LatentCompilation.covariance_floor
#print axioms LatentCompilation.global_optimum_of_attainment
#print axioms LatentCompilation.improvement_le_gap
#print axioms LatentCompilation.attains_of_no_cancellation
#print axioms LatentCompilation.vanishing_antitone
#print axioms LatentCompilation.equality_on_reachable_span
#check LatentCompilation.receiver_ignores_exceptional_fiber
#check LatentCompilation.zero_fiber_scaling
#print axioms LatentCompilation.receiver_ignores_exceptional_fiber
#print axioms LatentCompilation.zero_fiber_scaling

open Lean in
run_cmd
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut project : Std.HashMap Name ConstantInfo := {}
  for (name, info) in (← getEnv).constants do
    if (`LatentCompilation).isPrefixOf name then
      -- Lean also emits unsafe native-code artifacts for executable definitions.
      -- As in the core audit, replay kernel declarations, not those artifacts.
      -- Every proof's transitive axiom dependencies are still inspected below.
      unless info.isUnsafe || info.isPartial do
        for ax in (← collectAxioms name) do
          unless allowed.contains ax do
            throwError "{name} depends on unexpected axiom {ax}"
        project := project.insert name info
  if project.isEmpty then throwError "no latent-compilation declarations found"
  let base ← importModules #[{ module := `Mathlib }] {}
  let checked ← Environment.replay project base
  for (name, _) in project.toList do
    if base.contains name || !checked.contains name then
      throwError "fresh kernel replay did not introduce {name}"
  logInfo m!"PASS_FRESH_KERNEL_REPLAY: {project.size} latent-compilation declarations over pinned Mathlib"
