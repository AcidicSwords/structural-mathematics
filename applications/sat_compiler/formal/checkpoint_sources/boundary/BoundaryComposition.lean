import BlockResidualProgram
import Mathlib.Data.Fintype.Prod

/-!
Exact composition of acquired boundary relations. Full coupled multiplicities
are retained, including goals involving eliminated variables. Nonnegative
integer marginalization preserves support, total counts, and successive
elimination. The cost theorem is conditional on explicitly supplied bounds for
every acquired/evaluated stage; no universal small-width hypothesis is assumed.
-/

namespace CompatibilityPush.BoundaryComposition

open PvsNP.CNF PreservationPush.SourceHornClosure
open CompatibilityPush.BlockResidual

universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

def project (R : X → Y → Prop) (y : Y) : Prop := ∃ x, R x y

theorem project_exact (R : X → Y → Prop) (y : Y) :
    project R y ↔ ∃ x, R x y := Iff.rfl

theorem project_with_outside (R : X → Y → Prop) (Q : Y → Prop) (y : Y) :
    project (fun x y => R x y ∧ Q y) y ↔ project R y ∧ Q y := by
  constructor
  · rintro ⟨x, hx, hq⟩
    exact ⟨⟨x, hx⟩, hq⟩
  · rintro ⟨⟨x, hx⟩, hq⟩
    exact ⟨x, hx, hq⟩

theorem project_compose (R : X → Y → Z → Prop) (z : Z) :
    (∃ y, project (fun x y => R x y z) y) ↔ ∃ xy : X × Y, R xy.1 xy.2 z := by
  constructor
  · rintro ⟨y, x, h⟩
    exact ⟨(x, y), h⟩
  · rintro ⟨⟨x, y⟩, h⟩
    exact ⟨y, x, h⟩

theorem project_compose_with_goal (R G : X → Y → Z → Prop) (z : Z) :
    (∃ y, project (fun x y => R x y z ∧ G x y z) y) ↔
      ∃ xy : X × Y, R xy.1 xy.2 z ∧ G xy.1 xy.2 z :=
  project_compose (fun x y z => R x y z ∧ G x y z) z

theorem finite_sum_positive (s : Finset X) (f : X → Nat) :
    0 < ∑ x ∈ s, f x ↔ ∃ x ∈ s, 0 < f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    constructor
    · intro h
      by_cases hp : 0 < f a
      · exact ⟨a, by simp, hp⟩
      · have hs : 0 < ∑ x ∈ s, f x := by omega
        obtain ⟨x, hx, hp⟩ := ih.mp hs
        exact ⟨x, Finset.mem_insert_of_mem hx, hp⟩
    · rintro ⟨x, hx, hp⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · have hs := ih.mpr ⟨x, hx, hp⟩
        omega

@[simp] theorem natIndicator_positive (p : Prop) [Decidable p] :
    (0 < (if p then 1 else 0 : Nat)) ↔ p := by
  by_cases h : p <;> simp [h]

def marginal [Fintype X] (weight : X → Y → Nat) (y : Y) : Nat :=
  ∑ x, weight x y

theorem marginal_positive_iff [Fintype X] (weight : X → Y → Nat) (y : Y) :
    0 < marginal weight y ↔ ∃ x, 0 < weight x y := by
  simp [marginal, finite_sum_positive]

theorem marginal_outside_factor [Fintype X]
    (weight : X → Y → Nat) (outside : Y → Nat) (y : Y) :
    marginal (fun x y => outside y * weight x y) y = outside y * marginal weight y := by
  simp only [marginal, Finset.mul_sum]

theorem marginal_compose [Fintype X] [Fintype Y]
    (weight : X → Y → Z → Nat) (z : Z) :
    (∑ y, marginal (fun x y => weight x y z) y) =
      ∑ xy : X × Y, weight xy.1 xy.2 z := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem marginal_swap [Fintype X] [Fintype Y]
    (weight : X → Y → Z → Nat) (z : Z) :
    (∑ y, marginal (fun x y => weight x y z) y) =
      ∑ x, marginal (fun y x => weight x y z) x := Finset.sum_comm

theorem marginal_indicator [Fintype X]
    (R : X → Y → Prop) [∀ x y, Decidable (R x y)] (y : Y) :
    marginal (fun x y => if R x y then 1 else 0) y =
      (Finset.univ.filter (fun x => R x y)).card := by
  simp [marginal]

theorem marginal_indicator_positive [Fintype X]
    (R : X → Y → Prop) [∀ x y, Decidable (R x y)] (y : Y) :
    0 < marginal (fun x y => if R x y then 1 else 0) y ↔ project R y := by
  rw [marginal_positive_iff]
  simp [project]

/-- The entire goal is inside the marginalized relation, including hidden coordinates. -/
theorem marginal_goal_positive [Fintype X]
    (R G : X → Y → Prop) [∀ x y, Decidable (R x y)]
    [∀ x y, Decidable (G x y)] (y : Y) :
    0 < marginal (fun x y => if R x y ∧ G x y then 1 else 0) y ↔
      ∃ x, R x y ∧ G x y := marginal_indicator_positive (fun x y => R x y ∧ G x y) y

/-- This decoder is a finite search, whose cardinality is charged separately. -/
def firstPositive (n : Nat) (weight : Fin n → Nat) : Option (Fin n) :=
  (List.finRange n).find? (fun a => decide (0 < weight a))

theorem firstPositive_sound (n : Nat) (weight : Fin n → Nat) (a : Fin n)
    (h : firstPositive n weight = some a) : 0 < weight a := by
  have hp := List.find?_some (p := fun b : Fin n => decide (0 < weight b)) h
  exact of_decide_eq_true hp

theorem firstPositive_none (n : Nat) (weight : Fin n → Nat) :
    firstPositive n weight = none ↔ ∀ a, weight a = 0 := by
  simp only [firstPositive, List.find?_eq_none, List.mem_finRange, true_implies,
    decide_eq_true_eq, Nat.not_lt, Nat.le_zero]

theorem firstPositive_exists (n : Nat) (weight : Fin n → Nat) :
    (∃ a, firstPositive n weight = some a) ↔ 0 < ∑ a, weight a := by
  rw [finite_sum_positive]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, firstPositive_sound n weight a ha⟩
  · rintro ⟨a, ha⟩
    cases h : firstPositive n weight with
    | none => have hz := (firstPositive_none n weight).mp h a; omega
    | some b => exact ⟨b, rfl⟩

section Block

variable {n : Nat} {V : Type}

theorem singleton_injective : Function.Injective (singleton (n := n)) := by
  intro a b h
  have hh := congrFun h a
  simpa [BlockResidual.singleton] using hh

def selectorAssignments (edges : List (Fin n × V)) (outside : V → Bool) :
    Finset (Fin n → Bool) := (allowed edges outside).image singleton

theorem selector_count_exact (edges : List (Fin n × V)) (outside : V → Bool) :
    (selectorAssignments edges outside).card = (allowed edges outside).card := by
  exact Finset.card_image_of_injective _ singleton_injective

theorem selector_assignment_sound (edges : List (Fin n × V)) (outside : V → Bool)
    (inside : Fin n → Bool) (h : inside ∈ selectorAssignments edges outside) :
    Sat (join inside outside) (fragment edges) := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
  exact singleton_fragment edges outside a ha

theorem source_with_outside_goal (F G : Formula V)
    (edges : List (Fin n × V)) (outside : V → Bool) :
    (∃ inside, Sat (join inside outside) (source (F ++ G) edges)) ↔
      Sat outside F ∧ Sat outside G ∧ 0 < (compileResidual edges).eval outside := by
  rw [projected_source_exact, sat_append]
  exact and_assoc

def goalLiftCount (F : Formula V) (edges : List (Fin n × V))
    (G : Formula (Sum (Fin n) V)) (outside : V → Bool) : Nat :=
  ∑ inside : Fin n → Bool,
    if formulaValue (join inside outside) (source F edges ++ G) then 1 else 0

theorem source_with_arbitrary_goal (F : Formula V) (edges : List (Fin n × V))
    (G : Formula (Sum (Fin n) V)) (outside : V → Bool) :
    0 < goalLiftCount F edges G outside ↔
      ∃ inside, Sat (join inside outside) (source F edges) ∧ Sat (join inside outside) G := by
  simp only [goalLiftCount, finite_sum_positive, Finset.mem_univ, true_and,
    natIndicator_positive, formulaValue_correct, sat_append]

theorem count_magnitude_bound (edges : List (Fin n × V)) (outside : V → Bool) :
    residualCount edges outside < 2 ^ n := by
  have hc : (allowed edges outside).card ≤ n := by
    simpa using Finset.card_le_univ (allowed edges outside)
  have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) hc
  have hn : 0 < 2 ^ (allowed edges outside).card := Nat.pow_pos (by decide)
  unfold residualCount
  omega

def evalCounted (outside : V → Bool) : Expr V → Nat × Nat
  | .one => (1, 1)
  | .negAtom v => (if outside v then 0 else 1, 1)
  | .add a b =>
      let x := evalCounted outside a
      let y := evalCounted outside b
      (x.1 + y.1, x.2 + y.2 + 1)
  | .mul a b =>
      let x := evalCounted outside a
      let y := evalCounted outside b
      (x.1 * y.1, x.2 + y.2 + 1)
  | .pred a =>
      let x := evalCounted outside a
      (x.1 - 1, x.2 + 1)

theorem evalCounted_value (outside : V → Bool) (e : Expr V) :
    (evalCounted outside e).1 = e.eval outside := by
  induction e <;> simp_all [evalCounted, Expr.eval]

theorem evalCounted_visits (outside : V → Bool) (e : Expr V) :
    (evalCounted outside e).2 = e.nodes := by
  induction e <;> simp_all [evalCounted, Expr.nodes]

theorem compiled_evaluation_exact (edges : List (Fin n × V)) (outside : V → Bool) :
    evalCounted outside (compileResidual edges) =
      (residualCount edges outside, 2 * edges.length + 4 * n + 2) := by
  apply Prod.ext
  · rw [evalCounted_value, compileResidual_eval]
  · rw [evalCounted_visits, compileResidual_nodes]

end Block

theorem boolean_boundary_cells (w : Nat) :
    Fintype.card (Fin w → Bool) = 2 ^ w := by simp

theorem direct_kernel_terms (b w : Nat) :
    Fintype.card ((Fin b → Bool) × (Fin w → Bool)) = 2 ^ (b + w) := by
  simp [pow_add]

def compositionCost (stageCosts : List Nat) : Nat := stageCosts.sum

theorem composition_cost_bound (stageCosts : List Nat) (bound : Nat)
    (h : ∀ c ∈ stageCosts, c ≤ bound) :
    compositionCost stageCosts ≤ stageCosts.length * bound := by
  induction stageCosts with
  | nil => simp [compositionCost]
  | cons c costs ih =>
    have hc := h c (by simp)
    have hi := ih (fun d hd => h d (by simp [hd]))
    simp only [compositionCost, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    unfold compositionCost at hi
    omega

/-- All stage costs include acquisition, readout and reconstruction. -/
theorem polynomial_composition_budget (stageCosts : List Nat) (N exponent : Nat)
    (steps : stageCosts.length ≤ N)
    (each : ∀ c ∈ stageCosts, c ≤ N ^ exponent) :
    compositionCost stageCosts ≤ N ^ (exponent + 1) := by
  calc
    compositionCost stageCosts ≤ stageCosts.length * N ^ exponent :=
      composition_cost_bound stageCosts (N ^ exponent) each
    _ ≤ N * N ^ exponent := Nat.mul_le_mul_right _ steps
    _ = N ^ (exponent + 1) := by simp [pow_succ, Nat.mul_comm]

end CompatibilityPush.BoundaryComposition
