import HallCubes
import ClusterControls

namespace CompatibilityPush.HallControls

open PvsNP.CNF
open CompatibilityPush.ClusterMatching CompatibilityPush.ConditionedMatching
open CompatibilityPush.SymbolicMatching CompatibilityPush.SymbolicHall CompatibilityPush.HallCubes

def smallBlock : Fin 1 → List (Fin 2) := fun _ => [0]

theorem optional_block_is_not_demanded :
    demandValue (compile smallBlock [] {0} id) {0} 0 = false := by decide

theorem optional_block_satisfies_hall_boundary :
    cutValue (compile smallBlock [] {0} id) {0} Finset.univ ∅ = true := by decide

theorem optional_block_has_pinned_model :
    Sat (fun v : Fin 2 => decide (v = 0)) (source smallBlock []) ∧
      Pins {0} {0} (fun v : Fin 2 => decide (v = 0)) := by
  unfold Pins
  decide

/-- An uncovered outside candidate remains a valid source witness even though
the proposed ordinary clause rejects the parameter assignment. -/
theorem uncovered_candidate_counterexample :
    checkCube smallBlock [] {1} id Finset.univ ∅ {1} = false ∧
      clauseValue (demandPins smallBlock {1} Finset.univ) {1} {1} = false ∧
      Sat (fun _ : Fin 2 => true) (source smallBlock []) ∧
      Pins {1} {1} (fun _ : Fin 2 => true) := by
  unfold Pins
  decide

theorem equal_capacity_is_not_a_deficiency :
    checkCube smallBlock [] ∅ id Finset.univ {0} ∅ = false := by decide

theorem blocker_literal_has_negative_polarity :
    clauseValue (∅ : Finset (Fin 2)) {1} ∅ = true := by decide

def generalizedBlock : Fin 1 → List (Fin 3) := fun _ => [0]
def generalizedEdges : List (Fin 3 × Fin 3) := [(0, 1)]

/-- One checked clause rejects both values of the second parameter.  It is a
region certificate, not a list containing two separately checked assignments. -/
theorem one_checked_clause_covers_two_assignments :
    checkCube generalizedBlock generalizedEdges {1, 2} id Finset.univ ∅ {1} = true ∧
      clauseValue (demandPins generalizedBlock {1, 2} Finset.univ) {1} {1} = false ∧
      clauseValue (demandPins generalizedBlock {1, 2} Finset.univ) {1} {1, 2} = false := by decide

theorem generalized_clause_keeps_the_satisfying_parameters :
    clauseValue (demandPins generalizedBlock {1, 2} Finset.univ) {1} ∅ = true ∧
      clauseValue (demandPins generalizedBlock {1, 2} Finset.univ) {1} {2} = true := by decide

end CompatibilityPush.HallControls
