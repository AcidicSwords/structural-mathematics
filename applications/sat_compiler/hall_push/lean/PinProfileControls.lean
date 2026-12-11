import PinProfile
import ClusterControls
import Mathlib.Data.Fintype.Prod

namespace CompatibilityPush.PinProfileControls

open PvsNP.CNF
open CompatibilityPush.ClusterMatching CompatibilityPush.ConditionedMatching CompatibilityPush.PinProfile

def noBlocks : Fin 0 → List (Fin 3) := fun i => Fin.elim0 i
def oneEdge : List (Fin 3 × Fin 3) := [(0, 2)]

theorem terminal_profiles_do_not_record_future_pin_conflicts :
    profile noBlocks oneEdge Finset.univ {0} = profile noBlocks oneEdge Finset.univ {1} ∧
      SafePins oneEdge {0} ∧ SafePins oneEdge {1} ∧
      ¬ SafePins oneEdge {0, 2} ∧ SafePins oneEdge {1, 2} := by
  simp [profile, coveredBlocks, outsideNeighbors, SafePins, oneEdge]

theorem target_safety_is_not_implied_by_equal_profiles :
    profile noBlocks oneEdge Finset.univ {0} = profile noBlocks oneEdge Finset.univ {0, 2} ∧
      SafePins oneEdge {0} ∧ ¬ SafePins oneEdge {0, 2} := by
  simp [profile, coveredBlocks, outsideNeighbors, SafePins, oneEdge]

def unownedTrueWitness : Fin 3 → Bool := fun v => decide (v ≠ 0)

/-- Atom 2 belongs to no positive block.  Forgetting it still destroys an
actual model and therefore invalidates a claim about all models or counts. -/
theorem unowned_outside_neighbor_is_semantically_visible :
    outsideNeighbors oneEdge {0, 1} {1} = ∅ ∧
      outsideNeighbors oneEdge {0, 1} {0} = {2} ∧
      Sat unownedTrueWitness (source noBlocks oneEdge) ∧
      ¬ Sat (overwrite {0, 1} {0} unownedTrueWitness) (source noBlocks oneEdge) := by
  decide

theorem a_goal_on_pins_is_not_exterior_invariant :
    ¬ ExteriorInvariant (Finset.univ : Finset (Fin 1)) (fun w => w 0 = false) := by
  intro h
  have he := h (fun _ => false) (fun _ => true) (by
    intro v hv
    exact False.elim (hv (Finset.mem_univ v)))
  have hfalse := he.mp rfl
  cases hfalse

end CompatibilityPush.PinProfileControls
