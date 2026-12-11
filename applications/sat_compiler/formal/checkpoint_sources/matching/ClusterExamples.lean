import ClusterMatching

namespace CompatibilityPush.ClusterMatching.Examples

open PvsNP.CNF UniversalPush

def k2Blocks (i : Fin 2) : List (Fin 6) := if i.val = 0 then [0,1,2] else [3,4,5]
def k2Edges : List (Fin 6 × Fin 6) := [(0,3), (1,4), (2,5)]
def k2Pick (i : Fin 2) : Fin 6 := if i.val = 0 then 0 else 4

theorem k2_actual_source : source k2Blocks k2Edges = ColoringStall.source := by decide

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem k2_components_acquired :
    acquire k2Blocks k2Edges = some (components k2Edges).table := by decide

theorem k2_selection_checked : Selection k2Blocks (representative k2Edges) k2Pick := by
  constructor
  · decide
  · decide

theorem k2_matching_supplies_model : Sat (assignment k2Pick) ColoringStall.source := by
  rw [← k2_actual_source]
  exact selection_satisfies k2Blocks k2Edges (representative k2Edges)
    (acquire_sound _ _ _ k2_components_acquired) k2Pick k2_selection_checked

def k4Blocks (i : Fin 4) : List (Fin 12) :=
  match i.val with
  | 0 => [0,1,2]
  | 1 => [3,4,5]
  | 2 => [6,7,8]
  | _ => [9,10,11]
def k4Edges : List (Fin 12 × Fin 12) :=
  [(0,3),(1,4),(2,5),(0,6),(1,7),(2,8),(0,9),(1,10),(2,11),
   (3,6),(4,7),(5,8),(3,9),(4,10),(5,11),(6,9),(7,10),(8,11)]

theorem k4_actual_source : source k4Blocks k4Edges = ColoringStall.k4Source := by decide

theorem k4_components_acquired :
    acquire k4Blocks k4Edges = some (components k4Edges).table := by decide

theorem k4_three_resources :
    neighbors k4Blocks (representative k4Edges) Finset.univ = {0,1,2} := by decide

theorem k4_hall_cut_checked :
    (neighbors k4Blocks (representative k4Edges) Finset.univ).card <
      (Finset.univ : Finset (Fin 4)).card := by
  rw [k4_three_resources]
  decide

theorem k4_hall_refutes_actual_source : ¬ Satisfiable ColoringStall.k4Source := by
  rw [← k4_actual_source]
  exact hall_cut_unsatisfiable k4Blocks k4Edges (representative k4Edges)
    (acquire_sound _ _ _ k4_components_acquired) Finset.univ k4_hall_cut_checked

/-- Both preceding fixed points enter the newly acquired class, and their
answers follow from a two-edge matching and the 4-to-3 Hall cut respectively. -/
theorem both_previous_fixed_points_resolved :
    Satisfiable ColoringStall.source ∧ ¬ Satisfiable ColoringStall.k4Source :=
  ⟨⟨assignment k2Pick, k2_matching_supplies_model⟩, k4_hall_refutes_actual_source⟩

end CompatibilityPush.ClusterMatching.Examples
