import ClusterHall
import ClusterExamples
import BalancedMatchingCount

/-! Semantic controls for indispensable hypotheses and distinct receivers. -/

namespace CompatibilityPush.ClusterMatching.Controls

open PvsNP.CNF UniversalPush
open Examples

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

instance literalSatDecidable {n : Nat} (assignment : Fin n → Bool) (lit : Literal (Fin n)) :
    Decidable (lit.Sat assignment) := by
  cases lit <;> unfold Literal.Sat <;> infer_instance

instance clauseSatDecidable {n : Nat} (assignment : Fin n → Bool) (clause : Clause (Fin n)) :
    Decidable (Clause.Sat assignment clause) :=
  inferInstanceAs (Decidable (∃ lit ∈ clause, lit.Sat assignment))

instance sourceSatDecidable {n : Nat} (assignment : Fin n → Bool) (F : Formula (Fin n)) :
    Decidable (Sat assignment F) :=
  inferInstanceAs (Decidable (∀ clause ∈ F, Clause.Sat assignment clause))

def sharedBlocks (i : Fin 4) : List (Fin 5) :=
  match i.val with
  | 0 => [0, 2]
  | 1 => [0, 3]
  | 2 => [0, 4]
  | _ => [1, 2]

def sharedEdges : List (Fin 5 × Fin 5) := [(0,1), (2,3), (2,4), (3,4)]

def sharedWitness (v : Fin 5) : Bool := v.val == 0 || v.val == 2

theorem shared_source_satisfiable : Sat sharedWitness (source sharedBlocks sharedEdges) := by decide

theorem shared_blocks_not_owned : ¬ Owners sharedBlocks := by decide

theorem shared_components_are_cliques : CliqueComplete sharedEdges (representative sharedEdges) := by decide

theorem shared_blocks_have_two_resources :
    neighbors sharedBlocks (representative sharedEdges) Finset.univ = {0,2} := by decide

theorem shared_blocks_false_matching_deficit :
    (neighbors sharedBlocks (representative sharedEdges) Finset.univ).card <
      (Finset.univ : Finset (Fin 4)).card := by
  rw [shared_blocks_have_two_resources]
  decide

theorem shared_blocks_acquisition_rejected : acquire sharedBlocks sharedEdges = none := by decide

theorem clique_components_without_ownership_do_not_prove_hall_soundness :
    CliqueComplete sharedEdges (representative sharedEdges) ∧
    Satisfiable (source sharedBlocks sharedEdges) ∧
    (neighbors sharedBlocks (representative sharedEdges) Finset.univ).card <
      (Finset.univ : Finset (Fin 4)).card :=
  ⟨shared_components_are_cliques, ⟨sharedWitness, shared_source_satisfiable⟩,
    shared_blocks_false_matching_deficit⟩

def pathBlocks (i : Fin 2) : List (Fin 3) := if i.val = 0 then [0] else [2]
def pathEdges : List (Fin 3 × Fin 3) := [(0,1), (1,2)]
def pathWitness (v : Fin 3) : Bool := v.val != 1

theorem path_source_satisfiable : Sat pathWitness (source pathBlocks pathEdges) := by decide
theorem path_ownership : Owners pathBlocks := by decide
theorem path_not_clique_complete : ¬ CliqueComplete pathEdges (representative pathEdges) := by decide
theorem path_acquisition_rejected : acquire pathBlocks pathEdges = none := by decide

def k2Models : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun assignment => Sat assignment ColoringStall.source)

def k2Selectors : Finset (Fin 2 → Fin 6) :=
  Finset.univ.filter (Selection k2Blocks (representative k2Edges))

theorem k2_raw_model_count : k2Models.card = 12 := by decide
theorem k2_selector_count : k2Selectors.card = 6 := by decide
theorem k2_counting_receivers_differ : k2Models.card ≠ k2Selectors.card := by
  rw [k2_raw_model_count, k2_selector_count]
  decide

end CompatibilityPush.ClusterMatching.Controls
