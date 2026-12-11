import DominanceSequence
import PureRestriction
import TwinQuotient

namespace HallPush.DominanceControls

open HallPush.SourceDominance HallPush.PureParameters
open HallPush.DominanceSequence

def state2 (a c : Bool) (z : Fin 2) : Bool := if z = 0 then a else c

def sourceValue2 (blocks : List (List (Fin 2)))
    (edges : List (Fin 2 × Fin 2)) (w : Fin 2 → Bool) : Bool :=
  blocks.all (fun block => block.any w) &&
    edges.all (fun e => !(w e.1 && w e.2))

def modelCount2 (blocks : List (List (Fin 2)))
    (edges : List (Fin 2 × Fin 2)) : Nat :=
  ([(false, false), (false, true), (true, false), (true, true)].filter
    (fun p => sourceValue2 blocks edges (state2 p.1 p.2))).length

def pinnedCount2 (blocks : List (List (Fin 2)))
    (edges : List (Fin 2 × Fin 2)) : Nat :=
  ([(false, false), (false, true), (true, false), (true, true)].filter
    (fun p => sourceValue2 blocks edges (state2 p.1 p.2) && !p.2)).length

theorem nonadjacent_twins_three_models : modelCount2 [[0, 1]] [] = 3 := by decide

theorem adjacent_twins_two_models : modelCount2 [[0, 1]] [(0, 1)] = 2 := by decide

theorem pinned_twins_one_model : pinnedCount2 [[0, 1]] [] = 1 := by decide

theorem twins_pass_checker :
    dominanceCheck (fun _ : Fin 1 => [(0 : Fin 2), 1]) [] 0 1 = true := by decide

theorem safe_repair_goals :
    SafeLiteral (0 : Fin 2) 1 (.pos 0) ∧ SafeLiteral (0 : Fin 2) 1 (.neg 1) := by
  unfold SafeLiteral
  decide

end HallPush.DominanceControls
