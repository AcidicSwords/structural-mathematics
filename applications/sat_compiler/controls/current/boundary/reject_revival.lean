import DominanceControls
open HallPush.DominanceSequence
example : applyPlan [((0 : Fin 2), 1), (1, 0)] (fun _ => true) 1 = false := by decide
