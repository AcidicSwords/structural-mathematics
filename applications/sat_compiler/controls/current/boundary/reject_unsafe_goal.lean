import DominanceControls
open HallPush.SourceDominance HallPush.DominanceControls
example : repair (0 : Fin 2) 1 (state2 false true) 1 = true := by decide
