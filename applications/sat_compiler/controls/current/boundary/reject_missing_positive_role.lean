import DominanceControls
open HallPush.SourceDominance
example : dominanceCheck (fun _ : Fin 1 => [(1 : Fin 2)]) [] 0 1 = true := by decide
