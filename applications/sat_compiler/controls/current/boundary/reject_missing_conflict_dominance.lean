import DominanceControls
open HallPush.SourceDominance
example : dominanceCheck (fun _ : Fin 1 => [(0 : Fin 3), 1]) [(0, 2)] 0 1 = true := by decide
