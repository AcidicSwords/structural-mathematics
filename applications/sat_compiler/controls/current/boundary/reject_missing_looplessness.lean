import DominanceControls
open HallPush.SourceDominance
example : dominanceCheck (fun _ : Fin 1 => [(0 : Fin 2), 1]) [(0, 0)] 0 1 = true := by decide
