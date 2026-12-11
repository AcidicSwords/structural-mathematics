import ConditionedMatching
open CompatibilityPush.ConditionedMatching
example : SafePins [(0,1)] ({0,1} : Finset (Fin 2)) := by
  unfold SafePins
  decide
