import PrefixProfile
open CompatibilityPush.ConditionedMatching
example : SafePins [((0 : Fin 1), 0)] {0} := by
  unfold SafePins
  decide
