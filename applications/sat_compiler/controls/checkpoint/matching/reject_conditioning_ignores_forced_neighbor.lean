import ConditionedMatching
open CompatibilityPush.ConditionedMatching
example : Available [(0,1)] ({0} : Finset (Fin 2)) {0} 1 := by decide
