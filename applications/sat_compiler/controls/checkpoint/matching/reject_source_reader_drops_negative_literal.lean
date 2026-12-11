import ClusterReader
open CompatibilityPush.ClusterMatching PvsNP.CNF
example : (readSource [[Literal.pos (0 : Fin 2), Literal.neg 1]]).isSome = true := by decide
