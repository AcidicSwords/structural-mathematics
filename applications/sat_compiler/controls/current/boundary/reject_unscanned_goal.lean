import DominanceControls
open PvsNP.CNF HallPush.PureParameters
example : pureCheck [[Literal.pos (0 : Fin 2)], [.neg 0]] 0 true = true := by decide
