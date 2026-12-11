import PrefixProfile
open HallPush.PrefixProfile
example : Allowed (⟨∅, {(1 : Fin 2)}, ∅⟩ : Key 2 1) 1 true := by
  unfold Allowed
  decide
