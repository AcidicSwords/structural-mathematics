import PrefixProfile
open HallPush.PrefixProfile
example : Simulates (⟨∅, ∅, {(0 : Fin 2)}⟩ : Key 2 1) ⟨∅, ∅, ∅⟩ := by
  unfold Simulates
  decide
