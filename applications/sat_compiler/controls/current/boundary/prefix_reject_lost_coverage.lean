import PrefixProfile
open HallPush.PrefixProfile
example : Simulates (⟨∅, ∅, ∅⟩ : Key 2 1) ⟨{0}, ∅, ∅⟩ := by
  unfold Simulates
  decide
