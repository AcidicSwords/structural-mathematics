import SignedMatchingSoundness

open MatchingFanout SignedMatchingEscape SignedMatchingSoundness

example : Matchable (fun a b => weight a b ≠ 0) ({2, 3, 4, 5} : Finset Nat) ↔
    partition weight [2, 3, 4, 5] ≠ 0 := by
  constructor
  · intro _
    rw [cancellation_has_actual_matching.1]
    decide
  · intro _
    exact cancellation_has_actual_matching.2
