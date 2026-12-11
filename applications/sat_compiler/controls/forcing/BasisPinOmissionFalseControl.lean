import PinnedBasisObstruction

open PinnedBasisObstruction

example : det2 (1 : ℚ) 1 1 (-1) ≠ 0 → dualEq4 (1 : ℚ) 1 1 (-1) 2 = 0 := by
  intro _
  rw [hadamard_eq4_is_even.2.2.1]
  decide
