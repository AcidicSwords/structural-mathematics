import AcquisitionBudget
open ResourcePush.Budget
-- Every local accounting inequality holds, but four new credits were spent.
example : (∀ _ : Fin 4, (1 : Nat) + 0 ≤ 0 + 1) →
    total 4 (fun _ => 1) ≤ 0 := by decide
