import AcquisitionBudget
open ResourcePush.Budget
-- A unit per-step bound is not a unit total bound.
example : (∀ _ : Fin 4, (1 : Nat) ≤ 1) →
    total 4 (fun _ => 1) ≤ 1 := by decide
