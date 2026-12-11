import SuccinctTraceValidity

open PvsNP PvsNP.Circuits ForcingPush.SuccinctTraceValidity

example : IdleRows false (rows (BooleanCircuit.const 0 true)) := by
  change false = false ∧ false = true ∧ True
  decide
