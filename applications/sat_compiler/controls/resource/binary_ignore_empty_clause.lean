import BinaryControls

/- Expected semantic rejection: the zero-variable source still has an explicit
empty clause. Vacuous implication consistency cannot satisfy it. -/
example : PvsNP.CNF.Clause.Sat (fun _ : Fin 0 => false) [] := by
  decide
