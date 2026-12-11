import ResourceControls

/- Expected semantic rejection: a target-only future block forbids this suffix. -/
example : Disjoint ({0} : Finset (Fin 1)) ({0} : Finset (Fin 1)) := by
  decide
