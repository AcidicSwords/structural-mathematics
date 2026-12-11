import BoundaryReader
open PvsNP.CNF CompatibilityPush.BoundaryReader
def badSource : Formula (Sum (Fin 1) (Fin 1)) :=
  [[Literal.pos (.inl 0)], [Literal.neg (.inl 0)]]
def missingConstraint : Proposal 1 (Fin 1) := ⟨[], []⟩
example : (acquire badSource missingConstraint).isSome = true := by decide
