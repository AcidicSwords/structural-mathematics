import Mathlib

/-!
# Partition-boundary joins and their exact observation characters

This source-independent module formalizes the structural law used by the
`PARTITION_BOUNDARY.md` finite connectivity interface. An upper-set question
is multiplicative under join. The full semiring convolution and the integer
Möbius/Smith analysis are stated and proved separately in the manuscript and
verified in `tests/verify_partition_boundary.py`; they are not yet claimed as
kernel-checked here.
-/

namespace SpectralCertificates.PartitionBoundary

variable {P : Type*} [SemilatticeSup P]

/-- An observation threshold q accepts a partition p when p refines q. -/
def Accepted (p q : P) : Prop := p ≤ q

/-- A context accepts a join iff it accepts both constituents. -/
theorem accepted_join_iff (p r q : P) :
    Accepted (p ⊔ r) q ↔ Accepted p q ∧ Accepted r q := by
  exact sup_le_iff

section Boolean

/-- A Boolean threshold is a monoid character of the join semilattice. -/
def accepts (p q : P) [DecidableLE P] : Bool := decide (Accepted p q)

theorem accepts_join (p r q : P) [DecidableLE P] :
    accepts (p ⊔ r) q = (accepts p q && accepts r q) := by
  simp [accepts, Accepted, sup_le_iff]

end Boolean

section Ring

variable {R : Type*} [CommSemiring R]

/-- The yes/no observation embeds as the indicator in a coefficient semiring. -/
def indicator (p q : P) [DecidableLE P] : R :=
  if p ≤ q then 1 else 0

/-- A partition join becomes multiplication in every upper-set coordinate. -/
theorem indicator_join (p r q : P) [DecidableLE P] :
    indicator (R := R) (p ⊔ r) q =
      indicator (R := R) p q * indicator (R := R) r q := by
  by_cases hp : p ≤ q <;> by_cases hr : r ≤ q <;>
    simp [indicator, sup_le_iff, hp, hr]

end Ring

end SpectralCertificates.PartitionBoundary