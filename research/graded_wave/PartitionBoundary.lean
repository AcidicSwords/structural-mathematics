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
def accepts (p q : P) [DecidableLE P] : Bool := decide (p ≤ q)

theorem accepts_join (p r q : P) [DecidableLE P] :
    accepts (p ⊔ r) q = (accepts p q && accepts r q) := by
  by_cases hp : p ≤ q <;> by_cases hr : r ≤ q <;>
    simp [accepts, sup_le_iff, hp, hr]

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

namespace SpectralCertificates.PartitionBoundary

section ZetaConvolution

variable {P R : Type*} [SemilatticeSup P] [Fintype P] [DecidableEq P]
    [DecidableLE P] [CommSemiring R]

/-- The upper-set zeta transform of a weighted partition response. -/
def upperZeta (f : P → R) (q : P) : R :=
  ∑ p : P, if p ≤ q then f p else 0

/-- Exact gluing of two independently weighted partition responses. -/
def joinConvolution (f g : P → R) (z : P) : R :=
  ∑ p : P, ∑ r : P, if p ⊔ r = z then f p * g r else 0

/-- The summation over a known join value selects exactly its target. -/
private theorem sum_join_delta (p r q : P) (v : R) :
    (∑ z : P, if p ⊔ r = z ∧ z ≤ q then v else 0) =
      if p ⊔ r ≤ q then v else 0 := by
  classical
  by_cases h : p ⊔ r ≤ q
  · have heq (z : P) : (p ⊔ r = z ∧ z ≤ q) ↔ (p ⊔ r = z) := by
      constructor
      · exact And.left
      · intro hp
        exact ⟨hp, hp ▸ h⟩
    simp only [if_pos h]
    simp_rw [heq]
    simp
  · have hne (z : P) : ¬(p ⊔ r = z ∧ z ≤ q) := by
      rintro ⟨hp,hz⟩
      exact h (hp ▸ hz)
    simp [h, hne]

/-- Enlarging the representation to all upper-set questions makes join gluing
coordinatewise multiplication, over every commutative semiring. -/
theorem upperZeta_joinConvolution (f g : P → R) (q : P) :
    upperZeta (joinConvolution f g) q = upperZeta f q * upperZeta g q := by
  classical
  unfold upperZeta joinConvolution
  calc
    (∑ z : P, if z ≤ q then (∑ p : P, ∑ r : P,
        if p ⊔ r = z then f p * g r else 0) else 0)
       = ∑ z : P, ∑ p : P, ∑ r : P,
           if p ⊔ r = z ∧ z ≤ q then f p * g r else 0 := by
             apply Finset.sum_congr rfl
             intro z hz
             by_cases h : z ≤ q <;> simp [h, and_comm]
    _ = ∑ p : P, ∑ r : P, ∑ z : P,
           if p ⊔ r = z ∧ z ≤ q then f p * g r else 0 := by
             rw [Finset.sum_comm]
             apply Finset.sum_congr rfl
             intro p hp
             rw [Finset.sum_comm]
    _ = ∑ p : P, ∑ r : P,
           if p ⊔ r ≤ q then f p * g r else 0 := by
             apply Finset.sum_congr rfl
             intro p hp
             apply Finset.sum_congr rfl
             intro r hr
             exact sum_join_delta p r q (f p * g r)
    _ = (∑ p : P, if p ≤ q then f p else 0) *
          (∑ r : P, if r ≤ q then g r else 0) := by
             rw [Finset.sum_mul_sum]
             apply Finset.sum_congr rfl
             intro p hp
             apply Finset.sum_congr rfl
             intro r hr
             by_cases h1 : p ≤ q <;> by_cases h2 : r ≤ q <;>
               simp [sup_le_iff, h1, h2]

end ZetaConvolution

end SpectralCertificates.PartitionBoundary