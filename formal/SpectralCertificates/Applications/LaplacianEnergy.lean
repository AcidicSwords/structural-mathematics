import Mathlib

/-!
# Exact cancellation in the NetworkX Laplacian-centrality deletion loop

For a finite real matrix, the source algorithm removes one row and column,
then subtracts the absolute value of the removed column from the remaining
diagonal.  Its energy is the sum of the squares of every remaining entry.
The theorem below eliminates that repeated matrix construction.  Symmetry,
positive weights and a graph interpretation are not hypotheses.

This is an exact real-arithmetic identity.  It does not assert bitwise
floating-point equivalence, or that this matrix update is the graph
Laplacian of a deleted vertex for every signed or directed graph.
-/

namespace SpectralCertificates.Applications.LaplacianEnergy

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of the squares of the entries in one row. -/
def rowEnergy (M : Matrix ι ι ℝ) (i : ι) : ℝ :=
  ∑ j, M i j ^ 2

/-- The actual sum-of-squares energy of the full matrix. -/
def energy (M : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, M i j ^ 2

/-- Entry remaining after removal of row/column `i` and the source diagonal
adjustment.  The caller restricts both indices to the complement of `i`. -/
def deletedEntry (M : Matrix ι ι ℝ) (i j k : ι) : ℝ :=
  if j = k then M j j - |M j i| else M j k

/-- Energy of the actual smaller matrix, with both retained indices summed.
An empty complement has energy zero, including the one-vertex case. -/
def deletedEnergy (M : Matrix ι ι ℝ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    ∑ k ∈ Finset.univ.erase i, deletedEntry M i j k ^ 2

private theorem deleted_row (M : Matrix ι ι ℝ) (i j : ι) (hji : j ≠ i) :
    rowEnergy M j -
        (∑ k ∈ Finset.univ.erase i, deletedEntry M i j k ^ 2) =
      2 * M j j * |M j i| := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
  have entries (k : ι) :
      deletedEntry M i j k ^ 2 = M j k ^ 2 +
        if k = j then (M j j - |M j i|) ^ 2 - M j j ^ 2 else 0 := by
    by_cases hk : k = j
    · subst k
      simp only [deletedEntry, ite_true]
      ring
    · have hjk : j ≠ k := Ne.symm hk
      simp [deletedEntry, hk, hjk]
  have erased := Finset.sum_erase_add Finset.univ (fun k => M j k ^ 2)
    (Finset.mem_univ i)
  have adjusted :
      (∑ k ∈ Finset.univ.erase i, deletedEntry M i j k ^ 2) =
        (∑ k ∈ Finset.univ.erase i, M j k ^ 2) +
          ((M j j - |M j i|) ^ 2 - M j j ^ 2) := by
    simp_rw [entries]
    rw [Finset.sum_add_distrib]
    simp [hj]
  rw [adjusted]
  unfold rowEnergy
  rw [← erased]
  dsimp only
  nlinarith [sq_abs (M j i)]

/-- Universal identity for the current deletion loop.  All entries of the
source matrix and the smaller adjusted matrix are present in the definitions;
no energy-decomposition hypothesis is assumed. -/
theorem energy_drop (M : Matrix ι ι ℝ) (i : ι) :
    energy M - deletedEnergy M i =
      rowEnergy M i +
        2 * ∑ j ∈ Finset.univ.erase i, M j j * |M j i| := by
  have full : energy M = rowEnergy M i +
      ∑ j ∈ Finset.univ.erase i, rowEnergy M j := by
    unfold energy rowEnergy
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    ring
  rw [full]
  unfold deletedEnergy
  calc
    rowEnergy M i + (∑ j ∈ Finset.univ.erase i, rowEnergy M j) -
        (∑ j ∈ Finset.univ.erase i,
          ∑ k ∈ Finset.univ.erase i, deletedEntry M i j k ^ 2) =
        rowEnergy M i +
          ∑ j ∈ Finset.univ.erase i,
            (rowEnergy M j -
              ∑ k ∈ Finset.univ.erase i, deletedEntry M i j k ^ 2) := by
      rw [Finset.sum_sub_distrib]
      ring
    _ = rowEnergy M i +
        ∑ j ∈ Finset.univ.erase i, 2 * M j j * |M j i| := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      exact deleted_row M i j (Finset.mem_erase.mp hj).1
    _ = rowEnergy M i +
        2 * ∑ j ∈ Finset.univ.erase i, M j j * |M j i| := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring

end SpectralCertificates.Applications.LaplacianEnergy
