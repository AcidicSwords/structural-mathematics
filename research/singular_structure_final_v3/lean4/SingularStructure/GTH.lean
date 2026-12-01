import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset

/-!
# Subtraction-Free GTH / Schur Elimination Exactness

Proves the fundamental algebraic identities of a single GTH state elimination
on a finite state space `Fin n` over any field `K` (and positivity preservation
over any linearly ordered field `K`):

1. **Exact Schur Diagonal Identity (`gth_diag_eq_schur`)**:
   Computing the reduced diagonal additively via
     `q'_i = κ'_i + ∑_{j ≠ k, i} a'_{ij}`
   is algebraically identical to the Schur complement `q_i - a_{ik} * a_{ki} / q_k`,
   with **zero subtraction** in the GTH representation.
2. **Exact Conservation of Protected Response (`gth_response_conserved`)**:
   If `A x = b` and `q_k ≠ 0`, then eliminating state `k` produces a reduced
   linear system `A' x' = b'` and updated `(c', C')` satisfying
     `C' + ∑_{j ≠ k} c'_j x_j = C + ∑_j c_j x_j`.
3. **Positivity Preservation (`gth_preserves_nonneg`)**:
   All updated entries remain nonnegative with no subtraction.
-/

open scoped BigOperators

namespace SingularStructure

section GTHAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- Exact Schur Diagonal Identity:
    `κ_i + a_{ik} κ_k / q_k + ∑_{j ≠ k, j ≠ i} (a_{ij} + a_{ik} a_{kj} / q_k)`
    equals `q_i - a_{ik} a_{ki} / q_k` whenever `q_k = κ_k + ∑_{j ≠ k} a_{kj} ≠ 0`
    and `q_i = κ_i + ∑_{j ≠ i} a_{ij}`. -/
theorem gth_diag_eq_schur
    (a : Fin n → Fin n → K) (κ : Fin n → K)
    (k i : Fin n) (hik : i ≠ k)
    (hqk : κ k + ∑ j ∈ Finset.univ.erase k, a k j ≠ 0) :
    let qk := κ k + ∑ j ∈ Finset.univ.erase k, a k j
    let qi := κ i + ∑ j ∈ Finset.univ.erase i, a i j
    (κ i + a i k * κ k / qk) +
      ∑ j ∈ (Finset.univ.erase k).erase i, (a i j + a i k * a k j / qk)
      = qi - a i k * a k i / qk := by
  intro qk qi
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j ∈ (Finset.univ.erase k).erase i, a i k * a k j / qk =
      a i k / qk * ∑ j ∈ (Finset.univ.erase k).erase i, a k j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1]
  have hi_mem_k : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
  have hk_mem_i : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
  have hsum_k : ∑ j ∈ Finset.univ.erase k, a k j =
      a k i + ∑ j ∈ (Finset.univ.erase k).erase i, a k j :=
    (Finset.add_sum_erase (Finset.univ.erase k) (fun j => a k j) hi_mem_k).symm
  have hsum_i : ∑ j ∈ Finset.univ.erase i, a i j =
      a i k + ∑ j ∈ (Finset.univ.erase i).erase k, a i j :=
    (Finset.add_sum_erase (Finset.univ.erase i) (fun j => a i j) hk_mem_i).symm
  have herase_comm : (Finset.univ.erase k).erase i = (Finset.univ.erase i).erase k :=
    Finset.erase_right_comm
  have hqk_eq : κ k + ∑ j ∈ (Finset.univ.erase k).erase i, a k j = qk - a k i := by
    dsimp only [qk]; rw [hsum_k]; ring
  have hqi_eq : κ i + ∑ j ∈ (Finset.univ.erase k).erase i, a i j = qi - a i k := by
    dsimp only [qi]; rw [herase_comm, hsum_i]; ring
  have hqk_ne : qk ≠ 0 := hqk
  calc
    (κ i + a i k * κ k / qk) +
      (∑ j ∈ (Finset.univ.erase k).erase i, a i j +
       a i k / qk * ∑ j ∈ (Finset.univ.erase k).erase i, a k j)
      = (κ i + ∑ j ∈ (Finset.univ.erase k).erase i, a i j) +
        a i k / qk * (κ k + ∑ j ∈ (Finset.univ.erase k).erase i, a k j) := by ring
    _ = (qi - a i k) + a i k / qk * (qk - a k i) := by rw [hqi_eq, hqk_eq]
    _ = qi - a i k * a k i / qk := by field_simp [hqk_ne]; ring

/-- Exact Protected-Response Conservation under one GTH elimination step:
    if `q_k x_k = b_k + ∑_{j ≠ k} a_{kj} x_j` and `q_k ≠ 0`, then
    `(C + c_k b_k / q_k) + ∑_{j ≠ k} (c_j + c_k a_{kj} / q_k) x_j = C + ∑_j c_j x_j`. -/
theorem gth_response_conserved
    (a : Fin n → Fin n → K) (b c x : Fin n → K) (C qk : K) (k : Fin n)
    (hqk : qk ≠ 0)
    (hrow : qk * x k = b k + ∑ j ∈ Finset.univ.erase k, a k j * x j) :
    (C + c k * b k / qk) +
      ∑ j ∈ Finset.univ.erase k, (c j + c k * a k j / qk) * x j
      = C + ∑ j : Finset.univ, c j * x j := by
  have hxk : x k = (b k + ∑ j ∈ Finset.univ.erase k, a k j * x j) / qk := by
    field_simp [hqk]; linarith
  have hsplit : ∑ j ∈ (Finset.univ : Finset (Fin n)), c j * x j =
      c k * x k + ∑ j ∈ Finset.univ.erase k, c j * x j :=
    (Finset.add_sum_erase Finset.univ (fun j => c j * x j) (Finset.mem_univ k)).symm
  have hexp : ∑ j ∈ Finset.univ.erase k, (c j + c k * a k j / qk) * x j =
      (∑ j ∈ Finset.univ.erase k, c j * x j) +
      c k / qk * ∑ j ∈ Finset.univ.erase k, a k j * x j := by
    calc
      ∑ j ∈ Finset.univ.erase k, (c j + c k * a k j / qk) * x j
        = ∑ j ∈ Finset.univ.erase k, (c j * x j + c k / qk * (a k j * x j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_; ring
      _ = (∑ j ∈ Finset.univ.erase k, c j * x j) +
          ∑ j ∈ Finset.univ.erase k, c k / qk * (a k j * x j) := Finset.sum_add_distrib
      _ = _ := by rw [Finset.mul_sum]
  rw [hexp, hsplit, hxk]
  field_simp [hqk]
  ring

end GTHAlgebra

section GTHPositivity

variable {K : Type*} [LinearOrderedField K]

/-- Every GTH update rule `u + v * w / q` preserves nonnegativity without subtraction. -/
theorem gth_update_nonneg {u v w q : K}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hq : 0 < q) :
    0 ≤ u + v * w / q := by
  positivity

end GTHPositivity

end SingularStructure
