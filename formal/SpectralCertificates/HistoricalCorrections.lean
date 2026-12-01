import Mathlib

/-! Exact corrections from the preserved singular-structure audit. -/
namespace SpectralCertificates.Historical

/-- The rational gain of the two-state path-surgery example in AU.A. -/
def pathGain (M : ℕ) (x y : ℚ) : ℚ := x * y ^ (M - 1) / (x ^ (M + 1) + y ^ M)

/-- No rational path mass can meet the two simultaneous constraints when M>0. -/
theorem no_path_mass (m : ℕ) :
    ¬ ∃ w : ℚ, w ≤ 1 / ((m : ℚ) + 2) ∧ 1 / ((m : ℚ) + 1) ≤ w := by
  rintro ⟨w, h₁, h₂⟩
  have h : (1 : ℚ) / (m + 2) < 1 / (m + 1) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  exact (not_le_of_gt h) (h₂.trans h₁)

/-- Substituting x=t^M and y=t^(M+1) gives exactly 1/(2t) for every M≥1. -/
theorem pathGain_curve (m : ℕ) (t : ℚ) (ht : 0 < t) :
    pathGain (m + 1) (t ^ (m + 1)) (t ^ (m + 2)) = 1 / (2 * t) := by
  have pow_identity : (m + 1) + (m + 2) * m + 1 = (m + 1) * (m + 2) := by ring
  simp only [pathGain, Nat.add_sub_cancel, ← pow_mul, ← pow_add]
  rw [Nat.mul_comm (m + 2) (m + 1)]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  calc
    t ^ ((m + 1) + (m + 2) * m) * (2 * t) =
        2 * (t ^ ((m + 1) + (m + 2) * m) * t) := by ring
    _ = _ := by rw [← pow_succ, pow_identity]; ring

/-- For every bound and every punctured positive interval, there is an actual
curve parameter in that interval with gain strictly larger than the bound. -/
theorem pathGain_unbounded (m : ℕ) (B ε : ℚ) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ t : ℚ, 0 < t ∧ t < ε ∧ B < pathGain (m + 1) (t ^ (m + 1)) (t ^ (m + 2)) := by
  let t := min (ε / 2) (1 / (2 * (B + 1)))
  have hpos : 0 < t := lt_min (by positivity) (by positivity)
  have hsmall : t ≤ ε / 2 := min_le_left _ _
  have hbnd : t ≤ 1 / (2 * (B + 1)) := min_le_right _ _
  have hprod := (le_div_iff₀ (by positivity : 0 < 2 * (B + 1))).mp hbnd
  refine ⟨t, hpos, by linarith, ?_⟩
  rw [pathGain_curve _ _ hpos, lt_div_iff₀ (by positivity)]
  nlinarith

section Offsets
variable {V E : Type*} [Fintype V]

/-- A rooted tree selects one outgoing edge per non-sink vertex. This total
works for every such selection and hence for the subset that forms trees. -/
def selectionCost (cost : V → E → ℚ) (choose : V → E) : ℚ :=
  ∑ i, cost i (choose i)

/-- Restoring the total offset recovers the signed cost of every selection. -/
theorem restore_signed_cost (cost : V → E → ℚ) (off : V → ℚ) (choose : V → E) :
    selectionCost (fun i e => cost i e - off i) choose + ∑ i, off i =
      selectionCost cost choose := by
  simp [selectionCost, Finset.sum_sub_distrib]

/-- Subtracting the same per-tail offset preserves every pairwise gap. -/
theorem signed_gap_invariant (cost : V → E → ℚ) (off : V → ℚ) (f g : V → E) :
    selectionCost (fun i e => cost i e - off i) f - selectionCost (fun i e => cost i e - off i) g =
      selectionCost cost f - selectionCost cost g := by
  linarith [restore_signed_cost cost off f, restore_signed_cost cost off g]
end Offsets

/-- An involution can negate a matrix by conjugation while its off-diagonal
blocks give a nonzero determinant, even over the integers. -/
theorem involution_breaker :
    let P : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
    let S : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
    P * P = 1 ∧ P * S * P = -S ∧ S.det = -1 := by
  dsimp only
  refine ⟨by decide, by decide, ?_⟩
  simp [Matrix.det_fin_two]

end SpectralCertificates.Historical
