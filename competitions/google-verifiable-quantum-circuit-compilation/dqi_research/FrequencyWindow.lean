import Mathlib.Tactic

/-! Frequencies formed by one index of weight 1 and subsequent indices of
weights 1, 2, 4, … . Stage zero denotes the initial index. -/
namespace QuantumCompetition.FrequencyWindow

/-- A new digit at stage k has weight 2^k. The unweighted first digit can use
the whole interval, even if all successive digits have a smaller alphabet. -/
def Reach (n : ℕ) (alphabet : ℕ → Prop) : ℕ → ℕ → Prop
  | 0, x => 1 ≤ x ∧ x ≤ n
  | k + 1, x => ∃ y j, Reach n alphabet k y ∧ alphabet j ∧ x = y + j * 2 ^ k

/-- The two translates by the endpoints meet at lo+hi. -/
theorem double_interval (lo hi x : ℕ) :
    2 * lo ≤ x ∧ x ≤ 2 * hi ↔
      ∃ y, (lo ≤ y ∧ y ≤ hi) ∧ (x = y + lo ∨ x = y + hi) := by
  constructor
  · intro bounds
    by_cases split : x ≤ lo + hi
    · exact ⟨x - lo, by omega, Or.inl (by omega)⟩
    · exact ⟨x - hi, by omega, Or.inr (by omega)⟩
  · rintro ⟨y, bounds, eq | eq⟩ <;> omega

/-- The exact window, even when only the two endpoints are available at
the higher-weight positions. Every value is attained, and none outside is. -/
theorem reach_iff (n : ℕ) (alphabet : ℕ → Prop) (one : alphabet 1) (last : alphabet n)
    (bounded : ∀ j, alphabet j → 1 ≤ j ∧ j ≤ n) (k x : ℕ) :
    Reach n alphabet k x ↔ 2 ^ k ≤ x ∧ x ≤ n * 2 ^ k := by
  induction k generalizing x with
  | zero => simp [Reach]
  | succ k ih =>
    have loeq : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
    have hieq : n * 2 ^ (k + 1) = 2 * (n * 2 ^ k) := by rw [pow_succ]; ring
    rw [hieq, loeq]
    constructor
    · rintro ⟨y, j, hy, hj, rfl⟩
      have hold := (ih y).mp hy
      have hmin : 2 ^ k ≤ j * 2 ^ k := by
        simpa using Nat.mul_le_mul_right (2 ^ k) (bounded j hj).1
      have hmax := Nat.mul_le_mul_right (2 ^ k) (bounded j hj).2
      omega
    · intro h
      obtain ⟨y, hy, eq | eq⟩ := (double_interval _ _ _).mp h
      · exact ⟨y, 1, (ih y).mpr hy, one, by simpa using eq⟩
      · exact ⟨y, n, (ih y).mpr hy, last, eq⟩

/-- Every residue has a lift in any run of m consecutive natural numbers. -/
theorem lift_residue {m r : ℕ} (hr : r < m) (lo : ℕ) :
    ∃ x, lo ≤ x ∧ x < lo + m ∧ x % m = r := by
  have hdiv := Nat.mod_add_div lo m
  have hmod := Nat.mod_lt lo (by omega : 0 < m)
  by_cases h : lo % m ≤ r
  · refine ⟨m * (lo / m) + r, by omega, by omega, ?_⟩
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  · refine ⟨m * (lo / m) + m + r, by omega, by omega, ?_⟩
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr]

/-- With 70 indices, stage 6 is the first to cover all 4095 nonzero-site
frequency residues. Its seven slots have weights 1,1,2,4,8,16,32. -/
theorem threshold_70 (k : ℕ) :
    (∀ r < 4095, ∃ x, Reach 70 (fun j => j = 1 ∨ j = 70) k x ∧ x % 4095 = r)
      ↔ 6 ≤ k := by
  have window := reach_iff 70 (fun j => j = 1 ∨ j = 70)
    (Or.inl rfl) (Or.inr rfl) (by rintro j (rfl | rfl) <;> decide)
  constructor
  · intro covers
    by_contra h
    have hk : k ≤ 5 := by omega
    have powBound : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hk
    norm_num at powBound
    obtain ⟨x, hx, residue⟩ := covers 2272 (by decide)
    have bounds := (window k x).mp hx
    rw [Nat.mod_eq_of_lt (by omega : x < 4095)] at residue
    omega
  · intro hk r hr
    have powBound : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    norm_num at powBound
    obtain ⟨x, lower, upper, residue⟩ := lift_residue hr (2 ^ k)
    exact ⟨x, (window k x).mpr ⟨lower, by omega⟩, residue⟩

/-- Include the stage-dependent scaling of a physical mask frequency.
At stage 5 the target residue is 32×71 = 2272, above the endpoint 2240. -/
theorem mask_71_iff (k : ℕ) :
    (∃ x, Reach 70 (fun j => j = 1 ∨ j = 70) k x ∧
      x % 4095 = (2^k * 71) % 4095) ↔ 6 ≤ k := by
  constructor
  · rintro ⟨x, hx, residue⟩
    by_contra h
    have hk : k ≤ 5 := by omega
    have powBound : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hk
    norm_num at powBound
    have pos : 0 < 2^k := by positivity
    have bounds := (reach_iff 70 (fun j => j = 1 ∨ j = 70)
      (Or.inl rfl) (Or.inr rfl) (by rintro j (rfl | rfl) <;> decide) k x).mp hx
    rw [Nat.mod_eq_of_lt (by omega : x < 4095),
        Nat.mod_eq_of_lt (by omega : 2^k * 71 < 4095)] at residue
    omega
  · intro hk
    exact (threshold_70 k).mpr hk _ (Nat.mod_lt _ (by decide))

/-- Uniform coverage in the physical frequency coordinates, with the same sharp cutoff. -/
theorem all_scaled_masks_iff (k : ℕ) :
    (∀ s < 4095, ∃ x, Reach 70 (fun j => j = 1 ∨ j = 70) k x ∧
      x % 4095 = (2^k * s) % 4095) ↔ 6 ≤ k := by
  constructor
  · intro all
    exact (mask_71_iff k).mp (all 71 (by decide))
  · intro hk s _
    exact (threshold_70 k).mpr hk _ (Nat.mod_lt _ (by decide))

end QuantumCompetition.FrequencyWindow
