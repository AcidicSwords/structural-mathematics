import MatchingFanout
import SignedMatchingEscape

/-!
# Faithful and unfaithful weighted matching supports

The signed head-partner recurrence never has nonzero output without an actual
matching witness. The converse is proved for nonnegative symmetric rational
weights. Signed cancellation is the exact missing hypothesis in that converse.
These are support theorems, not an assertion about the complexity of summation.
-/

namespace SignedMatchingSoundness

open MatchingFanout SignedMatchingEscape

private theorem sum_ne_zero_witness (xs : List ℚ) (h : xs.sum ≠ 0) :
    ∃ x ∈ xs, x ≠ 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = 0
    · have hs : xs.sum ≠ 0 := by simpa [hx] using h
      obtain ⟨y, hy, hny⟩ := ih hs
      exact ⟨y, by simp [hy], hny⟩
    · exact ⟨x, by simp, hx⟩

private theorem erase_finset (vertices : List Nat) (h : vertices.Nodup) (b : Nat) :
    (vertices.erase b).toFinset = vertices.toFinset.erase b := by
  ext z
  by_cases hz : z = b
  · subst z
    simp [List.Nodup.not_mem_erase h]
  · simp [List.mem_erase_of_ne hz, hz]

theorem nonzero_partition_has_matching (weight : Nat → Nat → ℚ)
    (vertices : List Nat) (hNodup : vertices.Nodup)
    (hvalue : partition weight vertices ≠ 0) :
    Matchable (fun a b => weight a b ≠ 0) vertices.toFinset := by
  induction vertices using WellFounded.induction (measure List.length).wf with
  | h vertices ih =>
    cases vertices with
    | nil => exact Matchable.empty
    | cons a rest =>
      rw [partition] at hvalue
      obtain ⟨value, hmem, hne⟩ := sum_ne_zero_witness _ hvalue
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem
      have hmul := mul_ne_zero_iff.mp hne
      have htail := List.nodup_cons.mp hNodup
      have hab : a ≠ b := by intro h; subst b; exact htail.1 hb
      have hm := ih (rest.erase b) (Nat.lt_succ_of_le List.length_erase_le)
        (htail.2.erase b) hmul.2
      have ha : a ∉ (rest.erase b).toFinset := by
        simp only [List.mem_toFinset]
        intro h
        exact htail.1 (List.mem_of_mem_erase h)
      have hb' : b ∉ (rest.erase b).toFinset := by
        simp [List.Nodup.not_mem_erase htail.2]
      have hpair := Matchable.pair hab ha hb' hmul.1 hm
      have hs : insert a (insert b (rest.erase b).toFinset) = (a :: rest).toFinset := by
        rw [erase_finset rest htail.2]
        simp [hb]
      rwa [hs] at hpair

theorem partition_nonnegative (weight : Nat → Nat → ℚ)
    (hweight : ∀ a b, 0 ≤ weight a b) (vertices : List Nat) :
    0 ≤ partition weight vertices := by
  induction vertices using WellFounded.induction (measure List.length).wf with
  | h vertices ih =>
    cases vertices with
    | nil => simp [partition]
    | cons a rest =>
      rw [partition]
      apply List.sum_nonneg
      intro value hv
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
      exact mul_nonneg (hweight a b)
        (ih (rest.erase b) (Nat.lt_succ_of_le List.length_erase_le))

/-- Nonnegative weights make nonzero matching support faithful. -/
theorem matching_has_positive_partition (weight : Nat → Nat → ℚ)
    (hweight : ∀ a b, 0 ≤ weight a b)
    (hsymm : ∀ a b, weight a b = weight b a)
    (vertices : List Nat) (hNodup : vertices.Nodup)
    (hm : Matchable (fun a b => weight a b ≠ 0) vertices.toFinset) :
    0 < partition weight vertices := by
  induction vertices using WellFounded.induction (measure List.length).wf with
  | h vertices ih =>
    cases vertices with
    | nil => simp [partition]
    | cons a rest =>
      have htail := List.nodup_cons.mp hNodup
      have hedge : ∀ {a b}, weight a b ≠ 0 → weight b a ≠ 0 := by
        intro a b h
        rwa [← hsymm a b]
      obtain ⟨b, hb, hab, hw, hrest⟩ := hm.partner hedge (a := a) (by simp)
      have hbRest : b ∈ rest := by simpa [Ne.symm hab] using hb
      have hset : (((a :: rest).toFinset.erase a).erase b) = (rest.erase b).toFinset := by
        rw [erase_finset rest htail.2]
        simp [htail.1]
      rw [hset] at hrest
      have hp := ih (rest.erase b) (Nat.lt_succ_of_le List.length_erase_le)
        (htail.2.erase b) hrest
      have hterm : 0 < weight a b * partition weight (rest.erase b) :=
        mul_pos (lt_of_le_of_ne (hweight a b) (Ne.symm hw)) hp
      rw [partition]
      apply lt_of_lt_of_le hterm
      apply List.single_le_sum
      · intro value hv
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
        exact mul_nonneg (hweight a j) (partition_nonnegative weight hweight _)
      · exact List.mem_map.mpr ⟨b, hbRest, rfl⟩

theorem nonnegative_support_faithful (weight : Nat → Nat → ℚ)
    (hweight : ∀ a b, 0 ≤ weight a b)
    (hsymm : ∀ a b, weight a b = weight b a)
    (vertices : List Nat) (hNodup : vertices.Nodup) :
    partition weight vertices ≠ 0 ↔
      Matchable (fun a b => weight a b ≠ 0) vertices.toFinset := by
  constructor
  · exact nonzero_partition_has_matching weight vertices hNodup
  · intro h
    exact ne_of_gt (matching_has_positive_partition weight hweight hsymm vertices hNodup h)

/-- An actual pair-partition witness survives at the signed cancellation boundary. -/
theorem cancellation_has_actual_matching :
    partition weight [2, 3, 4, 5] = 0 ∧
      Matchable (fun a b => weight a b ≠ 0) ({2, 3, 4, 5} : Finset Nat) := by
  constructor
  · norm_num [partition, weight, List.erase]
  · apply Matchable.pair (a := 2) (b := 3) (S := {4, 5})
      (by decide) (by decide) (by decide) (by norm_num [weight])
    exact Matchable.pair (a := 4) (b := 5) (S := ∅)
      (by decide) (by simp) (by simp) (by norm_num [weight]) Matchable.empty

end SignedMatchingSoundness
