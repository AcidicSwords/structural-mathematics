import Mathlib

namespace QuantumCompetition.ShellTranslation

/-- Intersections with disjoint planted supports use disjoint parts of the input. -/
theorem disjoint_intersections {α : Type*} [DecidableEq α] (e a b : Finset α)
    (separate : Disjoint a b) :
    (e ∩ a).card + (e ∩ b).card ≤ e.card := by
  have d : Disjoint (e ∩ a) (e ∩ b) :=
    separate.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_union_of_disjoint d]
  exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)

/-- The union keeps each overlapping site once, then removes sites with equal amplitudes. -/
theorem translated_card {α : Type*} [DecidableEq α] (e s c : Finset α)
    (cancel : c ⊆ e ∩ s) :
    ((e ∪ s) \ c).card = s.card + e.card - (e ∩ s).card - c.card := by
  have hc : c ⊆ e ∪ s := cancel.trans (Finset.inter_subset_left.trans Finset.subset_union_left)
  rw [Finset.card_sdiff hc]
  have h := Finset.card_union_add_card_inter e s
  omega

/-- At least one disjoint plant overlaps the input in at most half its weight. -/
theorem two_count (a w i j c d t : ℕ) (small : w < a) (capacity : 2*a-1 ≤ t)
    (disjoint_budget : i+j ≤ w) (left_cancel : c ≤ i) (right_cancel : d ≤ j) :
    (a ≤ a+w-i-c ∧ a+w-i-c ≤ t) ∨ (a ≤ a+w-j-d ∧ a+w-j-d ≤ t) := by
  omega

/-- These hypotheses apply to arbitrary nonzero amplitudes, through their cancellation sets. -/
theorem two_shell_cover {α : Type*} [DecidableEq α] (e s u c d : Finset α)
    (a t : ℕ) (size_s : s.card = a) (size_u : u.card = a)
    (disjoint_plants : Disjoint s u) (small : e.card < a) (capacity : 2*a-1 ≤ t)
    (cancel_s : c ⊆ e ∩ s) (cancel_u : d ⊆ e ∩ u) :
    (a ≤ ((e ∪ s) \ c).card ∧ ((e ∪ s) \ c).card ≤ t) ∨
    (a ≤ ((e ∪ u) \ d).card ∧ ((e ∪ u) \ d).card ≤ t) := by
  rw [translated_card e s c cancel_s, translated_card e u d cancel_u, size_s, size_u]
  exact two_count _ _ _ _ _ _ _ small capacity (disjoint_intersections e s u disjoint_plants)
    (Finset.card_le_card cancel_s) (Finset.card_le_card cancel_u)

/-- If all cancellations and disjoint additions of a-1 sites can be planted,
one offset can satisfy the two extremal weight constraints exactly at this threshold. -/
theorem one_offset_iff (a t : ℕ) (pos : 0 < a) :
    (∃ s : ℕ, a ≤ s ∧ a ≤ s-(a-1) ∧ s+(a-1) ≤ t) ↔ 3*a-2 ≤ t := by
  constructor
  · rintro ⟨s, hs, hl, hu⟩
    omega
  · intro ht
    exact ⟨2*a-1, by omega, by omega, by omega⟩

/-- The two extremal 17-site completions exclude one universal additional offset. -/
theorem benchmark_one_offset_impossible :
    ¬ ∃ s : ℕ, 18 ≤ s ∧ 18 ≤ s-17 ∧ s+17 ≤ 35 := by
  omega

end QuantumCompetition.ShellTranslation
