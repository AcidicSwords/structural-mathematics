import Mathlib

namespace QuantumCompetition.RotationCover

/-- An oriented involution pairs each pattern with its complement.
Only the jointly present lower representatives can raise coverage above half. -/
theorem involution_cover {α : Type*} [Fintype α] [LinearOrder α]
    (flip : α ≃ α) (inv : ∀ x, flip (flip x) = x)
    (free : ∀ x, flip x ≠ x) (used : Finset α) :
    used.card ≤ Fintype.card α / 2 +
      (used.filter (fun x => x < flip x ∧ flip x ∈ used)).card := by
  classical
  let doubled := used ∩ used.map flip.toEmbedding
  let low := used.filter (fun x => x < flip x ∧ flip x ∈ used)
  have flipped_mem (x : α) : x ∈ used.map flip.toEmbedding ↔ flip x ∈ used := by
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
      simpa [inv] using hy
    · intro h
      exact Finset.mem_map.mpr ⟨flip x, h, inv x⟩
  have split : low ∪ low.map flip.toEmbedding = doubled := by
    ext x
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨hx, _, hf⟩ := Finset.mem_filter.mp h
        exact Finset.mem_inter.mpr ⟨hx, (flipped_mem x).mpr hf⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
        obtain ⟨hy, _, hf⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_inter.mpr ⟨hf, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩
    · intro h
      obtain ⟨hx, hf⟩ := Finset.mem_inter.mp h
      have hf' := (flipped_mem x).mp hf
      rcases lt_or_gt_of_ne (free x) with lt | gt
      · apply Finset.mem_union_right
        exact Finset.mem_map.mpr ⟨flip x, Finset.mem_filter.mpr ⟨hf', by simpa [inv] using lt,
          by simpa [inv] using hx⟩, inv x⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, gt, hf'⟩)
  have disj : Disjoint low (low.map flip.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro x hx hf
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hf
    have lo := (Finset.mem_filter.mp hy).2.1
    have hi := (Finset.mem_filter.mp hx).2.1
    change flip y < flip (flip y) at hi
    rw [inv] at hi
    exact (not_lt_of_ge lo.le) hi
  have two := Finset.card_union_of_disjoint disj
  rw [split, Finset.card_map] at two
  have sum := Finset.card_union_add_card_inter used (used.map flip.toEmbedding)
  rw [Finset.card_map] at sum
  have cap := Finset.card_le_univ (used ∪ used.map flip.toEmbedding)
  change (used ∩ used.map flip.toEmbedding).card = low.card + low.card at two
  change used.card ≤ Fintype.card α / 2 + low.card
  omega

end QuantumCompetition.RotationCover
