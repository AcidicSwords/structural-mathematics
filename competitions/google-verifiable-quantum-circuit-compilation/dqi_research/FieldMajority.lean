import Mathlib

namespace QuantumCompetition.FieldMajority

/-- Any Boolean observation of a strictly repeated symbol is the strict
majority of the observations. The symbol need never be reconstructed. -/
theorem observe {α ι : Type*} [DecidableEq α] (s : Finset ι) (f : ι → α)
    (a : α) (p : α → Prop) [DecidablePred p] (t : ℕ)
    (size : s.card ≤ 2 * t + 1)
    (repeats : t < (s.filter (fun i => f i = a)).card) :
    t < (s.filter (fun i => p (f i))).card ↔ p a := by
  classical
  by_cases hit : p a
  · have inc : s.filter (fun i => f i = a) ⊆ s.filter (fun i => p (f i)) := by
      intro i hi
      obtain ⟨hi, eq⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi, eq.symm ▸ hit⟩
    exact ⟨fun _ => hit, fun _ => lt_of_lt_of_le repeats (Finset.card_le_card inc)⟩
  · have inc : s.filter (fun i => f i = a) ⊆ s.filter (fun i => ¬p (f i)) := by
      intro i hi
      obtain ⟨hi, eq⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi, eq.symm ▸ hit⟩
    have lower := Finset.card_le_card inc
    have total := Finset.filter_card_add_filter_neg_card_eq_card (s := s) (fun i => p (f i))
    exact ⟨fun h => False.elim (by omega), fun yes => (hit yes).elim⟩

end QuantumCompetition.FieldMajority
