import Mathlib.Data.Set.Insert
import Mathlib.Tactic

namespace SantaCompetition.HelperExchange

variable {V : Type*}

/-- Monotone enabling models a persistent set of values. Register allocation is a
separate hypothesis when converting this search to a physical upper bound. -/
inductive Run (enabled : Set V → V → Prop) : Set V → List V → Prop where
  | nil (s) : Run enabled s []
  | step {s x xs} : enabled s x → Run enabled (insert x s) xs → Run enabled s (x :: xs)

variable {enabled : Set V → V → Prop}
def MonotoneEnabling (enabled : Set V → V → Prop) : Prop :=
  ∀ ⦃s t : Set V⦄, s ⊆ t → ∀ ⦃v⦄, enabled s v → enabled t v

/-- Starting with v permits deletion of all its later occurrences. -/
theorem run_with_value [DecidableEq V] (mono : MonotoneEnabling enabled) (v : V)
    {s : Set V} {xs : List V} (r : Run enabled s xs) :
    Run enabled (insert v s) (xs.filter (fun x => decide (x ≠ v))) := by
  induction r with
  | nil s => exact Run.nil _
  | @step s x xs available _ ih =>
    by_cases h : x = v
    · subst x
      simpa using ih
    · have hx : enabled (insert v s) x := mono (Set.subset_insert v s) available
      simpa [List.filter_cons, h, Set.insert_comm] using
        (Run.step (xs := xs.filter (fun a => decide (a ≠ v))) hx
          (by simpa [Set.insert_comm] using ih))

/-- Any enabled member of a successful helper list can be chosen next. If it occurs
in the list, this permutation with duplicate removal introduces no new value. -/
theorem take_enabled_first [DecidableEq V] (mono : MonotoneEnabling enabled)
    {s : Set V} {xs : List V} {v : V} (hv : enabled s v) (r : Run enabled s xs) :
    Run enabled s (v :: xs.filter (fun x => decide (x ≠ v))) :=
  Run.step hv (run_with_value mono v r)

def Can (op : V → V → V → Prop) (s : Set V) (target : V) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, op a b target

/-- Exact last-two operand disjunction, including both orientations of a binary operation. -/
theorem two_value_support (op : V → V → V → Prop) (s : Set V) (x y t : V) :
    Can op (insert x (insert y s)) t ↔
      Can op (insert x s) t ∨ Can op (insert y s) t ∨ op x y t ∨ op y x t := by
  simp only [Can, Set.mem_insert_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb <;> aesop
  · rintro (⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩ | h | h)
    · exact ⟨a, ha.imp_right Or.inr, b, hb.imp_right Or.inr, hab⟩
    · exact ⟨a, Or.inr ha, b, Or.inr hb, hab⟩
    · exact ⟨x, Or.inl rfl, y, Or.inr (Or.inl rfl), h⟩
    · exact ⟨y, Or.inr (Or.inl rfl), x, Or.inl rfl, h⟩

#print axioms run_with_value
#print axioms take_enabled_first
#print axioms two_value_support

/-- At a write the fresh destination and every value surviving that write each
require a distinct resident slot. The executable constructs the matching assignment. -/
theorem live_write_lower_bound [DecidableEq V] (survive resident : Finset V) (v : V)
    (kept : survive ⊆ resident) (written : v ∈ resident) (fresh : v ∉ survive) :
    survive.card + 1 ≤ resident.card := by
  have cover : insert v survive ⊆ resident := Finset.insert_subset_iff.mpr ⟨written, kept⟩
  simpa only [Finset.card_insert_of_not_mem fresh] using Finset.card_le_card cover

#print axioms live_write_lower_bound
end SantaCompetition.HelperExchange
