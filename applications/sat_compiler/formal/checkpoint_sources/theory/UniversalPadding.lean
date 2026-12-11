import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
Exact support and multiplicity of the private padding in the actual
OccurrenceTransversal constructor. These identities remove the padding for
existence, retaining its multiplicity when counting is the requested output.
The arbitrary predicate P represents ALL remaining source constraints.
-/

namespace MatchingExtension.UniversalPadding

abbrev Gadget := Fin 4 → Bool

/-- Coordinates are b,c,d,e. The exterior atom a is not eliminated. -/
def Local (a : Bool) (w : Gadget) : Prop :=
  (w 0 = true ∨ w 1 = true) ∧
  (w 2 = true ∨ w 3 = true) ∧
  ¬ (a = true ∧ w 0 = true) ∧
  ¬ (w 0 = true ∧ w 2 = true) ∧
  ¬ (w 1 = true ∧ w 3 = true)

instance (a : Bool) (w : Gadget) : Decidable (Local a w) :=
  inferInstanceAs (Decidable ((_ ∨ _) ∧ (_ ∨ _) ∧ ¬ (_ ∧ _) ∧ ¬ (_ ∧ _) ∧ ¬ (_ ∧ _)))

def fixedLift : Gadget := ![false, true, true, false]

theorem fixedLift_valid (a : Bool) : Local a fixedLift := by
  cases a <;> decide

theorem support_universal (a : Bool) : ∃ w, Local a w :=
  ⟨fixedLift, fixedLift_valid a⟩

theorem padded_source_equivalence {I : Type*} (P : (I → Bool) → Prop) :
    (∃ a : I → Bool, ∃ w : I → Gadget, P a ∧ ∀ i, Local (a i) (w i)) ↔ ∃ a, P a := by
  constructor
  · rintro ⟨a, w, ha, hw⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, fun _ => fixedLift, ha, fun i => fixedLift_valid (a i)⟩

def liftCount (a : Bool) : Nat :=
  ((Finset.univ : Finset Gadget).filter (Local a)).card

theorem false_lifts : liftCount false = 2 := by decide
theorem true_lifts : liftCount true = 1 := by decide

theorem exact_lift_count (a : Bool) : liftCount a = if a then 1 else 2 := by
  cases a <;> decide

abbrev Lift (a : Bool) := {w : Gadget // Local a w}

theorem local_fiber_card (a : Bool) : Fintype.card (Lift a) = if a then 1 else 2 := by
  rw [Fintype.card_subtype]
  exact exact_lift_count a

/-- Independent private gadgets multiply fiber counts; core variables remain shared. -/
theorem simultaneous_fiber_card {I : Type*} [Fintype I] [DecidableEq I] (a : I → Bool) :
    Fintype.card (∀ i, Lift (a i)) = ∏ i, (if a i then 1 else 2) := by
  rw [Fintype.card_pi]
  simp only [local_fiber_card]

/-- A duplicated occurrence is collapsed by OR, not by assuming equal truth values. -/
def twinWeight (selected : Bool) : Nat :=
  ∑ a : Bool, ∑ b : Bool,
    if (a || b) = selected then liftCount a * liftCount b else 0

theorem false_twin_weight : twinWeight false = 4 := by decide
theorem true_twin_weight : twinWeight true = 5 := by decide

theorem exact_twin_weight (selected : Bool) :
    twinWeight selected = if selected then 5 else 4 := by
  cases selected <;> decide

theorem twin_support_equivalence {I : Type*} (P : (I → Bool) → Prop) :
    (∃ a b : I → Bool, P (fun i => a i || b i)) ↔ ∃ selected, P selected := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨fun i => a i || b i, h⟩
  · rintro ⟨selected, h⟩
    refine ⟨selected, fun _ => false, ?_⟩
    simpa using h

/-- All padding and duplication can be removed for existence, for any retained core P. -/
theorem twin_padded_source_equivalence {I : Type*} (P : (I → Bool) → Prop) :
    (∃ a b : I → Bool, ∃ wa wb : I → Gadget,
      P (fun i => a i || b i) ∧
      (∀ i, Local (a i) (wa i)) ∧ (∀ i, Local (b i) (wb i))) ↔
    ∃ selected, P selected := by
  constructor
  · rintro ⟨a, b, wa, wb, h, ha, hb⟩
    exact ⟨fun i => a i || b i, h⟩
  · rintro ⟨selected, h⟩
    refine ⟨selected, fun _ => false, fun _ => fixedLift, fun _ => fixedLift, ?_, ?_, ?_⟩
    · simpa using h
    · exact fun i => fixedLift_valid (selected i)
    · exact fun _ => fixedLift_valid false

end MatchingExtension.UniversalPadding
