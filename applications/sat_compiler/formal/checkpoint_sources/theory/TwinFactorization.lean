import UniversalPadding

/-!
The doubled occurrence core factors through OR of the two copies. Unlike
equality quotienting, this does not claim that the copies agree in a model.
All original positive-block and exclusion incidences remain parameters.
-/

namespace MatchingExtension.TwinFactorization

open MatchingExtension.UniversalPadding

def Cross (a b c d : Bool) : Prop :=
  ¬ (a = true ∧ c = true) ∧ ¬ (a = true ∧ d = true) ∧
  ¬ (b = true ∧ c = true) ∧ ¬ (b = true ∧ d = true)

theorem cross_factor (a b c d : Bool) :
    Cross a b c d ↔ ¬ ((a || b) = true ∧ (c || d) = true) := by
  unfold Cross
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def Core {C O : Type*} (block : C → O → Prop) (edge : O → O → Prop)
    (selected : O → Bool) : Prop :=
  (∀ c, ∃ o, block c o ∧ selected o = true) ∧
  ∀ o p, edge o p → ¬ (selected o = true ∧ selected p = true)

def TwinCore {C O : Type*} (block : C → O → Prop) (edge : O → O → Prop)
    (a b : O → Bool) : Prop :=
  (∀ c, ∃ o, block c o ∧ (a o = true ∨ b o = true)) ∧
  ∀ o p, edge o p → Cross (a o) (b o) (a p) (b p)

theorem twin_core_iff {C O : Type*} (block : C → O → Prop) (edge : O → O → Prop)
    (a b : O → Bool) :
    TwinCore block edge a b ↔ Core block edge (fun o => a o || b o) := by
  simp only [TwinCore, Core, cross_factor, Bool.or_eq_true]

theorem padded_twin_core_equivalence {C O : Type*}
    (block : C → O → Prop) (edge : O → O → Prop) :
    (∃ a b : O → Bool, ∃ wa wb : O → Gadget,
      TwinCore block edge a b ∧
      (∀ o, Local (a o) (wa o)) ∧ (∀ o, Local (b o) (wb o))) ↔
      ∃ selected, Core block edge selected := by
  simp_rw [twin_core_iff]
  exact twin_padded_source_equivalence (Core block edge)

end MatchingExtension.TwinFactorization
