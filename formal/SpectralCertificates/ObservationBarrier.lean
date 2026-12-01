import Mathlib.Computability.Halting

/-!
# Bounded observations do not decide unrestricted behavior

`boundedObservation c input budget` is a total Boolean observation of Mathlib's
bounded evaluator. The budget is the bound used by `Nat.Partrec.Code.evaln`;
it is not asserted to count Turing-machine instructions.

Every observation is primitive recursive and every resulting Boolean stream is
eventually constant. Nevertheless, recognizing the streams which are always
false is not a computable predicate of the program code, for any fixed input.
This is a direct reduction from Mathlib's halting theorem, not a new axiom or
an identification of classical `DecidablePred` with effective computability.
-/

namespace SpectralCertificates.ObservationBarrier

open Nat.Partrec (Code)

/-- Whether bounded evaluation has returned a result at the supplied budget. -/
def boundedObservation (c : Code) (input budget : ℕ) : Bool :=
  (Code.evaln budget c input).isSome

/-- The finite observation is uniformly primitive recursive in all its inputs. -/
theorem boundedObservation_prim :
    Primrec fun a : (ℕ × Code) × ℕ => boundedObservation a.1.2 a.2 a.1.1 := by
  exact Primrec.option_isSome.comp Code.evaln_prim

/-- A false observation means precisely that this bounded evaluation failed. -/
theorem boundedObservation_false_iff (c : Code) (input budget : ℕ) :
    boundedObservation c input budget = false ↔ Code.evaln budget c input = none := by
  cases h : Code.evaln budget c input <;> simp [boundedObservation, h]

/-- Failure at every budget is equivalent to the partial evaluation being undefined. -/
theorem all_none_iff_not_dom (c : Code) (input : ℕ) :
    (∀ budget, Code.evaln budget c input = none) ↔ ¬(Code.eval c input).Dom := by
  constructor
  · intro h hdom
    obtain ⟨value, hvalue⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨budget, hbudget⟩ := Code.evaln_complete.mp hvalue
    simp [h budget] at hbudget
  · intro h budget
    cases heval : Code.evaln budget c input with
    | none => rfl
    | some value => exact (h (Code.evaln_sound heval).1).elim

/-- The total Boolean stream is always false exactly for a nonterminating evaluation. -/
theorem all_false_iff_not_dom (c : Code) (input : ℕ) :
    (∀ budget, boundedObservation c input budget = false) ↔
      ¬(Code.eval c input).Dom := by
  simp_rw [boundedObservation_false_iff]
  exact all_none_iff_not_dom c input

/-- Once a bounded observation succeeds, every larger budget also succeeds. -/
theorem boundedObservation_persistent (c : Code) (input : ℕ) {m n : ℕ}
    (hmn : m ≤ n) (hm : boundedObservation c input m = true) :
    boundedObservation c input n = true := by
  cases heval : Code.evaln m c input with
  | none => simp [boundedObservation, heval] at hm
  | some value =>
    have hn : value ∈ Code.evaln n c input := Code.evaln_mono hmn heval
    change (Code.evaln n c input).isSome = true
    rw [show Code.evaln n c input = some value from hn]
    rfl

/-- Eventual constancy is an existence theorem, not an effective stopping-bound extractor. -/
theorem boundedObservation_eventually_constant (c : Code) (input : ℕ) :
    ∃ output : Bool, ∃ budget : ℕ,
      ∀ n, budget ≤ n → boundedObservation c input n = output := by
  classical
  by_cases hdom : (Code.eval c input).Dom
  · obtain ⟨value, hvalue⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨budget, hbudget⟩ := Code.evaln_complete.mp hvalue
    refine ⟨true, budget, fun n hn => boundedObservation_persistent c input hn ?_⟩
    simp [boundedObservation, show Code.evaln budget c input = some value from hbudget]
  · exact ⟨false, 0, fun n _ => (all_false_iff_not_dom c input).mpr hdom n⟩

/-- No effective predicate recognizes the codes which fail at every bounded evaluation. -/
theorem not_computable_all_none (input : ℕ) :
    ¬ComputablePred (fun c : Code => ∀ budget, Code.evaln budget c input = none) := by
  classical
  intro h
  have hnonhalt : ComputablePred (fun c : Code => ¬(Code.eval c input).Dom) :=
    h.of_eq fun c => all_none_iff_not_dom c input
  apply ComputablePred.halting_problem input
  simpa only [not_not] using hnonhalt.not

/-- Even for these total, eventually constant streams, recognizing the all-false
behavior from their program codes is not computable. -/
theorem not_computable_all_false (input : ℕ) :
    ¬ComputablePred (fun c : Code => ∀ budget, boundedObservation c input budget = false) := by
  intro h
  apply not_computable_all_none input
  exact h.of_eq fun c => by simp only [boundedObservation_false_iff]

end SpectralCertificates.ObservationBarrier
