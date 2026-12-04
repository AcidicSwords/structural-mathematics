import Mathlib.Data.Bool.Basic

namespace QuantumCompetition.BorrowedPhase

/-- Each level adds its old borrowed bit to a controlled copy of the prefix. -/
def walk (x : Bool) : List (Bool × Bool) → Bool
  | [] => x
  | (d, c) :: rest => walk (d ^^ (c && x)) rest

def controls : List (Bool × Bool) → Bool
  | [] => true
  | (_, c) :: rest => c && controls rest

/-- The two ladder traversals cancel all initial borrowed bits. -/
theorem walk_delta (levels : List (Bool × Bool)) (x a : Bool) :
    (walk (x ^^ a) levels ^^ walk x levels) = (a && controls levels) := by
  induction levels generalizing x a with
  | nil => cases x <;> cases a <;> rfl
  | cons pair tail ih =>
      obtain ⟨d, c⟩ := pair
      change (walk (d ^^ (c && (x ^^ a))) tail ^^ walk (d ^^ (c && x)) tail) =
        (a && (c && controls tail))
      have step : (d ^^ (c && (x ^^ a))) = ((d ^^ (c && x)) ^^ (c && a)) := by
        cases d <;> cases c <;> cases x <;> cases a <;> rfl
      rw [step, ih]
      cases a <;> cases c <;> rfl

/-- Flipping the borrowed coordinate by A between two B-controlled signs
removes its input value from the observed phase. -/
theorem phase_delta (w a b : Bool) :
    (((w ^^ a) && b) ^^ (w && b)) = (a && b) := by
  cases w <;> cases a <;> cases b <;> rfl

end QuantumCompetition.BorrowedPhase
