import Frontier
import SatSharp
namespace Joint.Exec
variable {I : Type} [DecidableEq I] {m : Nat}

def widths (F : LitForm I m) : List (Fin m) → List (Partial m) → List Nat
  | [], ps => [ps.length]
  | i::todo, ps => ps.length :: widths F todo (frontierStep F i todo ps)

theorem widths_last (F : LitForm I m) (order : List (Fin m)) (ps : List (Partial m)) :
    (widths F order ps).getLast? = some (frontier F order ps).length := by
  induction order generalizing ps with
  | nil => rfl
  | cons i is ih =>
    rw [widths, frontier]
    cases is with
    | nil => rfl
    | cons y ys =>
      exact ih _

/-- Three positive pairs and their negative mates. The clauses force
exactly one true variable per pair. -/
def pairsSix : LitForm (Nat × Bool) 6 := fun i j =>
  ((i.val % 3, decide (j = 0)),decide (i.val < 3))

set_option maxHeartbeats 8000000 in
theorem blocked_width : widths pairsSix [0,1,2,3,4,5] [[]] = [1,2,4,8,4,2,1] := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem paired_width : widths pairsSix [0,3,1,4,2,5] [[]] = [1,2,1,2,1,2,1] := by decide +kernel

theorem twin_check (b : Bool) : (frontierSolve (twin b)).isSome = b := by
  apply Bool.eq_iff_iff.mpr
  exact (frontier_sat (twin b)).trans (twin_sat b)
end Joint.Exec
