import Counter
import AcqDemo

/-!
End-to-end checks by kernel reduction. The statistics are
(solution count, terminal leaves, affine pivots).
-/
namespace Joint.Exec

theorem both_stats :
    stats (solve AcqDemo.bits [crossValue (AcqDemo.both false),
      crossValue (AcqDemo.both true)]) = (5,2,2) := by decide

theorem alone_stats :
    stats (solve AcqDemo.bits [crossValue (AcqDemo.alone ())]) = (6,2,1) := by decide

/-- x = y, xy = 1, z² = 1. -/
def diagonalRows : List (Bit (Fin 3)) :=
  [fun v => v 0 ^^ v 1, fun v => !(v 0 && v 1), fun v => !(v 2 && v 2)]

theorem raw_diagonal_stats : stats (raw AcqDemo.bits diagonalRows) = (1,2,2) := by decide

theorem diagonal_stats : stats (solve AcqDemo.bits diagonalRows) = (1,1,3) := by decide

theorem diagonal_witness :
    let v := (solve AcqDemo.bits diagonalRows).point
    (v 0, v 1, v 2) = (true,true,true) ∧
    (v 0 ^^ v 1) = false ∧ !(v 0 && v 1) = false ∧ !(v 2 && v 2) = false := by
  decide

theorem no_rows_stats : stats (solve AcqDemo.bits []) = (8,1,0) := by decide

theorem contradiction_stats :
    stats (solve AcqDemo.bits [fun x => x 1, fun x => !(x 1)]) = (0,1,1) := by decide

/-- On the remaining subcube, substituting the first equation turns
the product into the remaining coordinate. -/
theorem diagonal_reduction (v : Vec (Fin 3)) (h : v 0 = false) :
    let w := plug 0 (fun x => x 0 ^^ x 1) v
    (w 0 ^^ w 1) = false ∧ (w 0 && w 1) = v 1 ∧ (w 2 && w 2) = v 2 := by
  simp [plug,h]

theorem diagonal_solution : Sol AcqDemo.bits diagonalRows (solve AcqDemo.bits diagonalRows).point := by
  refine ⟨fun j hj => False.elim (hj (AcqDemo.all_bits j)),?_⟩
  intro f hf
  simp only [diagonalRows,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl <;> decide

/-- Cubic monomials can evade every degree-two sample. The solver
returns all eight, though the all-true vector violates this row. -/
def cubicRow : Bit (Fin 3) := fun x => x 0 && x 1 && x 2

theorem cubic_breaker :
    stats (solve AcqDemo.bits [cubicRow]) = (8,1,0) ∧
    ¬ Sol AcqDemo.bits [cubicRow] (fun _ => true) ∧ ¬ QuadBit cubicRow := by
  refine ⟨by decide,fun h => Ne.symm Bool.false_ne_true (h.2 cubicRow (by simp)),?_⟩
  intro q
  have e := constant_ok (is := AcqDemo.bits) (b := false) q (by decide) (fun _ => true)
    (fun j hj => False.elim (hj (AcqDemo.all_bits j)))
  exact Ne.symm Bool.false_ne_true e

/-- Repeated indices inflate the free-dimension formula. Here the
solver reports four but the actual supported assignment count is two. -/
theorem duplicate_breaker :
    stats (solve [(),()] []) = (4,1,0) ∧ HasCount (Sol [(),()] []) 2 := by
  refine ⟨by decide, [zero Unit,fun _ => true], ?_, ?_, rfl⟩
  · have ne : zero Unit ≠ (fun _ : Unit => true) :=
      fun e => Bool.false_ne_true (congrFun e ())
    simp [ne]
  · intro x
    constructor
    · exact fun _ => ⟨fun j h => False.elim (h (by cases j; simp)),fun f h => by cases h⟩
    · intro _
      cases h : x () with
      | false => exact List.mem_cons.mpr (.inl (funext fun j => by cases j; exact h))
      | true => exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr
          (funext fun j => by cases j; exact h)))

end Joint.Exec
