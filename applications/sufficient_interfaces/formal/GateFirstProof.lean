import GateFirst
import CounterProof

namespace Joint.Exec

/-- This certificate does not evaluate the solver. Its consequences apply
to the separately timed run on the same variable order. -/
theorem gateFirst24_correct :
    let a := solve gateFirst24 mixEqs24
    a.count = 766 ∧ mixed24 a.point ∧ 16 ≤ a.leaves ∧
      Tally gateFirst24 mixed24 a.leaves 766 := by
  have c := solve_correct gateFirst24_covers gateFirst24_nodup mixEqs24_quad
  have t := (solve_certified gateFirst24_covers gateFirst24_nodup mixEqs24_quad).1
  have eq : Roots mixEqs24 = mixed24 := mixEqs24_good
  rw [eq] at c t
  have e := hasCount_unique c.1 mixed_766
  rw [e] at t
  exact ⟨e,c.2.2.1 (by rw [e]; decide),mixed_optimum.2 _ c.2.1,t⟩

end Joint.Exec
