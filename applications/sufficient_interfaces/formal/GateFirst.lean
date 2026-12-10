import GridProgram

namespace Joint.Exec
def gateInputs : List Bit24 := [(0,0),(1,0),(2,0),(2,1)]
def gateFirst24 : List Bit24 :=
  gateInputs ++ bits24.filter (fun i => decide (i ∉ gateInputs))

theorem gateFirst24_covers : Covers gateFirst24 := by
  intro i
  by_cases h : i ∈ gateInputs
  · exact List.mem_append.mpr (.inl h)
  · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨covers24 i, decide_eq_true h⟩))

theorem gateFirst24_nodup : gateFirst24.Nodup := by decide

end Joint.Exec
