import SignalShare
/-!
An exact four-clause boundary example. At the empty prefix the three
bins contain 7, 8 and 9 successful plans. All three estimates can legally
be 8 in units of 1/24. The fixed tie-break then keeps the first bin.
Subsequent prefixes use the certified exhaustive estimator.
-/
namespace Joint.Exec

def sharpForm : LitForm (Fin 3) 4 := fun i j =>
  match i.val, j.val with
  | 0,0 => (1,false)
  | 0,1 => (1,true)
  | 0,_ => (2,true)
  | 1,0 => (2,true)
  | 1,1 => (1,true)
  | 1,_ => (1,false)
  | 2,0 => (2,false)
  | 2,1 => (1,true)
  | 2,_ => (0,false)
  | _,0 => (0,false)
  | _,1 => (1,false)
  | _,_ => (0,true)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem sharpForm_counts : goodBin sharpForm [] 0 = 7 ∧
    goodBin sharpForm [] 1 = 8 ∧ goodBin sharpForm [] 2 = 9 ∧
    goodSuffixes sharpForm [] = 24 := by decide +kernel
def sharpEstimate (xs : Picks) : Fin 3 → Nat :=
  if xs = [] then (fun _ => 8) else referenceEstimate sharpForm xs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem sharpEstimate_accurate : SignalAccurate sharpForm sharpEstimate := by
  intro xs v short
  by_cases h : xs = []
  · subst xs
    unfold MarginalClose
    decide +kernel
  · rw [sharpEstimate,if_neg h]
    exact reference_accurate sharpForm _ v short

theorem signal_retention_sharp :
    SignalAccurate sharpForm sharpEstimate ∧
    Viable (GoodPlan sharpForm) [] ∧
    0 < goodSuffixes sharpForm [] ∧
    7 * goodSuffixes sharpForm [] = 24 * goodSuffixes sharpForm [signalStep sharpEstimate []] := by
  obtain ⟨a,_,_,g⟩ := sharpForm_counts
  have picked : signalStep sharpEstimate [] = 0 := by decide
  have child := suffix_child sharpForm (xs := []) (by decide) (0 : Fin 3)
  refine ⟨sharpEstimate_accurate,?_,by omega,?_⟩
  · refine ⟨[0,0,2,0],?_⟩
    decide +kernel
  · rw [picked,g]
    change 7 * 24 = 24 * goodSuffixes sharpForm ([] ++ [0])
    rw [←child,a]

end Joint.Exec
