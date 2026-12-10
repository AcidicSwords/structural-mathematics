import ProbeRows

/-!
A two-coordinate source and an adversarial edit. The same advertised
pivot works for the first source and fails on the edit, despite agreement
on every probe of weight at most one.
-/

namespace Joint

/-- With coordinates x,y the unedited equations are xy+x=0 and x=0.
After the edit both rows are x=0. -/
def probeSource (edited : Bool) (k : Bool) : CrossPoly (fun i : Bool => i) where
  terms := if edited || k then [] else [(false,true)]
  cross p hp := by
    split at hp
    · simp at hp
    · have := List.mem_singleton.mp hp
      subst p
      decide
  bias x := x false
  affine _ _ _ := rfl

/-- At y the proposed equation is yx=0. At x no pivot is requested. -/
def demoPivot : PivotData (fun i : Bool => i) Unit Bool where
  active i _ := i = true
  neighbors _ _ := [false]
  outside i _ h t ht := by
    have e := List.mem_singleton.mp ht
    subst i t
    decide
  tail _ _ _ := false
  affine _ _ _ _ _ _ := rfl
  origins _ _ := [false,true]

theorem example_probes : Probed (probeSource false) demoPivot := by
  intro i j hi
  change i = true at hi
  subst i
  refine ⟨rfl,fun u => ?_,fun u v => ?_⟩
  · cases u <;> rfl
  · cases u <;> cases v <;> rfl

theorem example_sourced : Sourced (probeSource false) demoPivot :=
  (probed_iff (is := [false,true]) (by intro b; cases b <;> simp) _ _).mp example_probes

theorem example_residual :
    ∃ x : Vec Bool, (∀ i j, demoPivot.active i j →
      (x i && xorList x (demoPivot.neighbors i j)) = demoPivot.tail i j x) ∧
      ¬ crossSystem (probeSource false) x := by
  refine ⟨unitBit false,?_,?_⟩
  · intro i j hi
    change i = true at hi
    subst i
    rfl
  · intro h
    have e := h true
    exact Bool.noConfusion e

theorem example_singletons_insufficient :
    (∀ i j, demoPivot.active i j →
      Agrees (probeSource true) demoPivot i j (zero Bool) ∧
      ∀ u, Agrees (probeSource true) demoPivot i j (unitBit u)) ∧
    ¬ Probed (probeSource true) demoPivot := by
  constructor
  · intro i j hi
    change i = true at hi
    subst i
    exact ⟨rfl,fun u => by cases u <;> rfl⟩
  · intro pr
    have e := (pr true () rfl).2.2 false true
    exact Bool.noConfusion e

/-- A second edit makes both true source equations vacuous. -/
def nullExample (_ : Bool) : CrossPoly (fun i : Bool => i) where
  terms := []
  cross p hp := by simp at hp
  bias _ := false
  affine _ _ _ := rfl

theorem example_false_certificate_removes_witness :
    (∀ i j, demoPivot.active i j →
      Agrees nullExample demoPivot i j (zero Bool) ∧
      ∀ u, Agrees nullExample demoPivot i j (unitBit u)) ∧
    ¬ Probed nullExample demoPivot ∧
    ∃ x, crossSystem nullExample x ∧ ¬ valid (rows_of_combinations nullExample demoPivot) x := by
  refine ⟨?_,?_,fun _ => true,?_,?_⟩
  · intro i j hi
    change i = true at hi
    subst i
    exact ⟨rfl,fun u => by cases u <;> rfl⟩
  · intro pr
    exact Bool.noConfusion ((pr true () rfl).2.2 false true)
  · intro k
    rfl
  · intro h
    exact Bool.noConfusion (h.2 true () rfl)

end Joint
