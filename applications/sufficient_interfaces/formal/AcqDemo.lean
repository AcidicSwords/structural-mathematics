import FromSource

/-!
Three bits with blocks {x} and {y,z}. The first source row is xy + xz.
The second is xz. All recognition checks use kernel reduction.
-/
namespace Joint.AcqDemo

def group (i : Fin 3) : Bool := decide (i = 0)
def bits : List (Fin 3) := [0,1,2]

def mixed : CrossPoly group where
  terms := [(0,1),(0,2)]
  cross := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> decide
  bias := fun _ => false
  affine := aff_bit_const false

def single : CrossPoly group where
  terms := [(0,2)]
  cross := by
    intro p hp
    rw [List.mem_singleton.mp hp]
    decide
  bias := fun _ => false
  affine := aff_bit_const false

def both : Bool → CrossPoly group
  | false => mixed
  | true => single

def alone : Unit → CrossPoly group := fun _ => mixed

theorem all_bits : Covers bits := by unfold Covers; decide
theorem all_rows : Covers [false,true] := by unfold Covers; decide
theorem one_row : Covers [()] := by intro k; cases k; simp

theorem complete : completeTest bits [false,true] both = true := by decide
theorem incomplete : completeTest bits [()] alone = false := by decide

theorem recover_xy : discover bits [false,true] both 0 [1] = .inl [false,true] := by
  decide

theorem recover_xy_identity (x : Vec (Fin 3)) :
    (crossValue (both false) x ^^ crossValue (both true) x) = (x 0 && x 1) := by
  simp [crossValue,both,mixed,single,xorList,Bool.xor_assoc]

theorem separate_xy : discover bits [()] alone 0 [1] = .inr [(0,1),(0,2)] := by
  decide

theorem no_affine_recovery : ¬ ∃ w, AffBit (remainder alone 0 [1] w) := by
  have spec := discover_spec all_bits one_row alone 0 [1]
  rw [separate_xy] at spec
  exact spec.2.2

theorem recover_joint : discover bits [()] alone 0 [1,2] = .inl [()] := by decide

theorem recover_joint_identity (x : Vec (Fin 3)) :
    crossValue (alone ()) x = (x 0 && (x 1 ^^ x 2)) := by
  simp [crossValue,alone,mixed,xorList,Bool.and_xor_distrib_left]

theorem demo_count {P : Vec (Fin 3) → Prop} (flat : Flat P) :
    ∃ k n, k ≤ 28 ∧ Tally bits (meet P (crossSystem both)) k n ∧
      HasCount (meet P (crossSystem both)) n ∧
      (n = 0 ↔ ¬ ∃ x, P x ∧ crossSystem both x) ∧
      (0 < n ↔ ∃ x, P x ∧ crossSystem both x) :=
  recognized_count both all_bits all_rows flat complete

private def v (a b c : Bool) : Vec (Fin 3) :=
  fun i => if i = 0 then a else if i = 1 then b else c

private theorem rep (x : Vec (Fin 3)) : v (x 0) (x 1) (x 2) = x := by
  funext i
  have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl <;> rfl

private local instance eqBits : DecidableEq (Vec (Fin 3)) := fun x y =>
  if h : x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 then
    isTrue (by rw [←rep x,h.1,h.2.1,h.2.2,rep])
  else isFalse (by rintro rfl; exact h ⟨rfl,rfl,rfl⟩)

private def answers := [v false false false,v false false true,v false true false,
  v false true true,v true false false]

theorem five : HasCount (crossSystem both) 5 := by
  refine ⟨answers, by decide, ?_, rfl⟩
  intro x
  have check : ∀ a b c : Bool, v a b c ∈ answers ↔ ∀ k, crossValue (both k) (v a b c) = false := by
    decide
  simpa only [rep,crossSystem] using check (x 0) (x 1) (x 2)

theorem five_tally : ∃ k, k ≤ 28 ∧ Tally bits (crossSystem both) k 5 := by
  obtain ⟨k,n,b,t,h,_⟩ := demo_count (P := fun _ => True) (fun _ _ _ _ _ _ => trivial)
  have e : meet (fun _ => True) (crossSystem both) = crossSystem both := by
    funext x
    simp [meet]
  rw [e] at t h
  exact ⟨k,b,hasCount_unique h five ▸ t⟩

end Joint.AcqDemo
