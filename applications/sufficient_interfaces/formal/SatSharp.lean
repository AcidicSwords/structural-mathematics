import SatCost

/-! A sharp boundary for extracting a SAT decision from the numerical
estimate alone. The two examples use the same variable and clause counts.
A method allowed to inspect the original literals can distinguish them.
-/
namespace Joint.Exec

/-- The first clause requires true, the second requires b. Each literal
is repeated three times so the input has the prescribed arity. -/
def twin (b : Bool) : LitForm Unit 2 := fun i _ => ((), if i = 0 then true else b)

theorem twin_sat (b : Bool) : Sat (twin b) ↔ b = true := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨_,t⟩ := h 0
    obtain ⟨_,u⟩ := h 1
    change x () = true at t
    change x () = b at u
    exact u.symm.trans t
  · rintro rfl
    exact ⟨fun _ => true, fun i => ⟨0, by simp [twin]⟩⟩

private theorem twin_budget (b : Bool) :
    ∃ vs, VertexSet (conflict (twin b)) vs ∧ vs.length ≤ (if b then 4 else 5) := by
  cases b with
  | true => exact (sat_vertex _).mp ((twin_sat true).mpr rfl)
  | false =>
    have one : Score (twin false) (fun _ => true) [(0,0)] := by
      refine ⟨by simp,?_⟩
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      rfl
    obtain ⟨vs,v,size⟩ := vertex_of_score one
    refine ⟨vs,v,?_⟩
    simp only [List.length_cons,List.length_nil] at size
    change vs.length ≤ 5
    omega

private theorem twin_floor (b : Bool) :
    ∀ vs, VertexSet (conflict (twin b)) vs → (if b then 4 else 5) ≤ vs.length := by
  intro vs v
  cases b with
  | true =>
    exact slot_floor vs (fun i a b ne =>
      v _ _ ⟨fun e => ne (congrArg Prod.snd e),.inl rfl⟩)
  | false =>
    change 5 ≤ vs.length
    apply Nat.lt_of_not_ge
    intro le
    have impossible := (twin_sat false).mp ((sat_vertex _).mpr ⟨vs,v,le⟩)
    cases impossible

theorem twin_optimum (b : Bool) (r : Nat) :
    let P := Graph (copies r (conflict (twin b)))
    let n := 2^(r*(if b then 4 else 5))
    Cover P n ∧ ∀ k, Cover P k → n ≤ k := by
  obtain ⟨vs,v,cap⟩ := twin_budget b
  have len := Nat.le_antisymm cap (twin_floor b vs v)
  obtain ⟨ws,w,cost⟩ := copies_up v r
  obtain ⟨js,cj,dj,_⟩ := copies_list (slots_cover 2) (slots_nd 2) r
  rw [len] at cost
  dsimp only
  rw [←cost]
  exact vertex_optimum cj dj (copies_irrefl (conflict_irrel (twin b)) r) w
    (fun xs h => by rw [cost]; exact copies_low (twin_floor b) r xs h)

/-- Relaxing the strict estimator factor to an inclusive one allows
the same number for both opposite outcomes. -/
theorem twin_common_estimate (b : Bool) (r : Nat) :
    let P := Graph (copies r (conflict (twin b)))
    let z := 2^(r*5)
    (∃ k, Cover P k ∧ k ≤ z) ∧ (∀ k, Cover P k → z ≤ 2^r*k) := by
  obtain ⟨c,lower⟩ := twin_optimum b r
  constructor
  · refine ⟨_,c,Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ?_)⟩
    cases b <;> decide
  · intro k h
    apply Nat.le_trans _ (Nat.mul_le_mul_left (2^r) (lower k h))
    rw [←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    cases b <;> simp <;> omega

theorem no_inclusive_decoder (r : Nat) :
    ¬ ∃ D : Nat → Prop, ∀ (F : LitForm Unit 2) (z : Nat),
      (∃ k, Cover (Graph (copies r (conflict F))) k ∧ k ≤ z) →
      (∀ k, Cover (Graph (copies r (conflict F))) k → z ≤ 2^r*k) →
      (D z ↔ Sat F) := by
  rintro ⟨D,correct⟩
  have decideTwin (b : Bool) : D (2^(r*5)) ↔ b = true := by
    obtain ⟨upper,factor⟩ := twin_common_estimate b r
    exact (correct _ _ upper factor).trans (twin_sat b)
  have bad := (decideTwin false).mp ((decideTwin true).mpr rfl)
  cases bad

/-- If the inclusive guarantee stays fixed while the number of copies
increases by one, the gap is strict again. This is a different promise
from allowing the factor to grow with every additional copy. -/
theorem extra_copy_sat {I : Type} [DecidableEq I] {m : Nat}
    (F : LitForm I m) (r z : Nat)
    (upper : ∃ k, Cover (Graph (copies (r+1) (conflict F))) k ∧ k ≤ z)
    (factor : ∀ k, Cover (Graph (copies (r+1) (conflict F))) k → z ≤ 2^r*k) :
    Sat F ↔ z < 2^((r+1)*(2*m+1)) := by
  apply sat_estimate F _ _ upper
  intro k h
  obtain ⟨_,ci,nd,_⟩ := copies_list (slots_cover m) (slots_nd m) (r+1)
  have pos : 2^0 ≤ k := vertex_lower ci nd (copies_irrefl (conflict_irrel F) (r+1))
    (fun _ _ => Nat.zero_le _) h
  apply Nat.lt_of_le_of_lt (factor k h)
  exact Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (Nat.lt_succ_self r)) pos

end Joint.Exec
