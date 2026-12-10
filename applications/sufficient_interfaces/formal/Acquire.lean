import SmallWords
namespace Joint
namespace Acquire

variable {A K : Type}
def ev (F : K → Vec A) (w : List K) : Vec A := fun a => xorList (fun k => F k a) w
def test (ds : List A) (v : Vec A) := xorList v ds

theorem test_add (ds : List A) (v w : Vec A) :
    test ds (add v w) = (test ds v ^^ test ds w) := xorList_add _ _ _

variable [DecidableEq K] (F : K → Vec A)
theorem ev_fuse (u v : List K) : ev F (fuse u v) = add (ev F u) (ev F v) :=
  funext fun _ => fuse_xor _ _ _

def clearAt (a : A) (p w : List K) : List K :=
  if ev F w a then fuse p w else w

def reduceAt (a : A) (p : List K) (v : Vec A) : Vec A :=
  if v a then add (ev F p) v else v

theorem ev_clear (a : A) (p w : List K) :
    ev F (clearAt F a p w) = reduceAt F a p (ev F w) := by
  unfold clearAt reduceAt
  split
  · exact ev_fuse _ _ _
  · rfl

def extend (a : A) (p : List K) (ds : List A) : List A :=
  if test ds (ev F p) then a::ds else ds

omit [DecidableEq K] in
theorem test_extend (a : A) (p : List K) (ds : List A) (v : Vec A) :
    test (extend F a p ds) v = test ds (reduceAt F a p v) := by
  unfold extend reduceAt
  cases h : test ds (ev F p) <;> cases g : v a <;>
    simp only [Bool.false_eq_true,if_false,if_true,test_add,h] <;>
    simp [test,xorList,g]

/-- Success supplies row indices. Failure supplies separating columns. -/
def solve : List A → List (List K) → Vec A → Sum (List K) (List A)
  | [], _, _ => .inl []
  | a::as, rows, v =>
    match rows.find? (fun p => ev F p a) with
    | none => if v a then .inr [a] else solve as rows v
    | some p =>
      match solve as (rows.map (clearAt F a p)) (reduceAt F a p v) with
      | .inl w => .inl (if v a then fuse p w else w)
      | .inr ds => .inr (extend F a p ds)

def Spec (xs : List A) (rs : List (List K)) (v : Vec A) :
    Sum (List K) (List A) → Prop
  | .inl w => (∀ a ∈ xs, ev F w a = v a) ∧
      (∀ b, (∀ r ∈ rs, ev F r b = false) → ev F w b = false) ∧ w.Nodup
  | .inr ds => (∀ r ∈ rs, test ds (ev F r) = false) ∧ test ds v = true

theorem solve_spec (xs : List A) (rs : List (List K)) (v : Vec A) :
    Spec F xs rs v (solve F xs rs v) := by
  induction xs generalizing rs v with
  | nil => exact ⟨(fun _ h => by cases h),(fun _ _ => rfl),by simp⟩
  | cons a xs ih =>
    rw [solve]
    cases h : rs.find? (fun p => ev F p a) with
    | none =>
      have no : ∀ r ∈ rs, ev F r a = false := by
        simpa using List.find?_eq_none.mp h
      cases va : v a with
      | true =>
        exact ⟨fun r hr => by simp [test,xorList,no r hr],by simp [test,xorList,va]⟩
      | false =>
        simp only [Bool.false_eq_true, if_false]
        have sp := ih rs v
        cases s : solve F xs rs v <;> rw [s] at sp
        · obtain ⟨ok,silent,nd⟩ := sp
          refine ⟨?_,silent,nd⟩
          intro b hb
          rcases List.mem_cons.mp hb with rfl | h'
          · exact (silent _ no).trans va.symm
          · exact ok _ h'
        · exact sp
    | some p =>
      simp only
      have hp : p ∈ rs := List.mem_of_find?_eq_some h
      have pa : ev F p a = true := by have hh := List.find?_some h; exact hh
      have sp := ih (rs.map (clearAt F a p)) (reduceAt F a p v)
      cases s : solve F xs (rs.map (clearAt F a p)) (reduceAt F a p v) with
      | inr ds =>
        rw [s] at sp
        obtain ⟨z,t⟩ := sp
        refine ⟨fun r hr => ?_,by rw [test_extend]; exact t⟩
        have q := z _ (List.mem_map_of_mem hr)
        rwa [ev_clear,←test_extend] at q
      | inl w =>
        rw [s] at sp
        obtain ⟨ok,silent,nd⟩ := sp
        have wa : ev F w a = false := by
          apply silent
          intro u hu
          obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
          rw [ev_clear]
          cases e : ev F r a <;> simp [reduceAt,e,add,pa]
        have same (b : A) (z : ∀ r ∈ rs, ev F r b = false) : ev F w b = false := by
          apply silent
          intro u hu
          obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
          rw [ev_clear]
          cases e : ev F r a <;> simp [reduceAt,e,add,z p hp,z r hr]
        change Spec F _ _ _ (.inl (if v a then fuse p w else w))
        cases va : v a with
        | false =>
          refine ⟨?_,same,nd⟩
          intro b hb
          rcases List.mem_cons.mp hb with rfl | h'
          · exact wa.trans va.symm
          · simpa [reduceAt,va] using ok _ h'
        | true =>
          refine ⟨?_,?_,fuse_nodup nd⟩
          · intro b hb
            rw [if_pos rfl,ev_fuse]
            rcases List.mem_cons.mp hb with rfl | h'
            · simp [add,pa,wa,va]
            · have hb' : ev F w b = add (ev F p) v b := by simpa [reduceAt,va] using ok b h'
              simp [add,hb',←Bool.xor_assoc]
          · intro b z
            rw [if_pos rfl,ev_fuse]
            simp [add,z p hp,same b z]
end Acquire
end Joint
