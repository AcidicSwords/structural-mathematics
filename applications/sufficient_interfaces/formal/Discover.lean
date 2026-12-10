import Acquire
import Polar
import SI17
import ProbeTests
namespace Joint
open Acquire
variable {I K B : Type} [DecidableEq I] {g : I → B}
variable {is : List I} {ks : List K}

def pairList (is : List I) := is.flatMap (fun a => is.map (fun b => (a,b)))

omit [DecidableEq I] in
theorem pairList_covers (h : Covers is) : Covers (pairList is) := by
  rintro ⟨a,b⟩
  exact List.mem_flatMap.mpr ⟨a,h a,List.mem_map.mpr ⟨b,h b,rfl⟩⟩

def target (i : I) (js : List I) (x : Vec I) := x i && xorList x js
def table (Q : K → CrossPoly g) (k : K) := polar (crossValue (Q k))
def remainder (Q : K → CrossPoly g) (i : I) (js : List I) (w : List K) (x : Vec I) :=
  target i js x ^^ xorList (fun k => crossValue (Q k) x) w

theorem remainder_affine (cov : Covers is) (Q : K → CrossPoly g)
    (i : I) (js : List I) (w : List K) :
    AffBit (remainder Q i js w) ↔ ev (table Q) w = polar (target i js) := by
  have q : QuadBit (remainder Q i js w) :=
    quad_bit_xor (quad_bit_prod (aff_bit_input i) (aff_bit_sum js))
      (quad_bit_sum (f:=fun k => crossValue (Q k)) (fun k => quad_cross (Q k)) w)
  rw [←zero_polar_iff cov q]
  have h (p : I × I) : polar (remainder Q i js w) p =
      (polar (target i js) p ^^ ev (table Q) w p) := by
    unfold remainder
    rw [polar_xor,polar_sum (fun k => crossValue (Q k))]
    rfl
  constructor
  · intro ok
    funext p
    have e := ok p
    rw [h] at e
    exact Bool.xor_right_inj.mp (e.trans (Bool.xor_self _).symm)
  · intro ok p
    rw [h,ok,Bool.xor_self]

omit [DecidableEq I] in
theorem dual_zero {A : Type} (F : K → Vec A) (ds : List A)
    (h : ∀ k, test ds (F k) = false) (w : List K) :
    test ds (ev F w) = false := by
  induction w with
  | nil => exact xorList_zero _ _ (fun _ _ => rfl)
  | cons k w ih =>
    have e : ev F (k::w) = add (F k) (ev F w) := rfl
    rw [e,test_add,ih,h]; rfl

variable [DecidableEq K]
def discover (is : List I) (ks : List K) (Q : K → CrossPoly g) (i : I) (js : List I) :=
  solve (table Q) (pairList is) (ks.map fun k => [k]) (polar (target i js))

/-- Both answers are certified. A separating functional excludes every
choice of source list, even with repetitions and arbitrary affine tail. -/
theorem discover_spec (cov : Covers is) (src : Covers ks)
    (Q : K → CrossPoly g) (i : I) (js : List I) :
    match discover is ks Q i js with
    | .inl w => AffBit (remainder Q i js w) ∧ w.Nodup ∧ w.length ≤ ks.length
    | .inr ds => (∀ k, test ds (table Q k) = false) ∧
        test ds (polar (target i js)) = true ∧ ¬ ∃ w, AffBit (remainder Q i js w) := by
  have spec : Spec (table Q) (pairList is) (ks.map fun k => [k]) (polar (target i js))
      (discover is ks Q i js) := solve_spec _ _ _ _
  cases h : discover is ks Q i js <;> rw [h] at spec
  case inl w =>
    obtain ⟨s,_,nd⟩ := spec
    exact ⟨(remainder_affine cov Q i js w).mpr (funext fun p => s p (pairList_covers cov p)),
      nd,list_count_bound nd (fun k _ => src k)⟩
  case inr ds =>
    obtain ⟨d,ob⟩ := spec
    have bad (k : K) : test ds (table Q k) = false := by
      have eq : ev (table Q) [k] = table Q k := by funext p; simp [ev,xorList]
      rw [←eq]
      exact d _ (List.mem_map.mpr ⟨k,src k,rfl⟩)
    refine ⟨bad,ob,?_⟩
    rintro ⟨w,hw⟩
    have e := (remainder_affine cov Q i js w).mp hw
    rw [←e,dual_zero _ _ bad] at ob
    contradiction

def found (is : List I) (ks : List K) (Q : K → CrossPoly g) (i : I) (js : List I) : Bool :=
  match discover is ks Q i js with
  | .inl _ => true
  | .inr _ => false

def originsFor (is : List I) (ks : List K) (Q : K → CrossPoly g) (i : I) (js : List I) :=
  match discover is ks Q i js with
  | .inl w => w
  | .inr _ => []

theorem found_iff (cov : Covers is) (src : Covers ks) (Q : K → CrossPoly g)
    (i : I) (js : List I) :
    found is ks Q i js = true ↔ ∃ w, AffBit (remainder Q i js w) := by
  have h := discover_spec cov src Q i js
  unfold found
  cases e : discover is ks Q i js <;> rw [e] at h
  · exact ⟨fun _ => ⟨_,h.1⟩,fun _ => rfl⟩
  · exact ⟨(fun n => by cases n), fun w => False.elim (h.2.2 w)⟩

theorem found_tail (cov : Covers is) (src : Covers ks) (Q : K → CrossPoly g)
    (i : I) (js : List I) (ok : found is ks Q i js = true) :
    AffBit (remainder Q i js (originsFor is ks Q i js)) := by
  have h := discover_spec cov src Q i js
  unfold found at ok
  unfold originsFor
  cases e : discover is ks Q i js <;> rw [e] at h ok
  · exact h.1
  · cases ok

end Joint
