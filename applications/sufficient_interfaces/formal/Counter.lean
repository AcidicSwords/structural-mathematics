import Choose
import PlugQuad
namespace Joint.Exec
variable {I : Type} [DecidableEq I]
variable {allBits is : List I} {qs : List (Bit I)}

theorem constant_ok {f : Bit I} (q : QuadBit f) {b : Bool}
    (h : constantOn is f b = true) (x : Vec I) (hx : Free is x) : f x = b := by
  have z : ∀ t ∈ sample is, (f t ^^ b) = false := by
    intro t ht
    have e : f t = b := beq_iff_eq.mp (List.all_eq_true.mp h t ht)
    rw [e,Bool.xor_self]
  have e := vanished (quad_bit_xor q (quad_of_aff (aff_bit_const b))) z x hx
  exact Bool.xor_left_inj.mp (e.trans (Bool.xor_self b).symm)

theorem choose_ok (cov : Covers allBits) (q : Quadratic qs) :
    Allowed is qs (choose allBits is qs) := by
  unfold choose
  split
  · rename_i any
    obtain ⟨f,hf,one⟩ := List.any_eq_true.mp any
    rintro ⟨x,free,sol⟩
    exact Bool.false_ne_true ((sol f hf).symm.trans (constant_ok (q f hf) one x free))
  split
  · rename_i every
    exact fun f hf => constant_ok (q f hf) (List.all_eq_true.mp every f hf)
  rename_i no
  split
  · rename_i f i h
    exact choice_forced cov q h
  · cases is with
    | nil =>
      rintro ⟨x,free,sol⟩
      have e : x = zero I := funext fun j => free j (by simp)
      apply no
      apply List.all_eq_true.mpr
      intro f hf
      have z := sol f hf
      rw [e] at z
      simp [constantOn,sample,z]
    | cons i l => exact List.mem_cons_self

structure Answer (I : Type) where
  count : Nat
  leaves : Nat
  pivots : Nat
  point : Vec I

def emptyAnswer : Answer I := ⟨0,1,0,zero I⟩
def fullAnswer (is : List I) : Answer I := ⟨2^is.length,1,0,zero I⟩
def liftAnswer (i : I) (f : Bit I) (a : Answer I) : Answer I :=
  ⟨a.count,a.leaves,a.pivots+1,plug i f a.point⟩
def joinAnswer (i : I) (a b : Answer I) : Answer I :=
  ⟨a.count+b.count,a.leaves+b.leaves,a.pivots+b.pivots,
    if a.count = 0 then plug i (fun _ => true) b.point else plug i (fun _ => false) a.point⟩

def normalize (reduce : Bool) (i : I) (qs : List (Bit I)) :=
  if reduce then plugRows qs i (fun _ => false) else qs

/-- The public entry point supplies a fuel unit for every free bit. -/
def run (reduce : Bool) (allBits : List I) : Nat → List I → List (Bit I) → Answer I
  | 0, _, qs => if qs.all (fun f => !(f (zero I))) then fullAnswer [] else emptyAnswer
  | n+1, is, qs =>
    match choose allBits is qs with
    | .void => emptyAnswer
    | .whole => fullAnswer is
    | .pivot f i => liftAnswer i f
        (run reduce allBits n (is.filter (fun j => j != i)) (normalize reduce i (plugRows qs i f)))
    | .fork i =>
        let tail := is.filter fun j => j != i
        joinAnswer i (run reduce allBits n tail (plugRows qs i (fun _ => false)))
          (run reduce allBits n tail (plugRows qs i (fun _ => true)))

def solve (is : List I) (qs : List (Bit I)) := run true is is.length is qs

def raw (is : List I) (qs : List (Bit I)) := run false is is.length is qs

def stats (a : Answer I) := (a.count,a.leaves,a.pivots)

end Joint.Exec
