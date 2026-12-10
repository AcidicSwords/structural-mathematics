import ProbeRows

/-!
Polarization on the Boolean cube. The pair table is linear under XOR
and, on functions of degree at most two, its kernel is exactly the
affine functions. No ordering or irredundancy of the coordinates is needed.
-/

namespace Joint

variable {I K : Type} [DecidableEq I] {is : List I}

def polar (f : Vec I → Bool) (p : I × I) : Bool :=
  ((f (zero I) ^^ f (unitBit p.1)) ^^ f (unitBit p.2)) ^^
    f (add (unitBit p.1) (unitBit p.2))

theorem polar_xor {f h : Vec I → Bool} (p : I × I) :
    polar (fun x => f x ^^ h x) p = (polar f p ^^ polar h p) := by
  have shuffle : ∀ a b c d e f g h : Bool,
      ((((a ^^ e) ^^ (b ^^ f)) ^^ (c ^^ g)) ^^ (d ^^ h)) =
      ((((a ^^ b) ^^ c) ^^ d) ^^ (((e ^^ f) ^^ g) ^^ h)) := by decide
  exact shuffle _ _ _ _ _ _ _ _

theorem polar_sum (F : K → Vec I → Bool) (ks : List K) (p : I × I) :
    polar (fun x => xorList (fun k => F k x) ks) p =
      xorList (fun k => polar (F k) p) ks := by
  unfold polar
  simp only [xorList_add]

theorem zero_polar_iff (cov : Covers is) {f : Vec I → Bool} (q : QuadBit f) :
    (∀ p, polar f p = false) ↔ AffBit f := by
  let d (x y : Vec I) := (f (add x y) ^^ f x) ^^ (f y ^^ f (zero I))
  have pair (i j : I) : d (unitBit i) (unitBit j) = polar f (i,j) := by
    have rearrange : ∀ a b c e : Bool,
        ((e ^^ b) ^^ (c ^^ a)) = (((a ^^ b) ^^ c) ^^ e) := by decide
    exact rearrange _ _ _ _
  have at_zero (y : Vec I) : d (zero I) y = false := by
    simp only [d, zero_add, Bool.xor_self]
  have symm (x y : Vec I) : d x y = d y x := by
    unfold d
    rw [add_comm x y]
    simp only [Bool.xor_assoc, Bool.xor_left_comm (f x) (f y)]
  have aff (u : Vec I) : AffBit (fun x => d x u) :=
    aff_bit_xor (q u) (aff_bit_const _)
  constructor
  · intro hp
    have axes (j : I) (x : Vec I) : d x (unitBit j) = false :=
      affine_zero cov (aff (unitBit j)) (at_zero _) (fun i => (pair i j).trans (hp _)) x
    have allzero (x y : Vec I) : d x y = false :=
      affine_zero cov (aff y) (at_zero y) (fun i => (symm _ _).trans (axes i y)) x
    have binary (x y : Vec I) : f (add x y) = (f x ^^ (f y ^^ f (zero I))) := by
      have rule : ∀ a b c : Bool, ((a ^^ b) ^^ c) = false → a = (b ^^ c) := by decide
      exact rule _ _ _ (allzero x y)
    intro x y z
    rw [binary, binary]
    have cancel : ∀ a b c e : Bool,
        ((a ^^ (b ^^ e)) ^^ (c ^^ e)) = ((a ^^ b) ^^ c) := by decide
    exact cancel _ _ _ _
  · intro hf p
    obtain ⟨i, j⟩ := p
    rw [← pair]
    unfold d
    rw [aff_bit_deriv hf]
    have cancel : ∀ a b : Bool, (((a ^^ b) ^^ a) ^^ b) = false := by decide
    exact cancel _ _

end Joint
