import CrossSums

/-!
The proposed pivot relations are identities of degree at most two. It
suffices to certify their values on zero, the axes, and sums of two axes.
No assumption of equality on other inputs is required.
-/

namespace Joint

variable {I B J K A : Type} {g : I → B}

def AffBit (f : Vec I → Bool) : Prop :=
  ∀ x y z, f (add (add x y) z) = ((f x ^^ f y) ^^ f z)

def QuadBit (f : Vec I → Bool) : Prop :=
  ∀ u, AffBit (fun x => f (add x u) ^^ f x)

theorem aff_bit_const (b : Bool) : AffBit (fun _ : Vec I => b) := by
  intro x y z
  simp only [Bool.xor_self, Bool.false_xor]

theorem aff_bit_input (i : I) : AffBit (fun x : Vec I => x i) :=
  fun _ _ _ => rfl

theorem aff_bit_xor {f h : Vec I → Bool} (hf : AffBit f) (hh : AffBit h) :
    AffBit (fun x => f x ^^ h x) := by
  intro x y z
  dsimp only
  rw [hf x y z, hh x y z]
  have shuffle : ∀ u v w r s t : Bool,
      (((u ^^ v) ^^ w) ^^ ((r ^^ s) ^^ t)) = (((u ^^ r) ^^ (v ^^ s)) ^^ (w ^^ t)) := by
    decide
  exact shuffle _ _ _ _ _ _

theorem aff_bit_deriv {f : Vec I → Bool} (hf : AffBit f) (x u : Vec I) :
    f (add x u) = (f x ^^ (f u ^^ f (zero I))) := by
  have he := hf x u (zero I)
  rw [add_zero, Bool.xor_assoc] at he
  exact he

theorem quad_of_aff {f : Vec I → Bool} (hf : AffBit f) : QuadBit f := by
  intro u
  have h : (fun x => f (add x u) ^^ f x) = (fun _ => f u ^^ f (zero I)) := by
    funext x
    rw [aff_bit_deriv hf, Bool.xor_comm (f x) (f u ^^ f (zero I)), Bool.xor_assoc (f u ^^ f (zero I)), Bool.xor_self, Bool.xor_false]
  rw [h]
  exact aff_bit_const _

theorem quad_bit_xor {f h : Vec I → Bool} (hf : QuadBit f) (hh : QuadBit h) :
    QuadBit (fun x => f x ^^ h x) := by
  intro u
  have he : (fun x => (f (add x u) ^^ h (add x u)) ^^ (f x ^^ h x)) =
      (fun x => (f (add x u) ^^ f x) ^^ (h (add x u) ^^ h x)) := by
    funext x
    simp only [Bool.xor_assoc, Bool.xor_left_comm (h (add x u)) (f x)]
  rw [he]
  exact aff_bit_xor (hf u) (hh u)

theorem quad_bit_prod {f h : Vec I → Bool} (hf : AffBit f) (hh : AffBit h) :
    QuadBit (fun x => f x && h x) := by
  intro u
  let a := f u ^^ f (zero I)
  let b := h u ^^ h (zero I)
  have hx : (fun x => (f (add x u) && h (add x u)) ^^ (f x && h x)) =
      (fun x => ((f x && b) ^^ (h x && a)) ^^ (a && b)) := by
    funext x
    rw [aff_bit_deriv hf, aff_bit_deriv hh]
    have he : ∀ s t v w : Bool, (((s ^^ v) && (t ^^ w)) ^^ (s && t)) =
        (((s && w) ^^ (t && v)) ^^ (v && w)) := by decide
    exact he _ _ _ _
  rw [hx]
  have h₁ : AffBit (fun x => f x && b) := by
    intro x y z
    simp only [hf x y z,Bool.and_xor_distrib_right]
  have h₂ : AffBit (fun x => h x && a) := by
    intro x y z
    simp only [hh x y z,Bool.and_xor_distrib_right]
  exact aff_bit_xor (aff_bit_xor h₁ h₂) (aff_bit_const _)

theorem quad_bit_sum {f : A → Vec I → Bool} (hf : ∀ i, QuadBit (f i)) (xs : List A) :
    QuadBit (fun x => xorList (fun k => f k x) xs) := by
  induction xs with
  | nil => exact quad_of_aff (aff_bit_const false)
  | cons a xs ih => exact quad_bit_xor (hf a) ih

theorem quad_cross (q : CrossPoly g) : QuadBit (crossValue q) :=
  quad_bit_xor
    (quad_bit_sum (f := fun (p : I × I) x => x p.1 && x p.2)
      (fun p => quad_bit_prod (aff_bit_input p.1) (aff_bit_input p.2)) q.terms)
    (quad_of_aff q.affine)

theorem aff_bit_sum (xs : List I) : AffBit (fun x : Vec I => xorList x xs) := by
  induction xs with
  | nil => exact aff_bit_const false
  | cons a xs ih => exact aff_bit_xor (aff_bit_input a) ih

def Agrees (Q : K → CrossPoly g) (D : PivotData g J K) (i : I) (j : J) (x : Vec I) : Prop :=
  ((x i && xorList x (D.neighbors i j)) ^^ D.tail i j x) =
    xorList (fun k => crossValue (Q k) x) (D.origins i j)

variable [DecidableEq I] {is : List I}

def unitBit (i : I) : Vec I := fun j => decide (j = i)

theorem bits_generate (is : List I) (P : Vec I → Prop) (z : P (zero I))
    (step : ∀ x, P x → ∀ i, P (add x (unitBit i))) (x : Vec I)
    (support : ∀ j, j ∉ is → x j = false) : P x := by
  induction is generalizing x with
  | nil =>
    have e : x = zero I := by
      funext i
      exact support i (by simp)
    exact e.symm ▸ z
  | cons i is ih =>
    cases h : x i with
    | false =>
      apply ih
      intro j hj
      by_cases he : j = i
      · rw [he,h]
      · exact support _ (by simp [he,hj])
    | true =>
      have hy : P (add x (unitBit i)) := by
        apply ih
        intro j hj
        by_cases he : j = i
        · simp [he,unitBit,add,h]
        · have h₀ := support j (by simp [he,hj])
          simp [add,unitBit,he,h₀]
      have fin := step _ hy i
      rwa [add_assoc, add_self, add_zero] at fin

theorem affine_zero (cov : Covers is) {f : Vec I → Bool} (hf : AffBit f)
    (hz : f (zero I) = false) (hs : ∀ i, f (unitBit i) = false) (x : Vec I) :
    f x = false := by
  refine bits_generate is (fun t => f t = false) hz ?_ x (fun i h => False.elim (h (cov i)))
  intro t ht i
  rw [aff_bit_deriv hf, ht, hs i, hz]
  rfl

theorem quad_zero (cov : Covers is) {f : Vec I → Bool} (hf : QuadBit f)
    (hz : f (zero I) = false) (hs : ∀ i, f (unitBit i) = false)
    (hp : ∀ i j, f (add (unitBit i) (unitBit j)) = false) (x : Vec I) :
    f x = false := by
  refine bits_generate is (fun t => f t = false) hz ?_ x (fun i h => False.elim (h (cov i)))
  intro t ht i
  have h := affine_zero cov (hf (unitBit i)) (by rw [zero_add, hs i, hz]; rfl)
    (fun j => by rw [hp j i,hs j]; rfl) t
  rw [ht, Bool.xor_false] at h
  exact h

def Probed (Q : K → CrossPoly g) (D : PivotData g J K) : Prop :=
  ∀ i j, D.active i j →
    Agrees Q D i j (zero I) ∧
    (∀ u, Agrees Q D i j (unitBit u)) ∧
    ∀ u v, Agrees Q D i j (add (unitBit u) (unitBit v))

theorem probed_iff (cov : Covers is) (Q : K → CrossPoly g) (D : PivotData g J K) :
    Probed Q D ↔ Sourced Q D := by
  constructor
  · intro pr i j act x
    have chk := pr i j act
    let l (v : Vec I) := (v i && xorList v (D.neighbors i j)) ^^ D.tail i j v
    let r (v : Vec I) := xorList (fun k => crossValue (Q k) v) (D.origins i j)
    have ql : QuadBit l := quad_bit_xor
      (quad_bit_prod (aff_bit_input i) (aff_bit_sum _)) (quad_of_aff (D.affine i j act))
    have qr : QuadBit r := quad_bit_sum (f := fun k => crossValue (Q k))
      (fun k => quad_cross (Q k)) _
    have matchAt (u : Vec I) (hu : Agrees Q D i j u) : (l u ^^ r u) = false := by
      change l u = r u at hu
      rw [hu,Bool.xor_self]
    have e := quad_zero cov (quad_bit_xor ql qr)
      (matchAt _ chk.1) (fun k => matchAt _ (chk.2.1 k))
      (fun k m => matchAt _ (chk.2.2 k m)) x
    exact Bool.xor_left_inj.mp (e.trans (Bool.xor_self (r x)).symm)
  · intro src i j act
    exact ⟨src i j act _,fun _ => src i j act _,fun _ _ => src i j act _⟩

end Joint
