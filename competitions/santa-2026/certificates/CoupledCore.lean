import Mathlib

/-! Exact algebraic contractions used by the target-labelled Santa core.
No assumption of an unrestricted efficient topology search is made. -/
namespace SantaCompetition.CoupledCore

structure Mob where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def det (f : Mob) : ℤ := f.a*f.d-f.b*f.c
def den (f : Mob) (x : ℤ) : ℤ := f.c*x+f.d
def num (f : Mob) (x : ℤ) : ℤ := f.a*x+f.b
def Rel (f : Mob) (x y : ℤ) : Prop := y * den f x = num f x

def comp (g f : Mob) : Mob :=
  ⟨g.a*f.a+g.b*f.c,g.a*f.b+g.b*f.d,
   g.c*f.a+g.d*f.c,g.c*f.b+g.d*f.d⟩

def inv (f : Mob) : Mob := ⟨f.d,-f.b,-f.c,f.a⟩

theorem det_comp (f g : Mob) : det (comp g f) = det g * det f := by
  simp [det, comp]
  ring

theorem det_inv (f : Mob) : det (inv f) = det f := by
  simp [det, inv]
  ring

theorem reverse_rel {f : Mob} {x y : ℤ} : Rel f x y ↔ Rel (inv f) y x := by
  unfold Rel den num inv
  dsimp
  constructor <;> intro h <;> linear_combination -h

theorem den_ne_zero {f : Mob} {x y : ℤ} (hd : det f ≠ 0) (h : Rel f x y) :
    den f x ≠ 0 := by
  intro hz
  have hn : num f x = 0 := by rw [← h, hz, mul_zero]
  apply hd
  unfold det
  unfold den at hz
  unfold num at hn
  linear_combination f.a*hz-f.c*hn

theorem output_unique {f : Mob} {x y z : ℤ} (hd : det f ≠ 0)
    (hy : Rel f x y) (hz : Rel f x z) : y = z := by
  have hh : (y-z)*den f x = 0 := by
    unfold Rel at hy hz
    linear_combination hy-hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (den_ne_zero hd hy))

/-- Entry into any actual label fixes its component root. -/
theorem entry_unique {f : Mob} {x y v : ℤ} (hd : det f ≠ 0)
    (hx : Rel f x v) (hy : Rel f y v) : x = y := by
  apply output_unique (f := inv f) (x := v)
  · rw [det_inv]; exact hd
  · exact reverse_rel.mp hx
  · exact reverse_rel.mp hy

/-- Exact rather than one-sided path contraction, retaining nonzero determinant. -/
theorem compose_rel_iff {f g : Mob} {x y z : ℤ} (hd : det f ≠ 0)
    (hf : Rel f x y) : Rel (comp g f) x z ↔ Rel g y z := by
  have hden := den_ne_zero hd hf
  unfold Rel den num at hf ⊢
  simp only [comp]
  constructor
  · intro h
    have he : (z*(g.c*y+g.d)-(g.a*y+g.b))*(f.c*x+f.d) = 0 := by
      linear_combination h+(z*g.c-g.a)*hf
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hden)
  · intro h
    linear_combination (f.c*x+f.d)*h-(z*g.c-g.a)*hf

/-- The cross-product equation is equivalent to the second chart relation,
not just necessary, when the first coordinate has already been decoded. -/
theorem cross_iff {f g : Mob} {x y : ℤ} (hd : det f ≠ 0) (h : Rel f x y) :
    num f x * den g x = num g x * den f x ↔ Rel g x y := by
  have hz := den_ne_zero hd h
  unfold Rel at h ⊢
  constructor
  · intro he
    have hh : (y*den g x-num g x)*den f x = 0 := by
      linear_combination den g x*h+he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hz)
  · intro he
    linear_combination den f x*he-den g x*h

/-- One cycle in the shared root is a polynomial of degree at most two. -/
theorem cycle_iff {f g r : Mob} {x u v : ℤ} (hf : det f ≠ 0) (hg : det g ≠ 0)
    (hu : Rel f x u) (hv : Rel g x v) : Rel r u v ↔
      num g x * den (comp r f) x = num (comp r f) x * den g x := by
  rw [← compose_rel_iff hf hu]
  exact (cross_iff hg hv).symm

theorem cross_quadratic (f g : Mob) (x : ℤ) :
    num f x * den g x - num g x * den f x =
    (f.a*g.c-g.a*f.c)*x^2 +
    (f.a*g.d+f.b*g.c-g.a*f.d-g.b*f.c)*x + (f.b*g.d-g.b*f.d) := by
  unfold num den
  ring

/-- Three distinct roots force the entire quadratic to be an identity. -/
theorem three_roots_identity (A B C x y z : ℤ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : A*x^2+B*x+C=0) (hy : A*y^2+B*y+C=0) (hz : A*z^2+B*z+C=0) :
    A=0 ∧ B=0 ∧ C=0 := by
  have e1 : (x-y)*(A*(x+y)+B)=0 := by linear_combination hx-hy
  have e2 : (x-z)*(A*(x+z)+B)=0 := by linear_combination hx-hz
  have k1 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hxy)
  have k2 := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hxz)
  have k3 : A*(y-z)=0 := by linear_combination k1-k2
  have ha : A=0 := (mul_eq_zero.mp k3).resolve_right (sub_ne_zero.mpr hyz)
  have hb : B=0 := by simpa [ha] using k1
  have hc : C=0 := by simpa [ha,hb] using hx
  exact ⟨ha,hb,hc⟩

/-- Integer points of a nonconstant-denominator chart have a finite
arithmetic divisor constraint even on a cycle-free component. -/
theorem denominator_divides_det {f : Mob} {x y : ℤ} (h : Rel f x y) :
    den f x ∣ det f := by
  refine ⟨f.a-f.c*y, ?_⟩
  unfold den det
  unfold Rel den num at h
  linear_combination f.c*h

/-- Joint linear elimination: the two incidences share one unknown. -/
theorem pencil_minor (a b c d y : ℤ) (h : a*y+b=0) (k : c*y+d=0) :
    a*d-b*c=0 := by linear_combination a*k-c*h

theorem pencil_exact (a b c d y : ℤ) (ha : a≠0) (h : a*y+b=0) :
    c*y+d=0 ↔ a*d-b*c=0 := by
  constructor
  · exact pencil_minor a b c d y h
  · intro k
    have he : a*(c*y+d)=0 := by linear_combination c*h+k
    exact (mul_eq_zero.mp he).resolve_left ha

/-- Cross multiplication of the first write into a not-yet-entered
invertible fractional-linear component. d is the defined denominator
of its actual operand-side arithmetic expression. -/
theorem entry_pencil (a b c e v n d y : ℤ) (hd : d ≠ 0) (hv : v*d=n) :
    v*(c*y+e)=a*y+b ↔ (n*c-d*a)*y+(n*e-d*b)=0 := by
  constructor
  · intro h
    linear_combination d*h-(c*y+e)*hv
  · intro h
    have h0 : d*(v*(c*y+e)-(a*y+b))=0 := by
      linear_combination h+(c*y+e)*hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hd)

/-- The pencil cannot have two zero coefficients at a legal entry into
an invertible chart. Thus no actual solution is lost by solving y. -/
theorem entry_leading_nonzero (a b c e v y : ℤ) (hd : a*e-b*c ≠ 0)
    (h : v*(c*y+e)=a*y+b) : v*c-a ≠ 0 := by
  intro hz
  have h0 : (v*c-a)*y+(v*e-b)=0 := by linear_combination h
  have h1 : v*e-b=0 := by simpa [hz] using h0
  apply hd
  linear_combination c*h1-e*hz

theorem rational_entry_leading_nonzero (a b c e v n d y : ℤ)
    (hdet : a*e-b*c ≠ 0) (hd : d ≠ 0) (hv : v*d=n)
    (h : v*(c*y+e)=a*y+b) : n*c-d*a ≠ 0 := by
  have h0 := mul_ne_zero hd (entry_leading_nonzero a b c e v y hdet h)
  rw [← hv]
  convert h0 using 1 <;> ring

/-- Ascending coefficient order. The homogeneous Horner form computes
A^(degree q) q(-B/A); an extra factor of A in the proof avoids truncated
natural subtraction for the empty coefficient list. -/
def evalCoeffs : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: cs, y => c+y*evalCoeffs cs y

def homogenized : List ℤ → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | c :: cs, a, b => c*a^cs.length+(-b)*homogenized cs a b

theorem homogenized_eval (cs : List ℤ) (a b y : ℤ) (h : a*y+b=0) :
    a*homogenized cs a b = a^cs.length*evalCoeffs cs y := by
  have hb : -b=a*y := by linear_combination -h
  induction cs with
  | nil => simp [homogenized,evalCoeffs]
  | cons c cs ih =>
    simp only [homogenized,evalCoeffs,List.length_cons,pow_succ]
    calc
      a*(c*a^cs.length+(-b)*homogenized cs a b) =
          c*a^cs.length*a+(-b)*(a*homogenized cs a b) := by ring
      _ = a^cs.length*a*(c+y*evalCoeffs cs y) := by rw [ih,hb]; ring

/-- Exact zero-set projection conditioned on a nondegenerate entry. -/
theorem project_iff (cs : List ℤ) (a b y : ℤ) (ha : a ≠ 0) (h : a*y+b=0) :
    homogenized cs a b=0 ↔ evalCoeffs cs y=0 := by
  have he := homogenized_eval cs a b y h
  constructor
  · intro hz
    rw [hz,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ ha)
  · intro hz
    rw [hz,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left ha

/-- Every alternative is projected separately, so the formula preserves
both disjunction within an arithmetic cut and conjunction across cuts. -/
theorem joint_project_iff (G : Set (Set (List ℤ))) (a b y : ℤ)
    (ha : a ≠ 0) (h : a*y+b=0) :
    (∀ C ∈ G, ∃ q ∈ C, homogenized q a b=0) ↔
      (∀ C ∈ G, ∃ q ∈ C, evalCoeffs q y=0) := by
  constructor
  · intro hh C hC
    obtain ⟨q,hq,hz⟩ := hh C hC
    exact ⟨q,hq,(project_iff q a b y ha h).mp hz⟩
  · intro hh C hC
    obtain ⟨q,hq,hz⟩ := hh C hC
    exact ⟨q,hq,(project_iff q a b y ha h).mpr hz⟩

/-- The pencil of an actual entry into the existing projective chart. -/
theorem chart_entry_pencil (f : Mob) (v n d y : ℤ) (hd : d ≠ 0) (hv : v*d=n) :
    Rel f y v ↔ (n*f.c-d*f.a)*y+(n*f.d-d*f.b)=0 :=
  entry_pencil f.a f.b f.c f.d v n d y hd hv

#print axioms chart_entry_pencil
#print axioms rational_entry_leading_nonzero
#print axioms homogenized_eval
#print axioms project_iff
#print axioms joint_project_iff
#print axioms compose_rel_iff
#print axioms entry_unique
#print axioms cycle_iff
#print axioms cross_quadratic
#print axioms three_roots_identity
#print axioms denominator_divides_det
#print axioms pencil_exact
end SantaCompetition.CoupledCore
