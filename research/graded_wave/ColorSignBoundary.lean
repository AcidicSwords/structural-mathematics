import Mathlib

/-! Source-local exact sign boundary messages, unbounded list composition,
and norm/quotient projection. The graph ear acquisition and finite extension
construction have separate written proofs. No machine-time claim is imported. -/
namespace SpectralCertificates.ColorSignBoundary

open scoped BigOperators

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
abbrev C := ZMod 3
abbrev Support := C → Bool
abbrev Rel := Bool → Bool → Bool

abbrev live (S : Support) : Prop := ∃ x, S x = true

def singleton (x : C) : Support := fun y => decide (y=x)

def tag (S : Support) : Option C :=
  if S 0 && !S 1 && !S 2 then some 0
  else if !S 0 && S 1 && !S 2 then some 1
  else if !S 0 && !S 1 && S 2 then some 2
  else none

def sumSupport (A B : Support) : Support := fun t =>
  decide (∃ a b : C, A a=true ∧ B b=true ∧ a+b=t)

def sumTag (a b : Option C) : Option C :=
  match a,b with
  | some x,some y => some (x+y)
  | _,_ => none

theorem singleton_summary : ∀ a : C, live (singleton a) ∧ tag (singleton a)=some a := by decide

theorem sum_summary : ∀ A B : Support, live A → live B →
    live (sumSupport A B) ∧ tag (sumSupport A B)=sumTag (tag A) (tag B) := by decide

def sumRun : List Support → Support
  | [] => singleton 0
  | a::as => sumSupport a (sumRun as)

def sumTags : List Support → Option C
  | [] => some 0
  | a::as => sumTag (tag a) (sumTags as)

theorem sumRun_exact (xs : List Support) (h : ∀ a ∈ xs, live a) :
    live (sumRun xs) ∧ tag (sumRun xs)=sumTags xs := by
  induction xs with
  | nil => exact singleton_summary 0
  | cons a as ih =>
    have ha := h a (by simp)
    have hb := ih (fun b hb => h b (by simp [hb]))
    have hh := sum_summary a (sumRun as) ha hb.1
    refine ⟨hh.1, ?_⟩
    simp only [sumRun, sumTags, hh.2, hb.2]

def shifted (c : C) (t : Option C) : Option C := t.map (fun a => c-a)

theorem vertex_reduce : ∀ (S : Support) (c z : C), live S →
    ((∃ a : C, S a=true ∧ z+a≠c) ↔ shifted c (tag S) ≠ some z) := by decide

def sign (b : Bool) : C := if b then 1 else -1

def bridgeImage (a b : Bool) (r : Option C) : Support := fun x =>
  decide (∃ s : Bool, r ≠ some (sign b * sign s) ∧ x=sign a * sign s)

def bridgeTag (a b : Bool) (r : Option C) : Option C :=
  match r with
  | none => none
  | some c => if c=0 then none else some (-(sign a * sign b * c))

theorem bridge_exact : ∀ (a b : Bool) (r : Option C),
    live (bridgeImage a b r) ∧ tag (bridgeImage a b r)=bridgeTag a b r := by decide

def localRow (a b : Bool) (r : Option C) : Rel := fun s t =>
  decide (r ≠ some (sign a*sign s+sign b*sign t))

def perm (f : Bool) : Rel := fun a b => decide (b=xor a f)

def compose (R S : Rel) : Rel := fun a b =>
  (R a false && S false b) || (R a true && S true b)

abbrev good (R : Rel) : Prop :=
  (∀ a, ∃ b, R a b=true) ∧ (∀ b, ∃ a, R a b=true)

abbrev wide (R : Rel) : Prop := ∃ a, R a false=true ∧ R a true=true

def describes (R : Rel) (t : Option Bool) : Prop := good R ∧
  match t with
  | some f => ∀ a b, R a b=perm f a b
  | none => wide R

instance (R : Rel) (t : Option Bool) : Decidable (describes R t) := by
  cases t <;> unfold describes <;> infer_instance

def rowTag (a b : Bool) (r : Option C) : Option Bool :=
  if r=some 0 then some (xor a b) else none

def mulTag (t u : Option Bool) : Option Bool :=
  match t,u with
  | some a,some b => some (xor a b)
  | _,_ => none

theorem local_summary : ∀ (a b : Bool) (r : Option C),
    describes (localRow a b r) (rowTag a b r) := by decide

theorem identity_summary : describes (perm false) (some false) := by decide

theorem compose_summary : ∀ (R S : Rel) (t u : Option Bool),
    describes R t → describes S u → describes (compose R S) (mulTag t u) := by decide

abbrev Spec := Bool × Bool × Option C

def pathRun : List Spec → Rel
  | [] => perm false
  | r::rs => compose (localRow r.1 r.2.1 r.2.2) (pathRun rs)

def pathTag : List Spec → Option Bool
  | [] => some false
  | r::rs => mulTag (rowTag r.1 r.2.1 r.2.2) (pathTag rs)

theorem path_exact (rs : List Spec) : describes (pathRun rs) (pathTag rs) := by
  induction rs with
  | nil => exact identity_summary
  | cons r rs ih =>
    exact compose_summary _ _ _ _ (local_summary r.1 r.2.1 r.2.2) ih

def cycleImage (a b : Bool) (R : Rel) : Support := fun z =>
  decide (∃ s t : Bool, R s t=true ∧ z=sign a*sign s+sign b*sign t)

def cycleTag (a b : Bool) (t : Option Bool) : Option C :=
  match t with
  | none => none
  | some f => if sign a*sign false+sign b*sign f=0 then some 0 else none

theorem cycle_summary : ∀ (a b : Bool) (R : Rel) (t : Option Bool),
    describes R t → live (cycleImage a b R) ∧ tag (cycleImage a b R)=cycleTag a b t := by decide

theorem cycle_exact (a b : Bool) (rs : List Spec) :
    live (cycleImage a b (pathRun rs)) ∧
    tag (cycleImage a b (pathRun rs))=cycleTag a b (pathTag rs) :=
  cycle_summary a b _ _ (path_exact rs)

theorem flexible_cycle_closes : ∀ R : Rel, describes R none → ∃ s, R s s=true := by decide

-- General receiver norm: three fibres and arbitrary independent tag encoding.
theorem three_values : ∀ x : C, x=0 ∨ x=1 ∨ x=2 := by decide

theorem fibre_norm {K : Type*} [Field K] (f : C → K) :
    f 0 * f 1 * f 2 = 0 ↔ ∃ x : C, f x=0 := by
  simp only [mul_eq_zero]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨x,h⟩
    rcases three_values x with rfl|rfl|rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem quadratic_norm {K : Type*} [CommRing K] (a b c : K) :
    a*(a+b+c)*(a-b+c)=a*((a+c)^2-b^2) := by ring

-- An actual field-valued injective linear encoding retains exactly the
-- vector zero test. The degree-m field extension is a separate construction.
theorem packed_projection {K V : Type*} [Field K] [AddCommGroup V]
    [Module C V] [Module C K] (e : V →ₗ[C] K) (hi : Function.Injective e)
    (f : C → V) :
    e (f 0)*e (f 1)*e (f 2)=0 ↔ ∃ x : C, f x=0 := by
  rw [fibre_norm (fun x => e (f x))]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x, hi (h.trans e.map_zero.symm)⟩
  · rintro ⟨x,h⟩
    exact ⟨x, by rw [h,e.map_zero]⟩

-- Tag-polynomial injection without choosing a finite field extension.
open Polynomial in
noncomputable def tagPack {K : Type*} [Field K] : List K → Polynomial K
  | [] => 0
  | a::as => Polynomial.C a + Polynomial.X * tagPack as

theorem tagPack_zero {K : Type*} [Field K] (xs : List K) :
    tagPack xs=0 ↔ ∀ a ∈ xs, a=0 := by
  induction xs with
  | nil => simp [tagPack]
  | cons a as ih =>
    constructor
    · intro h
      have ha : a=0 := by
        have h0 := congrArg (fun p : Polynomial K => p.coeff 0) h
        simpa [tagPack] using h0
      have ht : Polynomial.X * tagPack as=0 := by simpa [tagPack,ha] using h
      have hs := (mul_eq_zero.mp ht).resolve_left Polynomial.X_ne_zero
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      · exact ih.mp hs b hb
    · intro h
      have ha := h a (by simp)
      have hs : tagPack as=0 := ih.mpr (fun b hb => h b (by simp [hb]))
      simp [tagPack,ha,hs]

theorem two_quadratics_fill_line : ∀ a b c d t : C,
    (a≠0 ∨ b≠0) → (c≠0 ∨ d≠0) →
    ∃ x y : C, a*x+b*x^2+c*y+d*y^2=t := by decide

-- Exact existential quotient by an attained line, including nonlinear
-- functions of all other variables in the offset a.
theorem attained_line_projection {V W : Type*} [AddCommGroup V] [Module C V]
    [AddCommGroup W] [Module C W] (Q : V →ₗ[C] W) (v a : V)
    (hker : ∀ z : V, Q z=0 ↔ ∃ t : C, z=t • v)
    (b c d e : C) (h1 : b≠0 ∨ c≠0) (h2 : d≠0 ∨ e≠0) :
    Q a=0 ↔ ∃ x y : C, a+(b*x+c*x^2+d*y+e*y^2) • v=0 := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (hker a).mp h
    obtain ⟨x,y,hxy⟩ := two_quadratics_fill_line b c d e (-t) h1 h2
    refine ⟨x,y,?_⟩
    rw [ht,hxy,← add_smul,add_neg_cancel,zero_smul]
  · rintro ⟨x,y,hxy⟩
    have hv : Q v=0 := (hker v).mpr ⟨1,by simp⟩
    have h := congrArg Q hxy
    simpa [hv] using h

-- The count is in the actual prime field. This finite identity covers all
-- coefficients, including singular forms; nonzero determinant gives existence.
def quadCount (a b c d e t : C) : C :=
  ∑ x : C, ∑ y : C, if a*x^2+b*x*y+c*y^2+d*x+e*y=t then 1 else 0

theorem quadratic_count : ∀ a b c d e t : C,
    quadCount a b c d e t = a*c-b^2 := by decide

theorem quadratic_surjective : ∀ a b c d e : C,
    a*c-b^2 ≠ 0 → ∀ t : C, ∃ x y : C, a*x^2+b*x*y+c*y^2+d*x+e*y=t := by decide

-- Uniform diagonal completion. The diagonal is chosen BEFORE the RHS.
-- The proof follows the actual Gaussian Schur recursion, in all dimensions.
theorem diagonal_completion {K : Type*} [Field K] : ∀ n (A : Fin n → Fin n → K),
    ∃ x : Fin n → K, ∀ b : Fin n → K, ∃ y : Fin n → K,
      ∀ i, (∑ j, A i j * y j) + x i * y i = b i := by
  classical
  intro n
  induction n with
  | zero =>
    intro A
    refine ⟨Fin.elim0, ?_⟩
    intro b
    exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro A
    let p : K := if A 0 0 = 0 then 1 else A 0 0
    have hp : p ≠ 0 := by
      dsimp [p]
      split_ifs <;> simp_all
    let S : Fin n → Fin n → K := fun i j => A i.succ j.succ - A i.succ 0 / p * A 0 j.succ
    obtain ⟨x,hx⟩ := ih S
    refine ⟨Fin.cons (p-A 0 0) x, ?_⟩
    intro b
    obtain ⟨y,hy⟩ := hx (fun i => b i.succ - A i.succ 0 / p * b 0)
    let w : K := (b 0 - ∑ j : Fin n, A 0 j.succ * y j)/p
    refine ⟨Fin.cons w y, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hw : p*w = b 0 - ∑ j : Fin n, A 0 j.succ*y j := by
        dsimp [w]
        field_simp [hp] <;> ring
      calc
        (A 0 0 * w + ∑ j : Fin n, A 0 j.succ * y j) + (p-A 0 0)*w =
            p*w + ∑ j : Fin n, A 0 j.succ*y j := by ring
        _ = b 0 := by rw [hw]; ring
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hs : (∑ l : Fin n, S j l * y l) =
          (∑ l : Fin n, A j.succ l.succ*y l) -
            (A j.succ 0 / p) * (∑ l : Fin n, A 0 l.succ*y l) := by
        simp only [S, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> first | rfl | (apply Finset.sum_congr rfl; intro l hl; ring)
      have h := hy j
      rw [hs] at h
      calc
        (A j.succ 0*w + ∑ l : Fin n, A j.succ l.succ*y l) + x j*y j =
          ((∑ l : Fin n, A j.succ l.succ*y l) - (A j.succ 0/p)*
            (∑ l : Fin n, A 0 l.succ*y l) + x j*y j) + A j.succ 0/p*b 0 := by
              dsimp [w]
              ring
        _ = b j.succ := by rw [h]; ring

theorem coupled_bilinear_surjective {K : Type*} [Field K] (n : ℕ)
    (A B : Fin n → Fin n → K) (c : Fin n → K) :
    ∃ x y : Fin n → K, ∀ i,
      x i*y i + (∑ j, A i j*x j) + (∑ j, B i j*y j) = c i := by
  obtain ⟨x,hx⟩ := diagonal_completion n B
  obtain ⟨y,hy⟩ := hx (fun i => c i - ∑ j, A i j*x j)
  refine ⟨x,y,fun i => ?_⟩
  have h := hy i
  calc
    x i*y i + (∑ j, A i j*x j) + (∑ j, B i j*y j) =
        ((∑ j, B i j*y j) + x i*y i) + ∑ j, A i j*x j := by ring
    _ = c i := by rw [h]; ring

-- Arbitrary nonlinear dependence of the RHS on all controls is harmless:
-- choose the diagonal before asking for the response to that actual RHS.
theorem nonlinear_control_surjective {K : Type*} [Field K] (n : ℕ)
    (B : Fin n → Fin n → K) (rhs : (Fin n → K) → (Fin n → K)) :
    ∃ x z : Fin n → K, ∀ i,
      (∑ j, B i j * z j) + x i*z i = rhs x i := by
  obtain ⟨x,hx⟩ := diagonal_completion n B
  obtain ⟨z,hz⟩ := hx (rhs x)
  exact ⟨x,z,hz⟩

#print axioms sumRun_exact
#print axioms vertex_reduce
#print axioms bridge_exact
#print axioms path_exact
#print axioms cycle_exact
#print axioms flexible_cycle_closes
#print axioms fibre_norm
#print axioms quadratic_norm
#print axioms packed_projection
#print axioms tagPack_zero
#print axioms two_quadratics_fill_line
#print axioms attained_line_projection
#print axioms quadratic_count
#print axioms quadratic_surjective
#print axioms diagonal_completion
#print axioms coupled_bilinear_surjective
#print axioms nonlinear_control_surjective

end SpectralCertificates.ColorSignBoundary
