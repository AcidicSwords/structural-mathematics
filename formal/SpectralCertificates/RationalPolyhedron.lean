import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

namespace SpectralCertificates.RationalPolyhedron

section Elimination

variable {s n : ℕ}

/-- A rational affine inequality uses an offset and rational coefficients for the
source coordinates and any extra real variables to be eliminated. -/
structure RationalInequality (s n : ℕ) where
  offset : ℚ
  source : Fin s → ℚ
  variableCoeff : Fin n → ℚ

def linearEval {m : ℕ} (a : Fin m → ℚ) (x : Fin m → ℝ) := ∑ i, (a i : ℝ)*x i

def affineValue (f : RationalInequality s n) (x : Fin s → ℝ) (z : Fin n → ℝ) : ℝ :=
  (f.offset : ℝ) + linearEval f.source x + linearEval f.variableCoeff z

private def addForm (f g : RationalInequality s n) : RationalInequality s n :=
  ⟨f.offset + g.offset,f.source + g.source,f.variableCoeff + g.variableCoeff⟩

private def scaleForm (a : ℚ) (f : RationalInequality s n) : RationalInequality s n :=
  ⟨a*f.offset,fun i => a*f.source i,fun i => a*f.variableCoeff i⟩

private def tailForm (f : RationalInequality s (n+1)) : RationalInequality s n :=
  ⟨f.offset,f.source,fun i => f.variableCoeff i.succ⟩

private def endpointForm (f : RationalInequality s (n+1)) : RationalInequality s n :=
  scaleForm (-1 / f.variableCoeff 0) (tailForm f)

private def orderedPair (f g : RationalInequality s (n+1)) : RationalInequality s n :=
  addForm (endpointForm f) (scaleForm (-1) (endpointForm g))

private theorem value_add (f g : RationalInequality s n) (x z) :
    affineValue (addForm f g) x z = affineValue f x z + affineValue g x z := by
  simp [addForm,affineValue,linearEval,add_mul,Finset.sum_add_distrib]
  ring

private theorem value_scale (a : ℚ) (f : RationalInequality s n) (x z) :
    affineValue (scaleForm a f) x z = (a : ℝ)*affineValue f x z := by
  simp [scaleForm,affineValue,linearEval,mul_assoc,Finset.mul_sum,mul_add]

private theorem value_cons (f : RationalInequality s (n+1)) (x z) (t : ℝ) :
    affineValue f x (Fin.cons t z) = affineValue (tailForm f) x z + (f.variableCoeff 0 : ℝ)*t := by
  simp only [affineValue,linearEval,tailForm,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

private theorem endpoint_low (f : RationalInequality s (n+1)) (x z) (t : ℝ)
    (hf : f.variableCoeff 0 < 0) : affineValue f x (Fin.cons t z) ≤ 0 ↔ affineValue (endpointForm f) x z ≤ t := by
  rw [value_cons,endpointForm,value_scale]
  push_cast
  rw [div_mul_eq_mul_div,div_le_iff_of_neg (by exact_mod_cast hf : (f.variableCoeff 0 : ℝ)<0)]
  constructor <;> intro h <;> linarith

private theorem endpoint_high (f : RationalInequality s (n+1)) (x z) (t : ℝ)
    (hf : 0 < f.variableCoeff 0) : affineValue f x (Fin.cons t z) ≤ 0 ↔ t ≤ affineValue (endpointForm f) x z := by
  rw [value_cons,endpointForm,value_scale]
  push_cast
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hf : 0<(f.variableCoeff 0 : ℝ))]
  constructor <;> intro h <;> linarith

private theorem value_pair (l u : RationalInequality s (n+1)) (x z) :
    affineValue (orderedPair l u) x z ≤ 0 ↔ affineValue (endpointForm l) x z ≤ affineValue (endpointForm u) x z := by
  rw [orderedPair,value_add,value_scale]
  push_cast
  constructor <;> intro h <;> linarith

private noncomputable def removeVariable (S : Finset (RationalInequality s (n+1))) :
    Finset (RationalInequality s n) := by
  classical
  exact ((S.filter fun f => f.variableCoeff 0 = 0).image tailForm) ∪
    (((S.filter fun f => f.variableCoeff 0 < 0) ×ˢ (S.filter fun f => 0 < f.variableCoeff 0)).image
      fun pair => orderedPair pair.1 pair.2)

private theorem remove_iff (S : Finset (RationalInequality s (n+1))) (x z) :
    (∀ f ∈ removeVariable S, affineValue f x z ≤ 0) ↔ ∃ t, ∀ f ∈ S, affineValue f x (Fin.cons t z) ≤ 0 := by
  classical
  simp only [removeVariable,Finset.forall_mem_union,Finset.forall_mem_image,Finset.mem_filter,
    Finset.mem_product,Prod.forall,and_imp,value_pair]
  constructor
  · rintro ⟨zero,pairs⟩
    let L := (S.filter (fun f => f.variableCoeff 0 < 0)).image (fun f => affineValue (endpointForm f) x z)
    let U := (S.filter (fun f => 0 < f.variableCoeff 0)).image (fun f => affineValue (endpointForm f) x z)
    have ordered (l) (hl : l ∈ L) (u) (hu : u ∈ U) : l ≤ u := by
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hfs,hfl⟩ := Finset.mem_filter.mp hf
      obtain ⟨hgs,hgu⟩ := Finset.mem_filter.mp hg
      exact pairs f g hfs hfl hgs hgu
    have pick : ∃ t, (∀ v ∈ L, v ≤ t) ∧ ∀ v ∈ U, t ≤ v := by
      by_cases low : L.Nonempty
      · exact ⟨L.max' low,Finset.le_max' L,ordered _ (Finset.max'_mem L low)⟩
      by_cases high : U.Nonempty
      · exact ⟨U.min' high,fun _ h => (low ⟨_,h⟩).elim,Finset.min'_le U⟩
      exact ⟨0,fun _ h => (low ⟨_,h⟩).elim,fun _ h => (high ⟨_,h⟩).elim⟩
    obtain ⟨t,lo,hi⟩ := pick
    refine ⟨t,fun f hf => ?_⟩
    rcases lt_trichotomy (f.variableCoeff 0) 0 with h|h|h
    · exact (endpoint_low f x z t h).2 (lo _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf,h⟩)))
    · simpa [value_cons,h] using zero hf h
    · exact (endpoint_high f x z t h).2 (hi _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf,h⟩)))
  · rintro ⟨t,h⟩
    constructor
    · intro f hf zero
      simpa [value_cons,zero] using h f hf
    · intro l u hl low hu high
      exact ((endpoint_low l x z t low).1 (h l hl)).trans ((endpoint_high u x z t high).1 (h u hu))

/-- Elimination of any finite number of real variables produces a single finite
system whose coefficients and offsets are rational, including empty and one-sided systems. -/
theorem project_rational_inequalities (S : Finset (RationalInequality s n)) :
    ∃ H : Finset (RationalInequality s 0), ∀ x : Fin s → ℝ,
      (∃ z : Fin n → ℝ, ∀ f ∈ S, affineValue f x z ≤ 0) ↔
        ∀ f ∈ H, (f.offset : ℝ) + (∑ i, (f.source i : ℝ)*x i) ≤ 0 := by
  induction n with
  | zero => exact ⟨S,fun x => ⟨fun ⟨_,h⟩ f hf => by simpa [affineValue,linearEval] using h f hf,
        fun h => ⟨Fin.elim0,fun f hf => by simpa [affineValue,linearEval] using h f hf⟩⟩⟩
  | succ n ih =>
    obtain ⟨H,hH⟩ := ih (removeVariable S)
    refine ⟨H,fun x => Iff.trans ?_ (hH x)⟩
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨Fin.tail z,(remove_iff S x _).2 ⟨z 0,?_⟩⟩
      simpa only [Fin.cons_self_tail] using hz
    · rintro ⟨z,hz⟩
      obtain ⟨t,ht⟩ := (remove_iff S x z).1 hz
      exact ⟨Fin.cons t z,ht⟩

end Elimination

section RationalWitness

variable {s n : ℕ}

private def valueQ (f : RationalInequality s n) (x : Fin s → ℚ) (z : Fin n → ℚ) : ℚ :=
  f.offset + (∑ i, f.source i * x i) + ∑ j, f.variableCoeff j * z j

private theorem cast_value (f : RationalInequality s n) (x : Fin s → ℚ) (z : Fin n → ℚ) :
    affineValue f (fun i => (x i : ℝ)) (fun i => (z i : ℝ)) = (valueQ f x z : ℝ) := by
  simp [affineValue,linearEval,valueQ]

private theorem rational_coordinate (S : Finset (RationalInequality s (n+1))) (x : Fin s → ℚ) (z : Fin n → ℚ)
    (t : ℝ) (h : ∀ f ∈ S, affineValue f (fun i => (x i : ℝ)) (Fin.cons t (fun i => (z i : ℝ))) ≤ 0) :
    ∃ c : ℚ, ∀ f ∈ S, affineValue f (fun i => (x i : ℝ)) (Fin.cons (c : ℝ) (fun i => (z i : ℝ))) ≤ 0 := by
  classical
  let L := (S.filter fun f => f.variableCoeff 0 < 0).image (fun f => valueQ (endpointForm f) x z)
  have pick : ∃ c : ℚ, (c : ℝ) ≤ t ∧ ∀ l ∈ L, l ≤ c := by
    by_cases non : L.Nonempty
    · let c := L.max' non
      have mem : c ∈ L := Finset.max'_mem L non
      obtain ⟨f,hf,he⟩ := Finset.mem_image.mp mem
      obtain ⟨hf,low⟩ := Finset.mem_filter.mp hf
      have hlow := (endpoint_low f _ _ t low).1 (h f hf)
      rw [cast_value,he] at hlow
      exact ⟨c,hlow,Finset.le_max' L⟩
    · obtain ⟨m,hm⟩ := exists_int_le t
      exact ⟨m,by simpa using hm,fun l hl => (non ⟨l,hl⟩).elim⟩
  obtain ⟨c,ct,bounds⟩ := pick
  refine ⟨c,fun f hf => ?_⟩
  rcases lt_trichotomy (f.variableCoeff 0) 0 with low|zero|high
  · apply (endpoint_low f _ _ _ low).2
    rw [cast_value]
    exact_mod_cast bounds _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf,low⟩))
  · simpa [value_cons,zero] using h f hf
  · exact (endpoint_high f _ _ _ high).2 (ct.trans ((endpoint_high f _ _ t high).1 (h f hf)))

/-- Every real feasible solution of a rational finite inequality system with rational parameters
can be replaced by a rational feasible solution, even on lower-dimensional faces. -/
theorem rational_witness (S : Finset (RationalInequality s n)) (x : Fin s → ℚ) :
    (∃ z : Fin n → ℝ, ∀ f ∈ S, affineValue f (fun i => (x i : ℝ)) z ≤ 0) ↔
      ∃ z : Fin n → ℚ, ∀ f ∈ S, f.offset + (∑ i, f.source i*x i) + (∑ j, f.variableCoeff j*z j) ≤ 0 := by
  constructor
  · intro realFeasible
    induction n with
    | zero =>
      obtain ⟨w,hw⟩ := realFeasible
      refine ⟨Fin.elim0,fun f hf => ?_⟩
      have h := hw f hf
      simp only [affineValue,linearEval,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h ⊢
      exact_mod_cast h
    | succ n ih =>
      obtain ⟨w,hw⟩ := realFeasible
      have tailOK := (remove_iff S _ (Fin.tail w)).2 ⟨w 0,by simpa only [Fin.cons_self_tail] using hw⟩
      obtain ⟨z,hz⟩ := ih (removeVariable S) ⟨_,tailOK⟩
      have rest (f) (hf : f ∈ removeVariable S) :
          affineValue f (fun i => (x i : ℝ)) (fun j => (z j : ℝ)) ≤ 0 := by
        rw [cast_value]; exact_mod_cast hz f hf
      obtain ⟨t,ht⟩ := (remove_iff S _ _).1 rest
      obtain ⟨c,hc⟩ := rational_coordinate S x z t ht
      have coe : (fun i : Fin (n+1) => ((Fin.cons (α := fun _ => ℚ) c z i : ℚ):ℝ)) =
          Fin.cons (α := fun _ => ℝ) (c:ℝ) (fun i => (z i : ℝ)) := by
        funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
      refine ⟨Fin.cons c z,fun f hf => ?_⟩
      have h := hc f hf
      rw [← coe,cast_value] at h
      exact_mod_cast h
  · rintro ⟨z,hz⟩
    refine ⟨fun j => (z j : ℝ),fun f hf => ?_⟩
    rw [cast_value]
    exact_mod_cast hz f hf

end RationalWitness

/-! ## Continuous rational piecewise-affine selection -/

section Selection

variable {s n : ℕ}

/-- Expressions over rational affine forms, with ordinary pointwise operations. -/
inductive RationalPiecewiseAffine {s : ℕ} : ((Fin s → ℝ) → ℝ) → Prop where
  | affine (a : RationalInequality s 0) :
      RationalPiecewiseAffine (fun x => affineValue a x Fin.elim0)
  | add {f g} : RationalPiecewiseAffine f → RationalPiecewiseAffine g →
      RationalPiecewiseAffine (f + g)
  | scale (c : ℚ) {f} : RationalPiecewiseAffine f →
      RationalPiecewiseAffine (fun x => (c : ℝ) * f x)
  | inf {f g} : RationalPiecewiseAffine f → RationalPiecewiseAffine g →
      RationalPiecewiseAffine (f ⊓ g)
  | sup {f g} : RationalPiecewiseAffine f → RationalPiecewiseAffine g →
      RationalPiecewiseAffine (f ⊔ g)

theorem piecewise_continuous {f : (Fin s → ℝ) → ℝ} (h : RationalPiecewiseAffine f) :
    Continuous f := by
  induction h with
  | affine a =>
    simp only [affineValue, linearEval, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact continuous_const.add (continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i)))
  | add _ _ f g => exact f.add g
  | scale _ _ f => exact continuous_const.mul f
  | inf _ _ f g => exact f.min g
  | sup _ _ f g => exact f.max g

theorem piecewise_rational {f : (Fin s → ℝ) → ℝ} (h : RationalPiecewiseAffine f)
    (x : Fin s → ℚ) : ∃ q : ℚ, f (fun i => (x i : ℝ)) = (q : ℝ) := by
  induction h with
  | affine a =>
    refine ⟨valueQ a x Fin.elim0, ?_⟩
    simpa [affineValue, linearEval] using cast_value a x Fin.elim0
  | add _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a+b, by simp [Pi.add_apply, ha, hb]⟩
  | scale c _ hf =>
    obtain ⟨a, ha⟩ := hf
    exact ⟨c*a, by simp [ha]⟩
  | inf _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨min a b, by simp [Pi.inf_apply, ha, hb]⟩
  | sup _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨max a b, by simp [Pi.sup_apply, ha, hb]⟩

private abbrev sourceValue (a : RationalInequality s 0) (x : Fin s → ℝ) :=
  affineValue a x Fin.elim0

private abbrev Patch (s : ℕ) := Finset (RationalInequality s 0) × RationalInequality s 0

private def inside (A : Finset (RationalInequality s 0)) (x : Fin s → ℝ) : Prop :=
  ∀ a ∈ A, sourceValue a x ≤ 0

private def cover (f : (Fin s → ℝ) → ℝ) (P : Finset (Patch s)) : Prop :=
  (∀ x, ∃ p ∈ P, inside p.1 x) ∧ ∀ p ∈ P, ∀ x, inside p.1 x → f x = sourceValue p.2 x

private theorem cover_global (f : (Fin s → ℝ) → ℝ) (a : RationalInequality s 0)
    (h : ∀ x, f x = sourceValue a x) : ∃ P, cover f P := by
  classical
  refine ⟨{(∅,a)},fun x => ⟨_,Finset.mem_singleton_self _,by simp [inside]⟩,?_⟩
  intro p hp
  obtain rfl := Finset.mem_singleton.mp hp
  exact fun x _ => h x

private theorem cover_combine (f g : (Fin s → ℝ) → ℝ) (op : ℝ → ℝ → ℝ)
    (hf : ∃ P, cover f P) (hg : ∃ Q, cover g Q)
    (localRule : ∀ a b : RationalInequality s 0,
      ∃ R, cover (fun x => op (sourceValue a x) (sourceValue b x)) R) :
    ∃ C, cover (fun x => op (f x) (g x)) C := by
  classical
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  choose R hR using localRule
  let region (p q r : Patch s) : Patch s := (p.1 ∪ q.1 ∪ r.1,r.2)
  let combine (pq : Patch s × Patch s) := (R pq.1.2 pq.2.2).image (region pq.1 pq.2)
  refine ⟨(P ×ˢ Q).biUnion combine, ?_, ?_⟩
  · intro x
    obtain ⟨p,hp,px⟩ := hP.1 x
    obtain ⟨q,hq,qx⟩ := hQ.1 x
    obtain ⟨r,hr,rx⟩ := (hR p.2 q.2).1 x
    refine ⟨region p q r, Finset.mem_biUnion.mpr
      ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,Finset.mem_image_of_mem _ hr⟩, ?_⟩
    simpa only [region,inside,Finset.forall_mem_union] using And.intro (And.intro px qx) rx
  · intro c hc x hx
    obtain ⟨⟨p,q⟩,hpq,hr⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    obtain ⟨r,hRr,rfl⟩ := Finset.mem_image.mp hr
    have hjoined : (inside p.1 x ∧ inside q.1 x) ∧ inside r.1 x := by
      simpa only [region,inside,Finset.forall_mem_union] using hx
    change op (f x) (g x) = sourceValue r.2 x
    rw [hP.2 p hp x hjoined.1.1,hQ.2 q hq x hjoined.1.2]
    exact (hR p.2 q.2).2 r hRr x hjoined.2

private theorem cover_scale (c : ℚ) (f : (Fin s → ℝ) → ℝ) (hf : ∃ P, cover f P) :
    ∃ P, cover (fun x => (c : ℝ) * f x) P := by
  classical
  obtain ⟨P,hP⟩ := hf
  let stretch (p : Patch s) : Patch s := (p.1,scaleForm c p.2)
  refine ⟨P.image stretch, ?_, ?_⟩
  · intro x
    obtain ⟨p,hp,px⟩ := hP.1 x
    exact ⟨stretch p,Finset.mem_image_of_mem _ hp,px⟩
  · rintro p hp x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    change (c : ℝ) * f x = affineValue (scaleForm c q.2) x Fin.elim0
    rw [value_scale,hP.2 q hq x hx]

private theorem cover_split (a b lo hi : RationalInequality s 0) (f : (Fin s → ℝ) → ℝ)
    (hl : ∀ x, sourceValue a x ≤ sourceValue b x → f x = sourceValue lo x)
    (hh : ∀ x, sourceValue b x ≤ sourceValue a x → f x = sourceValue hi x) :
    ∃ P, cover f P := by
  classical
  let cell (u v w : RationalInequality s 0) : Patch s := ({addForm u (scaleForm (-1) v)},w)
  have side (u v w : RationalInequality s 0) (x : Fin s → ℝ) :
      inside (cell u v w).1 x ↔ sourceValue u x ≤ sourceValue v x := by
    simp [cell,inside,sourceValue,value_add,value_scale]
  refine ⟨{cell a b lo,cell b a hi}, ?_, ?_⟩
  · intro x
    rcases le_total (sourceValue a x) (sourceValue b x) with h|h
    · exact ⟨_,Finset.mem_insert_self _ _,(side a b lo x).2 h⟩
    · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),(side b a hi x).2 h⟩
  · intro p hp x
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact fun hx => hl x ((side _ _ _ x).1 hx)
    · obtain rfl := Finset.mem_singleton.mp hp
      exact fun hx => hh x ((side _ _ _ x).1 hx)

/-- A finite family of closed rational polyhedra covers the entire source space.
On each member the given expression agrees everywhere with its assigned rational affine form. -/
theorem piecewise_affine_cover {f : (Fin s → ℝ) → ℝ} (h : RationalPiecewiseAffine f) :
    ∃ P : Finset (Finset (RationalInequality s 0) × RationalInequality s 0),
      (∀ x, ∃ p ∈ P, ∀ a ∈ p.1, affineValue a x Fin.elim0 ≤ 0) ∧
      ∀ p ∈ P, ∀ x, (∀ a ∈ p.1, affineValue a x Fin.elim0 ≤ 0) →
        f x = affineValue p.2 x Fin.elim0 := by
  change ∃ P, cover f P
  induction h with
  | affine a => exact cover_global _ a (fun _ => rfl)
  | add _ _ hf hg =>
    exact cover_combine _ _ (· + ·) hf hg
      (fun a b => cover_global _ (addForm a b) (fun x => (value_add a b x Fin.elim0).symm))
  | scale c _ hf => exact cover_scale c _ hf
  | inf _ _ hf hg =>
    exact cover_combine _ _ min hf hg (fun a b =>
      cover_split a b a b _ (fun _ => min_eq_left) (fun _ => min_eq_right))
  | sup _ _ hf hg =>
    exact cover_combine _ _ max hf hg (fun a b =>
      cover_split a b b a _ (fun _ => max_eq_right) (fun _ => max_eq_left))


private theorem piecewise_linear (c : ℚ) (a : Fin s → ℚ) :
    RationalPiecewiseAffine (fun x => (c : ℝ) + linearEval a x) := by
  simpa [affineValue, linearEval] using
    (RationalPiecewiseAffine.affine (RationalInequality.mk c a (0 : Fin 0 → ℚ)))

private theorem piecewise_zero : RationalPiecewiseAffine (0 : (Fin s → ℝ) → ℝ) := by
  simpa [linearEval, Pi.zero_def] using piecewise_linear (s := s) 0 0

private theorem piecewise_substitution (a : RationalInequality s n)
    (z : (Fin s → ℝ) → Fin n → ℝ) (hz : ∀ j, RationalPiecewiseAffine (fun x => z x j)) :
    RationalPiecewiseAffine (fun x => affineValue a x (z x)) := by
  classical
  let t (j : Fin n) (x : Fin s → ℝ) := (a.variableCoeff j : ℝ) * z x j
  have sumOK (K : Finset (Fin n)) : RationalPiecewiseAffine (∑ j ∈ K, t j) := by
    induction K using Finset.induction_on with
    | empty => simpa using (piecewise_zero (s := s))
    | insert j K hj ih =>
      rw [Finset.sum_insert hj]
      exact (RationalPiecewiseAffine.scale (a.variableCoeff j) (hz j)).add ih
  have h := (piecewise_linear a.offset a.source).add (sumOK Finset.univ)
  convert h using 1
  funext x
  simp [affineValue, linearEval, Finset.sum_apply, t]

private theorem select_head (S : Finset (RationalInequality s (n+1)))
    (z : (Fin s → ℝ) → Fin n → ℝ) (hz : ∀ j, RationalPiecewiseAffine (fun x => z x j)) :
    ∃ g : (Fin s → ℝ) → ℝ, RationalPiecewiseAffine g ∧ ∀ x,
      (∃ t, ∀ f ∈ S, affineValue f x (Fin.cons t (z x)) ≤ 0) →
        ∀ f ∈ S, affineValue f x (Fin.cons (g x) (z x)) ≤ 0 := by
  classical
  let L := S.filter (fun f => f.variableCoeff 0 < 0)
  let U := S.filter (fun f => 0 < f.variableCoeff 0)
  let E (f : RationalInequality s (n+1)) (x : Fin s → ℝ) := affineValue (endpointForm f) x (z x)
  have hE (f) : RationalPiecewiseAffine (E f) := piecewise_substitution _ z hz
  have pick : ∃ g : (Fin s → ℝ) → ℝ, RationalPiecewiseAffine g ∧ ∀ x t,
      (∀ f ∈ S, affineValue f x (Fin.cons t (z x)) ≤ 0) →
      (∀ f ∈ L, E f x ≤ g x) ∧ ∀ f ∈ U, g x ≤ E f x := by
    by_cases low : L.Nonempty
    · refine ⟨L.sup' low E, Finset.sup'_mem {g | RationalPiecewiseAffine g}
        (fun _ ha _ hb => ha.sup hb) L low E (fun f _ => hE f), ?_⟩
      intro x t ht
      constructor
      · intro l hl
        exact Finset.le_sup' E hl x
      · intro u hu
        rw [Finset.sup'_apply, Finset.sup'_le_iff]
        intro l hl
        obtain ⟨hls,hlow⟩ := Finset.mem_filter.mp hl
        obtain ⟨hus,hhigh⟩ := Finset.mem_filter.mp hu
        exact ((endpoint_low l x (z x) t hlow).1 (ht l hls)).trans
          ((endpoint_high u x (z x) t hhigh).1 (ht u hus))
    by_cases high : U.Nonempty
    · refine ⟨U.inf' high E, Finset.inf'_mem {g | RationalPiecewiseAffine g}
        (fun _ ha _ hb => ha.inf hb) U high E (fun f _ => hE f), ?_⟩
      exact fun x _ _ => ⟨fun f hf => (low ⟨f,hf⟩).elim, fun _ hf => Finset.inf'_le E hf x⟩
    exact ⟨0, piecewise_zero, fun _ _ _ =>
      ⟨fun f hf => (low ⟨f,hf⟩).elim, fun f hf => (high ⟨f,hf⟩).elim⟩⟩
  obtain ⟨g,hg,bounds⟩ := pick
  refine ⟨g,hg,?_⟩
  rintro x ⟨t,ht⟩ f hf
  obtain ⟨lo,hi⟩ := bounds x t ht
  rcases lt_trichotomy (f.variableCoeff 0) 0 with h|h|h
  · exact (endpoint_low f x (z x) (g x) h).2 (lo f (Finset.mem_filter.mpr ⟨hf,h⟩))
  · simpa [value_cons,h] using ht f hf
  · exact (endpoint_high f x (z x) (g x) h).2 (hi f (Finset.mem_filter.mpr ⟨hf,h⟩))

/-- One global continuous rational piecewise-affine map selects a feasible witness in every
nonempty fiber. Its values at all rational inputs are rational, including outside the projection. -/
theorem rational_piecewise_selection (S : Finset (RationalInequality s n)) :
    ∃ select : (Fin s → ℝ) → Fin n → ℝ,
      (∀ j, RationalPiecewiseAffine (fun x => select x j)) ∧
      (∀ x : Fin s → ℚ, ∃ q : Fin n → ℚ, select (fun i => (x i : ℝ)) = fun j => (q j : ℝ)) ∧
      ∀ x, (∃ z, ∀ f ∈ S, affineValue f x z ≤ 0) ↔ ∀ f ∈ S, affineValue f x (select x) ≤ 0 := by
  classical
  have build : ∃ select : (Fin s → ℝ) → Fin n → ℝ,
      (∀ j, RationalPiecewiseAffine (fun x => select x j)) ∧
      ∀ x, (∃ z, ∀ f ∈ S, affineValue f x z ≤ 0) → ∀ f ∈ S, affineValue f x (select x) ≤ 0 := by
    induction n with
    | zero =>
      refine ⟨fun _ => Fin.elim0, (fun j => j.elim0), ?_⟩
      rintro x ⟨z,hz⟩
      simpa only [Subsingleton.elim z (Fin.elim0 : Fin 0 → ℝ)] using hz
    | succ n ih =>
      obtain ⟨z,pw,hz⟩ := ih (removeVariable S)
      obtain ⟨g,pg,hg⟩ := select_head S z pw
      refine ⟨fun x => Fin.cons (g x) (z x), ?_, ?_⟩
      · intro j
        exact Fin.cases pg (fun i => pw i) j
      · rintro x ⟨w,hw⟩
        apply hg x
        apply (remove_iff S x (z x)).1
        apply hz x
        exact ⟨Fin.tail w, (remove_iff S x _).2 ⟨w 0, by simpa only [Fin.cons_self_tail] using hw⟩⟩
  obtain ⟨select,hp,hs⟩ := build
  refine ⟨select,hp,?_,fun x => ⟨hs x, fun h => ⟨select x,h⟩⟩⟩
  intro x
  choose q hq using (fun j => piecewise_rational (hp j) x)
  exact ⟨q,funext hq⟩

end Selection


end SpectralCertificates.RationalPolyhedron
