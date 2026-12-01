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

end SpectralCertificates.RationalPolyhedron
