import SpectralCertificates.CriticalRate
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Normalized exact-length layers of the original rational matrix semigroup over ℤ_p. -/

noncomputable section
namespace SpectralCertificates.BlockLattice

open Matrix CriticalRate
open scoped Matrix
variable {s d : ℕ}

abbrev Block (s b : ℕ) := {w : List (Fin s) // w.length = b}

private def normalizedProduct (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (a : ℤ) (n : ℕ) (w : List (Fin s)) : Matrix (Fin d) (Fin d) ℚ_[p] :=
  (((p : ℚ)^(-a*(n:ℤ))) • (w.map A).prod).map (Rat.castHom ℚ_[p])

/-- A row of p^(-a n) times the original chronological product, embedded in ℚ_p. -/
def normalizedRow (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (a : ℤ) (n : ℕ) (w : List (Fin s)) (i : Fin d) : Fin d → ℚ_[p] :=
  normalizedProduct A p a n w i

theorem normalizedRow_apply (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (a : ℤ) (n : ℕ) (w : List (Fin s)) (i j : Fin d) :
    normalizedRow A p a n w i j = (((p : ℚ)^(-a*(n:ℤ)) * actual A w i j : ℚ) : ℚ_[p]) := rfl

/-- The actual normalized row span at length b n + j. -/
def layer (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (a : ℤ) (b n j : ℕ) :
    Submodule ℤ_[p] (Fin d → ℚ_[p]) :=
  Submodule.span ℤ_[p] {x | ∃ (w : List (Fin s)) (i : Fin d),
    w.length = b*n+j ∧ normalizedRow A p a n w i = x}

/-- All remainder classes are included, so the lattice also works for rational
families with denominators at p. -/
def lattice (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (a : ℤ) (b : ℕ) :
    Submodule ℤ_[p] (Fin d → ℚ_[p]) := ⨆ j : Fin b, ⨆ n, layer A p a b n j.val

theorem layer_le_lattice (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (a : ℤ) (b n : ℕ) (j : Fin b) : layer A p a b n j.val ≤ lattice A p a b :=
  le_iSup_of_le j (le_iSup_of_le n le_rfl)

private def ambientTransition (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (a : ℤ) {b : ℕ} (u : Block s b) : (Fin d → ℚ_[p]) →ₗ[ℤ_[p]] (Fin d → ℚ_[p]) :=
  (normalizedProduct A p a 1 u.val).vecMulLinear.restrictScalars ℤ_[p]

private theorem append_block (A : Fin s → Mat d) (p : ℕ) [hp : Fact p.Prime]
    (a : ℤ) (n : ℕ) (w : List (Fin s)) {b : ℕ} (u : Block s b) (i : Fin d) :
    ambientTransition A p a u (normalizedRow A p a n w i) = normalizedRow A p a (n+1) (w++u.val) i := by
  have pn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have prod : normalizedProduct A p a n w * normalizedProduct A p a 1 u.val =
      normalizedProduct A p a (n+1) (w++u.val) := by
    rw [normalizedProduct, normalizedProduct, normalizedProduct, ← Matrix.map_mul]
    simp only [List.map_append,List.prod_append,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Nat.cast_succ,Nat.cast_one,mul_one,← zpow_add₀ pn]
    ring_nf
  exact congrArg (fun M => M i) prod

private theorem layer_advance (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (a : ℤ) (b n j : ℕ) :
    layer A p a b (n+1) j = ⨆ u : Block s b, (layer A p a b n j).map (ambientTransition A p a u) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,i,hw,rfl⟩
    let k := b*n+j
    have hk : k ≤ w.length := by simp only [Nat.mul_succ] at hw; dsimp [k]; omega
    let t : Block s b := ⟨w.drop k,by simp only [List.length_drop]; dsimp [k]; rw [hw,Nat.mul_succ]; omega⟩
    have htake : (w.take k).length = b*n+j := by simp [List.length_take, hk, k]
    apply (le_iSup (fun u : Block s b => (layer A p a b n j).map (ambientTransition A p a u)) t)
    refine ⟨normalizedRow A p a n (w.take k) i, Submodule.subset_span ⟨w.take k,i,htake,rfl⟩, ?_⟩
    simp only [append_block,t,List.take_append_drop]
  · apply iSup_le
    intro u
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,i,hw,rfl⟩
    change ambientTransition A p a u (normalizedRow A p a n w i) ∈ layer A p a b (n+1) j
    rw [append_block]
    exact Submodule.subset_span ⟨w++u.val,i,by simp [hw,u.property,Nat.mul_succ]; omega,rfl⟩

private theorem preserved (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (a : ℤ) {b : ℕ} (u : Block s b) :
    lattice A p a b ≤ (lattice A p a b).comap (ambientTransition A p a u) := by
  apply iSup_le
  intro j
  apply iSup_le
  intro n
  rw [← Submodule.map_le_iff_le_comap]
  apply le_trans _ (layer_le_lattice A p a b (n+1) j)
  rw [layer_advance]
  exact le_iSup (fun u : Block s b => (layer A p a b n j.val).map (ambientTransition A p a u)) u

/-- One fixed integral endomorphism for each actual length-b word. -/
def transition (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (a : ℤ) (b : ℕ) (u : Block s b) :
    lattice A p a b →ₗ[ℤ_[p]] lattice A p a b :=
  (ambientTransition A p a u).restrict (fun _ h => preserved A p a u h)

/-- The exact-length module as a submodule of the common invariant lattice. -/
def inside (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (a : ℤ) (b n : ℕ) (j : Fin b) :
    Submodule ℤ_[p] (lattice A p a b) := (layer A p a b n j.val).comap (lattice A p a b).subtype

theorem inside_map (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (a : ℤ) (b n : ℕ) (j : Fin b) :
    (inside A p a b n j).map (lattice A p a b).subtype = layer A p a b n j.val := by
  rw [inside,Submodule.map_comap_eq,Submodule.range_subtype,inf_eq_right.mpr (layer_le_lattice A p a b n j)]

/-- Deterministic exact sum-of-images recurrence for all residues, before any finite reduction. -/
theorem inside_advance (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (a : ℤ) (b n : ℕ) (j : Fin b) :
    inside A p a b (n+1) j = ⨆ u : Block s b, (inside A p a b n j).map (transition A p a b u) := by
  apply Submodule.map_injective_of_injective (f := (lattice A p a b).subtype) Subtype.val_injective
  rw [inside_map, layer_advance, Submodule.map_iSup]
  apply iSup_congr
  intro u
  rw [← inside_map A p a b n j, ← Submodule.map_comp, ← Submodule.map_comp]
  rfl


private def coordinateEmbedding (p : ℕ) [Fact p.Prime] :
    (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℚ_[p]) :=
  LinearMap.pi (fun i => (Algebra.linearMap ℤ_[p] ℚ_[p]).comp (LinearMap.proj i))

private theorem mem_integral_range (p : ℕ) [Fact p.Prime] (x : Fin d → ℚ_[p]) :
    x ∈ LinearMap.range (coordinateEmbedding p) ↔ ∀ i, ‖x i‖ ≤ 1 := by
  constructor
  · rintro ⟨w,rfl⟩ i
    exact (w i).property
  · intro h
    exact ⟨fun i => ⟨x i,h i⟩,rfl⟩

private def scaleMap (p N : ℕ) [Fact p.Prime] : (Fin d → ℚ_[p]) →ₗ[ℤ_[p]] (Fin d → ℚ_[p]) where
  toFun x i := (p : ℚ_[p])^N * x i
  map_add' x y := funext (fun i => mul_add _ _ _)
  map_smul' z x := funext (fun i => by change _ * ((z : ℚ_[p]) * x i) = (z : ℚ_[p]) * (_*x i); ring)

/-- One p-power clears every coordinate of every normalized layer. The hypothesis
is exactly membership of the rational block slope in the source's uniform-rate set. -/
theorem lattice_clearing (A : Fin s → Mat d) (p : ℕ) [hp : Fact p.Prime]
    (a : ℤ) (b : ℕ) (hb : 0 < b) (rate : CommonRate A p ((a:ℝ)/b)) :
    ∃ N : ℕ, ∀ x ∈ lattice A p a b, ∀ i, ‖(p : ℚ_[p])^N * x i‖ ≤ 1 := by
  obtain ⟨C, bound⟩ := rate
  let μ : ℝ := (a:ℝ)/b
  let costs (j : Fin b) : ℕ := ⌈C-μ*j.val⌉₊
  let N := Finset.univ.sup costs
  have lower (j : Fin b) : C-μ*j.val ≤ (N:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Finset.le_sup (f:=costs) (Finset.mem_univ j)))
  have scaled : μ*(b:ℝ) = a := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne')
  have pin : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have all : lattice A p a b ≤ (LinearMap.range (coordinateEmbedding p)).comap (scaleMap p N) := by
    apply iSup_le
    intro j
    apply iSup_le
    intro n
    apply Submodule.span_le.mpr
    rintro _ ⟨w,i,hw,rfl⟩
    apply (mem_integral_range p _).2
    intro k
    change ‖(p:ℚ_[p])^N * normalizedRow A p a n w i k‖ ≤ 1
    rw [normalizedRow_apply]
    by_cases hz : actual A w i k = 0
    · simp [hz]
    have hcast : ((actual A w i k : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hz
    have before := bound w i k hz
    change μ*w.length-C ≤ _ at before
    rw [hw, Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, scaled] at before
    have total : (0:ℝ) ≤ (N:ℝ) + (-(a:ℝ)*(n:ℝ) + (padicValRat p (actual A w i k):ℝ)) := by
      linarith [lower j]
    rw [Rat.cast_mul,Rat.cast_zpow,Rat.cast_natCast,Padic.norm_le_one_iff_val_nonneg,
      Padic.valuation_mul (pow_ne_zero N pin) (mul_ne_zero (zpow_ne_zero _ pin) hcast),
      Padic.valuation_mul (zpow_ne_zero _ pin) hcast, Padic.valuation_pow, Padic.valuation_zpow,
      Padic.valuation_p,Padic.valuation_ratCast,mul_one,mul_one]
    exact_mod_cast total
  exact ⟨N,fun x hx => (mem_integral_range p _).1 (all hx)⟩

private theorem standard_in_zero (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (a : ℤ) (b : ℕ) : LinearMap.range (coordinateEmbedding p) ≤ layer A p a b 0 0 := by
  rintro _ ⟨x,rfl⟩
  have each (i : Fin d) : (1 : Matrix (Fin d) (Fin d) ℚ_[p]) i ∈ layer A p a b 0 0 := by
    apply Submodule.subset_span
    refine ⟨[],i,by simp,?_⟩
    funext k
    by_cases e : i=k <;> simp [normalizedRow_apply,actual,Matrix.one_apply,e]
  have sum := (layer A p a b 0 0).sum_mem (fun i (_ : i ∈ Finset.univ) =>
    (layer A p a b 0 0).smul_mem (x i) (each i))
  convert sum using 1
  funext i
  change (x i : ℚ_[p]) = _
  simp [Finset.sum_apply,Matrix.one_apply,Pi.smul_apply,smul_ite]
  exact (mul_one (x i:ℚ_[p])).symm

/-- The invariant row lattice over the actual p-adic integers is finite free
of the full ambient rank, even for rational letters and a signed numerator. -/
theorem lattice_full (A : Fin s → Mat d) (p : ℕ) [hp : Fact p.Prime]
    (a : ℤ) (b : ℕ) (hb : 0 < b) (rate : CommonRate A p ((a:ℝ)/b)) :
    Module.Finite ℤ_[p] (lattice A p a b) ∧ Module.Free ℤ_[p] (lattice A p a b) ∧
      Module.finrank ℤ_[p] (lattice A p a b) = d := by
  obtain ⟨N,clear⟩ := lattice_clearing A p a b hb rate
  let L := lattice A p a b
  let scale : L →ₗ[ℤ_[p]] (Fin d → ℤ_[p]) := {
    toFun := fun x i => ⟨(p:ℚ_[p])^N * x.val i, clear x.val x.property i⟩
    map_add' := fun x y => funext (fun i => Subtype.ext (mul_add _ _ _))
    map_smul' := fun z x => funext (fun i => Subtype.ext (by
      change _ * ((z:ℚ_[p])*x.val i) = (z:ℚ_[p])*(_*x.val i); ring)) }
  have inj : Function.Injective scale := by
    intro x y h
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ (pow_ne_zero N (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℚ_[p]) ≠ 0))
      (congrArg Subtype.val (congrFun h i))
  letI := isNoetherian_of_injective scale inj
  letI : Module.Free ℤ_[p] L := Module.Free.of_equiv (LinearEquiv.ofInjective scale inj).symm
  let embed := (coordinateEmbedding p (d:=d)).codRestrict L
    (fun x => layer_le_lattice A p a b 0 ⟨0,hb⟩ (standard_in_zero A p a b ⟨x,rfl⟩))
  have injE : Function.Injective embed := by
    intro x y h
    funext i
    exact Subtype.ext (congrFun (congrArg Subtype.val h) i)
  exact ⟨inferInstance,inferInstance,le_antisymm (by simpa using LinearMap.finrank_le_finrank_of_injective inj)
    (by simpa using LinearMap.finrank_le_finrank_of_injective injE)⟩


private theorem integral_start (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (a : ℤ) (b j : ℕ)
    (integral : ∀ t i k, A t i k ≠ 0 → 0 ≤ padicValRat p (A t i k)) :
    layer A p a b 0 j ≤ layer A p a b 0 0 := by
  have norm (t i k) : ‖(A t i k : ℚ_[p])‖ ≤ 1 := by
    rw [Padic.norm_le_one_iff_val_nonneg,Padic.valuation_ratCast]
    by_cases h : A t i k=0
    · simp [h]
    · exact integral t i k h
  let E (t : Fin s) : Matrix (Fin d) (Fin d) ℤ_[p] := fun i k => ⟨(A t i k:ℚ_[p]),norm t i k⟩
  have prods (w : List (Fin s)) : ((w.map E).prod).map (algebraMap ℤ_[p] ℚ_[p]) =
      ((w.map A).prod).map (Rat.castHom ℚ_[p]) := by
    induction w with
    | nil => simp
    | cons t w ih => simp only [List.map_cons,List.prod_cons,Matrix.map_mul,ih]; rfl
  apply le_trans _ (standard_in_zero A p a b)
  apply Submodule.span_le.mpr
  rintro _ ⟨w,i,_,rfl⟩
  refine ⟨(w.map E).prod i,?_⟩
  funext k
  simpa [normalizedRow_apply,actual] using congrFun (congrFun (prods w) i) k

private theorem integral_residues (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (a : ℤ) (b n j : ℕ)
    (integral : ∀ t i k, A t i k ≠ 0 → 0 ≤ padicValRat p (A t i k)) :
    layer A p a b n j ≤ layer A p a b n 0 := by
  induction n with
  | zero => exact integral_start A p a b j integral
  | succ n ih =>
    rw [layer_advance,layer_advance]
    exact iSup_mono (fun _ => Submodule.map_mono ih)

/-- For p-integral original matrices, the common lattice is exactly the span of the
normalized b-step layers of block lengths strictly below the raw dimension. -/
theorem integral_short_lattice (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (a : ℤ) (b : ℕ) (hb : 0 < b) (rate : CommonRate A p ((a:ℝ)/b))
    (integral : ∀ t i k, A t i k ≠ 0 → 0 ≤ padicValRat p (A t i k)) :
    lattice A p a b = ⨆ n : Fin d, layer A p a b n.val 0 := by
  let L := lattice A p a b
  let t := transition A p a b
  let o : Fin b := ⟨0,hb⟩
  let S : Set L := inside A p a b 0 o
  let V := Submodule.span ℤ_[p] (Horizon.wordValues t S (fun _ => True))
  have stable (u : Block s b) : V ≤ V.comap (t u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,w,_,rfl⟩
    apply Submodule.subset_span
    exact ⟨x,hx,w++[u],trivial,by rw [Horizon.run_append]; rfl⟩
  have reached (n : ℕ) : inside A p a b n o ≤ V := by
    induction n with
    | zero => exact fun x hx => Submodule.subset_span ⟨x,hx,[],trivial,rfl⟩
    | succ n ih =>
      rw [inside_advance]
      apply iSup_le
      intro u
      exact Submodule.map_le_iff_le_comap.mpr (ih.trans (stable u))
  have all : V = ⊤ := by
    apply Submodule.map_injective_of_injective (f:=L.subtype) Subtype.val_injective
    rw [Submodule.map_top, Submodule.range_subtype]
    apply le_antisymm (by rintro _ ⟨x,_,rfl⟩; exact x.property)
    apply iSup_le
    intro j
    apply iSup_le
    intro n
    apply (integral_residues A p a b n j.val integral).trans
    calc layer A p a b n 0 = (inside A p a b n o).map L.subtype := (inside_map A p a b n o).symm
      _ ≤ V.map L.subtype := Submodule.map_mono (reached n)
  obtain ⟨ff,fr,rank⟩ := lattice_full A p a b hb rate
  letI : Module.Finite ℤ_[p] L := ff
  letI : Module.Free ℤ_[p] L := fr
  have short := Horizon.local_horizon t S all
  rw [rank] at short
  have endpoint (w : List (Block s b)) (x : L) (hx : x ∈ S) :
      run t x w ∈ inside A p a b w.length o := by
    induction w using List.reverseRecOn with
    | nil => exact hx
    | append_singleton w u ih =>
      rw [Horizon.run_append]
      simp only [List.length_append,List.length_cons,List.length_nil,zero_add]
      rw [inside_advance]
      exact (le_iSup (fun v => (inside A p a b w.length o).map (t v)) u) ⟨_,ih,rfl⟩
  apply le_antisymm _ (iSup_le (fun n : Fin d => layer_le_lattice A p a b n.val o))
  have cover : (⊤ : Submodule ℤ_[p] L) ≤ (⨆ n : Fin d, layer A p a b n.val 0).comap L.subtype := by
    rw [← short]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,w,hw,rfl⟩
    exact (le_iSup (fun n : Fin d => layer A p a b n.val 0) ⟨w.length,hw⟩) (endpoint w x hx)
  exact fun x hx => cover (x := ⟨x,hx⟩) Submodule.mem_top

end SpectralCertificates.BlockLattice
