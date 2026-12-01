import SpectralCertificates.Horizon
import SpectralCertificates.TaggedSwitching

/-! Bounded chronological row orbits over a valuation ring. -/

namespace SpectralCertificates.BoundedOrbitLattice

open Matrix
open scoped Matrix

variable {K d α J : Type*} [Field K] [Fintype d] [DecidableEq d]
variable (v : AddValuation K (WithTop ℚ))
local notation "O" => Switching.integers v

def row (A : α → Matrix d d K) (c : d → K) (w : List α) : d → K :=
  c ᵥ* (w.map A).prod

def orbit (A : α → Matrix d d K) (s : J → d → K) : Submodule O (d → K) :=
  Submodule.span O (Set.range fun jw : J × List α => row A (s jw.1) jw.2)

def Bounded (A : α → Matrix d d K) (s : J → d → K) : Prop :=
  ∃ t : ℚ, ∀ j w i, (t : WithTop ℚ) ≤ v (row A (s j) w i)

variable (A : α → Matrix d d K) (s : J → d → K)

private def ball (t : WithTop ℚ) : Submodule O K where
  carrier := {x | t ≤ v x}
  zero_mem' := by simp
  add_mem' hx hy := (le_min hx hy).trans (v.map_add _ _)
  smul_mem' z x hx := by
    change t ≤ v ((z : K) * x)
    rw [v.map_mul]
    exact hx.trans (by simpa using add_le_add_right (show 0 ≤ v (z : K) from z.property) (v x))

private theorem tag_mem (j : J) (w : List α) : row A (s j) w ∈ orbit v A s :=
  Submodule.subset_span ⟨(j,w), rfl⟩

/-- Restriction is legitimate for every letter because appending that letter gives another
actual source word. The letters themselves may have nonintegral entries. -/
theorem invariant (a : α) {x : d → K} (hx : x ∈ orbit v A s) : x ᵥ* A a ∈ orbit v A s := by
  let T := (A a).vecMulLinear.restrictScalars O
  have h : orbit v A s ≤ (orbit v A s).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,w⟩,rfl⟩
    simpa [T, row, List.map_append, Matrix.vecMul_vecMul] using tag_mem v A s j (w ++ [a])
  exact h hx

/-- One scalar clears all coordinates of the whole orbit span. It is obtained from a
common lower bound on the actual words and a positive-valued unit of the fraction field. -/
theorem clearing_scalar (π : Kˣ) (q : ℚ) (hq : 0 < q) (hπ : v (π : K) = (q : WithTop ℚ))
    (h : Bounded v A s) :
    ∃ m : ℕ, ∀ x ∈ orbit v A s, ∀ i, (((π : K) ^ m) * x i) ∈ O := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨m, hm⟩ := exists_nat_ge (-t / q)
  have hmq : -t ≤ (m : ℚ)*q := (div_le_iff₀ hq).mp hm
  refine ⟨m, fun x hx i => ?_⟩
  have le : orbit v A s ≤ (ball v t).comap (LinearMap.proj i : (d → K) →ₗ[O] K) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,w⟩,rfl⟩
    exact ht j w i
  have hxv : (t : WithTop ℚ) ≤ v (x i) := le hx
  rw [Switching.mem_integers, v.map_mul]
  have hp := Switching.unit_power_value v π q hπ (m : ℤ)
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, Int.cast_natCast] at hp
  rw [hp]
  have h0 : (0 : ℚ) ≤ (m : ℚ)*q+t := by linarith
  exact (show (0 : WithTop ℚ) ≤ ((m : ℚ)*q : ℚ) + (t : WithTop ℚ) by exact_mod_cast h0).trans
    (add_le_add_left hxv _)

/-- The actual row orbit is finite free of rank at most the ambient dimension, including
empty or zero seeds. Finiteness is derived from boundedness. -/
theorem finite_free [IsPrincipalIdealRing O]
    (π : Kˣ) (q : ℚ) (hq : 0 < q) (hπ : v (π : K) = (q : WithTop ℚ)) (h : Bounded v A s) :
    Module.Finite O (orbit v A s) ∧ Module.Free O (orbit v A s) ∧
      Module.finrank O (orbit v A s) ≤ Fintype.card d := by
  obtain ⟨m,hm⟩ := clearing_scalar v A s π q hq hπ h
  let f : orbit v A s →ₗ[O] (d → O) := {
    toFun := fun x i => ⟨(π : K)^m * x.val i, hm x.val x.property i⟩
    map_add' := by intro x y; ext i; exact mul_add _ _ _
    map_smul' := by
      intro z x; ext i
      change (π : K)^m * ((z : K) * x.val i) = (z : K) * ((π : K)^m * x.val i)
      ring }
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ (pow_ne_zero m π.ne_zero) (congrArg Subtype.val (congrFun eq i))
  letI := isNoetherian_of_injective f inj
  have free : Module.Free O (orbit v A s) :=
    Module.Free.of_equiv (LinearEquiv.ofInjective f inj).symm
  exact ⟨inferInstance, free, by simpa using LinearMap.finrank_le_finrank_of_injective inj⟩

private def action (a : α) : orbit v A s →ₗ[O] orbit v A s :=
  ((A a).vecMulLinear.restrictScalars O).restrict (fun _ hx => invariant v A s a hx)

private def seed (j : J) : orbit v A s :=
  ⟨s j, by simpa [row] using tag_mem v A s j []⟩

private theorem coe_run (x : orbit v A s) (w : List α) :
    (run (action v A s) x w).val = row A x.val w := by
  induction w generalizing x with
  | nil => simp [row, run]
  | cons a w ih =>
    change (run _ (action v A s a x) w).val = _
    rw [ih]
    change (x.val ᵥ* A a) ᵥ* (w.map A).prod = _
    simp [row, Matrix.vecMul_vecMul]

private theorem generated :
    Submodule.span O (Horizon.wordValues (action v A s) (Set.range (seed v A s))
      (fun _ => True)) = ⊤ := by
  apply Submodule.map_injective_of_injective (f := (orbit v A s).subtype) Subtype.val_injective
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  unfold orbit
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨j,rfl⟩, w, _, rfl⟩, rfl⟩
    exact ⟨(j,w), (coe_run v A s (seed v A s j) w).symm⟩
  · rintro ⟨⟨j,w⟩,rfl⟩
    exact ⟨_, ⟨_, ⟨j,rfl⟩, w, trivial, rfl⟩, coe_run v A s (seed v A s j) w⟩

/-- Even for nonintegral letters, a basis is made of actual seed/word pairs of length
strictly below the intrinsic orbit rank. A zero orbit has an empty basis. -/
theorem exists_short_basis [IsPrincipalIdealRing O]
    (π : Kˣ) (q : ℚ) (hq : 0 < q) (hπ : v (π : K) = (q : WithTop ℚ)) (h : Bounded v A s) :
    let r := Module.finrank O (orbit v A s)
    ∃ (tags : Fin r → {jw : J × List α // jw.2.length < r})
      (b : Basis (Fin r) O (orbit v A s)),
      ∀ i, (b i).val = row A (s (tags i).val.1) (tags i).val.2 := by
  classical
  intro r
  obtain ⟨hfin,hfree,_⟩ := finite_free v A s π q hq hπ h
  letI := hfin
  letI := hfree
  let tag (jw : {jw : J × List α // jw.2.length < r}) : orbit v A s :=
    ⟨_, tag_mem v A s jw.val.1 jw.val.2⟩
  have values : Horizon.wordValues (action v A s) (Set.range (seed v A s))
      (fun w => w.length < r) = Set.range tag := by
    ext x
    constructor
    · rintro ⟨_,⟨j,rfl⟩,w,hw,rfl⟩
      exact ⟨⟨(j,w),hw⟩, Subtype.ext (coe_run v A s (seed v A s j) w).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨_,⟨t.val.1,rfl⟩,t.val.2,t.property,Subtype.ext (coe_run v A s _ _)⟩
  have spans : Submodule.span O (Set.range tag) = ⊤ := by
    rw [← values]
    exact Horizon.local_horizon (action v A s) _ (generated v A s)
  letI : Module.FinitePresentation O (orbit v A s) := Module.finitePresentation_of_finite O _
  obtain ⟨κ,pick,basis,htag⟩ := Module.exists_basis_of_span_of_flat tag spans
  letI : Finite κ := Module.Finite.finite_basis basis
  letI := Fintype.ofFinite κ
  let e : κ ≃ Fin r := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis basis).symm
  refine ⟨fun i => pick (e.symm i), basis.reindex e, fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact congrArg Subtype.val (htag (e.symm i))

private def pairing (b : d → K) : (d → K) →ₗ[O] K where
  toFun x := x ⬝ᵥ b
  map_add' x y := add_dotProduct x y b
  map_smul' z x := smul_dotProduct z x b

/-- Every scalar port valuation has a global minimizer among actual words shorter
than the ambient dimension. This includes the identically zero port (value infinity). -/
theorem short_pairing_minimum [IsPrincipalIdealRing O] [Nonempty d] (c b : d → K)
    (π : Kˣ) (q : ℚ) (hq : 0 < q) (hπ : v (π : K) = (q : WithTop ℚ))
    (h : ∃ B : ℚ, ∀ w : List α, ∀ i, (B : WithTop ℚ) ≤ v ((c ᵥ* (w.map A).prod) i)) :
    ∃ w : List α, w.length < Fintype.card d ∧ ∀ t : List α,
      v ((c ᵥ* (w.map A).prod) ⬝ᵥ b) ≤ v ((c ᵥ* (t.map A).prod) ⬝ᵥ b) := by
  classical
  let seeds : Unit → d → K := fun _ => c
  obtain ⟨B,hB⟩ := h
  have bounded : Bounded v A seeds := ⟨B,fun _ => hB⟩
  obtain ⟨tags,basis,htag⟩ := exists_short_basis v A seeds π q hq hπ bounded
  have hr := (finite_free v A seeds π q hq hπ bounded).2.2
  let words := insert ([] : List α) (Finset.univ.image (fun i => (tags i).val.2))
  let cost (w : List α) := v ((row A c w) ⬝ᵥ b)
  obtain ⟨w,hw,hwmin⟩ := Finset.exists_min_image words cost ⟨[],Finset.mem_insert_self ..⟩
  refine ⟨w, ?_, fun t => ?_⟩
  · rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Fintype.card_pos
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      exact (tags i).property.trans_le hr
  · let P := (ball v (cost w)).comap ((pairing v b).comp (orbit v A seeds).subtype)
    have hp : (⊤ : Submodule O (orbit v A seeds)) ≤ P := by
      rw [← basis.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change cost w ≤ v ((basis i).val ⬝ᵥ b)
      rw [htag]
      apply hwmin
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact hp (x := ⟨_,tag_mem v A seeds () t⟩) Submodule.mem_top

/-- For the entire word orbit a uniform lower bound is equivalent to finite generation
over the valuation ring. The reverse implication uses only integrality of coefficients. -/
theorem bounded_iff_finite [IsPrincipalIdealRing O]
    (π : Kˣ) (q : ℚ) (hq : 0 < q) (hπ : v (π : K) = (q : WithTop ℚ)) :
    Bounded v A s ↔ Module.Finite O (orbit v A s) := by
  classical
  refine ⟨fun h => (finite_free v A s π q hq hπ h).1, fun hfin => ?_⟩
  obtain ⟨g,hg⟩ := (Submodule.fg_top (orbit v A s)).mp hfin.1
  let sample (xi : (d → K) × d) := (v (xi.1 xi.2)).untopD 0
  let values := insert (0 : ℚ) ((g ×ˢ (Finset.univ : Finset d)).image sample)
  have nonempty : values.Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  let t := values.min' nonempty
  refine ⟨t, fun j w i => ?_⟩
  have hball : orbit v A s ≤ (ball v t).comap (LinearMap.proj i : (d → K) →ₗ[O] K) := by
    rw [← hg]
    apply Submodule.span_le.mpr
    intro x hx
    have ht : t ≤ sample (x,i) := Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hx,Finset.mem_univ i⟩)))
    exact (WithTop.coe_le_coe.mpr ht).trans (WithTop.coe_untopD_le _ _)
  exact hball (tag_mem v A s j w)

/-- Starting with the rows of the identity forces the full ambient rank, even when the
orbit strictly contains the standard integral lattice. -/
theorem identity_seed_rank [IsPrincipalIdealRing O]
    (π : Kˣ) (q : ℚ) (hq : 0 < q) (hπ : v (π : K) = (q : WithTop ℚ))
    (h : Bounded v A (1 : Matrix d d K)) :
    Module.finrank O (orbit v A (1 : Matrix d d K)) = Fintype.card d := by
  classical
  obtain ⟨hfin,_,hr⟩ := finite_free v A _ π q hq hπ h
  letI := hfin
  let L := orbit v A (1 : Matrix d d K)
  have mem (x : d → O) : (fun i => (x i : K)) ∈ L := by
    have each (j : d) : (1 : Matrix d d K) j ∈ L := (seed v A _ j).property
    have hs := L.sum_mem fun j (_ : j ∈ Finset.univ) => L.smul_mem (x j) (each j)
    convert hs using 1
    ext i
    simp [Finset.sum_apply, Matrix.one_apply, Pi.smul_apply, ite_smul, smul_ite]
    exact (mul_one (x i : K)).symm
  let f : (d → O) →ₗ[O] L := {
    toFun := fun x => ⟨_,mem x⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y eq
    funext i
    exact Subtype.ext (congrFun (congrArg Subtype.val eq) i)
  exact hr.antisymm (by simpa [L] using LinearMap.finrank_le_finrank_of_injective inj)

/-- Integral span of the actual seed rows reached in fewer than n source letters. -/
def shortSpan (n : ℕ) : Submodule O (d → K) :=
  Submodule.span O ((fun jw : J × List α => row A (s jw.1) jw.2) ''
    ((Set.univ : Set J) ×ˢ {w : List α | w.length < n}))

/-- For finite seeds and letters a finite closure test decides boundedness
mathematically: each seed is present and each one-letter extension of a short tag
belongs to the tested span. The explicit seed test also covers dimension zero. -/
theorem bounded_iff_short_closure [IsPrincipalIdealRing O] [Finite J] [Finite α]
    (π : Kˣ) (q : ℚ) (hq : 0 < q) (hπ : v (π : K) = (q : WithTop ℚ)) :
    let n := Fintype.card d
    let P := shortSpan v A s n
    Bounded v A s ↔ (∀ j, s j ∈ P) ∧
      ∀ a j (w : List α), w.length < n → row A (s j) (w ++ [a]) ∈ P := by
  classical
  intro n P
  have included : P ≤ orbit v A s := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,w⟩,_,rfl⟩
    exact tag_mem v A s j w
  constructor
  · intro h
    obtain ⟨tags,basis,htag⟩ := exists_short_basis v A s π q hq hπ h
    have hr := (finite_free v A s π q hq hπ h).2.2
    have hp : (⊤ : Submodule O (orbit v A s)) ≤ P.comap (orbit v A s).subtype := by
      rw [← basis.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change (basis i).val ∈ P
      rw [htag]
      exact Submodule.subset_span ⟨(tags i).val,⟨trivial,(tags i).property.trans_le hr⟩,rfl⟩
    exact ⟨fun j => hp (x := seed v A s j) Submodule.mem_top,
      fun a j w _ => hp (x := ⟨_,tag_mem v A s j (w ++ [a])⟩) Submodule.mem_top⟩
  · rintro ⟨hs,he⟩
    have stable (a : α) : P ≤ P.comap ((A a).vecMulLinear.restrictScalars O) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨j,w⟩,⟨_,hw⟩,rfl⟩
      simpa [row, Matrix.vecMul_vecMul] using he a j w hw
    have entire : orbit v A s ≤ P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨j,w⟩,rfl⟩
      induction w using List.reverseRecOn with
      | nil => simpa [row] using hs j
      | append_singleton w a ih =>
        simpa [row, Matrix.vecMul_vecMul] using stable a ih
    apply (bounded_iff_finite v A s π q hq hπ).mpr
    rw [entire.antisymm included]
    exact ⟨(Submodule.fg_top P).mpr (Submodule.fg_span
      (((Set.finite_univ : (Set.univ : Set J).Finite).prod (List.finite_length_lt α n)).image _))⟩

/-- For bounded matrix products in positive dimension, the least entry value of
every word and coordinate is attained at an actual word of length < dimension. -/
theorem short_entry_minimum [IsPrincipalIdealRing O] [Nonempty d]
    (π : Kˣ) (q : ℚ) (hq : 0 < q) (hπ : v (π : K) = (q : WithTop ℚ))
    (h : ∃ B : ℚ, ∀ (w : List α) i j, (B : WithTop ℚ) ≤ v ((w.map A).prod i j)) :
    ∃ (w : List α) (i j : d), w.length < Fintype.card d ∧
      ∀ (t : List α) k l, v ((w.map A).prod i j) ≤ v ((t.map A).prod k l) := by
  classical
  obtain ⟨B,hB⟩ := h
  have coord (p : d × d) : ∃ w : List α, w.length < Fintype.card d ∧ ∀ t : List α,
      v ((w.map A).prod p.1 p.2) ≤ v ((t.map A).prod p.1 p.2) := by
    simpa [dotProduct_single_one] using short_pairing_minimum v A
      (Pi.single p.1 1) (Pi.single p.2 1) π q hq hπ
      ⟨B, fun t j => by simpa using hB t p.1 j⟩
  choose word short least using coord
  let cost (p : d × d) := v (((word p).map A).prod p.1 p.2)
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image (Finset.univ : Finset (d × d)) cost Finset.univ_nonempty
  exact ⟨word p,p.1,p.2,short p,fun t k l => (hp (k,l) (Finset.mem_univ _)).trans (least _ t)⟩

section Normalization

variable {F : Type*} [Field F] (ι : F →+* K) (π : Kˣ) (n : α → ℤ) (T : α → Matrix d d F)

/-- Signed integer exponents in a chosen extension keep each letter's original tag. -/
def normalized (a : α) : Matrix d d K := (((π ^ (-n a) : Kˣ) : K)) • (T a).map ι

/-- Multiplying the actual normalized letters subtracts exactly the sum of their
original tags and preserves their order, including the empty product. -/
theorem normalized_product (w : List α) :
    (w.map (normalized ι π n T)).prod =
      ((π ^ (-(w.map n).sum) : Kˣ) : K) • ((w.map T).prod).map ι := by
  induction w with
  | nil => simp [Matrix.map_one]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, normalized, neg_add,
      _root_.zpow_add, Units.val_mul, Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm]

/-- With a valuation-preserving embedding and an actual unit of value 1/D, the
normalized word has exactly the original entry value minus its signed rational rate. -/
theorem normalized_entry_value (u : AddValuation F (WithTop ℚ))
    (hi : ∀ x, v (ι x) = u x) (D : ℕ) (hD : 0 < D)
    (hπ : v (π : K) = ((1 / (D : ℚ) : ℚ) : WithTop ℚ)) (w : List α) (i j : d) :
    v ((w.map (normalized ι π n T)).prod i j) =
      ((-((w.map n).sum : ℚ) / D : ℚ) : WithTop ℚ) + u ((w.map T).prod i j) := by
  rw [normalized_product]
  change v (((π ^ (-(w.map n).sum) : Kˣ) : K) * ι ((w.map T).prod i j)) = _
  rw [v.map_mul,hi,Switching.unit_power_value v π _ hπ]
  congr 2
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hD.ne']

/-- A finite accepted signed rational rate has a unique least intercept. A short
original word and an entry certify equality; arbitrary words characterize every
allowable intercept. The empty identity word forces the intercept to be nonnegative. -/
theorem sharp_tagged_intercept [IsPrincipalIdealRing O] [Nonempty d]
    (u : AddValuation F (WithTop ℚ)) (hi : ∀ x, v (ι x) = u x)
    (D : ℕ) (hD : 0 < D) (hπ : v (π : K) = ((1 / (D : ℚ) : ℚ) : WithTop ℚ)) :
    let value (w : List α) (i j : d) :=
      ((-((w.map n).sum : ℚ) / D : ℚ) : WithTop ℚ) + u ((w.map T).prod i j)
    (∃ B : ℚ, ∀ w i j, (B : WithTop ℚ) ≤ value w i j) →
    ∃ C : ℚ, 0 ≤ C ∧
      (∃ (w : List α) (i j : d), w.length < Fintype.card d ∧ value w i j = ((-C : ℚ) : WithTop ℚ)) ∧
      ∀ c : ℚ, (∀ w i j, ((-c : ℚ) : WithTop ℚ) ≤ value w i j) ↔ C ≤ c := by
  classical
  intro value h
  let Y := normalized ι π n T
  have val (w : List α) (i j : d) : v ((w.map Y).prod i j) = value w i j :=
    normalized_entry_value v ι π n T u hi D hD hπ w i j
  obtain ⟨B,hB⟩ := h
  have hY : ∃ B : ℚ, ∀ (w : List α) i j, (B : WithTop ℚ) ≤ v ((w.map Y).prod i j) :=
    ⟨B,fun w i j => (hB w i j).trans_eq (val w i j).symm⟩
  obtain ⟨w,i,j,hw,hm⟩ := short_entry_minimum v Y π (1 / (D : ℚ)) (by positivity) hπ hY
  have minval (t : List α) (k l : d) : value w i j ≤ value t k l := by
    simpa only [← val] using hm t k l
  have hz : value w i j ≤ (0 : WithTop ℚ) := by simpa [value] using minval [] i i
  have finite : value w i j ≠ ⊤ := ne_of_lt (hz.trans_lt (WithTop.coe_lt_top (0 : ℚ)))
  let m := (value w i j).untop finite
  have hm' : (m : WithTop ℚ) = value w i j := WithTop.coe_untop _ _
  have hm0 : m ≤ 0 := WithTop.coe_le_coe.mp (hm'.le.trans hz)
  refine ⟨-m,neg_nonneg.mpr hm0,⟨w,i,j,hw,by simpa using hm'.symm⟩,fun c => ?_⟩
  constructor
  · intro hc
    have le : -c ≤ m := WithTop.coe_le_coe.mp ((hc w i j).trans hm'.ge)
    linarith
  · intro hc t k l
    have le : -c ≤ m := by linarith
    exact (WithTop.coe_le_coe.mpr le).trans (hm'.le.trans (minval t k l))

end Normalization

end SpectralCertificates.BoundedOrbitLattice

