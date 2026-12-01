import SpectralCertificates.MatrixRankTests

/-! Intrinsic normalized directions and the minimum size of an inside
representative for OC.01. The rank-bounded field tests act on the entire
operator matrix. The residue space is taken in coordinates of the source. -/

namespace SpectralCertificates.NormalizedDirections

open Matrix
open scoped Pointwise

variable {K Γ a b m : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)
local notation "O" => v.valuationSubring
local notation "κ" => IsLocalRing.ResidueField O
local notation "ρ" => IsLocalRing.residue O
local notation "ι" => algebraMap O K

variable {M : Submodule v.valuationSubring (Matrix a b K)} [Fintype m]
variable (B : Basis m v.valuationSubring M)

local instance : RingHomSurjective (IsLocalRing.residue v.valuationSubring) :=
  ⟨IsLocalRing.residue_surjective⟩

/-- Reduce coefficients in the actual source basis, including for a source
contained entirely in the maximal ideal of the ambient matrix lattice. -/
noncomputable def reduceCoordinates : M →ₛₗ[ρ] (m → κ) where
  toFun x i := ρ (B.equivFun x i)
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp

noncomputable def intrinsicResidue (N : Submodule O M) : Submodule κ (m → κ) :=
  N.map (reduceCoordinates v B)

/-- Thus the full residue is M / mM and the image of N is (N+mM)/mM. -/
theorem coordinates_kernel :
    LinearMap.ker (reduceCoordinates v B) = IsLocalRing.maximalIdeal O • (⊤ : Submodule O M) := by
  apply le_antisymm
  · intro x hx
    rw [← B.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    exact (IsLocalRing.residue_eq_zero_iff _).1 (congrFun hx i)
  · apply Submodule.smul_le.mpr
    intro r hr x _
    change reduceCoordinates v B (r • x) = 0
    rw [map_smulₛₗ, (IsLocalRing.residue_eq_zero_iff _).2 hr, zero_smul]

theorem coordinates_surjective : Function.Surjective (reduceCoordinates v B) := by
  intro z
  choose c hc using fun i => IsLocalRing.residue_surjective (z i)
  refine ⟨B.equivFun.symm c, ?_⟩
  funext i
  change ρ (B.equivFun (B.equivFun.symm c) i) = z i
  rw [B.equivFun.apply_symm_apply, hc]

/-- The linear functional pairing coefficient vectors with the supplied row. -/
def dualRow {A : Type*} [CommRing A] (d : m → A) : Module.Dual A (m → A) where
  toFun z := z ⬝ᵥ d
  map_add' x y := add_dotProduct x y d
  map_smul' r x := smul_dotProduct r x d

variable [Fintype a] [Fintype b]

/-- Values of one actual shared trace test on the chosen source basis. -/
noncomputable def coefficients (Z : Matrix b a K) (i : m) : K := (Z * (B i : Matrix a b K)).trace

/-- Dividing the field coefficient row by c gives integral d with a unit
entry. Such c has maximal multiplicative valuation among the coefficients. -/
def Normalizes (p : m → K) (c : K) (d : m → O) : Prop :=
  c ≠ 0 ∧ (∀ i, p i = c * ι (d i)) ∧ ∃ i, IsUnit (d i)

theorem exists_normalization (p : m → K) (hp : ∃ j, p j ≠ 0) :
    ∃ (c : K) (d : m → O), Normalizes v p c d ∧ ∃ j, c = p j ∧ ∀ i, v (p i) ≤ v c := by
  classical
  obtain ⟨j, hj⟩ := hp
  obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => v (p i))
    ⟨j, Finset.mem_univ _⟩
  let c := p j₀
  have hbound (i : m) : v (p i) ≤ v c := hmax i (Finset.mem_univ _)
  have hpos := (v.pos_iff.mpr hj).trans_le (hbound j)
  have hc : c ≠ 0 := v.pos_iff.mp hpos
  let d (i : m) : O := ⟨p i / c, by
    rw [Valuation.mem_valuationSubring_iff, v.map_div]
    exact (div_le_one₀ hpos).mpr (hbound i)⟩
  have hunit : d j₀ = 1 := Subtype.ext (div_self hc)
  refine ⟨c, d, ⟨hc, ?_, j₀, hunit ▸ isUnit_one⟩, j₀, rfl, hbound⟩
  intro i
  change p i = c * (p i / c)
  field_simp

private theorem normalization_line_le (p : m → K) {c c' : K} {d d' : m → O}
    (hn : Normalizes v p c d) (hn' : Normalizes v p c' d') :
    (κ ∙ dualRow (ρ ∘ d')) ≤ κ ∙ dualRow (ρ ∘ d) := by
  obtain ⟨i, ui⟩ := hn.2.2
  obtain ⟨u, hu⟩ := ui
  let t := d' i * (↑u⁻¹ : O)
  have ht : c' * ι t = c := by
    change c' * ι (d' i * (↑u⁻¹ : O)) = c
    rw [map_mul, ← mul_assoc, ← hn'.2.1 i, hn.2.1 i, ← hu, mul_assoc, ← map_mul]
    simp
  have coeff (j : m) : t * d j = d' j := by
    apply IsFractionRing.injective O K
    apply mul_left_cancel₀ hn'.1
    rw [map_mul, ← mul_assoc, ht, ← hn.2.1 j, hn'.2.1 j]
  have hRow : ρ ∘ d' = ρ t • (ρ ∘ d) := by
    funext j
    change ρ (d' j) = ρ t * ρ (d j)
    rw [← map_mul, coeff]
  apply (Submodule.span_singleton_le_iff_mem _ _).2
  apply Submodule.mem_span_singleton.mpr
  refine ⟨ρ t, ?_⟩
  apply LinearMap.ext
  intro x
  change ρ t • (x ⬝ᵥ (ρ ∘ d)) = x ⬝ᵥ (ρ ∘ d')
  rw [hRow, dotProduct_smul]

/-- All primitive normalizations of the same nonzero coefficient row define
one projective residue line. Unit rescalings therefore cannot change avoidance. -/
theorem normalization_line_unique (p : m → K) {c c' : K} {d d' : m → O}
    (hn : Normalizes v p c d) (hn' : Normalizes v p c' d') :
    (κ ∙ dualRow (ρ ∘ d)) = κ ∙ dualRow (ρ ∘ d') :=
  le_antisymm (normalization_line_le v p hn' hn) (normalization_line_le v p hn hn')


variable (k : Type*) [Fintype k]

/-- Projective directions are represented by the lines spanned by the
nonzero reduced functionals. Different choices of a primitive representative
of a fixed line have identical annihilator tests. -/
def directions : Set (Submodule κ (Module.Dual κ (m → κ))) :=
  {L | ∃ (Z : Matrix b a K), Z.rank ≤ Fintype.card k ∧ ∃ (c : K) (d : m → O),
    Normalizes v (coefficients v B Z) c d ∧ L = κ ∙ dualRow (ρ ∘ d)}

/-- Over a finite residue field the projective direction set is finite.
This assertion counts neither search cost nor the precision needed to acquire
the directions from their field tests. -/
theorem directions_finite [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    (directions v B k).Finite := by
  classical
  letI : Finite (Module.Dual κ (m → κ)) :=
    Finite.of_injective (fun f : Module.Dual κ (m → κ) => (f : (m → κ) → κ)) DFunLike.coe_injective
  letI : Finite (Submodule κ (Module.Dual κ (m → κ))) :=
    Finite.of_injective (fun U : Submodule κ (Module.Dual κ (m → κ)) =>
      (U : Set (Module.Dual κ (m → κ))))
      SetLike.coe_injective
  exact Set.toFinite _


def Avoids (U : Submodule κ (m → κ)) : Prop :=
  ∀ L ∈ directions v B k, ¬ L ≤ U.dualAnnihilator

private theorem pairing_in_coordinates (Z : Matrix b a K) (x : M) :
    (Z * (x : Matrix a b K)).trace =
      ∑ i, ι (B.equivFun x i) * coefficients v B Z i := by
  let f := ((Separation.traceFunctional Z).restrictScalars O).comp M.subtype
  have h := congrArg f (B.sum_repr x)
  change f x = _
  rw [← h, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [f.map_smul]
  rfl

private theorem pairing_normalized (Z : Matrix b a K) {c : K} {d : m → O}
    (hn : Normalizes v (coefficients v B Z) c d) (x : M) :
    (Z * (x : Matrix a b K)).trace = c * ι (dualRow d (B.equivFun x)) := by
  rw [pairing_in_coordinates v B]
  change _ = c * ι (∑ i, B.equivFun x i * d i)
  simp only [hn.2.1, map_sum, map_mul, Finset.mul_sum, mul_left_comm]

omit [Fintype a] [Fintype b] in
private theorem residue_eval (d : m → O) (x : M) :
    dualRow (ρ ∘ d) (reduceCoordinates v B x) = ρ (dualRow d (B.equivFun x)) :=
  (RingHom.map_dotProduct ρ _ _).symm

variable [IsPrincipalIdealRing v.valuationSubring]

/-- An inside operator module is equivalent to its source at the requested
probe rank exactly when its intrinsic coefficient residue meets every projective
direction nontrivially. Sources of rank zero and tests annihilating all of M
are included. -/
theorem probeEquiv_iff_avoids (N : Submodule O M) :
    Compression.ModuleProbeEquiv k (N.map M.subtype) M ↔ Avoids v B k (intrinsicResidue v B N) := by
  classical
  letI : Module.Finite O M := Module.Finite.of_basis B
  letI : IsNoetherian O M := isNoetherian_of_linearEquiv B.equivFun.symm
  have hImages := RankTests.probeEquiv_iff_rank_trace_images k (N.map M.subtype) M
    ((IsNoetherian.noetherian N).map _) (Module.Finite.iff_fg.mp inferInstance)
  constructor
  · intro h L hL hbad
    obtain ⟨Z, hRank, c, d, hn, rfl⟩ := hL
    obtain ⟨i, hi⟩ := hn.2.2
    obtain ⟨_, ⟨x, hx, rfl⟩, hEq⟩ := ((hImages.1 h) Z hRank _).2 ⟨B i, (B i).property, rfl⟩
    change (Z * (x : Matrix a b K)).trace = coefficients v B Z i at hEq
    rw [pairing_normalized v B Z hn x, hn.2.1 i] at hEq
    have hv : dualRow d (B.equivFun x) = d i :=
      IsFractionRing.injective O K (mul_left_cancel₀ hn.1 hEq)
    have hVan := (Submodule.mem_dualAnnihilator _).1
      ((Submodule.span_singleton_le_iff_mem _ _).1 hbad)
    have hx' := hVan (reduceCoordinates v B x) (Submodule.mem_map_of_mem hx)
    rw [residue_eval, hv] at hx'
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hi hx'
  · intro hAvoid
    apply hImages.2
    intro Z hRank z
    constructor
    · rintro ⟨_, ⟨x, _, rfl⟩, hz⟩
      exact ⟨x, x.property, hz⟩
    · rintro ⟨A, hA, hAz⟩
      let x : M := ⟨A, hA⟩
      by_cases hp : ∃ i, coefficients v B Z i ≠ 0
      · obtain ⟨c, d, hn, _⟩ := exists_normalization v _ hp
        let ℓ := dualRow (ρ ∘ d)
        have hBad : ¬ ℓ ∈ (intrinsicResidue v B N).dualAnnihilator := by
          intro hℓ
          exact hAvoid (κ ∙ ℓ) ⟨Z, hRank, c, d, hn, rfl⟩
            ((Submodule.span_singleton_le_iff_mem _ _).2 hℓ)
        rw [Submodule.mem_dualAnnihilator] at hBad
        push_neg at hBad
        obtain ⟨_, ⟨y, hy, rfl⟩, hunit⟩ := hBad
        change dualRow (ρ ∘ d) (reduceCoordinates v B y) ≠ 0 at hunit
        rw [residue_eval] at hunit
        obtain ⟨u, hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hunit
        let t := dualRow d (B.equivFun x) * (↑u⁻¹ : O)
        have hValue : dualRow d (B.equivFun (t • y)) = dualRow d (B.equivFun x) := by
          rw [map_smul, map_smul, smul_eq_mul, ← hu]
          simp [t, mul_assoc]
        refine ⟨(t • y : M), ⟨t • y, N.smul_mem t hy, rfl⟩, ?_⟩
        calc
          _ = c * ι (dualRow d (B.equivFun (t • y))) := pairing_normalized v B Z hn _
          _ = c * ι (dualRow d (B.equivFun x)) := by rw [hValue]
          _ = (Z * A).trace := (pairing_normalized v B Z hn x).symm
          _ = z := hAz
      · push_neg at hp
        have hZero := pairing_in_coordinates v B Z x
        simp only [hp, mul_zero, Finset.sum_const_zero] at hZero
        have hz : z = 0 := hAz.symm.trans hZero
        exact ⟨0, (N.map M.subtype).zero_mem, by simp [hz]⟩

omit [Fintype a] [Fintype b] [IsPrincipalIdealRing v.valuationSubring] in
/-- The coefficient residue of a generated inside module is generated by the
reductions of the same tagged family. -/
private theorem residue_span {n : ℕ} (g : Fin n → M) :
    intrinsicResidue v B (Submodule.span O (Set.range g)) =
      Submodule.span κ (Set.range (reduceCoordinates v B ∘ g)) := by
  rw [intrinsicResidue, Submodule.map_span, ← Set.range_comp]

omit [Fintype a] [Fintype b] [IsPrincipalIdealRing v.valuationSubring] in
/-- Every intrinsic residue subspace has an inside lift given by exactly
its dimension many actual source vectors. This requires no residue-field
cardinality assumption. -/
theorem lift_subspace (U : Submodule κ (m → κ)) :
    ∃ g : Fin (Module.finrank κ U) → M,
      intrinsicResidue v B (Submodule.span O (Set.range g)) = U := by
  classical
  let E := Module.finBasis κ U
  choose g hg using fun i => coordinates_surjective v B (E i : m → κ)
  refine ⟨g, ?_⟩
  rw [residue_span]
  have hMap : reduceCoordinates v B ∘ g = U.subtype ∘ E := funext hg
  rw [hMap]
  have hBasis := congrArg (Submodule.map U.subtype) E.span_eq
  simpa only [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] using hBasis

/-- Feasibility up to a generator budget is equivalent to feasibility of an
intrinsic residue subspace of that dimension or smaller. -/
theorem generator_budget_iff (t : ℕ) :
    (∃ n ≤ t, ∃ g : Fin n → M,
      Compression.ModuleProbeEquiv k ((Submodule.span O (Set.range g)).map M.subtype) M) ↔
      ∃ U : Submodule κ (m → κ), Module.finrank κ U ≤ t ∧ Avoids v B k U := by
  constructor
  · rintro ⟨n, hn, g, hg⟩
    let N := Submodule.span O (Set.range g)
    refine ⟨intrinsicResidue v B N, ?_, (probeEquiv_iff_avoids v B k N).1 hg⟩
    apply le_trans _ hn
    change Module.finrank κ (intrinsicResidue v B (Submodule.span O (Set.range g))) ≤ n
    rw [residue_span]
    simpa only [Fintype.card_fin, Set.finrank] using
      (finrank_range_le_card (R := κ) (reduceCoordinates v B ∘ g))
  · rintro ⟨U, hu, hAvoid⟩
    obtain ⟨g, hg⟩ := lift_subspace v B U
    refine ⟨_, hu, g, (probeEquiv_iff_avoids v B k _).2 ?_⟩
    rwa [hg]

omit [IsPrincipalIdealRing v.valuationSubring] in
private theorem directions_ne_bot {L} (hL : L ∈ directions v B k) : L ≠ ⊥ := by
  classical
  obtain ⟨_, _, _, d, hn, rfl⟩ := hL
  obtain ⟨i, hi⟩ := hn.2.2
  intro heq
  have h := LinearMap.congr_fun (Submodule.span_singleton_eq_bot.mp heq) (Pi.single i 1)
  change Pi.single i (1 : κ) ⬝ᵥ (ρ ∘ d) = 0 at h
  rw [single_dotProduct, one_mul] at h
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hi h

/-- Dimensions of dual subspaces containing none of the projective directions. -/
def FreeDimension (n : ℕ) : Prop :=
  ∃ W : Submodule κ (Module.Dual κ (m → κ)), Module.finrank κ W = n ∧
    ∀ L ∈ directions v B k, ¬ L ≤ W

/-- A maximum of the attainable dimensions. This is a mathematical definition
using classical existence of subspaces and supplies no enumeration algorithm. -/
noncomputable def maxFreeDimension : ℕ := by
  classical
  exact Nat.findGreatest (FreeDimension v B k) (Fintype.card m)

/-- The least generator budget for an equivalent representative *inside M*
is the source rank minus the largest dimension of an avoiding dual subspace.
The equivalence for every budget simultaneously proves attainment and optimality. -/
theorem inside_optimum (t : ℕ) :
    (∃ n ≤ t, ∃ g : Fin n → M,
      Compression.ModuleProbeEquiv k ((Submodule.span O (Set.range g)).map M.subtype) M) ↔
      Fintype.card m - maxFreeDimension v B k ≤ t := by
  classical
  rw [generator_budget_iff v B k t]
  have dim (U : Submodule κ (m → κ)) :
      Module.finrank κ U + Module.finrank κ U.dualAnnihilator = Fintype.card m := by
    simpa only [Module.finrank_fintype_fun_eq_card] using
      Subspace.finrank_add_finrank_dualAnnihilator_eq U
  constructor
  · rintro ⟨U, ht, hU⟩
    have hSum := dim U
    have hFree : FreeDimension v B k (Module.finrank κ U.dualAnnihilator) :=
      ⟨U.dualAnnihilator, rfl, hU⟩
    have hMax : Module.finrank κ U.dualAnnihilator ≤ maxFreeDimension v B k :=
      Nat.le_findGreatest (by omega : Module.finrank κ U.dualAnnihilator ≤ Fintype.card m) hFree
    omega
  · intro ht
    have zeroFree : FreeDimension v B k 0 := by
      refine ⟨⊥, finrank_bot κ _, ?_⟩
      intro L hL hBottom
      exact directions_ne_bot v B k hL (le_bot_iff.mp hBottom)
    have hMaximum : FreeDimension v B k (maxFreeDimension v B k) :=
      Nat.findGreatest_spec (Nat.zero_le _) zeroFree
    obtain ⟨W, hW, avoids⟩ := hMaximum
    have hDual : W.dualCoannihilator.dualAnnihilator = W :=
      Subspace.dualCoannihilator_dualAnnihilator_eq
    refine ⟨W.dualCoannihilator, ?_, ?_⟩
    · have hSum := dim W.dualCoannihilator
      rw [hDual, hW] at hSum
      omega
    · intro L hL
      rw [hDual]
      exact avoids L hL

omit [IsPrincipalIdealRing v.valuationSubring] in
/-- Ambient reduction loses even a one-coordinate distinction. For every
nonzero element of the maximal ideal, the two scalar lattices it and its
square generate both reduce to zero entrywise. A single identity probe still
distinguishes their exact field-valued actions. -/
theorem ambient_residue_counterexample (π : O) (hπ : π ≠ 0) (hResidue : ρ π = 0) :
    (∀ r : O, ρ (r * π) = 0 ∧ ρ (r * π^2) = 0) ∧
    let A (r : O) : Matrix (Fin 1) (Fin 1) K := fun _ _ => ι r
    ¬ Compression.ModuleProbeEquiv (Fin 1) (O ∙ A (π^2)) (O ∙ A π) := by
  let A (r : O) : Matrix (Fin 1) (Fin 1) K := fun _ _ => ι r
  refine ⟨fun r => by simp [hResidue], ?_⟩
  change ¬ Compression.ModuleProbeEquiv (Fin 1) (O ∙ A (π^2)) (O ∙ A π)
  intro he
  have hA : A π ∈ O ∙ A π := Submodule.mem_span_singleton_self _
  obtain ⟨C, hC, hEq⟩ := (he (1 : Matrix (Fin 1) (Fin 1) K) _).2 ⟨A π, hA, rfl⟩
  rw [Matrix.one_mul, Matrix.one_mul] at hEq
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hC
  have hProd : r * π^2 = π := by
    apply IsFractionRing.injective O K
    rw [map_mul]
    exact congrFun (congrFun (hr.trans hEq) (0 : Fin 1)) 0
  have hCancel : π * (r * π) = π * 1 := by
    calc
      π * (r * π) = r * π^2 := by ring
      _ = π * 1 := by rwa [mul_one]
  have hInv := congrArg ρ (mul_left_cancel₀ hπ hCancel)
  simp [hResidue] at hInv

-- The translated criterion is independent of the index set and basis chosen
-- to express the intrinsic residue of a fixed submodule.
example {m' : Type*} [Fintype m'] (B' : Basis m' O M) (N : Submodule O M) :
    Avoids v B k (intrinsicResidue v B N) ↔ Avoids v B' k (intrinsicResidue v B' N) :=
  (probeEquiv_iff_avoids v B k N).symm.trans (probeEquiv_iff_avoids v B' k N)

-- A rank-zero source has an equivalent inside family with zero generators.
example [IsEmpty m] : ∃ n ≤ 0, ∃ g : Fin n → M,
    Compression.ModuleProbeEquiv k ((Submodule.span O (Set.range g)).map M.subtype) M := by
  apply (inside_optimum v B k 0).2
  simp

end SpectralCertificates.NormalizedDirections

