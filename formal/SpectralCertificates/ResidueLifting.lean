import SpectralCertificates.MatrixRankTests

/-! Integral lifting of the rank-bounded residue annihilator criterion in OC.02. -/

namespace SpectralCertificates.ResidueLifting

open Matrix

section ChangeOfRing

variable {R K F a b : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K] [Field F] [Fintype a] [Fintype b]

omit [Fintype b] in
/-- Rank of an integral matrix after any specialization to a field is bounded
by its rank over the fraction field of the PID. -/
theorem rank_specialization_le_fraction (ρ : R →+* F) (H : Matrix b a R) :
    (H.map ρ).rank ≤ (H.map (algebraMap R K)).rank := by
  classical
  let f := H.mulVecLin
  let image := LinearMap.range f
  let B := Module.finBasis R image
  let coords := B.equivFun
  let left := LinearMap.toMatrix' (image.subtype.comp coords.symm.toLinearMap)
  let right := LinearMap.toMatrix' (coords.toLinearMap.comp f.rangeRestrict)
  have hFactor : left * right = H := by
    have hComp : (image.subtype.comp coords.symm.toLinearMap).comp
        (coords.toLinearMap.comp f.rangeRestrict) = f := by
      apply LinearMap.ext
      intro x
      change ((coords.symm (coords (f.rangeRestrict x))) : b → R) = f x
      rw [LinearEquiv.symm_apply_apply]
      rfl
    calc
      left * right = LinearMap.toMatrix' _ := (LinearMap.toMatrix'_comp _ _).symm
      _ = LinearMap.toMatrix' f := congrArg LinearMap.toMatrix' hComp
      _ = H := LinearMap.toMatrix'_toLin' H
  have hReduction : (H.map ρ).rank ≤ Module.finrank R image := by
    have h := (RankTests.rank_le_iff_factor (Fin (Module.finrank R image)) (H.map ρ)).2
      ⟨left.map ρ, right.map ρ, by rw [← Matrix.map_mul, hFactor]⟩
    simpa only [Fintype.card_fin] using h
  let change : (b → R) →ₗ[R] (b → K) :=
    LinearMap.pi fun j => (Algebra.linearMap R K).comp (LinearMap.proj j)
  let embed := change.comp image.subtype
  have hInj : Function.Injective embed := by
    intro u v huv
    apply Subtype.ext
    funext j
    exact IsFractionRing.injective R K (congrFun huv j)
  have hLI : LinearIndependent K (embed ∘ B) :=
    (LinearIndependent.iff_fractionRing R K).mp
      (B.linearIndependent.map' embed (LinearMap.ker_eq_bot.mpr hInj))
  let fieldImage := LinearMap.range (H.map (algebraMap R K)).mulVecLin
  have hMem (i : Fin (Module.finrank R image)) : embed (B i) ∈ fieldImage := by
    obtain ⟨x, hx⟩ := (B i).property
    refine ⟨(algebraMap R K) ∘ x, ?_⟩
    funext j
    change ((H.map (algebraMap R K)) *ᵥ ((algebraMap R K) ∘ x)) j =
      algebraMap R K ((B i).val j)
    rw [← RingHom.map_mulVec]
    exact congrArg (algebraMap R K) (congrFun hx j)
  let family (i : Fin (Module.finrank R image)) : fieldImage := ⟨embed (B i), hMem i⟩
  have hIndependent : LinearIndependent K family := LinearIndependent.of_comp fieldImage.subtype hLI
  exact hReduction.trans (by simpa only [Fintype.card_fin] using hIndependent.fintype_card_le_finrank)

end ChangeOfRing

section Lift

variable {R F K a b : Type*} [CommRing R] [Field F] [Field K] [Fintype a] [Fintype b]
variable (k : Type*) [Fintype k]

omit [Fintype b] in
/-- Lift both rectangular factors of a residue test. Their product has that
exact residue and its rank over the target field still fits the shared probe. -/
theorem lift_rank_test (ρ : R →+* F) (hρ : Function.Surjective ρ) (ι : R →+* K)
    (Z : Matrix b a F) (hRank : Z.rank ≤ Fintype.card k) :
    ∃ H : Matrix b a R, H.map ρ = Z ∧ (H.map ι).rank ≤ Fintype.card k := by
  classical
  obtain ⟨Y, X, rfl⟩ := (RankTests.rank_le_iff_factor k Z).1 hRank
  let lift : F → R := fun t => (hρ t).choose
  have hY : (Y.map lift).map ρ = Y := by
    ext i j
    exact (hρ _).choose_spec
  have hX : (X.map lift).map ρ = X := by
    ext i j
    exact (hρ _).choose_spec
  refine ⟨Y.map lift * X.map lift, ?_, ?_⟩
  · rw [Matrix.map_mul, hY, hX]
  · apply (RankTests.rank_le_iff_factor k _).2
    exact ⟨(Y.map lift).map ι, (X.map lift).map ι, Matrix.map_mul.symm⟩

end Lift

section Normalization

variable {K Γ a b : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) (k : Type*) [Fintype k] [Fintype a] [Fintype b]
variable [IsPrincipalIdealRing v.valuationSubring]

local notation "O" => v.valuationSubring
local notation "κ" => IsLocalRing.ResidueField O
local notation "ρ" => IsLocalRing.residue O
local notation "ι" => algebraMap O K

/-- A nonzero field test can be divided by an actual entry of maximal
multiplicative valuation. The resulting integral primitive test has nonzero
residue and retains the rank bound after reduction. -/
theorem normalize_rank_test (Z : Matrix b a K) (hNon : Z ≠ 0)
    (hRank : Z.rank ≤ Fintype.card k) :
    ∃ c : K, c ≠ 0 ∧ ∃ H : Matrix b a O, Z = c • H.map ι ∧ H.map ρ ≠ 0 ∧
      (H.map ρ).rank ≤ Fintype.card k := by
  classical
  have someEntry : ∃ i j, Z i j ≠ 0 := by
    by_contra! h
    exact hNon (Matrix.ext h)
  obtain ⟨i, j, hn⟩ := someEntry
  let ev (q : b × a) := v (Z q.1 q.2)
  obtain ⟨q, _, hmax⟩ := Finset.exists_max_image Finset.univ ev
    ⟨(i, j), Finset.mem_univ _⟩
  let c := Z q.1 q.2
  have hval (i' : b) (j' : a) : v (Z i' j') ≤ v c := hmax (i',j') (Finset.mem_univ _)
  have hpos : 0 < v c := (v.pos_iff.mpr hn).trans_le (hval i j)
  have hC : c ≠ 0 := v.pos_iff.mp hpos
  let H : Matrix b a O := fun i' j' => ⟨Z i' j' / c, by
    rw [Valuation.mem_valuationSubring_iff, v.map_div]
    exact (div_le_one₀ hpos).mpr (hval i' j')⟩
  have hScale : Z = c • H.map ι := by
    ext i' j'
    change Z i' j' = c * (Z i' j' / c)
    field_simp
  have hOne : H q.1 q.2 = 1 := Subtype.ext (div_self hC)
  have hPrim : H.map ρ ≠ 0 := by
    intro hz
    have hz' := congrFun (congrFun hz q.1) q.2
    change ρ (H q.1 q.2) = 0 at hz'
    rw [hOne, map_one] at hz'
    exact one_ne_zero hz'
  obtain ⟨Y, X, hYX⟩ := (RankTests.rank_le_iff_factor k Z).1 hRank
  have hIntegral : (H.map ι).rank ≤ Fintype.card k := by
    apply (RankTests.rank_le_iff_factor k _).2
    refine ⟨c⁻¹ • Y, X, ?_⟩
    rw [Matrix.smul_mul, hYX, hScale, smul_smul, inv_mul_cancel₀ hC, one_smul]
  exact ⟨c, hC, H, hScale, hPrim, (rank_specialization_le_fraction ρ H).trans hIntegral⟩

end Normalization

section Criterion

variable {K Γ a b : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)
local notation "O" => v.valuationSubring
local notation "κ" => IsLocalRing.ResidueField O
local notation "ρ" => IsLocalRing.residue O
local notation "ι" => algebraMap O K

/-- Regard the given integral operator module as an actual submodule of the
matrix space over the fraction field. -/
def fieldModule (N : Submodule O (Matrix a b O)) : Submodule O (Matrix a b K) :=
  N.map (Algebra.linearMap O K).mapMatrix

variable (k : Type*) [Fintype k] [Fintype a] [Fintype b]

/-- Every nonzero residue test of the allowed rank detects an actual member
of the integral source after reducing its entries. -/
def ResidueSeparates (N : Submodule O (Matrix a b O)) : Prop :=
  ∀ Z : Matrix b a κ, Z.rank ≤ Fintype.card k → Z ≠ 0 →
    ∃ B ∈ N, Matrix.trace (Z * B.map ρ) ≠ 0

private theorem trace_map_pair {D E : Type*} [CommRing D] [CommRing E] (σ : D →+* E)
    (H : Matrix b a D) (B : Matrix a b D) :
    (H.map σ * B.map σ).trace = σ ((H * B).trace) := by
  rw [← Matrix.map_mul]
  exact (AddMonoidHom.map_trace σ (H * B)).symm

variable [IsPrincipalIdealRing v.valuationSubring]

private theorem fieldModule_fg (N : Submodule O (Matrix a b O)) : (fieldModule v N).FG :=
  (IsNoetherian.noetherian N).map _

/-- The OC.02 residue criterion characterizes exact field-probe equivalence
with the full integral lattice. The valuation ring must be a PID, which
includes discrete valuation rings. Its residue field may be infinite.
The equivalence also holds when the probe index is empty. -/
theorem probeEquiv_full_iff_residue (N : Submodule O (Matrix a b O)) :
    Compression.ModuleProbeEquiv k (fieldModule v N) (fieldModule v ⊤) ↔ ResidueSeparates v k N := by
  classical
  let full : Submodule O (Matrix a b O) := ⊤
  have hImages := RankTests.probeEquiv_iff_rank_trace_images k (fieldModule v N)
    (fieldModule v full) (fieldModule_fg v N) (fieldModule_fg v full)
  constructor
  · intro he Z hRank hNon
    obtain ⟨H, hRes, hField⟩ := lift_rank_test k ρ IsLocalRing.residue_surjective ι Z hRank
    have hEntry : ∃ i j, Z i j ≠ 0 := by
      by_contra! h
      exact hNon (Matrix.ext h)
    obtain ⟨i, j, hij⟩ := hEntry
    let E : Matrix a b O := fun s t => if t = i then (if s = j then 1 else 0) else 0
    have hE : (H * E).trace = H i j := by
      simp [E, Matrix.trace, Matrix.diag, Matrix.mul_apply, mul_ite, Finset.sum_ite_irrel]
    have memE : E.map ι ∈ fieldModule v full := ⟨E, Submodule.mem_top, rfl⟩
    obtain ⟨_, ⟨B, hB, rfl⟩, hEq⟩ :=
      ((hImages.1 he) (H.map ι) hField _).2 ⟨_, memE, rfl⟩
    change (H.map ι * B.map ι).trace = (H.map ι * E.map ι).trace at hEq
    have hO : (H * B).trace = (H * E).trace :=
      IsFractionRing.injective O K (by simpa only [trace_map_pair] using hEq)
    refine ⟨B, hB, ?_⟩
    rw [← hRes, trace_map_pair, hO, hE]
    change (H.map ρ) i j ≠ 0
    simpa only [hRes] using hij
  · intro hr
    apply hImages.2
    intro Z hRank z
    constructor
    · rintro ⟨V, hV, hVz⟩
      exact ⟨V, Submodule.map_mono (le_top : N ≤ full) hV, hVz⟩
    · rintro ⟨_, ⟨A, _, rfl⟩, hAz⟩
      change Matrix.trace (Z * A.map ι) = z at hAz
      by_cases hZero : Z = 0
      · subst Z
        have hz : (0 : K) = z := by simpa using hAz
        exact ⟨0, Submodule.zero_mem _, by simpa using hz⟩
      obtain ⟨c, _, H, hScale, hNon, hRed⟩ := normalize_rank_test v k Z hZero hRank
      obtain ⟨B, hB, hPass⟩ := hr (H.map ρ) hRed hNon
      rw [trace_map_pair] at hPass
      obtain ⟨u, hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hPass
      let t := (H * A).trace * (↑u⁻¹ : O)
      have hPair : (H * (t • B)).trace = (H * A).trace := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← hu]
        simp [t, mul_assoc]
      refine ⟨(t • B).map ι, ⟨t • B, N.smul_mem t hB, rfl⟩, ?_⟩
      rw [hScale, Matrix.smul_mul, Matrix.trace_smul, trace_map_pair, hPair]
      simpa only [hScale, Matrix.smul_mul, Matrix.trace_smul, trace_map_pair] using hAz

/-- One integral source witness realizes the requested probe at every positive
power of the maximal ideal simultaneously. The proof first obtains exact
equality of the entire shared probe over the fraction field. -/
theorem one_witness_all_precisions (N : Submodule O (Matrix a b O)) (hr : ResidueSeparates v k N)
    (X : Matrix k a O) (A : Matrix a b O) :
    ∃ B ∈ N, ∀ n : ℕ,
      (X * B).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ (n+1))) =
        (X * A).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ (n+1))) := by
  have he := (probeEquiv_full_iff_residue v k N).2 hr
  have hA : A.map ι ∈ fieldModule v (⊤ : Submodule O (Matrix a b O)) :=
    ⟨A, Submodule.mem_top, rfl⟩
  obtain ⟨_, ⟨B, hB, rfl⟩, hEq⟩ := (he (X.map ι) _).2 ⟨_, hA, rfl⟩
  change X.map ι * B.map ι = X.map ι * A.map ι at hEq
  rw [← Matrix.map_mul, ← Matrix.map_mul] at hEq
  have hExact : X * B = X * A := by
    apply Matrix.ext
    intro i j
    exact IsFractionRing.injective O K (congrFun (congrFun hEq i) j)
  exact ⟨B, hB, fun _ => by rw [hExact]⟩


end Criterion

/-- The diagonal matrix 2I₂ has determinant zero modulo four. Every integral
lift has determinant four modulo eight, so none is a rank-one rational test. -/
theorem mod_four_determinant_counterexample :
    (2 : ZMod 4) * 2 = 0 ∧ ∀ a b c d : ℤ,
      (2 + 4*a) * (2 + 4*d) - (4*b) * (4*c) ≠ 0 := by
  refine ⟨by decide, ?_⟩
  intro a b c d
  have factor : (2 + 4*a) * (2 + 4*d) - (4*b) * (4*c) =
      4 + 8 * (a + d + 2 * (a*d - b*c)) := by ring
  omega

end SpectralCertificates.ResidueLifting

