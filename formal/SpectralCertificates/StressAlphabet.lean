import SpectralCertificates.FiniteFieldProbes
import SpectralCertificates.ResidueLifting
import SpectralCertificates.TaggedSwitching

/-! Optimal integral alphabets in independent contexts and normalized affine
uncertainty. Each occurrence of an operator has a single matrix witness. -/

namespace SpectralCertificates.StressAlphabet

open Matrix
open scoped Pointwise

section Lift

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)
local notation "O" => v.valuationSubring
local notation "κ" => IsLocalRing.ResidueField O
local notation "ρ" => IsLocalRing.residue O
local notation "ι" => algebraMap O K
variable {a b k : ℕ}

local instance : RingHomSurjective (IsLocalRing.residue v.valuationSubring) :=
  ⟨IsLocalRing.residue_surjective⟩

/-- Entrywise residue reduction of an integral operator. -/
def reduceMatrix {n m : Type*} : Matrix n m O →ₛₗ[ρ] Matrix n m κ where
  toFun A := A.map ρ
  map_add' A B := by ext; simp
  map_smul' r A := by ext; simp [smul_eq_mul]

private theorem lift_entries {n m : Type*} (A : Matrix n m κ) :
    ∃ B : Matrix n m O, B.map ρ = A := by
  choose B hB using fun i j => IsLocalRing.residue_surjective (A i j)
  exact ⟨B, Matrix.ext hB⟩

/-- Exact integral shared-probe equivalence reduces to shared-probe equivalence
of the actual residue image, retaining the same simultaneous row witnesses. -/
theorem reduce_universal (N : Submodule O (Matrix (Fin a) (Fin b) O))
    (hN : Compression.ModuleProbeEquiv (Fin k) (ResidueLifting.fieldModule v N)
      (ResidueLifting.fieldModule v ⊤)) :
    Compression.ModuleProbeEquiv (Fin k) (N.map (reduceMatrix v)) ⊤ := by
  intro X Y
  constructor
  · rintro ⟨A, _, hA⟩
    exact ⟨A, Submodule.mem_top, hA⟩
  · rintro ⟨A, _, rfl⟩
    obtain ⟨X₀, rfl⟩ := lift_entries v X
    obtain ⟨A₀, rfl⟩ := lift_entries v A
    have memA : A₀.map ι ∈ ResidueLifting.fieldModule v
        (⊤ : Submodule O (Matrix (Fin a) (Fin b) O)) := ⟨A₀, Submodule.mem_top, rfl⟩
    obtain ⟨_, ⟨B, hB, rfl⟩, hEq⟩ := (hN (X₀.map ι) _).2 ⟨_, memA, rfl⟩
    change X₀.map ι * B.map ι = X₀.map ι * A₀.map ι at hEq
    rw [← Matrix.map_mul, ← Matrix.map_mul] at hEq
    have hExact : X₀ * B = X₀ * A₀ := by
      apply Matrix.ext
      intro i j
      exact IsFractionRing.injective O K (congrFun (congrFun hEq i) j)
    exact ⟨B.map ρ, ⟨B, hB, rfl⟩, by rw [← Matrix.map_mul, hExact, Matrix.map_mul]⟩

/-- The number of integral generators required for a rectangular universal
alphabet is at least the finite-field Singleton bound, by actual reduction. -/
theorem generator_lower (hka : k ≤ a) (hkb : k ≤ b) {n : ℕ}
    (g : Fin n → Matrix (Fin a) (Fin b) O)
    (hN : Compression.ModuleProbeEquiv (Fin k)
      (ResidueLifting.fieldModule v (Submodule.span O (Set.range g))) (ResidueLifting.fieldModule v ⊤)) :
    k * max a b ≤ n := by
  classical
  have h := FiniteFieldProbes.dimension_lower κ hka hkb _ (reduce_universal v _ hN)
  rw [Submodule.map_span, ← Set.range_comp] at h
  apply h.trans
  simpa only [Fintype.card_fin, Set.finrank] using
    (finrank_range_le_card (R := κ) (reduceMatrix v ∘ g))

/-- An alphabet of optimal smaller-probe size cannot serve a larger joint
probe. The inequality refers to the actual supplied generator family. -/
theorem rejects_larger_probe {k' : ℕ} (hkk : k < k') (ha : k' ≤ a) (hb : k' ≤ b)
    (g : Fin (k * max a b) → Matrix (Fin a) (Fin b) O) :
    ¬ Compression.ModuleProbeEquiv (Fin k')
      (ResidueLifting.fieldModule v (Submodule.span O (Set.range g))) (ResidueLifting.fieldModule v ⊤) := by
  intro h
  have small := generator_lower v ha hb g h
  have pos : 0 < max a b := (by omega : 0 < a).trans_le (le_max_left _ _)
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right hkk pos)) small


variable [IsPrincipalIdealRing v.valuationSubring]

omit [IsPrincipalIdealRing v.valuationSubring] in
private theorem residue_test_detects
    (N : Submodule O (Matrix (Fin a) (Fin b) O))
    (hN : Compression.ModuleProbeEquiv (Fin k) (N.map (reduceMatrix v)) ⊤) :
    ResidueLifting.ResidueSeparates v (Fin k) N := by
  classical
  intro Z hRank hNon
  have hEntry : ∃ i j, Z i j ≠ 0 := by
    by_contra! h
    exact hNon (Matrix.ext h)
  obtain ⟨i, j, hij⟩ := hEntry
  let E : Matrix (Fin a) (Fin b) κ := fun s t => if t = i then (if s = j then 1 else 0) else 0
  have hE : (Z * E).trace = Z i j := by
    simp [E, Matrix.trace, Matrix.diag, Matrix.mul_apply, mul_ite, Finset.sum_ite_irrel]
  have vals := (RankTests.probeEquiv_iff_rank_trace_images (Fin k) (N.map (reduceMatrix v)) ⊤
    (IsNoetherian.noetherian _) (IsNoetherian.noetherian _)).1 hN Z hRank
  obtain ⟨_, ⟨B, hB, rfl⟩, heq⟩ := (vals _).2 ⟨E, Submodule.mem_top, hE⟩
  exact ⟨B, hB, heq ▸ hij⟩

/-- Lift a basis of the checked optimal finite-field alphabet. Its
k max(a,b) whole matrices generate an integral module that realizes every
field probe of the full integral lattice exactly. -/
theorem optimal_lifted_alphabet [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    (hk : 0 < k) (hka : k ≤ a) (hkb : k ≤ b) :
    ∃ g : Fin (k * max a b) → Matrix (Fin a) (Fin b) O,
      Compression.ModuleProbeEquiv (Fin k)
        (ResidueLifting.fieldModule v (Submodule.span O (Set.range g))) (ResidueLifting.fieldModule v ⊤) := by
  classical
  letI : Fintype κ := Fintype.ofFinite _
  obtain ⟨H, _, hProbe, hDim⟩ := FiniteFieldProbes.optimal_alphabet κ hk hka hkb
  let S := LinearMap.range H
  let basis := Module.finBasisOfFinrankEq κ S hDim
  choose g hg using fun i => lift_entries v (basis i : Matrix (Fin a) (Fin b) κ)
  refine ⟨g, (ResidueLifting.probeEquiv_full_iff_residue v (Fin k) _).2 ?_⟩
  apply residue_test_detects v
  have hReduce : reduceMatrix v ∘ g = S.subtype ∘ basis := funext hg
  have hImage : (Submodule.span O (Set.range g)).map (reduceMatrix v) = S := by
    rw [Submodule.map_span, ← Set.range_comp, hReduce]
    have he := congrArg (Submodule.map S.subtype) basis.span_eq
    simpa only [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] using he
  rwa [hImage]

end Lift

section Contexts

variable {K d k α : Type*} [Field K] [Fintype d] [Fintype k]

omit [Fintype k] in
/-- Affine shifts and common scaling preserve full shared-probe images on the
raw choices. No separate choices for different rows are introduced. -/
theorem affine_probe (S T : Set (Matrix d d K)) (h : Compression.ProbeEquiv (k := k) S T)
    (A : Matrix d d K) (c : K) :
    Compression.ProbeEquiv (k := k) ((fun B => A + c • B) '' S) ((fun B => A + c • B) '' T) := by
  have forward (U V : Set (Matrix d d K)) (e : Compression.ProbeEquiv (k := k) U V)
      (X : Matrix k d K) (Y : Matrix k d K)
      (hy : ∃ B ∈ (fun B => A + c • B) '' U, X * B = Y) :
      ∃ B ∈ (fun B => A + c • B) '' V, X * B = Y := by
    obtain ⟨_, ⟨B, hB, rfl⟩, hY⟩ := hy
    obtain ⟨C, hC, eC⟩ := (e X (X * B)).1 ⟨B, hB, rfl⟩
    refine ⟨_, ⟨C, hC, rfl⟩, ?_⟩
    simpa only [Matrix.mul_add, Matrix.mul_smul, eC] using hY
  intro X Y
  exact ⟨forward S T h X Y, forward T S (fun X Y => (h X Y).symm) X Y⟩

variable [DecidableEq d]

/-- Fixed parent words retain precisely their attainable complete shared-probe
outputs under independent occurrence-by-occurrence substitution. -/
theorem word_probe {L L' : α → Set (Matrix d d K)}
    (h : ∀ a, Compression.ProbeEquiv (k := k) (L a) (L' a)) (w : List α) :
    Compression.ProbeEquiv (k := k) (Switching.products L w) (Switching.products L' w) := by
  induction w with
  | nil => exact fun _ _ => Iff.rfl
  | cons c w ih => exact Compression.product_equiv _ _ _ _ (h c) ih

/-- Sums over the prescribed language preserve the same probe contract. The
language may mark eligible positions and restrict their nominal contexts. -/
theorem language_spans {O : Type*} [CommRing O] [Algebra O K]
    {L L' : α → Set (Matrix d d K)} (h : ∀ a, Compression.ProbeEquiv (k := k) (L a) (L' a))
    (allowed : Set (List α)) :
    Compression.ModuleProbeEquiv k
      (⨆ w : allowed, Submodule.span O (Switching.products L w.1))
      (⨆ w : allowed, Submodule.span O (Switching.products L' w.1)) :=
  Compression.probeEquiv_iSup _ _ fun w => Compression.probeEquiv_span _ _ (word_probe h w.1)

/-- In particular every allowed linear trace test has the same actual scalar
image on the two word families, including every valuation threshold. -/
theorem word_rank_trace {L L' : α → Set (Matrix d d K)}
    (h : ∀ a, Compression.ProbeEquiv (k := k) (L a) (L' a)) (w : List α)
    (Z : Matrix d d K) (hRank : Z.rank ≤ Fintype.card k) (z : K) :
    (∃ B ∈ Switching.products L w, (Z * B).trace = z) ↔
      ∃ B ∈ Switching.products L' w, (Z * B).trace = z := by
  obtain ⟨Y, X, rfl⟩ := (RankTests.rank_le_iff_factor k Z).1 hRank
  have hw := word_probe h w
  have oneWay (U V : Set (Matrix d d K)) (e : Compression.ProbeEquiv (k := k) U V)
      (hz : ∃ B ∈ U, (Y * X * B).trace = z) : ∃ B ∈ V, (Y * X * B).trace = z := by
    obtain ⟨B, hB, rfl⟩ := hz
    obtain ⟨C, hC, hCB⟩ := (e X _).1 ⟨B, hB, rfl⟩
    exact ⟨C, hC, by simp only [Matrix.mul_assoc, hCB]⟩
  exact ⟨oneWay _ _ hw, oneWay _ _ (fun X Y => (hw X Y).symm)⟩

omit [DecidableEq d] [Fintype k] in
private theorem entry_bounds_iff [Nonempty k] (v : AddValuation K (WithTop ℚ))
    (U V : Set (Matrix d d K)) (e : Compression.ProbeEquiv (k := k) U V) (t : WithTop ℚ) :
    (∀ A ∈ U, t ≤ Switching.entryOrder v A) ↔ ∀ A ∈ V, t ≤ Switching.entryOrder v A := by
  classical
  have forward (S T : Set (Matrix d d K)) (h : Compression.ProbeEquiv (k := k) S T)
      (hS : ∀ A ∈ S, t ≤ Switching.entryOrder v A) (B : Matrix d d K) (hB : B ∈ T) :
      t ≤ Switching.entryOrder v B := by
    apply (Switching.le_entryOrder_iff _ _ _).2
    intro i j
    obtain ⟨r⟩ := (inferInstance : Nonempty k)
    let X : Matrix k d K := fun _ l => if l = i then 1 else 0
    have extract (A : Matrix d d K) : (X * A) r j = A i j := by simp [X, Matrix.mul_apply]
    obtain ⟨A, hA, he⟩ := (h X _).2 ⟨B, hB, rfl⟩
    have same : A i j = B i j := by
      simpa only [extract] using congrArg (fun Y : Matrix k d K => Y r j) he
    rw [← same]
    exact (Switching.le_entryOrder_iff _ _ _).1 (hS A hA) i j
  exact ⟨forward U V e, forward V U (fun X Y => (e X Y).symm)⟩

end Contexts

section Affine

variable {K d α J k : Type*} [Field K] [Fintype d] [DecidableEq d] [Fintype J]
variable (v : AddValuation K (WithTop ℚ))
local notation "O" => Switching.integers v
local notation "ι" => algebraMap O K

/-- The physical source allows every integral matrix perturbation, independently
per occurrence, with its parent rate and integer error strength. -/
def fullParent (π p : Kˣ) (n M : α → ℤ) (T : α → Matrix d d K) (a : α) : Set (Matrix d d K) :=
  (fun Q => ((π ^ (-(n a)) : Kˣ) : K) • (T a + ((p ^ M a : Kˣ) : K) • Q)) ''
    (ResidueLifting.fieldModule v.toValuation (⊤ : Submodule O (Matrix d d O)) : Set (Matrix d d K))

/-- Actual finite choices use the nominal letter or one entire lifted error,
with the exact exponent D*M-n for that parent. -/
def finiteParent (π : Kˣ) (D : ℕ) (n M : α → ℤ) (T : α → Matrix d d K)
    (g : J → Matrix d d O) (a : α) : Set (Matrix d d K) :=
  Switching.variants (((π ^ (-(n a)) : Kˣ) : K) • T a)
    (fun j => ((π ^ ((D : ℤ) * M a - n a) : Kˣ) : K) • (g j).map ι)

private theorem actual_image (A : Matrix d d K) (e : K) (g : J → Matrix d d O) :
    Switching.actual O A (fun j => e • (g j).map ι) =
      (fun Q => A + e • Q) '' (ResidueLifting.fieldModule v.toValuation
        (Submodule.span O (Set.range g)) : Set (Matrix d d K)) := by
  classical
  have expand (z : J → O) : A + ∑ j, z j • (e • (g j).map ι) =
      A + e • (∑ j, z j • (g j).map ι) := by
    rw [Finset.smul_sum]
    exact congrArg (A + ·) (Finset.sum_congr rfl fun j _ => smul_comm _ _ _)
  have spanField : ResidueLifting.fieldModule v.toValuation (Submodule.span O (Set.range g)) =
      Submodule.span O (Set.range fun j => (g j).map ι) := by
    rw [ResidueLifting.fieldModule, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [spanField]
  ext W
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (Submodule.mem_span_range_iff_exists_fun O).mpr ⟨z, rfl⟩, (expand z).symm⟩
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp hQ
    exact ⟨z, expand z⟩

/-- Universal error generators preserve the *attained* worst entry order of
the full affine uncertainty on each fixed parent word after normalization. -/
theorem tagged_stress_minimum [Fintype k] [Nonempty k] (π p : Kˣ) (D : ℕ) (hp : π ^ D = p)
    (n M : α → ℤ) (T : α → Matrix d d K) (g : J → Matrix d d O)
    (hProbe : Compression.ModuleProbeEquiv k
      (ResidueLifting.fieldModule v.toValuation (Submodule.span O (Set.range g)))
      (ResidueLifting.fieldModule v.toValuation ⊤)) (w : List α) :
    ∃ u ∈ Switching.products (finiteParent v π D n M T g) w,
      IsLeast (Switching.entryOrder v '' Switching.products (fullParent v π p n M T) w)
        (Switching.entryOrder v u) ∧
      IsLeast (Switching.entryOrder v '' Switching.products (finiteParent v π D n M T g) w)
        (Switching.entryOrder v u) := by
  let s (a : α) := ((π ^ (-(n a)) : Kˣ) : K)
  let e (a : α) := ((π ^ ((D : ℤ) * M a - n a) : Kˣ) : K)
  let A (a : α) := s a • T a
  let E (a : α) (j : J) := e a • (g j).map ι
  let compact (a : α) := Switching.actual O (A a) (E a)
  let full := ResidueLifting.fieldModule v.toValuation (⊤ : Submodule O (Matrix d d O))
  have tag (a : α) : s a * ((p ^ M a : Kˣ) : K) = e a :=
    congrArg (fun z : Kˣ => (z : K)) (Switching.tag_normalization π p D hp (M a) (n a))
  have fullEq (a : α) : fullParent v π p n M T a = (fun Q => A a + e a • Q) '' (full : Set _) := by
    apply congrArg (fun f : Matrix d d K → Matrix d d K => f '' (full : Set _))
    funext Q
    change s a • (T a + ((p ^ M a : Kˣ) : K) • Q) = A a + e a • Q
    rw [smul_add, smul_smul, tag]
  have hWord (a : α) : Compression.ProbeEquiv (k := k) (compact a) (fullParent v π p n M T a) := by
    rw [fullEq]
    change Compression.ProbeEquiv (k := k) (Switching.actual O (A a) (fun j => e a • (g j).map ι)) _
    rw [actual_image]
    exact affine_probe _ _ hProbe _ _
  have hSubset (a : α) : compact a ⊆ fullParent v π p n M T a := by
    rw [fullEq]
    change Switching.actual O (A a) (fun j => e a • (g j).map ι) ⊆ _
    rw [actual_image]
    exact Set.image_mono (Submodule.map_mono (le_top : Submodule.span O (Set.range g) ≤ ⊤))
  obtain ⟨u, hu, hmin, _⟩ := Switching.switching_minimum_between v A E compact
    (fun a => Switching.variants_subset_actual O _ _) (fun _ => Set.Subset.rfl) w
  have contained := Switching.products_mono
    (L := fun a => Switching.variants (A a) (E a)) (L' := compact)
    (fun a => Switching.variants_subset_actual O _ _) w
  have wordBounds := entry_bounds_iff v _ _ (word_probe hWord w) (Switching.entryOrder v u)
  have boundCompact : ∀ x ∈ Switching.products compact w,
      Switching.entryOrder v u ≤ Switching.entryOrder v x :=
    fun x hx => hmin.2 ⟨x, hx, rfl⟩
  refine ⟨u, hu, ⟨⟨u, Switching.products_mono hSubset w (contained hu), rfl⟩, ?_⟩,
    ⟨⟨u, hu, rfl⟩, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (wordBounds.1 boundCompact) x hx
  · rintro _ ⟨x, hx, rfl⟩
    exact boundCompact x (contained hx)

/-- Every lower-bound policy on exactly the allowed parent words transfers
in both directions. It can specify a finite length budget, a word-dependent
threshold or a uniform intercept at the supplied rates. -/
theorem tagged_word_bounds [Fintype k] [Nonempty k] (π p : Kˣ) (D : ℕ) (hp : π ^ D = p)
    (n M : α → ℤ) (T : α → Matrix d d K) (g : J → Matrix d d O)
    (hProbe : Compression.ModuleProbeEquiv k
      (ResidueLifting.fieldModule v.toValuation (Submodule.span O (Set.range g)))
      (ResidueLifting.fieldModule v.toValuation ⊤)) (allowed : Set (List α)) (t : List α → WithTop ℚ) :
    (∀ w ∈ allowed, ∀ Q ∈ Switching.products (fullParent v π p n M T) w,
      t w ≤ Switching.entryOrder v Q) ↔
    (∀ w ∈ allowed, ∀ Q ∈ Switching.products (finiteParent v π D n M T g) w,
      t w ≤ Switching.entryOrder v Q) := by
  constructor
  · intro h w hw Q hQ
    obtain ⟨u, _, hFull, hSmall⟩ := tagged_stress_minimum v π p D hp n M T g hProbe w
    obtain ⟨P, hP, hPu⟩ := hFull.1
    exact (hPu ▸ h w hw P hP : t w ≤ Switching.entryOrder v u).trans (hSmall.2 ⟨Q, hQ, rfl⟩)
  · intro h w hw Q hQ
    obtain ⟨u, hu, hFull, _⟩ := tagged_stress_minimum v π p D hp n M T g hProbe w
    exact (h w hw u hu).trans (hFull.2 ⟨Q, hQ, rfl⟩)

end Affine

section OptimalStress

variable {K α : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
variable [IsPrincipalIdealRing v.toValuation.valuationSubring]
variable [Finite (IsLocalRing.ResidueField v.toValuation.valuationSubring)]
local notation "O" => Switching.integers v

/-- A square source has an optimal k*d lifted alphabet and a finite attainable
worst variant for every normalized parent word, including the empty word. -/
theorem optimal_tagged_stress {d k : ℕ} (hk : 0 < k) (hkd : k ≤ d)
    (π p : Kˣ) (D : ℕ) (hp : π ^ D = p) (n M : α → ℤ)
    (T : α → Matrix (Fin d) (Fin d) K) :
    ∃ g : Fin (k*d) → Matrix (Fin d) (Fin d) O,
      Compression.ModuleProbeEquiv (Fin k)
        (ResidueLifting.fieldModule v.toValuation (Submodule.span O (Set.range g)))
        (ResidueLifting.fieldModule v.toValuation ⊤) ∧
      ∀ w : List α, ∃ u ∈ Switching.products (finiteParent v π D n M T g) w,
        IsLeast (Switching.entryOrder v '' Switching.products (fullParent v π p n M T) w)
          (Switching.entryOrder v u) ∧
        IsLeast (Switching.entryOrder v '' Switching.products (finiteParent v π D n M T g) w)
          (Switching.entryOrder v u) := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let valid (count : ℕ) := ∃ g : Fin count → Matrix (Fin d) (Fin d) O,
    Compression.ModuleProbeEquiv (Fin k)
      (ResidueLifting.fieldModule v.toValuation (Submodule.span O (Set.range g)))
      (ResidueLifting.fieldModule v.toValuation ⊤)
  have possible : valid (k * max d d) := optimal_lifted_alphabet v.toValuation hk hkd hkd
  have square : valid (k*d) := (congrArg valid (by rw [max_self] : k * max d d = k*d)).mp possible
  obtain ⟨g, hg⟩ := square
  exact ⟨g, hg, tagged_stress_minimum v π p D hp n M T g hg⟩

end OptimalStress

-- Reusing one unknown operator at both occurrences can prohibit a product
-- realized by the actual switching source. The two fixed squares are zero.
example : ¬ ∃ z : ZMod 2, Switching.tiedLetter z * Switching.tiedLetter z =
    Switching.tiedLetter 1 * Switching.tiedLetter 0 := by
  rintro ⟨z, hz⟩
  exact Switching.tied_choice_breaker.2 (hz.symm.trans (Switching.tied_choice_breaker.1 z))


end SpectralCertificates.StressAlphabet

