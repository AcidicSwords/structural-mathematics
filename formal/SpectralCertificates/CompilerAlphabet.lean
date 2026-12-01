import SpectralCertificates.CompilerInput
import SpectralCertificates.FiniteFieldProbes
import SpectralCertificates.ResidueLifting
import Mathlib.NumberTheory.Padics.RingHoms

/-! Exact rectangular shared probes for parsed independent affine uncertainty. -/

namespace SpectralCertificates.CompilerCertificate

open Matrix
open scoped Matrix NNReal

private noncomputable def valuation (p : Nat) [Fact p.Prime] : Valuation ℚ_[p] NNReal where
  toFun x := ‖x‖₊
  map_zero' := nnnorm_zero
  map_one' := nnnorm_one
  map_mul' := nnnorm_mul
  map_add_le_max' x y := padicNormE.nonarchimedean x y

private noncomputable abbrev O (p : Nat) [Fact p.Prime] := (valuation p).valuationSubring

/-- The norm valuation ring consists exactly of the p-adic integers. -/
private def padicEquiv (p : Nat) [Fact p.Prime] : O p ≃+* ℤ_[p] where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private noncomputable def residueEquiv (p : Nat) [Fact p.Prime] :
    IsLocalRing.ResidueField (O p) ≃+* ZMod p :=
  (IsLocalRing.ResidueField.mapEquiv (padicEquiv p)).trans (PadicInt.residueField (p := p))

private instance (p : Nat) [Fact p.Prime] : IsPrincipalIdealRing (O p) :=
  IsPrincipalIdealRing.of_surjective (padicEquiv p).symm.toRingHom (padicEquiv p).symm.surjective

private noncomputable def liftEntry (p : Nat) [Fact p.Prime] (x : Entry) : O p :=
  (x.num : O p) * Ring.inverse (x.den : O p)

private theorem liftEntry_map (p q : Nat) [Fact p.Prime] (φ : O p →+* ZMod q)
    (x : Entry) (hp : x.den.Coprime p) (hq : x.den.Coprime q) :
    φ (liftEntry p x) = x.fraction q := by
  have unit : IsUnit (x.den : O p) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).1
    intro h
    have zero := congrArg (residueEquiv p) h
    exact ((ZMod.isUnit_iff_coprime _ _).2 hp).ne_zero (by simpa using zero)
  have inv : φ (Ring.inverse (x.den : O p)) * (x.den : ZMod q) = 1 := by
    rw [← map_natCast φ, ← map_mul, Ring.inverse_mul_cancel _ unit, map_one]
  simp only [liftEntry, Entry.fraction, map_mul, map_intCast]
  rw [left_inv_eq_right_inv inv (ZMod.coe_mul_inv_eq_one _ hq)]

private abbrev Mat (u : Uncertainty) (D : Type*) := Matrix (Fin u.rows) (Fin u.cols) D
private abbrev Probe (u : Uncertainty) (D : Type*) := Matrix (Fin u.probes) (Fin u.rows) D
private abbrev Gen (a : Alphabet) := Fin a.generators.length

private def rawGen (u : Uncertainty) (a : Alphabet) (j : Gen a) : Mat u Entry :=
  matrix id (a.generators.get j)

private def rawNom (u : Uncertainty) : Mat u Entry := matrix id u.nominal

/-- Exact finite residue separability by the actual supplied generators. Every factorization
through the probe type is enumerated, including rank-deficient shared probes. -/
private def Separates (p : Nat) [Fact p.Prime] (u : Uncertainty) (a : Alphabet) : Prop :=
  ∀ (Y : Matrix (Fin u.cols) (Fin u.probes) (ZMod p)) (X : Probe u (ZMod p)),
    Y * X ≠ 0 → ∃ j : Gen a, ((Y * X) * (rawGen u a j).map (Entry.residue p)).trace ≠ 0

private instance (p : Nat) [Fact p.Prime] (u : Uncertainty) (a : Alphabet) :
    Decidable (Separates p u a) := by unfold Separates; infer_instance

private def Good (p : Nat) (x : Entry) := x.den.Coprime p ∧ x.inverseOK p
private instance (p : Nat) (x : Entry) : Decidable (Good p x) := by unfold Good; infer_instance

private def DataOK (p : Nat) (u : Uncertainty) (a : Alphabet) : Prop :=
  1 ≤ u.probes ∧ u.probes ≤ min u.rows u.cols ∧
  a.generators.length = u.probes * max u.rows u.cols ∧
  entriesOK p u.rows u.cols u.nominal = true ∧ inversesOK p u.nominal = true ∧
  (∀ g ∈ a.generators, entriesOK p u.rows u.cols g = true ∧ inversesOK p g = true) ∧
  (∀ j : Gen a, ∀ i l, Good p (rawGen u a j i l))

private instance (p : Nat) (u : Uncertainty) (a : Alphabet) : Decidable (DataOK p u a) := by
  unfold DataOK
  infer_instance

private noncomputable def integralModule (p : Nat) [Fact p.Prime] (u : Uncertainty) (a : Alphabet) :
    Submodule (O p) (Mat u (O p)) :=
  Submodule.span (O p) (Set.range fun j : Gen a => (rawGen u a j).map (liftEntry p))

private theorem field_separation (p : Nat) [Fact p.Prime] (u : Uncertainty) (a : Alphabet)
    (good : ∀ j : Gen a, ∀ i l, Good p (rawGen u a j i l)) (test : Separates p u a) :
    ResidueLifting.ResidueSeparates (valuation p) (Fin u.probes) (integralModule p u a) := by
  let e := residueEquiv p
  let ρ := IsLocalRing.residue (O p)
  let φ := e.toRingHom.comp ρ
  intro Z rank nz
  obtain ⟨Y, X, rfl⟩ := (RankTests.rank_le_iff_factor (Fin u.probes) Z).1 rank
  have non : Y.map e.toRingHom * X.map e.toRingHom ≠ 0 := by
    rw [← Matrix.map_mul]
    intro h
    apply nz
    ext i j
    apply e.injective
    simpa using congrFun (congrFun h i) j
  obtain ⟨j, hit⟩ := test (Y.map e.toRingHom) (X.map e.toRingHom) non
  let G := (rawGen u a j).map (liftEntry p)
  refine ⟨G, Submodule.subset_span (Set.mem_range_self j), ?_⟩
  intro zero
  have same : (G.map ρ).map e.toRingHom = (rawGen u a j).map (Entry.residue p) := by
    ext i l
    change φ (liftEntry p _) = _
    rw [liftEntry_map p p φ _ (good j i l).1 (good j i l).1]
    exact (entry_residue_eq _ _ (good j i l).2 (good j i l).1).symm
  have mapped := congrArg e zero
  apply hit
  rw [← same, ← Matrix.map_mul, ← Matrix.map_mul]
  change (∑ i, e ((Y * X * G.map ρ) i i)) = 0
  rw [← map_sum]
  exact mapped.trans (map_zero e)

private noncomputable def reduction (p n : Nat) [Fact p.Prime] : O p →+* ZMod (p ^ n) :=
  (PadicInt.toZModPow n).comp (padicEquiv p).toRingHom

private theorem reduced_onto (p n : Nat) [Fact p.Prime] : Function.Surjective (reduction p n) :=
  (ZMod.ringHom_surjective (PadicInt.toZModPow n)).comp (padicEquiv p).surjective

private theorem exact_probe (p : Nat) [Fact p.Prime] (u : Uncertainty) (a : Alphabet)
    (separation : ResidueLifting.ResidueSeparates (valuation p) (Fin u.probes) (integralModule p u a))
    (X : Probe u (O p)) (A : Mat u (O p)) :
    ∃ B ∈ integralModule p u a, X * B = X * A := by
  let ι := algebraMap (O p) ℚ_[p]
  have he := (ResidueLifting.probeEquiv_full_iff_residue (valuation p) (Fin u.probes)
    (integralModule p u a)).2 separation
  have ha : A.map ι ∈ ResidueLifting.fieldModule (valuation p) (⊤ : Submodule (O p) (Mat u (O p))) :=
    ⟨A, Submodule.mem_top, rfl⟩
  obtain ⟨_, ⟨B, hB, rfl⟩, eq⟩ := (he (X.map ι) _).2 ⟨A.map ι, ha, rfl⟩
  refine ⟨B, hB, ?_⟩
  change X.map ι * B.map ι = X.map ι * A.map ι at eq
  rw [← Matrix.map_mul, ← Matrix.map_mul] at eq
  apply Matrix.ext
  intro i j
  exact IsFractionRing.injective (O p) ℚ_[p] (congrFun (congrFun eq i) j)

private theorem finite_probe (p : Nat) [Fact p.Prime] (u : Uncertainty) (a : Alphabet)
    (good : ∀ j : Gen a, ∀ i l, Good p (rawGen u a j i l)) (sep : Separates p u a)
    (n : Nat) (X : Probe u (ZMod (p^n))) (A : Mat u (ZMod (p^n))) :
    ∃ c : Gen a → ZMod (p^n),
      X * ((rawNom u).map (Entry.fraction (p^n)) +
        ∑ j, c j • (rawGen u a j).map (Entry.fraction (p^n))) =
      X * ((rawNom u).map (Entry.fraction (p^n)) + A) := by
  classical
  let φ := reduction p n
  choose x hx using fun i j => reduced_onto p n (X i j)
  choose z hz using fun i j => reduced_onto p n (A i j)
  have xeq : Matrix.map x φ = X := Matrix.ext hx
  have zeq : Matrix.map z φ = A := Matrix.ext hz
  obtain ⟨B, hB, eq⟩ := exact_probe p u a (field_separation p u a good sep) x z
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (O p)).1 hB
  have sumB : B.map φ = ∑ j, φ (c j) • (rawGen u a j).map (Entry.fraction (p^n)) := by
    rw [← hc]
    ext i l
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [liftEntry_map p (p^n) φ _ (good j i l).1 ((good j i l).1.pow_right n)]
  refine ⟨fun j => φ (c j), ?_⟩
  have projected := congrArg (fun M : Matrix (Fin u.probes) (Fin u.cols) (O p) => M.map φ) eq
  simp only [Matrix.map_mul, xeq, zeq, sumB] at projected
  rw [Matrix.mul_add, Matrix.mul_add, projected]

private def degree (u : Uncertainty) := max u.rows u.cols

private def powerCoefficients (p : Nat) (poly : List Nat) (d : Nat) : Nat → List (ZMod p)
  | 0 => (List.range d).map fun i => if i = 0 then 1 else 0
  | e+1 =>
    let v := powerCoefficients p poly d e
    (List.range d).map fun i =>
      (if i = 0 then 0 else v.getD (i-1) 0) - v.getD (d-1) 0 * (poly.getD i 0 : ZMod p)

private def replayedEntry (p : Nat) (u : Uncertainty) (a : Alphabet) (j : Gen a)
    (row : Fin u.rows) (col : Fin u.cols) : ZMod p :=
  let d := degree u
  let input := if u.rows ≤ u.cols then row.val else col.val
  let output := if u.rows ≤ u.cols then col.val else row.val
  (powerCoefficients p a.polynomial d (j.val % d + input * p ^ (j.val / d))).getD output 0

/-- Exact coefficients of the product of two degree-bounded candidate factors. -/
private def convolution {p d : Nat} (f g : Fin d → ZMod p) (i : Nat) : ZMod p :=
  ∑ j : Fin d, if h : j.val ≤ i ∧ i - j.val < d then f j * g ⟨i-j.val, h.2⟩ else 0

private def Construction (p : Nat) [Fact p.Prime] (u : Uncertainty) (a : Alphabet) : Prop :=
  let d := degree u
  a.polynomial.length = d+1 ∧ a.polynomial.getD d 0 = 1 ∧ (∀ z ∈ a.polynomial, z < p) ∧
  (∀ f g : Fin d → ZMod p, (∃ i, 0 < i.val ∧ f i ≠ 0) → (∃ i, 0 < i.val ∧ g i ≠ 0) →
    ∃ t : Fin (2*d+1), convolution f g t.val ≠ (a.polynomial.getD t.val 0 : ZMod p)) ∧
  (∀ j : Gen a, ∀ i l, (rawGen u a j i l).residue p = replayedEntry p u a j i l)

private instance (p : Nat) [Fact p.Prime] (u : Uncertainty) (a : Alphabet) :
    Decidable (Construction p u a) := by unfold Construction; infer_instance

/-- The accepted finite-field arithmetic, construction data and rank-separation tests are
all tied to the parsed generator matrices. -/
private def alphabetCheck (prime : Nat) (u : Uncertainty) (a : Alphabet) : Bool :=
  if hp : prime.Prime then
    letI : Fact prime.Prime := ⟨hp⟩
    decide (DataOK prime u a ∧ Construction prime u a ∧ Separates prime u a)
  else false

def AlphabetOK (prime : Nat) (u : Uncertainty) (a : Alphabet) : Prop := alphabetCheck prime u a = true

instance (p : Nat) (u : Uncertainty) (a : Alphabet) : Decidable (AlphabetOK p u a) := by
  unfold AlphabetOK
  infer_instance

/-- At precision one, any competing residue-field matrix subspace having full images under
every shared probe needs at least as many dimensions as there are submitted generators.
This also bounds the size of any competing finite generating family. -/
def ResidueOptimal (p : Nat) (u : Uncertainty) (a : Alphabet) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    (∀ H : Submodule (ZMod p) (Mat u (ZMod p)),
      Compression.ModuleProbeEquiv (Fin u.probes) H ⊤ →
        a.generators.length ≤ Module.finrank (ZMod p) H) ∧
    (∀ (m : Nat) (g : Fin m → Mat u (ZMod p)),
      Compression.ModuleProbeEquiv (Fin u.probes) (Submodule.span (ZMod p) (Set.range g)) ⊤ →
        a.generators.length ≤ m)

/-- The submitted family attains the precision-one dimension lower bound. At every precision
each occurrence can choose coefficients independently and the full affine image is preserved. -/
def AlphabetConclusion (p : Nat) (u : Uncertainty) (a : Alphabet) : Prop :=
  a.generators.length = u.probes * max u.rows u.cols ∧
  ResidueOptimal p u a ∧
  ∀ (n occurrences : Nat) (X : Fin occurrences → Probe u (ZMod (p^n))),
    Set.range (fun (c : Fin occurrences → Gen a → ZMod (p^n)) t =>
      X t * ((rawNom u).map (Entry.fraction (p^n)) +
        ∑ j, c t j • (rawGen u a j).map (Entry.fraction (p^n)))) =
    Set.range (fun (A : Fin occurrences → Mat u (ZMod (p^n))) t =>
      X t * ((rawNom u).map (Entry.fraction (p^n)) + A t))

/-- Exact residue separation lifts to every finite precision for the parsed affine source,
preserving the whole shared probe in each independently chosen occurrence. -/
theorem alphabet_sound (p : Nat) (u : Uncertainty) (a : Alphabet) (h : AlphabetOK p u a) :
    AlphabetConclusion p u a := by
  by_cases hp : p.Prime
  · letI : Fact p.Prime := ⟨hp⟩
    have hw : DataOK p u a ∧ Construction p u a ∧ Separates p u a := by
      simpa only [AlphabetOK, alphabetCheck, dif_pos hp, decide_eq_true_eq] using h
    obtain ⟨data, _, sep⟩ := hw
    obtain ⟨_, bounds, count, _, _, _, good⟩ := data
    have lower (H : Submodule (ZMod p) (Mat u (ZMod p)))
        (hH : Compression.ModuleProbeEquiv (Fin u.probes) H ⊤) :
        a.generators.length ≤ Module.finrank (ZMod p) H := by
      rw [count]
      exact FiniteFieldProbes.dimension_lower (ZMod p)
        (bounds.trans (min_le_left _ _)) (bounds.trans (min_le_right _ _)) H hH
    have optimal : ResidueOptimal p u a := by
      refine ⟨hp, lower, ?_⟩
      intro m g hg
      apply (lower _ hg).trans
      simpa using (finrank_range_le_card (R := ZMod p) g)
    refine ⟨count, optimal, ?_⟩
    intro n occurrences X
    ext outputs
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨fun t => ∑ j, c t j • (rawGen u a j).map (Entry.fraction (p^n)), rfl⟩
    · rintro ⟨A, rfl⟩
      choose c hc using fun i => finite_probe p u a good sep n (X i) (A i)
      exact ⟨c, funext hc⟩
  · simp [AlphabetOK, alphabetCheck, hp] at h

end SpectralCertificates.CompilerCertificate
