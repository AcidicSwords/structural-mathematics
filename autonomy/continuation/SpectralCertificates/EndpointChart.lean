import SpectralCertificates.RateImprovement

noncomputable section

namespace SpectralCertificates.EndpointChart

open Matrix RamifiedValuation
open scoped Matrix

variable {s d : ℕ}

/-- The ramified scalar normalizes each actual rational source letter at the queried shift. -/
def normalizedLetter (A : Fin s → CriticalRate.Mat d) (p D : ℕ) [Fact p.Prime] (hD : 0 < D)
    (n : Fin s → ℤ) (t : ℚ) (a : Fin s) : Matrix (Fin d) (Fin d) (RateField p D t) :=
  (rateUnit p D hD t (n a) : RateField p D t) • (A a).map (Rat.castHom _)

open private letterMatrix scalar scaled_action scalar_value from SpectralCertificates.CriticalRate in
/-- In these common coordinates every normalized word entry has exactly the shifted
source valuation, including zero entries and the empty word. -/
theorem normalized_word_valuation (A : Fin s → CriticalRate.Mat d) (p D : ℕ) [Fact p.Prime]
    (hD : 0 < D) (n : Fin s → ℤ) (t : ℚ) (w : List (Fin s)) (i j : Fin d) :
    valuation p (RateField p D t) ((w.map (normalizedLetter A p D hD n t)).prod i j) =
      (CriticalRate.shift D n t w : WithTop ℚ) + Switching.rationalOrder p (CriticalRate.actual A w i j) := by
  let K := RateField p D t
  let v := valuation p K
  let γ := fun a => rateUnit p D hD t (n a)
  change v ((w.map (letterMatrix (Rat.castHom K) γ A)).prod i j) = _
  rw [scaled_action]
  change v ((scalar γ w : K) * (Rat.castHom K) (CriticalRate.actual A w i j)) = _
  rw [v.map_mul, scalar_value v γ D n t (fun a => rateUnit_value p D hD t (n a)),
    valuation_rational]

/-- A bounded full row orbit supplies one basis in which every generator is integral.
The basis is chosen from the common orbit lattice of the identity rows. -/
theorem bounded_integral_chart {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    [IsPrincipalIdealRing (Switching.integers v)] (Y : Fin s → Matrix (Fin d) (Fin d) K)
    (π : Kˣ) (q : ℚ) (hq : 0 < q) (hπ : v (π : K) = (q : WithTop ℚ))
    (bounded : BoundedOrbitLattice.Bounded v Y (1 : Matrix (Fin d) (Fin d) K)) :
    ∃ (Q : (Matrix (Fin d) (Fin d) K)ˣ)
      (B : Fin s → Matrix (Fin d) (Fin d) (Switching.integers v)),
      ∀ a, (B a).map (Switching.integers v).subtype = Q.val * Y a * Q.inv := by
  classical
  let I : Matrix (Fin d) (Fin d) K := 1
  let L := BoundedOrbitLattice.orbit v Y I
  have short := BoundedOrbitLattice.exists_short_basis v Y I π q hq hπ bounded
  dsimp only at short
  rw [BoundedOrbitLattice.identity_seed_rank v Y π q hq hπ bounded, Fintype.card_fin] at short
  obtain ⟨_, basis, _⟩ := short
  let P : Matrix (Fin d) (Fin d) K := fun i => (basis i : Fin d → K)
  have represent (x : L) : (fun j => (basis.repr x j : K)) ᵥ* P = (x : Fin d → K) := by
    funext k
    have eq := congrFun (congrArg (fun y : L => (y : Fin d → K)) (basis.sum_repr x)) k
    change (∑ j, (basis.repr x j : K) * (basis j : Fin d → K) k) = _
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply] using eq
  have seed (i : Fin d) : I i ∈ L := by
    apply Submodule.subset_span
    refine ⟨(i, []), ?_⟩
    simp [BoundedOrbitLattice.row]
  let C : Matrix (Fin d) (Fin d) K := fun i j => (basis.repr ⟨I i, seed i⟩ j : K)
  have left : C * P = 1 := by
    ext i k
    exact congrFun (represent ⟨I i, seed i⟩) k
  have det := congrArg Matrix.det left
  rw [Matrix.det_mul, Matrix.det_one] at det
  have unitP : IsUnit P.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    simp [hz] at det
  let Q : (Matrix (Fin d) (Fin d) K)ˣ :=
    ⟨P, P⁻¹, Matrix.mul_nonsing_inv _ unitP, Matrix.nonsing_inv_mul _ unitP⟩
  let step (a : Fin s) (i : Fin d) : L :=
    ⟨P i ᵥ* Y a, BoundedOrbitLattice.invariant v Y I a (basis i).property⟩
  let B (a : Fin s) : Matrix (Fin d) (Fin d) (Switching.integers v) :=
    fun i j => basis.repr (step a i) j
  have conjugate (a : Fin s) : (B a).map (Switching.integers v).subtype * P = P * Y a := by
    ext i j
    exact congrFun (represent (step a i)) j
  refine ⟨Q, B, fun a => ?_⟩
  calc
    (B a).map (Switching.integers v).subtype =
        (B a).map (Switching.integers v).subtype * (Q.val * Q.inv) := by rw [Q.val_inv, mul_one]
    _ = _ := by rw [← Matrix.mul_assoc]; exact congrArg (fun M => M * Q.inv) (conjugate a)

/-- Every admitted shift of the given rational source has an integral realization,
simultaneously conjugate to all its actual normalized letters over its own rate field. -/
theorem admitted_chart (A : Fin s → CriticalRate.Mat d) (p D : ℕ) [Fact p.Prime] (hD : 0 < D)
    (n : Fin s → ℤ) (t : ℚ) (admitted : CriticalRate.Admitted A p D n t) :
    ∃ (Q : (Matrix (Fin d) (Fin d) (RateField p D t))ˣ)
      (B : Fin s → Matrix (Fin d) (Fin d) (Switching.integers (valuation p (RateField p D t)))),
      ∀ a, (B a).map (Switching.integers (valuation p (RateField p D t))).subtype =
        Q.val * normalizedLetter A p D hD n t a * Q.inv := by
  let K := RateField p D t
  let v := valuation p K
  let Y := normalizedLetter A p D hD n t
  have bounded : BoundedOrbitLattice.Bounded v Y (1 : Matrix (Fin d) (Fin d) K) := by
    obtain ⟨C, hC⟩ := admitted
    refine ⟨C, fun i w j => ?_⟩
    change (C : WithTop ℚ) ≤ v (((1 : Matrix (Fin d) (Fin d) K) * (w.map Y).prod) i j)
    rw [one_mul]
    rw [show v ((w.map Y).prod i j) = _
      from normalized_word_valuation A p D hD n t w i j]
    exact hC w i j
  let π := Units.mk0 (p : K) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hπ : v (π : K) = ((1 : ℚ) : WithTop ℚ) := valuation_prime p K
  exact bounded_integral_chart v Y π 1 zero_lt_one hπ bounded

/-- At the least admitted rational shift of an actual nonnilpotent source, the full
integral chart has a residue family that is not jointly nilpotent. Its shift retains
the denominator bound from the source critical-rate theorem. -/
theorem source_endpoint_chart (A : Fin s → CriticalRate.Mat d) (p D : ℕ) [Fact p.Prime]
    (hD : 0 < D) (n : Fin s → ℤ)
    (nonzero : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) :
    ∃ f : ℚ, f.den ≤ D*d ∧ IsLeast {t | CriticalRate.Admitted A p D n t} f ∧
      ∃ (Q : (Matrix (Fin d) (Fin d) (RateField p D f))ˣ)
        (B : Fin s → Matrix (Fin d) (Fin d) (Switching.integers (valuation p (RateField p D f)))),
        (∀ a, (B a).map (Switching.integers (valuation p (RateField p D f))).subtype =
          Q.val * normalizedLetter A p D hD n f a * Q.inv) ∧
          ¬ ∃ N : ℕ, ∀ w : List (Fin s), N ≤ w.length →
            (w.map (fun a => (B a).map (IsLocalRing.residue _))).prod = 0 := by
  obtain ⟨_, f, _, den, least, _⟩ := CriticalRate.source_critical A p D hD n nonzero
  obtain ⟨Q, B, chart⟩ := admitted_chart A p D hD n f least.1
  refine ⟨f, den, least, Q, B, chart, ?_⟩
  rintro ⟨N, nil⟩
  obtain ⟨w, hw, live⟩ :=
    RateImprovement.minimal_residue_survives A p D hD n f least Q B chart (N+1) (Nat.zero_lt_succ _)
  exact live (nil w (by omega))

end SpectralCertificates.EndpointChart
