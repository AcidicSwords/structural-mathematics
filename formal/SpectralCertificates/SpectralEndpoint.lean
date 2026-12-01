import SpectralCertificates.SpectralReduction

/-! Actual integral charts, block gains and source spectral slack at the least ramified shift. -/

namespace SpectralCertificates.SpectralEndpoint.RateImprovement

open Matrix
open scoped Pointwise

variable {K : Type*} [Field K] {s d : ℕ} (v : AddValuation K (WithTop ℚ))
local notation "O" => Switching.integers v

private def orderIdeal (c : ℚ) : Ideal O where
  carrier := {x | (c : WithTop ℚ) ≤ v (x : K)}
  zero_mem' := by simp
  add_mem' hx hy := (le_min hx hy).trans (v.map_add _ _)
  smul_mem' z x hx := by
    change (c : WithTop ℚ) ≤ v ((z : K) * x)
    rw [v.map_mul]
    exact hx.trans (le_add_of_nonneg_left z.property)

private theorem orderIdeal_pow (c : ℚ) (N : ℕ) :
    (orderIdeal v c)^N ≤ orderIdeal v ((N : ℚ)*c) := by
  induction N with
  | zero =>
    intro x _
    change (((0 : ℚ)*c : ℚ) : WithTop ℚ) ≤ v (x : K)
    rw [zero_mul, WithTop.coe_zero]
    exact x.property
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    apply (mul_le_mul_right' ih _).trans
    apply Ideal.mul_le.mpr
    intro x hx y hy
    change ((n*c+c : ℚ) : WithTop ℚ) ≤ v ((x : K) * y)
    rw [WithTop.coe_add, v.map_mul]
    exact add_le_add hx hy

private theorem finite_positive_floor {J : Type*} [Fintype J] (f : J → WithTop ℚ)
    (pos : ∀ j, 0 < f j) : ∃ c : ℚ, 0 < c ∧ ∀ j, (c : WithTop ℚ) ≤ f j := by
  classical
  have one (j : J) : ∃ b : ℚ, 0 < b ∧ (b : WithTop ℚ) ≤ f j := by
    cases e : f j using WithTop.recTopCoe with
    | top => exact ⟨1, zero_lt_one, le_top⟩
    | coe b => exact ⟨b, by simpa [e] using pos j, le_rfl⟩
  have finite (S : Finset J) : ∃ c : ℚ, 0 < c ∧ ∀ j ∈ S, (c : WithTop ℚ) ≤ f j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert i S _ ih =>
      obtain ⟨a, ha, low⟩ := ih
      obtain ⟨b, hb, hi⟩ := one i
      refine ⟨min a b, lt_min ha hb, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact (WithTop.coe_le_coe.mpr (min_le_right _ _)).trans hi
      · exact (WithTop.coe_le_coe.mpr (min_le_left _ _)).trans (low j h)
  simpa using finite Finset.univ

/-- All entries of each complete m-letter block gain a common strictly positive
rational order. Every product with at least N full blocks gains N times that order. -/
theorem positive_block_gain (B : Fin s → Matrix (Fin d) (Fin d) O) (m : ℕ)
    (vanish : ∀ w : List (Fin s), w.length = m →
      (w.map (fun a => (B a).map (IsLocalRing.residue O))).prod = 0) :
    ∃ c : ℚ, 0 < c ∧ ∀ N (w : List (Fin s)), m*N ≤ w.length → ∀ i j,
      (((N : ℚ)*c : ℚ) : WithTop ℚ) ≤ v (((w.map B).prod i j : O) : K) := by
  classical
  let W := {w : List (Fin s) // w.length = m}
  letI : Fintype W := (List.finite_length_eq (Fin s) m).fintype
  let f (a : W × Fin d × Fin d) := v (((a.1.val.map B).prod a.2.1 a.2.2 : O) : K)
  have pos (a : W × Fin d × Fin d) : 0 < f a := by
    have criterion (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ 0 < v (x : K) :=
      v.toValuation.mem_maximalIdeal_iff
    apply (criterion _).mp
    have h := SpectralReduction.nilpotent_residue_gain (IsLocalRing.maximalIdeal O) B m
      vanish 1 a.1.val (by simp [a.1.property]) a.2.1 a.2.2
    simpa using h
  obtain ⟨c, hc, low⟩ := finite_positive_floor f pos
  let I := orderIdeal v c
  have inside (w : List (Fin s)) (hw : w.length = m) (i j : Fin d) :
      (w.map B).prod i j ∈ I := low (⟨w, hw⟩, i, j)
  have quotient (w : List (Fin s)) (hw : w.length = m) :
      (w.map (fun a => (B a).map (Ideal.Quotient.mk I))).prod = 0 := by
    let h : Matrix (Fin d) (Fin d) O →+* Matrix (Fin d) (Fin d) (O ⧸ I) :=
      (Ideal.Quotient.mk I).mapMatrix
    have mapped := map_list_prod h (w.map B)
    rw [List.map_map] at mapped
    change (List.map (h ∘ B) w).prod = 0
    rw [← mapped]
    apply Matrix.ext
    intro i j
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (inside w hw i j)
  refine ⟨c, hc, fun N w hlen i j => ?_⟩
  apply orderIdeal_pow v c N
  exact SpectralReduction.nilpotent_residue_gain I B m quotient N w hlen i j

private theorem matrix_floor (M : Matrix (Fin d) (Fin d) K) :
    ∃ a : ℚ, ∀ i j, (a : WithTop ℚ) ≤ v (M i j) := by
  obtain ⟨a, ha⟩ : ∃ a : ℚ, (a : WithTop ℚ) ≤ Switching.entryOrder v M := by
    cases e : Switching.entryOrder v M using WithTop.recTopCoe with
    | top => exact ⟨0, le_top⟩
    | coe a => exact ⟨a, le_rfl⟩
  exact ⟨a, (Switching.le_entryOrder_iff v a M).mp ha⟩

private theorem matrix_product_floor (X Y : Matrix (Fin d) (Fin d) K) (a b : ℚ)
    (hx : ∀ i j, (a : WithTop ℚ) ≤ v (X i j)) (hy : ∀ i j, (b : WithTop ℚ) ≤ v (Y i j)) :
    ∀ i j, ((a+b : ℚ) : WithTop ℚ) ≤ v ((X*Y) i j) := by
  intro i j
  rw [Matrix.mul_apply]
  apply v.map_le_sum
  intro k _
  rw [WithTop.coe_add, v.map_mul]
  exact add_le_add (hx i k) (hy k j)

open private letterMatrix scalar scaled_action scalar_value from SpectralCertificates.CriticalRate in
/-- A full integral chart of the actual normalized rational generators can have nilpotent
residue only if the source admits a strictly smaller rational shift. -/
theorem nilpotent_improves_rate (A : Fin s → CriticalRate.Mat d) (p D : ℕ) [Fact p.Prime]
    (n : Fin s → ℤ) (t : ℚ) (ι : ℚ →+* K) (hi : ∀ x, v (ι x) = Switching.rationalOrder p x)
    (γ : Fin s → Kˣ) (hγ : ∀ a, v (γ a : K) = ((t-(n a : ℚ)/D : ℚ) : WithTop ℚ))
    (Q : (Matrix (Fin d) (Fin d) K)ˣ) (B : Fin s → Matrix (Fin d) (Fin d) O)
    (chart : ∀ a, (B a).map (Switching.integers v).subtype = Q.val * ((γ a : K) • (A a).map ι) * Q.inv)
    (m : ℕ) (hm : 0 < m) (vanish : ∀ w : List (Fin s), w.length = m →
      (w.map (fun a => (B a).map (IsLocalRing.residue O))).prod = 0) :
    ∃ ε : ℚ, 0 < ε ∧ CriticalRate.Admitted A p D n (t-ε) := by
  obtain ⟨c, hc, gain⟩ := positive_block_gain v B m vanish
  obtain ⟨a, hlo⟩ := matrix_floor v Q.inv
  obtain ⟨b, hhi⟩ := matrix_floor v Q.val
  let e : Matrix (Fin d) (Fin d) O →+* Matrix (Fin d) (Fin d) K := (Switching.integers v).subtype.mapMatrix
  let Y := letterMatrix ι γ A
  have words (w : List (Fin s)) : e ((w.map B).prod) = Q.val * (w.map Y).prod * Q.inv := by
    induction w with
    | nil => simpa using Q.val_inv.symm
    | cons x w ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih]
      rw [show e (B x) = Q.val * Y x * Q.inv from chart x]
      simp only [mul_assoc, ← mul_assoc Q.inv Q.val, Q.inv_val, one_mul]
  have raw (w : List (Fin s)) : (w.map Y).prod = Q.inv * e ((w.map B).prod) * Q.val := by
    rw [words]
    simp only [mul_assoc, ← mul_assoc Q.inv Q.val, Q.inv_val, one_mul, mul_one]
  have read (w : List (Fin s)) (i j : Fin d) : v ((w.map Y).prod i j) =
      (CriticalRate.shift D n t w : WithTop ℚ) + Switching.rationalOrder p (CriticalRate.actual A w i j) := by
    rw [show (w.map Y).prod = _ from scaled_action ι γ A w]
    change v ((scalar γ w : K)*ι (CriticalRate.actual A w i j)) = _
    rw [v.map_mul, scalar_value v γ D n t hγ, hi]
  have mpos : 0 < (m : ℚ) := by exact_mod_cast hm
  refine ⟨c/m, div_pos hc mpos, a+b-c, fun w i j => ?_⟩
  let N := w.length / m
  have blocks : m*N ≤ w.length := Nat.mul_div_le _ _
  have tail : (w.length : ℚ) < (m : ℚ)*((N : ℚ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ w.length hm
  have loss : c / m * (w.length : ℚ) ≤ (N : ℚ)*c+c := by
    have frac : (w.length : ℚ)/m < (N : ℚ)+1 := (div_lt_iff₀ mpos).mpr (by
      rwa [mul_comm ((N : ℚ)+1)])
    calc
      _ = c*((w.length : ℚ)/m) := by ring
      _ ≤ c*((N : ℚ)+1) := (mul_lt_mul_of_pos_left frac hc).le
      _ = _ := by ring
  have hg : ∀ r l, (((N : ℚ)*c : ℚ) : WithTop ℚ) ≤ v (e ((w.map B).prod) r l) :=
    gain N w blocks
  have bound := matrix_product_floor v _ _ (a+(N:ℚ)*c) b
    (matrix_product_floor v _ _ a _ hlo hg) hhi i j
  rw [← raw, read] at bound
  by_cases hz : CriticalRate.actual A w i j = 0
  · simp [hz]
  · have ord : Switching.rationalOrder p (CriticalRate.actual A w i j) =
        ((padicValRat p (CriticalRate.actual A w i j) : ℚ) : WithTop ℚ) := by
      exact if_neg hz
    rw [ord, ← WithTop.coe_add, WithTop.coe_le_coe] at bound ⊢
    unfold CriticalRate.shift at bound ⊢
    linarith only [bound, loss]

open RamifiedValuation in
/-- At a least admitted rational shift every full integral chart of the actual normalized
generators has a surviving reduced product at every positive length. -/
theorem minimal_residue_survives (A : Fin s → CriticalRate.Mat d) (p D : ℕ) [Fact p.Prime]
    (hD : 0 < D) (n : Fin s → ℤ) (t : ℚ)
    (least : IsLeast {r | CriticalRate.Admitted A p D n r} t)
    (Q : (Matrix (Fin d) (Fin d) (RateField p D t))ˣ)
    (B : Fin s → Matrix (Fin d) (Fin d) (Switching.integers (valuation p (RateField p D t))))
    (chart : ∀ a, (B a).map (Switching.integers (valuation p (RateField p D t))).subtype =
      Q.val * ((rateUnit p D hD t (n a) : RateField p D t) • (A a).map (Rat.castHom _)) * Q.inv)
    (m : ℕ) (hm : 0 < m) :
    ∃ w : List (Fin s), w.length = m ∧
      (w.map (fun a => (B a).map (IsLocalRing.residue
        (Switching.integers (valuation p (RateField p D t)))))).prod ≠ 0 := by
  let F := RateField p D t
  by_contra! zero
  obtain ⟨ε, hε, improved⟩ := nilpotent_improves_rate (valuation p F) A p D n t (Rat.castHom F)
    (valuation_rational p F) (fun a => rateUnit p D hD t (n a))
    (fun a => rateUnit_value p D hD t (n a)) Q B chart m hm zero
  exact (not_le_of_gt (sub_lt_self t hε)) (least.2 improved)

end SpectralCertificates.SpectralEndpoint.RateImprovement

noncomputable section

namespace SpectralCertificates.SpectralEndpoint.EndpointChart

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

end SpectralCertificates.SpectralEndpoint.EndpointChart

end

namespace SpectralCertificates.SpectralEndpoint

open Matrix Polynomial
open SpectralReduction

variable {K ι : Type*} [Field K] {d s : ℕ}
variable (v : AddValuation K (WithTop ℚ))
local notation "O" => Switching.integers v

private theorem integral_unit_order (u : O) : IsUnit u ↔ v (u : K) = 0 := by
  exact (Valuation.integer.integers v.toValuation).isUnit_iff_valuation_eq_one

private theorem scalar_sum (q : ι → K) (c : ι → ℚ) (cost : ∀ a, v (q a) = (c a : WithTop ℚ))
    (w : List ι) : v (w.map q).prod = (((w.map c).sum : ℚ) : WithTop ℚ) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,v.map_mul,cost,ih,WithTop.coe_add]

/-- In an actual integral simultaneous chart, the spectral slack is the valuation
of its submitted coefficient. Equality is precisely survival in the residue field. -/
theorem coefficient_slack (emb : ℚ →+* K) (p : ℕ) [Fact p.Prime]
    (rational : ∀ x, v (emb x) = Switching.rationalOrder p x)
    (A : ι → Matrix (Fin d) (Fin d) ℚ) (B : ι → Matrix (Fin d) (Fin d) O)
    (q : ι → K) (c : ι → ℚ) (cost : ∀ a, v (q a) = (c a : WithTop ℚ))
    (Q : (Matrix (Fin d) (Fin d) K)ˣ)
    (chart : ∀ a, (B a).map (algebraMap O K) = Q.val * (q a • (A a).map emb) * Q.inv)
    (w : List ι) (k : ℕ) (hk : k ≤ d)
    (nz : (w.map A).prod.charpoly.coeff (d-k) ≠ 0) :
    let slack := (padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℚ) + k*(w.map c).sum
    0 ≤ slack ∧ (IsUnit ((w.map B).prod.charpoly.coeff (d-k)) ↔ slack = 0) := by
  dsimp only
  let u := ((w.map B).prod.charpoly.coeff (d-k))
  let x := ((w.map A).prod.charpoly.coeff (d-k))
  have words : (w.map (fun i => (A i).map emb)).prod = ((w.map A).prod).map emb := by
    change _ = emb.mapMatrix ((w.map A).prod)
    rw [map_list_prod,List.map_map]
    rfl
  have identity := chart_word_coefficient (algebraMap O K) (fun i => (A i).map emb) B q Q chart w k hk
  rw [words, Matrix.charpoly_map, Polynomial.coeff_map] at identity
  have val : v (u : K) = (((padicValRat p x : ℚ) + k*(w.map c).sum : ℚ) : WithTop ℚ) := by
    change v ((algebraMap O K) u) = _
    rw [show (algebraMap O K) u = _ from identity, v.map_mul, rational, v.map_pow, scalar_sum v q c cost w]
    change (if (w.map A).prod.charpoly.coeff (d-k) = 0 then (⊤ : WithTop ℚ)
      else ↑(padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℚ)) + _ = _
    simp only [if_neg nz, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add]
    rfl
  have nonneg := (Switching.mem_integers v (u:K)).1 u.property
  rw [val] at nonneg
  refine ⟨WithTop.coe_le_coe.mp nonneg,?_⟩
  change IsUnit u ↔ _
  rw [integral_unit_order v u,val]
  exact WithTop.coe_eq_coe

private theorem rational_cost (D : ℕ) (n : Fin s → ℤ) (t : ℚ) (w : List (Fin s)) :
    (w.map (fun a => t - (n a : ℚ)/D)).sum = CriticalRate.shift D n t w := by
  induction w with
  | nil => simp [CriticalRate.shift,CriticalRate.total]
  | cons a w ih =>
    simp only [List.map_cons, List.sum_cons, ih, CriticalRate.shift,CriticalRate.total,
      List.length_cons,Nat.cast_add,Nat.cast_one,Int.cast_add]
    ring


end SpectralCertificates.SpectralEndpoint
