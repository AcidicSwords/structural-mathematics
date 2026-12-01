import SpectralCertificates.MatrixNewton
import SpectralCertificates.SpectralEnvelope

/-! Exact all-prime trace-only boundedness tests for zero and rational charges in SC.04. -/

namespace SpectralCertificates.IntegralTrace

open CriticalRate Matrix RamifiedValuation

variable {s d : ℕ}

private theorem singleton_product {M : Type*} [Monoid M] (A : Fin 1 → M) (w : List (Fin 1)) :
    (w.map A).prod = A 0 ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih => simp [Subsingleton.elim a 0, ih, pow_succ']

private theorem repeats (A : Fin s → Mat d) (w : List (Fin s)) (m : ℕ) :
    (List.replicate m w).flatten.length = m*w.length ∧
      ((List.replicate m w).flatten.map A).prod = (w.map A).prod^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp [List.replicate_succ, ih.1, ih.2, pow_succ', Nat.succ_mul, Nat.add_comm]

private theorem repeat_charge (q : Fin s → ℝ) (w : List (Fin s)) (m : ℕ) :
    charge q (List.replicate m w).flatten = m * charge q w := by
  induction m with
  | zero => simp [charge]
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, charge, List.map_append, List.sum_append] at ih ⊢
    rw [ih, Nat.cast_succ, add_mul, one_mul, add_comm]

private theorem repeat_total (n : Fin s → ℤ) (w : List (Fin s)) (m : ℕ) :
    total n (List.replicate m w).flatten = (m : ℤ) * total n w := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, total, List.map_append, List.sum_append] at ih ⊢
    rw [ih, Nat.cast_succ, add_mul, one_mul, add_comm]

private theorem zero_charge {α : ℕ} (w : List (Fin α)) : charge 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [charge] using ih

/-- Every admitted real charge bounds the trace of every word, including the empty
word. Restriction to a single word preserves its actual accumulated charge. -/
theorem bounded_word_charge (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (q : Fin s → ℝ)
    (bounded : VectorAdmitted A p q) (w : List (Fin s)) (nz : (w.map A).prod.trace ≠ 0) :
    charge q w ≤ (padicValRat p (w.map A).prod.trace : ℝ) := by
  let W := (w.map A).prod
  let T : Fin 1 → Mat d := fun _ => W
  let r : Fin 1 → ℝ := fun _ => charge q w
  have subsys : VectorAdmitted T p r := by
    obtain ⟨C, bound⟩ := bounded
    refine ⟨C, fun u i j hu => ?_⟩
    let z := (List.replicate u.length w).flatten
    have entries : actual T u i j = actual A z i j := by
      unfold actual z
      rw [singleton_product, (repeats A w u.length).2]
    have cq : charge r u = charge q z := by
      rw [show charge q z = _ from repeat_charge q w u.length]
      simp [charge, r, List.map_const', nsmul_eq_mul]
    simpa only [cq, entries] using bound z i j (entries ▸ hu)
  have hd : 0 < d := by
    by_contra! h
    obtain rfl : d = 0 := by omega
    exact nz (by simp [Matrix.trace])
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have c : W.charpoly.coeff (d-1) = -W.trace := by
    simpa using congrArg Neg.neg (Matrix.trace_eq_neg_charpoly_coeff W).symm
  have nonzero : ([0].map T).prod.charpoly.coeff (d-1) ≠ 0 := by simpa [T,c] using nz
  have h := (SpectralEnvelope.spectral_halfspaces T p r).1 subsys [0] (by simp)
    (by simpa using Nat.one_le_pow 2 d hd) 1 (by decide) hd nonzero
  simpa [T, W, r, charge, c, padicValRat.neg] using h

/-- A bounded family has integral ordinary trace on every word, regardless of its length. -/
theorem bounded_word_trace (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (bounded : VectorAdmitted A p 0) (w : List (Fin s)) (nz : (w.map A).prod.trace ≠ 0) :
    0 ≤ padicValRat p (w.map A).prod.trace := by
  simpa [zero_charge] using bounded_word_charge A p 0 bounded w nz

private theorem conjugated_trace {F : Type*} [Field F] (emb : ℚ →+* F)
    (Q : (Matrix (Fin d) (Fin d) F)ˣ) (g : F) (W : Mat d) (m : ℕ) :
    ((Q.val * (g • W.map emb) * Q.inv)^m).trace = g^m * emb ((W^m).trace) := by
  change ((((Q : Matrix (Fin d) (Fin d) F) * (g • W.map emb) *
    (↑Q⁻¹ : Matrix (Fin d) (Fin d) F))^m).trace) = _
  rw [Q.conj_pow, Matrix.trace_units_conj, smul_pow, Matrix.trace_smul, smul_eq_mul,
    AddMonoidHom.map_trace]
  congr 2
  exact (map_pow (emb.mapMatrix : Mat d →+* Matrix (Fin d) (Fin d) F) W m).symm

/-- The same endpoint chart gives a lower spectral constraint on an actual source
coefficient and an upper constraint on a power trace of the same matrix. -/
private theorem scalar_window (W : Mat d) (p : ℕ) [Fact p.Prime] (k : ℕ)
    (hk : 0 < k) (kd : k ≤ d) (nz : W.charpoly.coeff (d-k) ≠ 0) (N : ℕ) :
    ∃ (f : ℚ) (j : ℕ), 0 ≤ (padicValRat p (W.charpoly.coeff (d-k)) : ℚ) + k*f ∧
      0 < j ∧ j ≤ d ∧ (W^(N*j)).trace ≠ 0 ∧
      ((N*j : ℕ) : ℚ)*f + (padicValRat p (W^(N*j)).trace : ℚ) ≤ (Nat.log p d : ℚ) := by
  let T : Fin 1 → Mat d := fun _ => W
  have notnil : ¬ IsNilpotent W :=
    (SpectralWords.lower_coefficient_iff W).1 ⟨d-k, by omega, nz⟩
  have live : ¬ ∀ u : List (Fin 1), u.length = d → (u.map T).prod = 0 := by
    intro h
    exact notnil ⟨d, by simpa [T] using h (List.replicate d 0) (by simp)⟩
  obtain ⟨f, _, _, Q, B, chart, survives⟩ :=
    SpectralEndpoint.EndpointChart.source_endpoint_chart T p 1 (by decide) (fun _ => 0) live
  let F := RateField p 1 f
  let v := valuation p F
  let O := Switching.integers v
  let emb := Rat.castHom F
  let g : F := rateUnit p 1 (by decide) f 0
  have cost : v g = (f : WithTop ℚ) := by
    simpa [g,v,F] using rateUnit_value p 1 (by decide) f 0
  have coord (a : Fin 1) : (B a).map (algebraMap O F) =
      Q.val * (g • (T a).map emb) * Q.inv := chart a
  have slack : 0 ≤ (padicValRat p (W.charpoly.coeff (d-k)) : ℚ) + k*f := by
    have h := SpectralEndpoint.coefficient_slack v emb p (valuation_rational p F) T B
      (fun _ => g) (fun _ => f) (fun _ => cost) Q coord [0] k kd (by simpa [T] using nz)
    simpa [T] using h.1
  have residual : ¬ IsNilpotent ((B 0).map (IsLocalRing.residue O)) := by
    rintro ⟨m, hm⟩
    apply survives
    refine ⟨m, fun u hu => ?_⟩
    rw [singleton_product]
    exact pow_eq_zero_of_le hu hm
  obtain ⟨j, jpos, jd, upper⟩ := MatrixNewton.Valuation.ramified_trace_window p 1 f (B 0) residual N
  let z := (W^(N*j)).trace
  have equality : (((B 0).map (Switching.integers v).subtype)^(N*j)).trace =
      g^(N*j) * emb z := by
    change (((B 0).map (algebraMap O F))^(N*j)).trace = _
    rw [coord]
    exact conjugated_trace emb Q g W _
  change v (((B 0).map (Switching.integers v).subtype)^(N*j)).trace ≤ ((Nat.log p d : ℚ) : WithTop ℚ) at upper
  rw [equality, v.map_mul, v.map_pow, cost, valuation_rational p F z] at upper
  have zn : z ≠ 0 := by
    intro hz
    simp [hz] at upper
  have vq : Switching.rationalOrder p z = ((padicValRat p z : ℚ) : WithTop ℚ) := if_neg zn
  rw [vq, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at upper
  exact ⟨f, j, slack, jpos, jd, zn, upper⟩

/-- For a charge C/D on one word, an offending integral coefficient order has an
integer numerator gap of at least one over D*k. A trace at N*j violates the same
charge with N = D*d*floor(log_p d)+1. -/
theorem weighted_offending_power (W : Mat d) (p D : ℕ) [Fact p.Prime] (hD : 0 < D)
    (C : ℤ) (k : ℕ) (hk : 0 < k) (kd : k ≤ d) (nz : W.charpoly.coeff (d-k) ≠ 0)
    (broken : (padicValRat p (W.charpoly.coeff (d-k)) : ℚ) < k*((C : ℚ)/D)) :
    let N := D*d*Nat.log p d+1
    ∃ j : ℕ, 0 < j ∧ j ≤ d ∧ (W^(N*j)).trace ≠ 0 ∧
      (padicValRat p (W^(N*j)).trace : ℚ) < ((N*j : ℕ) : ℚ)*((C : ℚ)/D) := by
  let h := Nat.log p d
  let N := D*d*h+1
  let β := padicValRat p (W.charpoly.coeff (d-k))
  obtain ⟨f, j, slack, jp, jd, zn, upper⟩ := scalar_window W p k hk kd nz N
  have den : 0 < (D : ℚ) := by exact_mod_cast hD
  have crossQ : (β : ℚ)*D < (k : ℚ)*C :=
    (lt_div_iff₀ den).mp (by simpa only [mul_div_assoc] using broken)
  have crossZ : β*(D : ℤ) < (k : ℤ)*C := by exact_mod_cast crossQ
  have gap : (β : ℚ)*D+1 ≤ (k : ℚ)*C := by
    exact_mod_cast (show β*(D : ℤ)+1 ≤ (k : ℤ)*C by omega)
  change 0 ≤ (β : ℚ) + k*f at slack
  have cancel : (D : ℚ)*k*((C : ℚ)/D) = k*C := by field_simp; ring
  have kf : 1 ≤ (D : ℚ)*k*(f+(C : ℚ)/D) := by
    nlinarith only [cancel, gap, mul_nonneg den.le slack]
  have positive : 0 < f+(C : ℚ)/D := by
    exact pos_of_mul_pos_right (zero_lt_one.trans_le kf) (mul_nonneg den.le (Nat.cast_nonneg k))
  have df := kf.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show (k : ℚ) ≤ d by exact_mod_cast kd) den.le) positive.le)
  have margin : (h : ℚ) < (N : ℚ)*(f+(C : ℚ)/D) := by
    dsimp [N]
    push_cast
    nlinarith only [positive, mul_le_mul_of_nonneg_right df (Nat.cast_nonneg (α := ℚ) h)]
  have one : (1 : ℚ) ≤ j := by exact_mod_cast jp
  have more : (h : ℚ) < ((N*j : ℕ) : ℚ)*(f+(C : ℚ)/D) := by
    push_cast
    nlinarith only [margin, mul_le_mul_of_nonneg_left one
      (mul_nonneg (Nat.cast_nonneg (α := ℚ) N) positive.le)]
  refine ⟨j, jp, jd, zn, ?_⟩
  change ((N*j : ℕ) : ℚ)*f + _ ≤ (h : ℚ) at upper
  linarith only [upper, more]

/-- A negative characteristic coefficient order finds a negative trace among the stated
powers of the same rational matrix. -/
theorem offending_power (W : Mat d) (p : ℕ) [Fact p.Prime] (k : ℕ)
    (hk : 0 < k) (kd : k ≤ d) (nz : W.charpoly.coeff (d-k) ≠ 0)
    (negative : padicValRat p (W.charpoly.coeff (d-k)) < 0) :
    let N := d * Nat.log p d + 1
    ∃ j : ℕ, 0 < j ∧ j ≤ d ∧ (W^(N*j)).trace ≠ 0 ∧ padicValRat p (W^(N*j)).trace < 0 := by
  have broken : (padicValRat p (W.charpoly.coeff (d-k)) : ℚ) < k*((0 : ℤ) / (1 : ℚ)) := by
    simpa using negative
  simpa using weighted_offending_power W p 1 (by decide) 0 k hk kd nz broken

open private rational_charge from SpectralCertificates.CriticalRate in
private theorem total_charge (D : ℕ) (n : Fin s → ℤ) (w : List (Fin s)) :
    charge (fun a => (n a : ℝ)/D) w = (((total n w : ℚ)/D : ℚ) : ℝ) := by
  simpa using rational_charge D n (fun a => (n a : ℚ)/D) (fun _ => rfl) w

/-- With signed numerators and a positive common denominator D, a genuine violating
trace exists through length d³(D*d*floor(log_p d)+1). The horizon depends on D itself. -/
theorem rational_unbounded_iff_short_trace (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime]
    (hD : 0 < D) (n : Fin s → ℤ) :
    ¬ VectorAdmitted A p (fun a => (n a : ℝ)/D) ↔ ∃ w : List (Fin s), 0 < w.length ∧
      w.length ≤ d^3*(D*d*Nat.log p d+1) ∧ (w.map A).prod.trace ≠ 0 ∧
      (padicValRat p (w.map A).prod.trace : ℚ) < (total n w : ℚ)/D := by
  let q : Fin s → ℝ := fun a => (n a : ℝ)/D
  constructor
  · intro unbounded
    have fail : ¬ SpectralEnvelope.ShortTests A p q := fun tests =>
      unbounded ((SpectralEnvelope.spectral_halfspaces A p q).2 tests)
    unfold SpectralEnvelope.ShortTests at fail
    push_neg at fail
    obtain ⟨w, wp, wb, k, kp, kd, nz, below⟩ := fail
    rw [show charge q w = _ from total_charge D n w] at below
    have broken : (padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℚ) <
        (k : ℚ)*((total n w : ℚ)/D) := by
      have kk : 0 < (k : ℝ) := by exact_mod_cast kp
      have violation := (div_lt_iff₀ kk).mp below
      rw [mul_comm] at violation
      exact_mod_cast violation
    let N := D*d*Nat.log p d+1
    obtain ⟨j, jp, jd, tn, violation⟩ :=
      weighted_offending_power (w.map A).prod p D hD (total n w) k kp kd nz broken
    change (padicValRat p (((w.map A).prod)^(N*j)).trace : ℚ) <
      ((N*j : ℕ) : ℚ)*((total n w : ℚ)/D) at violation
    let u := (List.replicate (N*j) w).flatten
    obtain ⟨length, value⟩ := repeats A w (N*j)
    have posN : 0 < N := Nat.zero_lt_succ _
    refine ⟨u, length ▸ Nat.mul_pos (Nat.mul_pos posN jp) wp, ?_, ?_, ?_⟩
    · calc
        u.length = N*j*w.length := length
        _ ≤ N*d*(d^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ jd) wb
        _ = _ := by dsimp only [N]; ring
    · simpa only [u, value] using tn
    · change _ < (total n (List.replicate (N*j) w).flatten : ℚ)/D
      rw [show (u.map A).prod = _ from value, repeat_total]
      push_cast at violation ⊢
      simpa only [mul_div_assoc, Nat.cast_mul] using violation
  · rintro ⟨w, _, _, nz, bad⟩ bounded
    have safe := bounded_word_charge A p q bounded w nz
    rw [show charge q w = _ from total_charge D n w] at safe
    exact (not_lt_of_ge (by exact_mod_cast safe)) bad

theorem rational_bounded_iff_short_traces (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime]
    (hD : 0 < D) (n : Fin s → ℤ) :
    VectorAdmitted A p (fun a => (n a : ℝ)/D) ↔ ∀ w : List (Fin s), 0 < w.length →
      w.length ≤ d^3*(D*d*Nat.log p d+1) → (w.map A).prod.trace ≠ 0 →
      (total n w : ℚ)/D ≤ (padicValRat p (w.map A).prod.trace : ℚ) := by
  constructor
  · intro h w _ _ nz
    have hw := bounded_word_charge A p _ h w nz
    rw [total_charge] at hw
    exact_mod_cast hw
  · intro test
    by_contra bad
    obtain ⟨w, wp, wb, nz, neg⟩ := (rational_unbounded_iff_short_trace A p D hD n).1 bad
    exact (not_lt_of_ge (test w wp wb nz)) neg

/-- At zero charge the all-prime obstruction is the trace of an actual source word
of length at most d³(d floor(log_p d)+1). -/
theorem unbounded_iff_short_negative_trace (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] :
    ¬ VectorAdmitted A p 0 ↔ ∃ w : List (Fin s), 0 < w.length ∧
      w.length ≤ d^3*(d*Nat.log p d+1) ∧
      (w.map A).prod.trace ≠ 0 ∧ padicValRat p (w.map A).prod.trace < 0 := by
  simpa [total, List.map_const'] using
    rational_unbounded_iff_short_trace A p 1 (by decide) (fun _ => 0)

theorem bounded_iff_short_traces (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] :
    VectorAdmitted A p 0 ↔ ∀ w : List (Fin s), 0 < w.length →
      w.length ≤ d^3*(d*Nat.log p d+1) →
      (w.map A).prod.trace ≠ 0 → 0 ≤ padicValRat p (w.map A).prod.trace := by
  simpa [total, List.map_const'] using
    rational_bounded_iff_short_traces A p 1 (by decide) (fun _ => 0)

open SpectralReduction.ScalarTrace

/-- For the original generator p times the p-dimensional identity, trace detects
the charge 1 + 1/D exactly on the words whose length exceeds D. -/
theorem prime_scalar_trace_violation (p D : ℕ) [Fact p.Prime] (hD : 0 < D)
    (w : List (Fin 1)) :
    ((w.map (primeScalar p)).prod.trace ≠ 0 ∧
      (padicValRat p (w.map (primeScalar p)).prod.trace : ℝ) <
        charge (fun _ : Fin 1 => 1+1/(D : ℝ)) w) ↔ D < w.length := by
  have tr := (prime_scalar_profile p w).2.1
  have nz : (w.map (primeScalar p)).prod.trace ≠ 0 := by
    intro hz
    rw [hz, padicValRat.zero] at tr
    omega
  have den : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  rw [and_iff_right nz, tr]
  simp only [charge, List.map_const', List.sum_replicate, nsmul_eq_mul, Int.cast_add,
    Int.cast_natCast, Int.cast_one, mul_add, mul_one, ← mul_div_assoc, add_lt_add_iff_left,
    lt_div_iff₀ den, one_mul, Nat.cast_lt]

/-- The source rejects the proposed rate, and an actual word attains the least
violating length D+1. All smaller lengths obey the ordinary trace inequality. -/
theorem prime_scalar_first_violation (p D : ℕ) [Fact p.Prime] (hD : 0 < D) :
    let A := primeScalar p
    let q : Fin 1 → ℝ := fun _ => 1+1/(D : ℝ)
    ¬ VectorAdmitted A p q ∧ IsLeast {m : ℕ | ∃ w : List (Fin 1), w.length = m ∧
      (w.map A).prod.trace ≠ 0 ∧ (padicValRat p (w.map A).prod.trace : ℝ) < charge q w}
      (D+1) := by
  let w := List.replicate (D+1) (0 : Fin 1)
  have bad := (prime_scalar_trace_violation p D hD w).2 (by simp [w])
  refine ⟨fun ok => (not_lt_of_ge (bounded_word_charge _ p _ ok w bad.1)) bad.2,
    ⟨w, by simp [w], bad⟩, ?_⟩
  rintro m ⟨u, rfl, violation⟩
  exact (prime_scalar_trace_violation p D hD u).1 violation

/-- Every proposed uniform finite trace horizon passes a rational charge on this
same family which the actual valued matrix products reject. -/
theorem no_uniform_trace_horizon (p H : ℕ) [Fact p.Prime] :
    ∃ D : ℕ, 0 < D ∧
      ¬ VectorAdmitted (primeScalar p) p (fun _ => 1+1/(D : ℝ)) ∧
      ∀ w : List (Fin 1), w.length ≤ H → (w.map (primeScalar p)).prod.trace ≠ 0 →
        charge (fun _ : Fin 1 => 1+1/(D : ℝ)) w ≤
          (padicValRat p (w.map (primeScalar p)).prod.trace : ℝ) := by
  refine ⟨H+1, Nat.succ_pos _, (prime_scalar_first_violation p (H+1) (Nat.succ_pos _)).1,
    fun w short nz => le_of_not_gt fun bad => ?_⟩
  have := (prime_scalar_trace_violation p (H+1) (Nat.succ_pos _) w).1 ⟨nz, bad⟩
  omega

end SpectralCertificates.IntegralTrace
