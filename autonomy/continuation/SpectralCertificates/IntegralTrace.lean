import SpectralCertificates.PrimeTraceBound
import SpectralCertificates.SpectralEnvelope

/-! Exact all-prime trace-only test for boundedness at zero charge in SC.04. -/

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

private theorem zero_charge {α : ℕ} (w : List (Fin α)) : charge 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [charge] using ih

/-- A bounded family has integral ordinary trace on every word, regardless of its length. -/
theorem bounded_word_trace (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (bounded : VectorAdmitted A p 0) (w : List (Fin s)) (nz : (w.map A).prod.trace ≠ 0) :
    0 ≤ padicValRat p (w.map A).prod.trace := by
  let W := (w.map A).prod
  let T : Fin 1 → Mat d := fun _ => W
  have subsys : VectorAdmitted T p 0 := by
    obtain ⟨C, bound⟩ := bounded
    refine ⟨C, fun u i j hu => ?_⟩
    let z := (List.replicate u.length w).flatten
    have entries : actual T u i j = actual A z i j := by
      unfold actual z
      rw [singleton_product, (repeats A w u.length).2]
    simpa only [zero_charge, entries] using bound z i j (entries ▸ hu)
  have hd : 0 < d := by
    by_contra! h
    obtain rfl : d = 0 := by omega
    exact nz (by simp [Matrix.trace])
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have c : W.charpoly.coeff (d-1) = -W.trace := by
    simpa using congrArg Neg.neg (Matrix.trace_eq_neg_charpoly_coeff W).symm
  have nonzero : ([0].map T).prod.charpoly.coeff (d-1) ≠ 0 := by simpa [T,c] using nz
  have h := (SpectralEnvelope.spectral_halfspaces T p 0).1 subsys [0] (by simp)
    (by simpa using Nat.one_le_pow 2 d hd) 1 (by decide) hd nonzero
  simpa [T, W, zero_charge, c, padicValRat.neg] using h

private theorem conjugated_trace {F : Type*} [Field F] (emb : ℚ →+* F)
    (Q : (Matrix (Fin d) (Fin d) F)ˣ) (g : F) (W : Mat d) (m : ℕ) :
    ((Q.val * (g • W.map emb) * Q.inv)^m).trace = g^m * emb ((W^m).trace) := by
  change ((((Q : Matrix (Fin d) (Fin d) F) * (g • W.map emb) *
    (↑Q⁻¹ : Matrix (Fin d) (Fin d) F))^m).trace) = _
  rw [Q.conj_pow, Matrix.trace_units_conj, smul_pow, Matrix.trace_smul, smul_eq_mul,
    AddMonoidHom.map_trace]
  congr 2
  exact (map_pow (emb.mapMatrix : Mat d →+* Matrix (Fin d) (Fin d) F) W m).symm

/-- A negative signed characteristic coefficient finds a negative trace among the stated
powers of the same rational matrix. -/
theorem offending_power (W : Mat d) (p : ℕ) [Fact p.Prime] (k : ℕ)
    (hk : 0 < k) (kd : k ≤ d) (nz : W.charpoly.coeff (d-k) ≠ 0)
    (negative : padicValRat p (W.charpoly.coeff (d-k)) < 0) :
    let N := d * Nat.log p d + 1
    ∃ j : ℕ, 0 < j ∧ j ≤ d ∧ (W^(N*j)).trace ≠ 0 ∧ padicValRat p (W^(N*j)).trace < 0 := by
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
  have negOne : (padicValRat p (W.charpoly.coeff (d-k)) : ℚ) ≤ -1 := by
    exact_mod_cast (show padicValRat p (W.charpoly.coeff (d-k)) ≤ -1 by omega)
  have kf : 1 ≤ (k : ℚ)*f := by linarith
  have pos : 0 < f := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) h]
  have df := kf.trans (mul_le_mul_of_nonneg_right (show (k : ℚ) ≤ d by exact_mod_cast kd) pos.le)
  let h := Nat.log p d
  let N := d*h+1
  have margin : (h : ℚ) < (N : ℚ)*f := by
    dsimp [N]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right df (Nat.cast_nonneg (α := ℚ) h)]
  have residual : ¬ IsNilpotent ((B 0).map (IsLocalRing.residue O)) := by
    rintro ⟨m, hm⟩
    apply survives
    refine ⟨m, fun u hu => ?_⟩
    rw [singleton_product]
    exact pow_eq_zero_of_le hu hm
  obtain ⟨j, jpos, jd, upper⟩ := PrimeTraceBound.ramified_trace_window p 1 f (B 0) residual N
  let z := (W^(N*j)).trace
  have equality : (((B 0).map (Switching.integers v).subtype)^(N*j)).trace =
      g^(N*j) * emb z := by
    change (((B 0).map (algebraMap O F))^(N*j)).trace = _
    rw [coord]
    exact conjugated_trace emb Q g W _
  change v (((B 0).map (Switching.integers v).subtype)^(N*j)).trace ≤ ((h : ℚ) : WithTop ℚ) at upper
  rw [equality, v.map_mul, v.map_pow, cost, valuation_rational p F z] at upper
  have zn : z ≠ 0 := by
    intro hz
    simp [hz] at upper
  have vq : Switching.rationalOrder p z = ((padicValRat p z : ℚ) : WithTop ℚ) := if_neg zn
  rw [vq, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at upper
  have jone : (1 : ℚ) ≤ j := by exact_mod_cast jpos
  have larger : (h : ℚ) < ((N*j : ℕ) : ℚ)*f := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left jone (mul_nonneg (Nat.cast_nonneg (α := ℚ) N) pos.le)]
  refine ⟨j, jpos, jd, zn, ?_⟩
  exact_mod_cast (show (padicValRat p z : ℚ) < 0 by linarith)

/-- At zero charge the all-prime obstruction is the trace of an actual source word
of length at most d³(d floor(log_p d)+1). -/
theorem unbounded_iff_short_negative_trace (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] :
    ¬ VectorAdmitted A p 0 ↔ ∃ w : List (Fin s), 0 < w.length ∧
      w.length ≤ d^3*(d*Nat.log p d+1) ∧
      (w.map A).prod.trace ≠ 0 ∧ padicValRat p (w.map A).prod.trace < 0 := by
  constructor
  · intro unbounded
    have fail : ¬ SpectralEnvelope.ShortTests A p 0 := fun tests =>
      unbounded ((SpectralEnvelope.spectral_halfspaces A p 0).2 tests)
    unfold SpectralEnvelope.ShortTests at fail
    push_neg at fail
    obtain ⟨w, wp, wb, k, kp, kd, nz, below⟩ := fail
    rw [zero_charge] at below
    have valneg : padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) < 0 := by
      have kk : 0 < (k : ℝ) := by exact_mod_cast kp
      have vneg := (div_lt_iff₀ kk).mp below
      simpa using vneg
    let N := d*Nat.log p d+1
    obtain ⟨j, jp, jd, traceNZ, neg⟩ := offending_power (w.map A).prod p k kp kd nz valneg
    let u := (List.replicate (N*j) w).flatten
    obtain ⟨length, value⟩ := repeats A w (N*j)
    have posN : 0 < N := Nat.zero_lt_succ _
    refine ⟨u, length ▸ Nat.mul_pos (Nat.mul_pos posN jp) wp, ?_, ?_, ?_⟩
    · calc
        u.length = N*j*w.length := length
        _ ≤ N*d*(d^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ jd) wb
        _ = _ := by dsimp only [N]; ring
    · simpa only [u, value] using traceNZ
    · simpa only [u, value] using neg
  · rintro ⟨w, _, _, nz, neg⟩ bounded
    exact (not_lt_of_ge (bounded_word_trace A p bounded w nz)) neg

theorem bounded_iff_short_traces (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] :
    VectorAdmitted A p 0 ↔ ∀ w : List (Fin s), 0 < w.length →
      w.length ≤ d^3*(d*Nat.log p d+1) →
      (w.map A).prod.trace ≠ 0 → 0 ≤ padicValRat p (w.map A).prod.trace := by
  refine ⟨fun h w _ _ => bounded_word_trace A p h w, fun tests => ?_⟩
  by_contra unbounded
  obtain ⟨w, pos, len, nz, neg⟩ := (unbounded_iff_short_negative_trace A p).1 unbounded
  exact (not_lt_of_ge (tests w pos len nz)) neg

end SpectralCertificates.IntegralTrace
