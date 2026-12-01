import SpectralCertificates.SpectralWords
import SpectralCertificates.CriticalRate

/-! Unit coefficients in integral word charts, nilpotent residue gains and the prime-dimensional trace obstruction (SC.02–04). -/

namespace SpectralCertificates.SpectralReduction

open SpectralWords

open Matrix Polynomial
variable {ι K : Type*} [Field K] {d : ℕ}

/-- The coefficient of degree d−k is homogeneous of degree k in the input matrix,
including singular matrices, zero scalars and characteristic dividing k. -/
theorem scaled_coefficient {R : Type*} [CommRing R] [Nontrivial R] (q : R)
    (A : Matrix (Fin d) (Fin d) R) (k : ℕ) (hk : k ≤ d) :
    (q • A).charpoly.coeff (d-k) = A.charpoly.coeff (d-k) * q^k := by
  let f := compRingHom (C q * X)
  have rev : (q • A).charpolyRev = (A.charpolyRev).comp (C q * X) := by
    change _ = f (det (1 - X • A.map C))
    rw [RingHom.map_det,Matrix.charpolyRev]
    congr 1
    change _ = f.mapMatrix (1 - X • A.map C)
    rw [map_sub,map_one]
    congr 1
    apply Matrix.ext
    intro i j
    change X * C (q * A i j) = (X * C (A i j)).comp (C q * X)
    rw [map_mul, mul_comp, X_comp, C_comp]
    ring
  have eq := congrArg (fun P : R[X] => P.coeff k) rev
  have degree (B : Matrix (Fin d) (Fin d) R) : B.charpoly.natDegree = d := by simp
  simpa only [← Matrix.reverse_charpoly, coeff_reverse, degree, revAt_le hk,
    comp_C_mul_X_coeff] using eq

/-- The characteristic polynomial is independent of an invertible matrix chart. -/
private theorem conjugate_charpoly {R : Type*} [CommRing R]
    (Q : (Matrix (Fin d) (Fin d) R)ˣ) (A : Matrix (Fin d) (Fin d) R) :
    (Q.val * A * Q.inv).charpoly = A.charpoly := by
  let f : Matrix (Fin d) (Fin d) R →+* Matrix (Fin d) (Fin d) R[X] := C.mapMatrix
  let U := Units.map f.toMonoidHom Q
  have h : (Q.val * A * Q.inv).charmatrix =
      U.val * A.charmatrix * U.inv := by
    rw [charmatrix, charmatrix]
    change _ - f _ = _ * (_ - f _) * _
    rw [map_mul, map_mul, mul_sub, sub_mul]
    congr 1
    · have central := Matrix.scalar_commute (X : R[X]) (fun _ => Commute.all ..) U.val
      rw [← central.eq, Matrix.mul_assoc, U.val_inv, mul_one]
  change det _ = det _
  rw [h]
  exact Matrix.det_units_conj U A.charmatrix

/-- A characteristic coefficient of the original integral word is a residue unit
exactly when the word survives the complete nilpotence test after reduction. -/
theorem integral_word_coefficient {R : Type*} [CommRing R] (res : R →+* K)
    (A : ι → Matrix (Fin d) (Fin d) R) (w : List ι) :
    (∃ j < d, res (((w.map A).prod).charpoly.coeff j) ≠ 0) ↔
      ¬ IsNilpotent ((w.map (fun a => (A a).map res)).prod) := by
  have word : (w.map (fun a => (A a).map res)).prod = ((w.map A).prod).map res := by
    change _ = res.mapMatrix ((w.map A).prod)
    rw [map_list_prod,List.map_map]
    rfl
  rw [word, ← lower_coefficient_iff, Matrix.charpoly_map]
  simp

/-- An integral invariant chart of the actual scaled letters gives the exact
coefficient identity for every word and every elementary symmetric index. -/
theorem chart_word_coefficient {O : Type*} [CommRing O] (embed : O →+* K)
    (A : ι → Matrix (Fin d) (Fin d) K) (B : ι → Matrix (Fin d) (Fin d) O)
    (q : ι → K) (Q : (Matrix (Fin d) (Fin d) K)ˣ)
    (chart : ∀ a, (B a).map embed = Q.val * (q a • A a) * Q.inv)
    (w : List ι) (k : ℕ) (hk : k ≤ d) :
    embed ((w.map B).prod.charpoly.coeff (d-k)) =
      (w.map A).prod.charpoly.coeff (d-k) * (w.map q).prod^k := by
  let e : Matrix (Fin d) (Fin d) O →+* Matrix (Fin d) (Fin d) K := embed.mapMatrix
  have words : ∀ v : List ι, e ((v.map B).prod) =
      Q.val * ((v.map q).prod • (v.map A).prod) * Q.inv := by
    intro v
    induction v with
    | nil =>
      simp only [List.map_nil, List.prod_nil, map_one, one_smul, mul_one]
      exact Q.val_inv.symm
    | cons a v ih =>
      simp only [List.map_cons,List.prod_cons,map_mul,ih]
      rw [show e (B a) = Q.val * (q a • A a) * Q.inv from chart a]
      simp only [mul_assoc, ← mul_assoc Q.inv Q.val, Q.inv_val, one_mul,
        ← mul_assoc (q a • A a) _, smul_mul_smul_comm]
  calc
    _ = (e ((w.map B).prod)).charpoly.coeff (d-k) := by
      rw [show (e ((w.map B).prod)).charpoly = _ from ((w.map B).prod.charpoly_map embed)]
      simp
    _ = _ := by rw [words,conjugate_charpoly,scaled_coefficient _ _ _ hk]

/-- If every length-m word vanishes after reduction by I, each further block costs
one more power of I in every entry of the actual product. -/
theorem nilpotent_residue_gain {O : Type*} [CommRing O] (I : Ideal O)
    (A : ι → Matrix (Fin d) (Fin d) O) (m : ℕ)
    (vanishes : ∀ u : List ι, u.length = m →
      (u.map (fun a => (A a).map (Ideal.Quotient.mk I))).prod = 0)
    (n : ℕ) (w : List ι) (length : m*n ≤ w.length) (i j : Fin d) :
    (w.map A).prod i j ∈ I^n := by
  induction n generalizing w i with
  | zero => simp
  | succ n ih =>
    have enough : m*n+m ≤ w.length := by simpa [Nat.mul_succ] using length
    have full : m ≤ w.length := by omega
    have firstBlock : ∀ i j : Fin d, ((w.take m).map A).prod i j ∈ I := by
      intro i j
      have hz := vanishes (w.take m) (by simp [List.length_take, min_eq_left full])
      have mapped := map_list_prod ((Ideal.Quotient.mk I).mapMatrix : Matrix (Fin d) (Fin d) O →+*
        Matrix (Fin d) (Fin d) (O ⧸ I)) ((w.take m).map A)
      rw [List.map_map] at mapped
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (congrFun (congrFun (mapped.trans hz) i) j)
    have remain : m*n ≤ (w.drop m).length := by
      simp only [List.length_drop]
      omega
    rw [← List.take_append_drop m w,List.map_append,List.prod_append,Matrix.mul_apply,pow_succ']
    exact (I*I^n).sum_mem fun k _ => Ideal.mul_mem_mul (firstBlock i k) (ih (w.drop m) remain k)

/-- A nonnilpotent residual family yields a unit on a short actual characteristic
coefficient, in exactly the integral chart of the submitted original letters. -/
theorem chart_unit_witness {O : Type*} [CommRing O] [IsLocalRing O] (embed : O →+* K)
    (A : ι → Matrix (Fin d) (Fin d) K) (B : ι → Matrix (Fin d) (Fin d) O)
    (q : ι → K) (Q : (Matrix (Fin d) (Fin d) K)ˣ)
    (chart : ∀ a, (B a).map embed = Q.val * (q a • A a) * Q.inv) :
    (¬ ∃ N : ℕ, ∀ w : List ι, N ≤ w.length →
      (w.map (fun a => (B a).map (IsLocalRing.residue O))).prod = 0) ↔
    ∃ (w : List ι) (k : ℕ) (u : Oˣ), 0 < w.length ∧ w.length ≤ d^2 ∧ 0 < k ∧ k ≤ d ∧
      (u : O) = (w.map B).prod.charpoly.coeff (d-k) ∧
      embed (u : O) = (w.map A).prod.charpoly.coeff (d-k) * (w.map q).prod^k := by
  let R := fun a => (B a).map (IsLocalRing.residue O)
  rw [short_spectral_word R]
  constructor
  · rintro ⟨w,hw,hw',hit⟩
    obtain ⟨j,hj,unit⟩ := (integral_word_coefficient (IsLocalRing.residue O) B w).2
      ((lower_coefficient_iff _).1 hit)
    obtain ⟨u,hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 unit
    have diff : d-(d-j) = j := by omega
    refine ⟨w,d-j,u,hw,hw',by omega,by omega,by simpa [diff] using hu,?_⟩
    rw [hu]
    simpa only [diff] using chart_word_coefficient embed A B q Q chart w (d-j) (by omega)
  · rintro ⟨w,k,u,hw,bound,hk,hd,rep,_⟩
    refine ⟨w,hw,bound,(lower_coefficient_iff _).2 ?_⟩
    apply (integral_word_coefficient (IsLocalRing.residue O) B w).1
    refine ⟨d-k,by omega,?_⟩
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (rep ▸ u.isUnit)

end SpectralCertificates.SpectralReduction

namespace SpectralCertificates.SpectralReduction.ScalarTrace

/-- The one-letter rational system `T = p I_p` from the small-prime trace obstruction. -/
def primeScalar (p : ℕ) : Fin 1 → CriticalRate.Mat p := fun _ => (p : ℚ) • 1

private theorem prime_product (p : ℕ) (w : List (Fin 1)) :
    (w.map (primeScalar p)).prod = (p : ℚ)^w.length • (1 : CriticalRate.Mat p) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    change ((p : ℚ) • (1 : CriticalRate.Mat p)) * (w.map (primeScalar p)).prod = _
    rw [ih, smul_mul_assoc, one_mul, smul_smul, List.length_cons, pow_succ']

theorem prime_scalar_live (p : ℕ) [hp : Fact p.Prime] :
    ¬ ∀ w : List (Fin 1), w.length = p → (w.map (primeScalar p)).prod = 0 := by
  intro h
  let i : Fin p := ⟨0, hp.out.pos⟩
  have eq := congrFun (congrFun (h (List.replicate p 0) (by simp)) i) i
  rw [prime_product] at eq
  have pnz : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  simp [Matrix.smul_apply, Matrix.one_apply, pnz] at eq

private theorem prime_entry (p : ℕ) [hp : Fact p.Prime] (w : List (Fin 1)) (i j : Fin p)
    (nz : CriticalRate.actual (primeScalar p) w i j ≠ 0) :
    padicValRat p (CriticalRate.actual (primeScalar p) w i j) = (w.length : ℤ) := by
  have e : i = j := by
    by_contra ne
    simp [CriticalRate.actual, prime_product, Matrix.smul_apply, Matrix.one_apply, ne] at nz
  subst j
  simp [CriticalRate.actual, prime_product, Matrix.smul_apply, Matrix.one_apply,
    padicValRat.pow (Nat.cast_ne_zero.mpr hp.out.ne_zero), padicValRat.self hp.out.one_lt]

/-- On every actual word, the raw minimum is its length, the full trace order exceeds
it by one, and the determinant order is dimension times length. This includes the empty word. -/
theorem prime_scalar_profile (p : ℕ) [hp : Fact p.Prime] (w : List (Fin 1)) :
    CriticalRate.finiteBeta (primeScalar p) p (prime_scalar_live p) w.length = (w.length : ℤ) ∧
    padicValRat p (Matrix.trace (w.map (primeScalar p)).prod) = (w.length : ℤ) + 1 ∧
    padicValRat p (Matrix.det (w.map (primeScalar p)).prod) = (w.length : ℤ) * p := by
  have ord (n : ℕ) : padicValRat p ((p : ℚ)^n) = (n : ℤ) := by
    rw [padicValRat.pow (Nat.cast_ne_zero.mpr hp.out.ne_zero), padicValRat.self hp.out.one_lt, mul_one]
  obtain ⟨u, i, j, len, nz, earns⟩ :=
    (CriticalRate.beta_attained (primeScalar p) p (prime_scalar_live p) w.length).2.1
  refine ⟨earns.symm.trans ((prime_entry p u i j nz).trans (congrArg Nat.cast len)), ?_, ?_⟩
  · rw [prime_product, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      ← pow_succ, ord, Nat.cast_add, Nat.cast_one]
  · rw [prime_product, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul, ord,
      Nat.cast_mul]

/-- No finite nonempty full trace attains rate one, whereas every normalized determinant does. -/
theorem prime_scalar_trace_gap (p : ℕ) [hp : Fact p.Prime] (w : List (Fin 1)) (hw : 0 < w.length) :
    1 < (padicValRat p (Matrix.trace (w.map (primeScalar p)).prod) : ℚ) / w.length ∧
    (padicValRat p (Matrix.det (w.map (primeScalar p)).prod) : ℚ) / (p * w.length) = 1 := by
  obtain ⟨_, tr, det⟩ := prime_scalar_profile p w
  rw [tr, det]
  push_cast
  have wp : 0 < (w.length : ℚ) := by exact_mod_cast hw
  have pp : 0 < (p : ℚ) := by exact_mod_cast hp.out.pos
  constructor
  · exact (lt_div_iff₀ wp).mpr (by linarith)
  · exact (div_eq_iff (mul_pos pp wp).ne').mpr (by ring)

/-- The source's true common rate is exactly one. -/
theorem prime_scalar_rate (p : ℕ) [hp : Fact p.Prime] (a : ℝ) :
    CriticalRate.CommonRate (primeScalar p) p a ↔ a ≤ 1 := by
  constructor
  · rintro ⟨C, bound⟩
    by_contra! large
    obtain ⟨k, hk⟩ := exists_nat_gt (C / (a-1))
    let i : Fin p := ⟨0, hp.out.pos⟩
    let w : List (Fin 1) := List.replicate k 0
    have nz : CriticalRate.actual (primeScalar p) w i i ≠ 0 := by
      simp [CriticalRate.actual, prime_product, Matrix.smul_apply, Matrix.one_apply, hp.out.ne_zero]
    have b := bound w i i nz
    rw [prime_entry p w i i nz] at b
    simp [w] at b
    have above := (div_lt_iff₀ (sub_pos.mpr large)).mp hk
    linarith
  · intro ha
    refine ⟨0, fun w i j nz => ?_⟩
    rw [prime_entry p w i j nz]
    simpa using mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg w.length)

end SpectralCertificates.SpectralReduction.ScalarTrace
