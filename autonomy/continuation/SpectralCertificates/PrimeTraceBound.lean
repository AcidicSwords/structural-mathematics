import SpectralCertificates.SpectralReduction
import SpectralCertificates.MatrixNewton

/-! The logarithmic loss in the all-prime power-trace observation of SC.04. -/

namespace SpectralCertificates.PrimeTraceBound

open Matrix

variable {K : Type*} [Field K] {d : ℕ}
variable (v : AddValuation K (WithTop ℚ)) (p : ℕ) [Fact p.Prime]
local notation "O" => Switching.integers v

private theorem natural_order (ι : ℚ →+* K) (hi : ∀ q, v (ι q) = Switching.rationalOrder p q)
    (k : ℕ) (hk : 0 < k) :
    v ((Switching.integers v).subtype (k : O)) = ((padicValNat p k : ℚ) : WithTop ℚ) := by
  rw [map_natCast, ← map_natCast ι, hi]
  have nz : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  change (if (k : ℚ) = 0 then ⊤ else ((padicValRat p (k : ℚ) : ℚ) : WithTop ℚ)) = _
  rw [if_neg nz, padicValRat.of_nat]
  norm_cast

/-- A residual nonnilpotent integral matrix has a power, of exponent between one
and its dimension, whose actual trace has normalized order at most floor(log_p d). -/
theorem small_power_trace (ι : ℚ →+* K)
    (hi : ∀ q, v (ι q) = Switching.rationalOrder p q) (B : Matrix (Fin d) (Fin d) O)
    (live : ¬ IsNilpotent (B.map (IsLocalRing.residue O))) :
    ∃ j : ℕ, 0 < j ∧ j ≤ d ∧
      v (((B^j).trace : O) : K) ≤ ((Nat.log p d : ℚ) : WithTop ℚ) := by
  classical
  let emb := (Switching.integers v).subtype
  let res := IsLocalRing.residue O
  obtain ⟨e, he, unit⟩ := (SpectralWords.lower_coefficient_iff (B.map res)).2 live
  rw [Matrix.charpoly_map, Polynomial.coeff_map] at unit
  let k := d-e
  have hk : 0 < k := Nat.sub_pos_of_lt he
  have kd : k ≤ d := Nat.sub_le _ _
  have cval : v (emb (B.charpoly.coeff (d-k))) = 0 := by
    rw [show d-k = e by dsimp [k]; omega]
    apply le_antisymm _ (B.charpoly.coeff e).property
    apply le_of_not_gt
    intro pos
    have mx : B.charpoly.coeff e ∈ IsLocalRing.maximalIdeal O ↔
        0 < v (emb (B.charpoly.coeff e)) := v.toValuation.mem_maximalIdeal_iff
    exact unit ((Ideal.Quotient.eq_zero_iff_mem).mpr (mx.mpr pos))
  by_contra! allLarge
  have sumLarge : ((Nat.log p d : ℚ) : WithTop ℚ) < v (emb ((k : O) * B.charpoly.coeff (d-k))) := by
    rw [MatrixNewton.coefficient_trace_sum B k kd, map_neg, v.map_neg, map_sum]
    apply v.map_lt_sum (by simp)
    intro j hj
    have hit := allLarge (k-j) (Nat.sub_pos_of_lt (Finset.mem_range.mp hj)) ((Nat.sub_le ..).trans kd)
    rw [map_mul, v.map_mul]
    exact hit.trans_le (le_add_of_nonneg_left (B.charpoly.coeff (d-j)).property)
  rw [map_mul, v.map_mul, cval, add_zero, natural_order v p ι hi k hk, WithTop.coe_lt_coe] at sumLarge
  have cap : padicValNat p k ≤ Nat.log p d :=
    (padicValNat_le_nat_log k).trans (Nat.log_mono_right kd)
  exact (not_lt_of_ge (by exact_mod_cast cap)) sumLarge

private theorem trace_in_field (B : Matrix (Fin d) (Fin d) O) (N j : ℕ) :
    (((((B^N)^j).trace : O) : K)) =
      ((B.map (Switching.integers v).subtype)^(N*j)).trace := by
  let f := (Switching.integers v).subtype
  change f (((B^N)^j).trace) = _
  rw [← pow_mul, AddMonoidHom.map_trace]
  exact congrArg Matrix.trace (map_pow (f.mapMatrix : Matrix (Fin d) (Fin d) O →+*
    Matrix (Fin d) (Fin d) K) B (N*j))

private theorem residual_power (B : Matrix (Fin d) (Fin d) O)
    (live : ¬ IsNilpotent (B.map (IsLocalRing.residue O))) (N : ℕ) :
    ¬ IsNilpotent ((B^N).map (IsLocalRing.residue O)) := by
  let res := IsLocalRing.residue O
  change ¬ IsNilpotent (res.mapMatrix (B^N))
  rw [map_pow]
  rintro ⟨j, hj⟩
  exact live ⟨N*j, (pow_mul _ _ _).trans hj⟩

/-- The same window applies starting at any power whose image is nonnilpotent.
The trace is taken in the ambient valued field on the actual power N*j. -/
theorem power_trace_window (ι : ℚ →+* K)
    (hi : ∀ q, v (ι q) = Switching.rationalOrder p q) (B : Matrix (Fin d) (Fin d) O)
    (N : ℕ) (live : ¬ IsNilpotent ((B^N).map (IsLocalRing.residue O))) :
    ∃ j : ℕ, 0 < j ∧ j ≤ d ∧
      v (((B.map (Switching.integers v).subtype)^(N*j)).trace) ≤ ((Nat.log p d : ℚ) : WithTop ℚ) := by
  obtain ⟨j, hj, hd, order⟩ := small_power_trace v p ι hi (B^N) live
  exact ⟨j, hj, hd, (trace_in_field v B N j) ▸ order⟩

open RamifiedValuation in
/-- In the ramified field used by the source normalization, the bound holds at every N
whenever the original residual matrix is nonnilpotent, with no extra field assumptions. -/
theorem ramified_trace_window (D : ℕ) (t : ℚ)
    (B : Matrix (Fin d) (Fin d) (Switching.integers (valuation p (RateField p D t))))
    (live : ¬ IsNilpotent (B.map (IsLocalRing.residue (Switching.integers (valuation p (RateField p D t))))))
    (N : ℕ) :
    let F := RateField p D t
    let u := valuation p F
    ∃ j : ℕ, 0 < j ∧ j ≤ d ∧
      u (((B.map (Switching.integers u).subtype)^(N*j)).trace) ≤ ((Nat.log p d : ℚ) : WithTop ℚ) := by
  let F := RateField p D t
  exact power_trace_window (valuation p F) p (Rat.castHom F) (valuation_rational p F) B N
    (residual_power (valuation p F) B live N)

end SpectralCertificates.PrimeTraceBound
