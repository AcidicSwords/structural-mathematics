import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Digits
import Mathlib.Tactic

/-! The signed-circuit identity reduction of IG.09 uses the actual rational polynomial after
substitution. A bounded exponent has a unique image and its coefficient survives unchanged. -/

namespace SpectralCertificates.KroneckerIdentity

open scoped BigOperators
open Polynomial

/-- The least-significant digit is the exponent of the first input variable. -/
def encodeDigits {d : ℕ} (B : ℕ) (v : Fin d → ℕ) : ℕ :=
  ∑ i, B ^ i.val * v i

private theorem encode_eq_ofDigits {d : ℕ} (B : ℕ) (v : Fin d → ℕ) :
    encodeDigits B v = Nat.ofDigits B (List.ofFn v) := by
  induction d with
  | zero => simp [encodeDigits]
  | succ d ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ← ih]
    unfold encodeDigits
    rw [Fin.sum_univ_succ]
    simp [pow_succ', Finset.mul_sum, Nat.mul_assoc]

/-- Fixed-length base-`B` words with digits below `B` encode injectively, including length zero. -/
theorem encode_injective {B d : ℕ} (hB : 1 < B) {u v : Fin d → ℕ}
    (hu : ∀ i, u i < B) (hv : ∀ i, v i < B) :
    encodeDigits B u = encodeDigits B v ↔ u = v := by
  refine ⟨fun h => ?_, congrArg _⟩
  apply List.ofFn_injective
  exact Nat.ofDigits_inj_of_len_eq hB (by simp) (List.forall_mem_ofFn_iff.mpr hu)
    (List.forall_mem_ofFn_iff.mpr hv) (by simpa only [encode_eq_ofDigits] using h)

theorem encode_lt {B d : ℕ} (hB : 1 < B) {v : Fin d → ℕ} (hv : ∀ i, v i < B) :
    encodeDigits B v < B ^ d := by
  rw [encode_eq_ofDigits]
  simpa using Nat.ofDigits_lt_base_pow_length hB (List.forall_mem_ofFn_iff.mpr hv)

def base (D : ℕ) : ℕ := max 2 (D + 1)

def Bounded {d : ℕ} (D : ℕ) (P : MvPolynomial (Fin d) ℚ) : Prop :=
  ∀ α ∈ P.support, ∀ i, α i ≤ D

noncomputable def substitute {d : ℕ} (B : ℕ) :
    MvPolynomial (Fin d) ℚ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom C (fun i => X ^ (B ^ i.val))

/-- The circuit leaf substitution preserves its rational coefficient and encodes its exponent. -/
theorem substitute_monomial {d : ℕ} (B : ℕ) (α : Fin d →₀ ℕ) (c : ℚ) :
    substitute B (MvPolynomial.monomial α c) = monomial (encodeDigits B α) c := by
  unfold substitute
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, C_mul_X_pow_eq_monomial]
  rfl

private theorem coeff_sum {d : ℕ} (P : MvPolynomial (Fin d) ℚ) (B k : ℕ) :
    (substitute B P).coeff k = ∑ α ∈ P.support,
      if encodeDigits B α = k then MvPolynomial.coeff α P else 0 := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  simp only [substitute_monomial, finset_sum_coeff, coeff_monomial]

private theorem valid_digit {D n : ℕ} (h : n ≤ D) : n < base D :=
  (Nat.lt_succ_of_le h).trans_le (le_max_right _ _)

private theorem valid_base (D : ℕ) : 1 < base D := lt_of_lt_of_le (by decide : 1 < 2)
  (le_max_left _ _)

/-- A coefficient query on the entire source box is preserved, even at absent monomials. -/
theorem substitute_coefficient {d D : ℕ} (P : MvPolynomial (Fin d) ℚ) (hP : Bounded D P)
    (β : Fin d →₀ ℕ) (hβ : ∀ i, β i ≤ D) :
    (substitute (base D) P).coeff (encodeDigits (base D) β) = MvPolynomial.coeff β P := by
  classical
  rw [coeff_sum]
  have uniq : ∀ α ∈ P.support, encodeDigits (base D) α = encodeDigits (base D) β ↔ α = β := by
    intro α hα
    rw [encode_injective (valid_base D) (fun i => valid_digit (hP α hα i))
      (fun i => valid_digit (hβ i))]
    exact DFunLike.coe_fn_eq
  calc
    _ = ∑ α ∈ P.support, if α = β then MvPolynomial.coeff α P else 0 := by
      exact Finset.sum_congr rfl (fun α hα => if_congr (uniq α hα) rfl rfl)
    _ = _ := by
      by_cases h : β ∈ P.support
      · simp [h]
      · simp [h, not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr h)]

/-- The transformed polynomial has no terms of degree `B^d` or greater. -/
theorem substitute_coeff_zero {d D : ℕ} (P : MvPolynomial (Fin d) ℚ) (hP : Bounded D P)
    (k : ℕ) (hk : base D ^ d ≤ k) : (substitute (base D) P).coeff k = 0 := by
  classical
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro α hα
  exact if_neg ((encode_lt (valid_base D) (fun i => valid_digit (hP α hα i))).trans_le hk).ne

/-- The actual univariate support is exactly the encoded support of the signed input polynomial. -/
theorem substitute_support {d D : ℕ} (P : MvPolynomial (Fin d) ℚ) (hP : Bounded D P) :
    (substitute (base D) P).support =
      P.support.image (fun α : Fin d →₀ ℕ => encodeDigits (base D) α) := by
  classical
  ext k
  rw [Polynomial.mem_support_iff, Finset.mem_image]
  constructor
  · intro hk
    by_contra hn
    apply hk
    rw [coeff_sum]
    exact Finset.sum_eq_zero (fun α hα => if_neg (fun he => hn ⟨α, hα, he⟩))
  · rintro ⟨α, hα, rfl⟩
    rw [substitute_coefficient P hP α (hP α hα)]
    exact MvPolynomial.mem_support_iff.mp hα

theorem substitute_eq_zero_iff {d D : ℕ} (P : MvPolynomial (Fin d) ℚ) (hP : Bounded D P) :
    substitute (base D) P = 0 ↔ P = 0 := by
  rw [← Polynomial.support_eq_empty, substitute_support P hP, Finset.image_eq_empty,
    MvPolynomial.support_eq_empty]

/-- Append a monic term at the first exponent outside the encoded box. -/
noncomputable def guarded {d : ℕ} (D : ℕ) (P : MvPolynomial (Fin d) ℚ) : Polynomial ℚ :=
  X ^ (base D ^ d) + substitute (base D) P

/-- The order at zero of the nonzero guarded polynomial solves identity testing, with strict
inequality for every nonzero input. The sentinel persists in dimension zero as well. -/
theorem guarded_order_test {d D : ℕ} (P : MvPolynomial (Fin d) ℚ) (hP : Bounded D P) :
    (guarded D P).coeff (base D ^ d) = 1 ∧ guarded D P ≠ 0 ∧
    ((guarded D P).rootMultiplicity 0 = base D ^ d ↔ P = 0) ∧
    ((guarded D P).rootMultiplicity 0 < base D ^ d ↔ P ≠ 0) := by
  classical
  have sentinel : (guarded D P).coeff (base D ^ d) = 1 := by
    simp [guarded, substitute_coeff_zero P hP _ le_rfl]
  refine ⟨sentinel, fun h => ?_, ?_⟩
  · simp [h] at sentinel
  rw [rootMultiplicity_eq_natTrailingDegree']
  by_cases hz : P = 0
  · subst P
    simp [guarded, natTrailingDegree_X_pow]
  · obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hz
    have low := encode_lt (valid_base D) (fun i => valid_digit (hP α hα i))
    have hc : (guarded D P).coeff (encodeDigits (base D) α) ≠ 0 := by
      simpa [guarded, coeff_X_pow, low.ne, substitute_coefficient P hP α (hP α hα)] using
        MvPolynomial.mem_support_iff.mp hα
    have hstrict := lt_of_le_of_lt (natTrailingDegree_le_of_ne_zero hc) low
    simp [hz, hstrict, hstrict.ne]

/-- Without the digit bound a nonzero polynomial can disappear under substitution. -/
theorem unbounded_digit_collision :
    let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
    P ≠ 0 ∧ substitute 2 P = 0 ∧ ¬ Bounded 1 P := by
  dsimp only
  let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
  change P ≠ 0 ∧ substitute 2 P = 0 ∧ ¬ Bounded 1 P
  have nz : P ≠ 0 := by
    intro h
    have eq := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (2:ℚ) else 1)) h
    norm_num [P] at eq
  have vanishes : substitute 2 P = 0 := by simp [P, substitute]
  exact ⟨nz, vanishes, fun bound => nz ((substitute_eq_zero_iff P bound).mp vanishes)⟩

end SpectralCertificates.KroneckerIdentity
