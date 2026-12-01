import SpectralCertificates.SpectralReduction

/-! A jointly nilpotent reduction in a full integral chart forces a strict improvement
of the original rational critical shift in SC.02. -/

namespace SpectralCertificates.RateImprovement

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

end SpectralCertificates.RateImprovement
