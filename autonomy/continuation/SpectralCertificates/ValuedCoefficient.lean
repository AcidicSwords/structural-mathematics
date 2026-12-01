import SpectralCertificates.SpectralReduction

namespace SpectralCertificates.SpectralRates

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

private theorem common_scale {α : Type*} [Finite α] (r : α → ℚ) :
    ∃ (D : ℕ) (n : α → ℤ), 0 < D ∧ ∀ a, r a = (n a : ℚ)/D := by
  obtain ⟨m,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) r
  choose z hz using h
  let b : ℤ := m.val
  have bn : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp m.property
  have positive : 0 < b*b := mul_self_pos.mpr bn
  refine ⟨(b*b).toNat, fun a => b*z a, by omega, fun a => ?_⟩
  have hcast : ((b*b).toNat : ℚ) = (b:ℚ)*b := by
    exact_mod_cast (Int.toNat_of_nonneg positive.le)
  rw [hcast]
  have nonzero : (b:ℚ) ≠ 0 := by exact_mod_cast bn
  apply (eq_div_iff (mul_ne_zero nonzero nonzero)).2
  have mult : (z a : ℚ) = (b : ℚ) * r a := by simpa [zsmul_eq_mul,b] using hz a
  push_cast
  rw [mult]
  ring

private theorem rate_charge (D : ℕ) (n : Fin s → ℤ) (r : Fin s → ℚ)
    (hr : ∀ a, r a = (n a : ℚ)/D) (w : List (Fin s)) :
    CriticalRate.charge (fun a => (r a : ℝ)) w = (((CriticalRate.total n w : ℚ)/D : ℚ) : ℝ) := by
  induction w with
  | nil => simp [CriticalRate.charge,CriticalRate.total]
  | cons a w ih =>
    change (r a : ℝ) + CriticalRate.charge _ w = (((n a + CriticalRate.total n w : ℤ) : ℚ)/D : ℚ)
    rw [ih,hr]
    push_cast
    ring

end SpectralCertificates.SpectralRates
