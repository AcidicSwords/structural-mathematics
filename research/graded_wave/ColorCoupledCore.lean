import Mathlib

/-!
Algebraic kernel of OG.29-34. Independent projected normals cannot absorb
an explicit missing integer generator. Integral decoders lift tight bases.
The signed-potential nearest-rounding lemma holds in arbitrary dimension.
The graph separator, Smith acquisition and fixed-dimension MILP complexity
are separate written theorems, not part of this kernel statement.
-/
namespace SpectralCertificates.ColorCoupledCore

-- The actual relation and a nondivisible coefficient certify nonsaturation
-- after any projection that keeps these rows independent.
theorem projected_missing_generator {I J : Type*} [Fintype I]
    (A : I → J → ℤ) (v : J → ℤ) (c : I → ℤ) (d : ℤ)
    (hrel : ∀ j, d * v j = ∑ i, c i * A i j)
    (hind : ∀ k : I → ℤ, (∀ j, (∑ i, k i * A i j) = 0) → ∀ i, k i = 0)
    (hmiss : ∃ i, ¬ d ∣ c i) :
    ¬ ∃ k : I → ℤ, ∀ j, v j = ∑ i, k i * A i j := by
  rintro ⟨k,hk⟩
  have hz : ∀ j, (∑ i, (c i - d*k i)*A i j) = 0 := by
    intro j
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [← hrel j, ← hk j]
    ring
  obtain ⟨i,hi⟩ := hmiss
  apply hi
  refine ⟨k i, ?_⟩
  exact sub_eq_zero.mp (hind (fun j => c j-d*k j) hz i)

-- Tight rows with an integer left inverse determine integral coordinates.
theorem tight_basis_integer {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : I → J → ℤ) (B : J → I → ℤ)
    (hBA : ∀ j k, (∑ i, B j i * A i k) = if j=k then 1 else 0)
    (x : J → ℚ) (c : I → ℤ)
    (hx : ∀ i, (∑ j, (A i j : ℚ)*x j) = (c i : ℚ)) :
    ∃ y : J → ℤ, ∀ j, (y j : ℚ) = x j := by
  classical
  have hQ (j k : J) : (∑ i, (B j i : ℚ)*(A i k : ℚ)) = if j=k then 1 else 0 := by
    have h := congrArg (fun a : ℤ => (a : ℚ)) (hBA j k)
    push_cast at h
    simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero] using h
  refine ⟨fun j => ∑ i, B j i*c i, fun j => ?_⟩
  calc
    ((∑ i, B j i*c i : ℤ) : ℚ) = ∑ i, (B j i : ℚ)*(c i : ℚ) := by push_cast <;> rfl
    _ = ∑ i, (B j i : ℚ)*(∑ k, (A i k : ℚ)*x k) := by simp only [hx]
    _ = ∑ k, (∑ i, (B j i : ℚ)*(A i k : ℚ))*x k := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = x j := by simp [hQ, eq_comm]

-- h is twice a half-integral point. Round each coordinate towards an actual
-- integer solution z; the latter is used only to prove completeness.
def toward (h z : ℤ) : ℤ := if 2*z ≤ h then h/2 else (h+1)/2

theorem nearest_signed_pair (a b h₁ h₂ z₁ z₂ c : ℤ)
    (ha : a=1 ∨ a=-1) (hb : b=1 ∨ b=-1)
    (hhalf : a*h₁+b*h₂ ≤ 2*c) (hz : a*z₁+b*z₂ ≤ c) :
    a*toward h₁ z₁+b*toward h₂ z₂ ≤ c := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp only [one_mul, neg_one_mul] at hhalf hz ⊢ <;>
    unfold toward <;> split_ifs <;> omega

-- The local proof gives an unbounded simultaneous nearest-rounding theorem.
-- A dummy fixed-zero coordinate permits unary constraints.
theorem signed_nearest_global {V E : Type*} (u v : E → V) (a b c : E → ℤ)
    (ha : ∀ e, a e=1 ∨ a e=-1) (hb : ∀ e, b e=1 ∨ b e=-1)
    (h : V → ℤ)
    (hhalf : ∀ e, a e*h (u e)+b e*h (v e) ≤ 2*c e) :
    (∃ z : V → ℤ, ∀ e, a e*z (u e)+b e*z (v e) ≤ c e) ↔
    (∃ z : V → ℤ, (∀ i, z i=h i/2 ∨ z i=(h i+1)/2) ∧
      ∀ e, a e*z (u e)+b e*z (v e) ≤ c e) := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨fun i => toward (h i) (z i), ?_, fun e => ?_⟩
    · intro i
      by_cases hi : 2*z i ≤ h i <;> simp [toward, hi]
    · exact nearest_signed_pair (a e) (b e) (h (u e)) (h (v e))
        (z (u e)) (z (v e)) (c e) (ha e) (hb e) (hhalf e) (hz e)
  · rintro ⟨z,_,hz⟩
    exact ⟨z,hz⟩

-- In a consistent signed difference graph, the only possible contradictory
-- pair of rounded opposite-sign path bounds is a tight odd pair.
theorem parity_path_obstruction (p q : ℤ) (h : 0 ≤ p+q) :
    (p/2+q/2 < 0) ↔ (p+q=0 ∧ p%2=1) := by omega

-- A source-bound CG cut: the exact multiplier identities imply the
-- rounded bound for every integer point. No numerical rank test is used.
theorem rounded_combination {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (b r : I → ℤ) (a x : J → ℤ) (d c : ℤ)
    (hd : 0 < d) (hr : ∀ i, 0 ≤ r i)
    (hA : ∀ j, d*a j = ∑ i, r i*A i j)
    (hB : (∑ i, r i*b i) < d*(c+1))
    (hx : ∀ i, (∑ j, A i j*x j) ≤ b i) : (∑ j, a j*x j) ≤ c := by
  have h : d*(∑ j, a j*x j) ≤ ∑ i, r i*b i := by
    calc
      d*(∑ j, a j*x j) = ∑ j, (d*a j)*x j := by simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ j, (∑ i, r i*A i j)*x j := by simp only [hA]
      _ = ∑ i, r i*(∑ j, A i j*x j) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ ≤ ∑ i, r i*b i := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i) (hr i))
  by_contra! hn
  have hc : c+1 ≤ ∑ j, a j*x j := by omega
  exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left hc hd.le) h)) hB

#print axioms rounded_combination
#print axioms projected_missing_generator
#print axioms tight_basis_integer
#print axioms nearest_signed_pair
#print axioms signed_nearest_global
#print axioms parity_path_obstruction
end SpectralCertificates.ColorCoupledCore
