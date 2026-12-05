import Mathlib

namespace SpectralCertificates.ColorIntegralFrame

-- The finite algebra below verifies arbitrary-dimensional acquired frames.
-- It does not claim to formalize graphic-matroid recognition or LP runtime.

def rooted {I R : Type*} [Zero R] (x : I → R) : Option I → R
  | none => 0
  | some i => x i

lemma compose_eval {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    (a : I → R) (U : I → J → R) (x : J → R) :
    (∑ i, a i * (∑ j, U i j * x j)) =
      ∑ j, (∑ i, a i * U i j) * x j := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma indicator_eval {I R : Type*} [Fintype I] [DecidableEq I] [Ring R]
    (x : I → R) (v : Option I) :
    (∑ j, (if v = some j then (1 : R) else 0) * x j) = rooted x v := by
  classical
  cases v with
  | none => simp [rooted]
  | some i => simp [rooted, eq_comm]

lemma difference_eval {I R : Type*} [Fintype I] [DecidableEq I] [Ring R]
    (x : I → R) (u v : Option I) :
    (∑ j, ((if v = some j then (1 : R) else 0) -
      (if u = some j then (1 : R) else 0)) * x j) = rooted x v - rooted x u := by
  simp only [sub_mul, Finset.sum_sub_distrib, indicator_eval]

lemma floor_difference (x y : ℝ) (k : ℤ)
    (h : x ≤ y + (k : ℝ)) : Int.floor x ≤ Int.floor y + k := by
  have hx : (Int.floor x : ℝ) ≤ x := Int.floor_le x
  have hy : y < (Int.floor y : ℝ) + 1 := Int.lt_floor_add_one y
  have hz : (Int.floor x : ℝ) < (Int.floor y : ℝ) + (k : ℝ) + 1 := by linarith
  have hz' : Int.floor x < Int.floor y + k + 1 := by exact_mod_cast hz
  omega

lemma rooted_floor {I : Type*} (x : I → ℝ) (v : Option I) :
    rooted (fun i => Int.floor (x i)) v = Int.floor (rooted x v) := by
  cases v <;> simp [rooted]

-- A complete algebraic integrality theorem for a supplied unimodular frame.
-- Both the forward and inverse integer matrices are checked by identities.
theorem integral_difference_frame {I E : Type*} [Fintype I] [DecidableEq I]
    (A : E → I → ℤ) (U V : I → I → ℤ) (b : E → ℤ)
    (u v : E → Option I)
    (hinv : ∀ i j, (∑ k, U i k * V k j) = if i=j then 1 else 0)
    (hrow : ∀ e j, (∑ i, A e i * U i j) =
      (if v e = some j then 1 else 0) - (if u e = some j then 1 else 0)) :
    (∃ x : I → ℝ, ∀ e, (∑ i, (A e i : ℝ) * x i) ≤ (b e : ℝ)) ↔
    (∃ z : I → ℤ, ∀ e, (∑ i, A e i * z i) ≤ b e) := by
  classical
  constructor
  · rintro ⟨x,hx⟩
    let y : I → ℝ := fun i => ∑ j, (V i j : ℝ) * x j
    have hinvR (i j : I) : (∑ k, (U i k : ℝ) * (V k j : ℝ)) =
        if i=j then 1 else 0 := by
      have h := congrArg (fun a : ℤ => (a : ℝ)) (hinv i j)
      push_cast at h
      simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero] using h
    have hy (i : I) : (∑ j, (U i j : ℝ) * y j) = x i := by
      dsimp [y]
      rw [compose_eval]
      simp [hinvR, eq_comm]
    have hrowR (e : E) (j : I) : (∑ i, (A e i : ℝ)*(U i j : ℝ)) =
        (if v e = some j then 1 else 0) - (if u e = some j then 1 else 0) := by
      have h := congrArg (fun a : ℤ => (a : ℝ)) (hrow e j)
      push_cast at h
      simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero] using h
    have hdiff (e : E) : rooted y (v e) - rooted y (u e) ≤ (b e : ℝ) := by
      calc
        rooted y (v e) - rooted y (u e) =
            ∑ j, ((if v e = some j then (1:ℝ) else 0) -
              (if u e = some j then 1 else 0))*y j := (difference_eval y (u e) (v e)).symm
        _ = ∑ j, (∑ i, (A e i : ℝ)*(U i j : ℝ))*y j := by simp only [hrowR]
        _ = ∑ i, (A e i : ℝ)*(∑ j, (U i j : ℝ)*y j) := (compose_eval _ _ _).symm
        _ = ∑ i, (A e i : ℝ)*x i := by simp only [hy]
        _ ≤ (b e : ℝ) := hx e
    let w : I → ℤ := fun i => Int.floor (y i)
    refine ⟨fun i => ∑ j, U i j * w j, fun e => ?_⟩
    change (∑ i, A e i * (∑ j, U i j*w j)) ≤ b e
    rw [compose_eval]
    simp only [hrow, difference_eval]
    have hr : rooted y (v e) ≤ rooted y (u e)+(b e : ℝ) := by linarith [hdiff e]
    have h := floor_difference _ _ (b e) hr
    dsimp [w]
    rw [rooted_floor, rooted_floor]
    omega
  · rintro ⟨z,hz⟩
    refine ⟨fun i => (z i : ℝ), fun e => ?_⟩
    have h : ((∑ i, A e i*z i : ℤ) : ℝ) ≤ (b e : ℝ) := Int.cast_le.mpr (hz e)
    push_cast at h
    exact h

-- Integer division cut, at any positive divisor, not just modulus three.
theorem divisor_round (a d z : ℤ) (hd : 0 < d) (h : d*z ≤ a) : z ≤ a/d := by
  have hr : a%d < d := Int.emod_lt_of_pos _ hd
  have ha : d*(a/d)+a%d=a := Int.ediv_add_emod _ _
  by_contra hn
  have hp : 0 ≤ d*(z-a/d-1) := mul_nonneg (le_of_lt hd) (by omega)
  nlinarith

-- A full integer lattice coordinate is forced by its two certified supports.
theorem forced_coordinate (z l u : ℤ) (hl : l ≤ z) (hu : z ≤ u) (h : l=u) : z=l := by omega

-- Algebraic core of a negative-cycle certificate in any acquired coordinates.
theorem cancelling_cuts {I E : Type*} [Fintype I]
    (S : Finset E) (A : E → I → ℤ) (b : E → ℤ)
    (hzero : ∀ i, (∑ e ∈ S, A e i) = 0) (hneg : (∑ e ∈ S, b e) < 0) :
    ¬ ∃ z : I → ℤ, ∀ e ∈ S, (∑ i, A e i*z i) ≤ b e := by
  rintro ⟨z,hz⟩
  have h := Finset.sum_le_sum hz
  have hsum : (∑ e ∈ S, ∑ i, A e i*z i) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hzero, zero_mul, Finset.sum_const_zero]
  rw [hsum] at h
  omega

#print axioms integral_difference_frame
#print axioms divisor_round
#print axioms forced_coordinate
#print axioms cancelling_cuts
end SpectralCertificates.ColorIntegralFrame
