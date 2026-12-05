import Mathlib

/-!
Core arithmetic and integral-lift lemmas for the winding representation of
three-colouring. The graph cycle basis, Smith compilation, Bellman--Ford,
minimum cut and fixed-integer-dimension complexity transfer are separate
written/executable obligations; these lemmas do not assert their formalization.
-/
namespace SpectralCertificates.ColorWinding

-- Exact consequences of short cycles, in the two relevant arithmetics.
theorem triangle_sign : ∀ a b c : ZMod 3,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → (a+b+c=0 ↔ a=b ∧ b=c) := by decide

theorem pair_nonzero_shift : ∀ a b c : ZMod 3,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → a-b=c → a = -c ∧ b=c := by
  intro a b c ha hb hc h
  have hs : a + (-b) + (-c) = 0 := by
    calc
      a + (-b) + (-c) = (a-b)-c := by ring
      _ = 0 := by rw [h, sub_self]
  obtain ⟨h₁,h₂⟩ := (triangle_sign a (-b) (-c) ha
    (neg_ne_zero.mpr hb) (neg_ne_zero.mpr hc)).mp hs
  exact ⟨h₁.trans h₂, neg_injective h₂⟩

theorem four_winding_zero (a b c d : ℤ)
    (ha : a=1 ∨ a=-1) (hb : b=1 ∨ b=-1)
    (hc : c=1 ∨ c=-1) (hd : d=1 ∨ d=-1)
    (h : 3 ∣ a+b+c+d) : a+b+c+d=0 := by
  obtain ⟨k,hk⟩ := h
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    rcases hc with hc|hc <;> rcases hd with hd|hd <;> omega

theorem crt_winding (t p : ℤ) :
    (3 ∣ t ∧ 2 ∣ t-p) ↔ 6 ∣ t-3*p := by omega

-- Every integral difference bound survives coordinatewise flooring.
theorem floor_difference (x y : ℝ) (k : ℤ)
    (h : x ≤ y + (k : ℝ)) : Int.floor x ≤ Int.floor y + k := by
  have hx : (Int.floor x : ℝ) ≤ x := Int.floor_le x
  have hy : y < (Int.floor y : ℝ) + 1 := Int.lt_floor_add_one y
  have hz : (Int.floor x : ℝ) < (Int.floor y : ℝ) + (k : ℝ) + 1 := by linarith
  have hz' : Int.floor x < Int.floor y + k + 1 := by exact_mod_cast hz
  omega

theorem odd_interval_round (b : ℤ) (hb : b % 2 = 1) (x y : ℝ)
    (hlo : -1 ≤ (b : ℝ)+2*(y-x)) (hhi : (b : ℝ)+2*(y-x) ≤ 1) :
    b+2*(Int.floor y-Int.floor x) = -1 ∨ b+2*(Int.floor y-Int.floor x)=1 := by
  let k : ℤ := b/2
  have hk : b=2*k+1 := by dsimp [k]; omega
  have hk' : (b : ℝ)=2*(k : ℝ)+1 := by exact_mod_cast hk
  have hu : y ≤ x + ((-k : ℤ) : ℝ) := by push_cast; linarith
  have hl : x ≤ y + ((k+1 : ℤ) : ℝ) := by push_cast; linarith
  have h1 := floor_difference y x (-k) hu
  have h2 := floor_difference x y (k+1) hl
  omega

-- The whole fixed-period fibre is integral, with no bound on its graph size.
-- b already includes the actual chord offsets and tree-parity correction.
theorem integral_fibre {V E : Type*} (u v : E → V) (b : E → ℤ)
    (hodd : ∀ e, b e % 2 = 1) :
    (∃ q : V → ℝ, ∀ e,
      -1 ≤ (b e : ℝ)+2*(q (v e)-q (u e)) ∧
      (b e : ℝ)+2*(q (v e)-q (u e)) ≤ 1) ↔
    (∃ q : V → ℤ, ∀ e,
      b e+2*(q (v e)-q (u e)) = -1 ∨
      b e+2*(q (v e)-q (u e)) = 1) := by
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨fun a => Int.floor (q a), fun e =>
      odd_interval_round (b e) (hodd e) (q (u e)) (q (v e)) (hq e).1 (hq e).2⟩
  · rintro ⟨q,hq⟩
    refine ⟨fun a => (q a : ℝ), fun e => ?_⟩
    rcases hq e with he|he
    · have he' : (b e : ℝ)+2*((q (v e) : ℝ)-(q (u e) : ℝ)) = -1 := by exact_mod_cast he
      constructor <;> linarith
    · have he' : (b e : ℝ)+2*((q (v e) : ℝ)-(q (u e) : ℝ)) = 1 := by exact_mod_cast he
      constructor <;> linarith

-- The elementary local proof is uniform over arbitrary source graphs.
-- Increasing all coordinates below the target by one preserves feasibility.
def upward {V : Type*} (p q : V → ℤ) (v : V) : ℤ :=
  if p v < q v then p v+1 else p v

def downward {V : Type*} (p q : V → ℤ) (v : V) : ℤ :=
  if q v < p v then p v-1 else p v

theorem upward_feasible {V : Type*} (p q : V → ℤ) (u v : V) (c : ℤ)
    (hp : p v ≤ p u+c) (hq : q v ≤ q u+c) :
    upward p q v ≤ upward p q u+c := by
  unfold upward
  split_ifs <;> omega

theorem downward_feasible {V : Type*} (p q : V → ℤ) (u v : V) (c : ℤ)
    (hp : p v ≤ p u+c) (hq : q v ≤ q u+c) :
    downward p q v ≤ downward p q u+c := by
  unfold downward
  split_ifs <;> omega

-- Exact threshold implication representation, used for arbitrary unary
-- costs and optimal correlated repairs by minimum cut.
theorem threshold_gap (a b c : ℤ) :
    a ≤ b+c ↔ ∀ k : ℤ, k ≤ a → k-c ≤ b := by
  constructor
  · intro h k hk; omega
  · intro h; have := h a le_rfl; omega

#print axioms triangle_sign
#print axioms pair_nonzero_shift
#print axioms four_winding_zero
#print axioms crt_winding
#print axioms floor_difference
#print axioms odd_interval_round
#print axioms integral_fibre
#print axioms upward_feasible
#print axioms downward_feasible
#print axioms threshold_gap
end SpectralCertificates.ColorWinding
