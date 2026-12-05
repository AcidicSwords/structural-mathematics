import Mathlib

/-! Finite-angle sign choices and observed coefficients on the joint projector fibre. -/

namespace QuantumCompetition.ProjectiveGauge

set_option maxRecDepth 10000

/-- Rotate or reflect a dyadic seven-bit angle according to its three tip signs. -/
def turn (w : BitVec 7) (incoming left right : Bool) : BitVec 7 :=
  (if left != right then -w else w) + (if incoming != left then 64 else 0)

/-- All seven coordinates of an equivalent active word are affine in the sign bits. -/
theorem turn_affine (w : BitVec 7) (incoming left right : Bool) :
    turn w incoming left right =
      w ^^^ (if left != right then w ^^^ (-w) else 0) ^^^
          (if incoming != left then 64 else 0) := by
  cases incoming <;> cases left <;> cases right <;> simp [turn] <;> revert w <;> decide

/-- Independent changes of signs compose by coordinatewise XOR. -/
theorem turn_compose (w : BitVec 7) (s l r a b c : Bool) :
    turn (turn w s l r) a b c = turn w (s != a) (l != b) (r != c) := by
  cases s <;> cases l <;> cases r <;> cases a <;> cases b <;> cases c <;>
    simp [turn] <;> revert w <;> decide

/-- Cycle data determine precisely the linear observations that annihilate its kernel. -/
theorem obs_iff_kernel {K V W Z : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] (T : V →ₗ[K] W) (f : V →ₗ[K] Z) :
    (∀ x y, T x = T y → f x = f y) ↔ LinearMap.ker T ≤ LinearMap.ker f := by
  constructor
  · intro h v hv
    exact (h v 0 (by simpa using hv)).trans (map_zero f)
  · intro h x y hxy
    have h₀ : x-y ∈ LinearMap.ker T := by
      change T (x-y) = 0
      simp [hxy]
    have hf := h h₀
    change f (x-y) = 0 at hf
    simpa only [map_sub, sub_eq_zero] using hf

#print axioms turn_affine
#print axioms turn_compose
#print axioms obs_iff_kernel
end QuantumCompetition.ProjectiveGauge
