import Std

/-! Integer certificates for the strict-record receiver.
No analytic asymptotic or all-source recurrence is assumed or formalized here. -/
namespace SpectralCertificates.RecordGate

/-- For the previous lower-box exit numerator triple a,r,b, the new
pivot 2*D-r clears all ties exactly; D is also the new maximal-port weight. -/
theorem cleared_row (a r b D : Nat) (h : a + r + b = D) (p : 0 < D) :
    a + b + D = 2*D - r ∧ D ≤ 2*D - r ∧
    0 < 2*D - r ∧ 2*a ≤ 2*D-r ∧ 2*D-r ≤ 2*D := by
  omega

/-- Uniqueness of the return-resummed integer response. -/
theorem pivot_unique (D r a x y : Nat) (p : 0 < D) (h : r ≤ D)
    (hx : (2*D-r)*x = a) (hy : (2*D-r)*y = a) : x = y := by
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*D-r) (hx.trans hy.symm)

/-- A new largest source can only go up on one of the two branches.
These factorizations display the odd parts without valuation oracles. -/
theorem positive_center (v : Nat) :
    3*(4*v+1)-1 = 2*(6*v+1) ∧
    3*(4*v+1)+1 = 4*(3*v+1) ∧
    (0 < v → 4*v+1 < 6*v+1 ∧ 3*v+1 < 4*v+1) := by
  omega

theorem negative_center (v : Nat) :
    3*(4*v+3)+1 = 2*(6*v+5) ∧
    3*(4*v+3)-1 = 4*(3*v+2) ∧
    4*v+3 < 6*v+5 ∧ 3*v+2 < 4*v+3 := by
  omega

/-- The ordinary frozen formulas in the two signs. In both cases the indicated
factors after division by 2 and 4 are odd and the old center is retained. -/
theorem frozen_positive (u : Nat) :
    3*(8*u+1)-1 = 2*(12*u+1) ∧ 3*(8*u+1)+1 = 4*(6*u+1) ∧
    (12*u+1)%2=1 ∧ (6*u+1)%2=1 := by
  omega

theorem frozen_negative (u : Nat) (p : 0 < u) :
    3*(8*u-1)+1 = 2*(12*u-1) ∧ 3*(8*u-1)-1 = 4*(6*u-1) ∧
    (12*u-1)%2=1 ∧ (6*u-1)%2=1 := by
  omega

/-- Centered distances until the ordinary gate; the two step equations
are precisely those in frozen_positive and frozen_negative. -/
inductive Ray : Nat → Nat → Nat → Nat → Prop where
  | start (x : Nat) : Ray x x 0 0
  | extend {x y z t A a : Nat} : Ray x y t A →
      (a = 1 ∨ a = 2) → 2^a*z = 3*y → Ray x z (t+1) (A+a)

theorem ray_product {x y t A : Nat} (h : Ray x y t A) :
    2^A * y = 3^t * x := by
  induction h with
  | start => simp
  | @extend y z t A a _ _ step ih =>
    calc
      2^(A+a)*z = 2^A*(2^a*z) := by rw [Nat.pow_add, Nat.mul_assoc]
      _ = 2^A*(3*y) := by rw [step]
      _ = 3*(2^A*y) := by rw [Nat.mul_left_comm]
      _ = 3^(t+1)*x := by
        rw [ih, Nat.pow_succ, Nat.mul_comm (3^t) 3, Nat.mul_assoc]

theorem first_ascent_test {x y t A : Nat} (p : 0 < x) (h : Ray x y t A) :
    x < y ↔ 2^A < 3^t := by
  have hp : 0 < 2^A := Nat.pow_pos (by decide)
  rw [← Nat.mul_lt_mul_left hp, ray_product h, Nat.mul_lt_mul_right p]

/-- An unbounded depth-2 family with a deep high child.
The index starts at r=0, i.e. at exponent 6. -/
def seed : Nat → Nat
  | 0 => 3
  | r+1 => 64 * seed r + 35

theorem seed_identity (r : Nat) : 18 * seed r + 10 = 2 ^ (6*(r+1)) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h : 6*(r+1+1) = 6*(r+1)+6 := by omega
    rw [h, Nat.pow_add, ← ih]
    simp only [seed]
    omega

def shallow (r : Nat) := 48 * seed r + 29

theorem deep_child (r : Nat) :
    shallow r % 3 = 2 ∧ shallow r % 8 = 5 ∧
    3 * shallow r + 1 = 8 * (2 ^ (6*(r+1)) + 1) ∧
    (2 ^ (6*(r+1)) + 1) % 2 = 1 ∧
    shallow r - 1 ≤ 3 * (2 ^ (6*(r+1))) ∧
    3 * shallow r - 1 = 2 * (72 * seed r + 43) ∧
    (72 * seed r + 43) % 2 = 1 ∧ shallow r < 72 * seed r + 43 := by
  rw [← seed_identity]
  unfold shallow
  omega


end SpectralCertificates.RecordGate
