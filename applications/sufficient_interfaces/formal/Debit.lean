import Std

namespace SpectralCertificates.Debit

/-- The smaller child can use either width bound. Each pays for one cross term. -/
theorem small_product (d₁ w w₁ m : Nat)
    (hd : d₁ ≤ m + w) (hm : w₁ ≤ m) (hw : w₁ ≤ w) :
    d₁ * w₁ ≤ m * w + m * w := by
  calc
    d₁ * w₁ ≤ (m + w) * w₁ := Nat.mul_le_mul_right _ hd
    _ = m * w₁ + w * w₁ := Nat.add_mul _ _ _
    _ ≤ m * w + w * m := Nat.add_le_add (Nat.mul_le_mul_left _ hw)
      (Nat.mul_le_mul_left _ hm)
    _ = m * w + m * w := by rw [Nat.mul_comm w m]

/-- Parent potential pays for both descendants and the local debit. -/
theorem potential_debit (d₀ d₁ w w₀ w₁ m : Nat)
    (hd : d₁ ≤ d₀) (hdw : d₁ ≤ m + w)
    (hm : w₁ ≤ m) (hw : w₁ ≤ w) (hw₀ : w₀ ≤ w) :
    d₀ * d₀ * w₀ + d₁ * d₁ * w₁ + m * m * w ≤ (d₀ + m) * (d₀ + m) * w := by
  have hs : d₁ * d₁ * w₁ ≤ d₀ * (m * w + m * w) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hd (small_product d₁ w w₁ m hdw hm hw)
  calc
    _ ≤ d₀ * d₀ * w + d₀ * (m * w + m * w) + m * m * w :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hw₀) hs) _
    _ = (d₀ + m) * (d₀ + m) * w := by
      simp only [Nat.add_mul, Nat.mul_add]
      ac_rfl

/-- Positive width and debit parameter force strict decrease. -/
theorem strict_decrease (d₀ d₁ w w₀ w₁ m : Nat)
    (hwpos : 1 ≤ w) (hmpos : 1 ≤ m)
    (hd : d₁ ≤ d₀) (hdw : d₁ ≤ m + w)
    (hm : w₁ ≤ m) (hw : w₁ ≤ w) (hw₀ : w₀ ≤ w) :
    d₀ * d₀ * w₀ + d₁ * d₁ * w₁ < (d₀ + m) * (d₀ + m) * w := by
  have hp : 0 < m * m * w := Nat.mul_pos (Nat.mul_pos hmpos hmpos) hwpos
  have h := potential_debit d₀ d₁ w w₀ w₁ m hd hdw hm hw hw₀
  omega

end SpectralCertificates.Debit
