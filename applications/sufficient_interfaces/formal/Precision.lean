import Std

namespace SpectralCertificates.IntegerPrecision

/-- A diagonal entry has valuation a. The base has local valuation e.
The requested exponent is e*b, and the input precision is e*(b+g).
A zero residue can be represented by any sufficiently high t. -/
theorem exact_local_guard (a e b g : Nat) (he : 0 < e) (hb : 0 < b) :
    (∀ t : Nat, e * (b + g) ≤ a + t → e * b ≤ t) ↔ a ≤ e * g := by
  rw [Nat.mul_add]
  have hpos : 0 < e * b := Nat.mul_pos he hb
  constructor
  · intro h
    by_cases ha : a ≤ e * g
    · exact ha
    · have hbad := h (e*b-1) (by omega)
      omega
  · intro h t ht
    omega

/-- Simultaneous restoration is equivalent to satisfying every local bound. -/
theorem guard_for_all {I : Type} (a e : I → Nat) (b g : Nat)
    (he : ∀ i, 0 < e i) (hb : 0 < b) :
    (∀ i t, e i * (b + g) ≤ a i + t → e i * b ≤ t) ↔
    (∀ i, a i ≤ e i * g) := by
  constructor
  · intro h i
    exact (exact_local_guard (a i) (e i) b g (he i) hb).mp (h i)
  · intro h i
    exact (exact_local_guard (a i) (e i) b g (he i) hb).mpr (h i)

/-- Two coefficient choices, represented by arbitrary step maps, produce the
same entire observed stream if the second step agrees on each window of the
first and both have the same initial samples. -/
theorem same_stream {R : Type} (r : Nat) (F G : (Fin r → R) → R)
    (x y : Nat → R) (hx : ∀ k, x (k+r) = F (fun i => x (k+i.val)))
    (hy : ∀ k, y (k+r) = G (fun i => y (k+i.val)))
    (agree : ∀ k, F (fun i => x (k+i.val)) = G (fun i => x (k+i.val)))
    (init : ∀ k, k < r → x k = y k) : x = y := by
  funext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < r
    · exact init k hk
    · have heq : k - r + r = k := by omega
      have arg : (fun i : Fin r => x (k-r+i.val)) =
                 (fun i : Fin r => y (k-r+i.val)) := by
        funext i
        apply ih
        have := i.isLt
        omega
      calc
        x k = F (fun i => x (k-r+i.val)) := by
          simpa only [heq] using hx (k-r)
        _ = G (fun i => x (k-r+i.val)) := agree (k-r)
        _ = G (fun i => y (k-r+i.val)) := congrArg G arg
        _ = y k := by simpa only [heq] using (hy (k-r)).symm

/-- No function on an entire observed stream can return distinct labels for
two sources having the same stream. -/
theorem no_stream_decoder {R C : Type} (x y : Nat → R) (a b : C)
    (he : x = y) (h : a ≠ b) :
    ¬ ∃ f : (Nat → R) → C, f x = a ∧ f y = b := by
  rintro ⟨f,hx,hy⟩
  exact h (hx.symm.trans ((congrArg f he).trans hy))

end SpectralCertificates.IntegerPrecision
