import Std

/-!
Source-conditioned finite recurrence certificates.

This module extends the repository's all-word closure logic by separating a
known global transition law from a finite observed prefix. A finite prefix
forces the whole sequence only after that law is supplied. It also proves
an output-size floor for the Pell observation sequence used in the example.

The polynomial-annihilator gcd theorem, Hankel rank theorem, and source
acquisition algorithm are written proofs and exact Python checks, not claims
made by this small kernel module.
-/

namespace SpectralCertificates.CertifiedRecurrence

universe u

/-- A finite window determines the next observation at every time. -/
def Follows {α : Type u} (r : Nat) (step : (Fin r → α) → α)
    (h : Nat → α) : Prop :=
  ∀ n, h (n + r) = step (fun i => h (n + i.val))

/-- The first r observations force every later observation under one
    supplied global order-r law. -/
theorem finite_prefix_forces_all {α : Type u} (r : Nat)
    (step : (Fin r → α) → α) (h g : Nat → α)
    (hh : Follows r step h) (hg : Follows r step g)
    (hPrefix : ∀ k, k < r → h k = g k) : ∀ k, h k = g k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < r
    · exact hPrefix k hk
    · have hkr : k - r + r = k := by omega
      have args : (fun i : Fin r => h (k - r + i.val)) =
          (fun i : Fin r => g (k - r + i.val)) := by
        funext i
        apply ih
        have hi := i.isLt
        omega
      calc
        h k = step (fun i : Fin r => h (k - r + i.val)) := by
          simpa only [hkr] using hh (k - r)
        _ = step (fun i : Fin r => g (k - r + i.val)) := congrArg step args
        _ = g k := by
          simpa only [hkr] using (hg (k - r)).symm

/-- Zero residual on a determining window certifies an identically zero
    residual, provided the residual's global recurrence is known. -/
theorem zero_residual_certificate {α : Type u} (r : Nat)
    (step : (Fin r → α) → α) (zero : α) (h : Nat → α)
    (law : Follows r step h) (step_zero : step (fun _ => zero) = zero)
    (hPrefix : ∀ k, k < r → h k = zero) : ∀ k, h k = zero := by
  apply finite_prefix_forces_all r step h (fun _ => zero) law
  · intro n
    exact step_zero.symm
  · exact hPrefix

/-- A nonzero sequence with a known order-r recurrence must reveal a
    nonzero observation in its first r terms. -/
theorem residual_has_short_witness {α : Type u} (r : Nat)
    (step : (Fin r → α) → α) (zero : α) (h : Nat → α)
    (law : Follows r step h) (step_zero : step (fun _ => zero) = zero)
    (nonzero : ∃ k, h k ≠ zero) : ∃ k, k < r ∧ h k ≠ zero := by
  classical
  by_cases found : ∃ k, k < r ∧ h k ≠ zero
  · exact found
  · have hPrefix : ∀ k, k < r → h k = zero := by
      intro k hk
      apply Classical.byContradiction
      intro bad
      exact found ⟨k, hk, bad⟩
    obtain ⟨k, hk⟩ := nonzero
    exact False.elim (hk (zero_residual_certificate r step zero h law step_zero hPrefix k))

/-- Recurrence certificates transport through a map that commutes with
    the finite window update. -/
theorem window_transport {α : Type u} {β : Type u} (r : Nat)
    (stepA : (Fin r → α) → α) (stepB : (Fin r → β) → β)
    (C : α → β) (h : Nat → α)
    (law : Follows r stepA h)
    (closed : ∀ x, C (stepA x) = stepB (fun i => C (x i))) :
    Follows r stepB (fun n => C (h n)) := by
  intro n
  change C (h (n + r)) = stepB (fun i => C (h (n + i.val)))
  rw [law n, closed]

/-- An arbitrary observed prefix always admits a later differing extension
    when no global recurrence/closure premise is supplied. -/
def delayedChange (h : Nat → Int) (L : Nat) (k : Nat) : Int :=
  h k + if k = L then 1 else 0

theorem delayed_prefix_agreement (h : Nat → Int) (L k : Nat) (hk : k < L) :
    delayedChange h L k = h k := by
  have ne : k ≠ L := by omega
  simp [delayedChange, ne]

theorem delayed_prefix_eventually_differs (h : Nat → Int) (L : Nat) :
    delayedChange h L L ≠ h L := by
  simp only [delayedChange, if_pos rfl]
  intro bad
  change h L + 1 = h L at bad
  omega

def pellObservation : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n + 2 => 2 * pellObservation (n + 1) + pellObservation n

theorem pell_doubling_floor (k : Nat) :
    2 * pellObservation k ≤ pellObservation (k + 1) := by
  cases k with
  | zero => decide
  | succ k =>
    simp only [pellObservation]
    omega

/-- Fast arithmetic exponentiation cannot make the expanded integer output
    shorter: the k-th value already requires at least k+1 binary digits. -/
theorem pell_output_size_floor (k : Nat) : 2 ^ k ≤ pellObservation k := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc
      2 ^ (k + 1) = 2 * 2 ^ k := by simp [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 * pellObservation k := Nat.mul_le_mul_left 2 ih
      _ ≤ pellObservation (k + 1) := pell_doubling_floor k

end SpectralCertificates.CertifiedRecurrence
