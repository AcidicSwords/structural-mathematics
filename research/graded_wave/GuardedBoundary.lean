import Mathlib

/-! Local kernel targets for guarded boundary acquisition. The fixed-point
rule is explicit; the concrete presentation compiler, polynomial-time LP
acquisition, and resolution saturation are separate written obligations. -/

namespace SpectralCertificates.GuardedBoundary

variable {P : Type*}

/-- Little-endian register of signed singleton marginals. -/
def register (p : P) : List (P → ℤ) → ℤ
  | [] => 0
  | q :: qs => q p + 2 * register p qs

/-- At a closed guarded pair table, the inactive row has digit zero.
If the active row with digit d has no unit-pin extension, it has been
deleted; the other active row then contributes the whole guard mass.
No positivity or Boolean-valued signed marginals are assumed. -/
def RowStable (ok : P → Prop) (g : P → ℤ) (qs : List (P → ℤ)) : Prop :=
  ∀ q ∈ qs, ∀ d : ℤ, (d = 0 ∨ d = 1) →
    (¬ ∃ p, ok p ∧ g p = 1 ∧ q p = d) →
    ∀ p, ok p → q p = (1-d) * g p

/-- A negative conditional unsigned total excludes the active guard in
every closed signed integral profile, for any finite register length. -/
theorem negative_guard_exclusion (ok : P → Prop) (g : P → ℤ)
    (qs : List (P → ℤ)) (C : ℤ) (hC : C < 0)
    (hEq : ∀ p, ok p → register p qs = C * g p)
    (hStable : RowStable ok g qs) :
    ∀ p, ok p → g p = 0 := by
  induction qs generalizing C with
  | nil =>
    intro p hp
    have he := hEq p hp
    change 0 = C * g p at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by omega)
  | cons q qs ih =>
    have hrd : C = C % 2 + 2 * (C / 2) := by omega
    have hbad : ¬ ∃ p, ok p ∧ g p = 1 ∧ q p = 1 - C % 2 := by
      rintro ⟨p, hp, hg, hq⟩
      have he := hEq p hp
      change q p + 2 * register p qs = C * g p at he
      rw [hg, mul_one, hq] at he
      omega
    have hfor : ∀ p, ok p → q p = (C % 2) * g p := by
      intro p hp
      have hb : 1 - C % 2 = 0 ∨ 1 - C % 2 = 1 := by omega
      have he := hStable q (by simp) (1 - C % 2) hb hbad p hp
      have hs : 1 - (1 - C % 2) = C % 2 := by omega
      rw [hs] at he
      exact he
    have htail : ∀ p, ok p → register p qs = (C / 2) * g p := by
      intro p hp
      have he := hEq p hp
      change q p + 2 * register p qs = C * g p at he
      rw [hfor p hp] at he
      have hcg : C * g p = (C % 2) * g p + 2 * ((C / 2) * g p) := by
        calc
          C * g p = (C % 2 + 2 * (C / 2)) * g p :=
            congrArg (fun v : ℤ => v * g p) hrd
          _ = _ := by ring
      omega
    exact ih (C / 2) (by omega) htail (by
      intro a ha d hd hnone p hp
      exact hStable a (by simp [ha]) d hd hnone p hp)

/-- Transfer a rowwise linear equation through arbitrary weights. In
particular R = ZMod 2 accepts signed integer weights reduced modulo 2.
This is the local premise of the source-discovered affine compiler. -/
theorem weighted_local_transfer {R I J : Type*} [CommSemiring R]
    [Fintype I] [Fintype J] (a : I → J → R) (w : I → R) (b : R)
    (hrow : ∀ i, ∑ j, a i j = b) :
    (∑ j, ∑ i, w i * a i j) = b * (∑ i, w i) := by
  calc
    (∑ j, ∑ i, w i * a i j) = ∑ i, ∑ j, w i * a i j := Finset.sum_comm
    _ = ∑ i, w i * b := by simp_rw [← Finset.mul_sum, hrow]
    _ = (∑ i, w i) * b := by rw [Finset.sum_mul]
    _ = b * (∑ i, w i) := mul_comm _ _

theorem normalized_local_transfer {R I J : Type*} [CommSemiring R]
    [Fintype I] [Fintype J] (a : I → J → R) (w : I → R) (b : R)
    (hrow : ∀ i, ∑ j, a i j = b) (hnorm : ∑ i, w i = 1) :
    (∑ j, ∑ i, w i * a i j) = b := by
  rw [weighted_local_transfer a w b hrow, hnorm, mul_one]

#print axioms negative_guard_exclusion
#print axioms weighted_local_transfer
#print axioms normalized_local_transfer

end SpectralCertificates.GuardedBoundary
