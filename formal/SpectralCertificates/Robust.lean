import Mathlib

/-!
Candidate local proof lemmas, UNCOMPILED as of this release. These lemmas are not
an asserted Lean proof of RS.01–06 or OR.01–03. General DVR and polyhedral
lifting obligations are in Blueprint.md. No admitted theorem is imported.
-/
namespace SpectralCertificates

section RankOne
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def rankOne (b c : ι → R) : Matrix ι ι R := fun i j => b i * c j

/-- Entry identity underlying the exact scalar coupling between rank-one ports. -/
theorem rankOne_mul_entry (b c d e : ι → R) (i j : ι) :
    (rankOne b c * rankOne d e) i j =
      b i * (∑ k : ι, c k * d k) * e j := by
  simp only [Matrix.mul_apply, rankOne, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring
end RankOne

section Graph
variable {V : Type*}

def pathWeight (W : V → V → ℚ) : V → List V → ℚ
  | _, [] => 0
  | a, b :: bs => W a b + pathWeight W b bs

def pathEnd : V → List V → V
  | a, [] => a
  | _, b :: bs => pathEnd b bs

/-- A feasible difference potential bounds the weight of every finite walk. -/
theorem potential_path (W : V → V → ℚ) (z : V → ℚ)
    (h : ∀ a b, z b - z a ≤ W a b) (a : V) (l : List V) :
    z (pathEnd a l) - z a ≤ pathWeight W a l := by
  induction l generalizing a with
  | nil => simp [pathEnd, pathWeight]
  | cons b bs ih =>
      simp only [pathEnd, pathWeight]
      have h1 := h a b
      have h2 := ih b
      linarith

/-- Any closed walk has nonnegative weight under a feasible potential. -/
theorem potential_cycle (W : V → V → ℚ) (z : V → ℚ)
    (h : ∀ a b, z b - z a ≤ W a b) (a : V) (l : List V)
    (hend : pathEnd a l = a) : 0 ≤ pathWeight W a l := by
  have h0 := potential_path W z h a l
  simpa [hend] using h0
end Graph

/-- The per-error threshold dominates the worst nominal transient uniformly.
    The actual lattice containment and sharpness are separate obligations. -/
theorem uniform_threshold {Q q m C M : ℚ} {d : ℕ}
    (hq : q ≤ Q) (hC : C ≤ (d : ℚ) * max 0 (Q-m))
    (hM : Q + (d : ℚ) * max 0 (Q-m) ≤ M) : q+C ≤ M := by linarith

/-- Scalar homogenization at positive projective scale. -/
theorem homogenize_scalar {a x b t : ℚ} (ht : t ≠ 0) :
    t * (a * (x/t) - b) = a*x-b*t := by
  field_simp
  <;> ring

/-- A rational gap that exceeds the total perturbation cannot disappear.
    Used at the infinity face of the compactified oracle. -/
theorem gap_survives {u y z e g : ℚ} (hg : u-y ≥ g)
    (he : 2*e < g) (hz : u-e ≤ z) : y+e < z := by linarith

end SpectralCertificates
