import Mathlib

/-!
Starter lemmas for the spectral certificate package. This file was NOT compiled
in the release environment. These are deliberately local abstract obligations,
not a claim to formalize the DVR, spectral, or algorithmic theorems in full.
-/

namespace SpectralCertificates

variable {R M A : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A generating-set check is enough for invariance of its entire span. -/
theorem span_invariant (T : A → M →ₗ[R] M) (S : Set M)
    (h : ∀ a x, x ∈ S → T a x ∈ Submodule.span R S) :
    ∀ a x, x ∈ Submodule.span R S → T a x ∈ Submodule.span R S := by
  intro a x hx
  have hs : Submodule.span R S ≤ (Submodule.span R S).comap (T a) :=
    Submodule.span_le.mpr (fun y hy => h a y hy)
  exact hs hx

/-- Chronological word action, not reverse multiplication. -/
def run (T : A → M →ₗ[R] M) (x : M) : List A → M
  | [] => x
  | a :: w => run T (T a x) w

/-- Once an invariant submodule is acquired, arbitrary future words remain in it. -/
theorem run_mem (T : A → M →ₗ[R] M) (L : Submodule R M)
    (h : ∀ a x, x ∈ L → T a x ∈ L) (w : List A) (x : M) (hx : x ∈ L) :
    run T x w ∈ L := by
  induction w generalizing x with
  | nil => simpa [run] using hx
  | cons a w ih => exact ih (T a x) (h a x hx)

/-- The finite rank counting obligation in SC.01, conditional on the dimension
    sequence and its strict-growth implication. -/
theorem dimension_plateau (f : ℕ → ℕ) (r : ℕ) (hr : 0 < r)
    (hseed : 1 ≤ f 0) (hbound : ∀ i ≤ r, f i ≤ r)
    (hmono : ∀ i < r, f i ≤ f (i+1)) :
    ∃ i < r, f i = f (i+1) := by
  by_contra hn
  push_neg at hn
  have hg : ∀ i ≤ r, i+1 ≤ f i := by
    intro i
    induction i with
    | zero => intro _; simpa using hseed
    | succ i ih =>
      intro hi
      have hi' : i < r := by omega
      have h1 := ih (by omega)
      have h2 := hmono i hi'
      have h3 := hn i hi'
      omega
  have h1 := hg r (le_refl r)
  have h2 := hbound r (le_refl r)
  omega

/-- A gap larger than every perturbation prevents an inactive affine piece
    from becoming optimal. This isolates the comparison part of SC.03. -/
theorem inactive_cannot_win {f p : A → ℚ} {i j : A} {g : ℚ}
    (hg : 0 < g) (hgap : f i + g ≤ f j)
    (hpi : p i < g) (hpj : 0 ≤ p j) :
    f i + p i < f j + p j := by linarith

/-- A matching upper and lower certificate gives exact optimality. -/
theorem matching_bounds {lo hi x : ℚ} (hlo : lo ≤ x) (hhi : x ≤ hi)
    (heq : lo = hi) : x = lo := by linarith

/-- A valid affine bound plus a strict attained violation separates a point. -/
theorem separates {X : Type*} (P : Set X) (a : X → ℚ) (b : ℚ) (q : X)
    (valid : ∀ x ∈ P, a x ≤ b) (viol : b < a q) : q ∉ P := by
  intro h
  exact (not_lt_of_ge (valid q h)) viol

/-- If two universal scalar inequalities hold, their convex combination holds.
    No assertion here that a rate family has the finite spectral description. -/
theorem convex_bound {a b c d t : ℚ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a ≤ b) (hc : c ≤ d) : t*a+(1-t)*c ≤ t*b+(1-t)*d := by
  have h1 := mul_le_mul_of_nonneg_left ha ht
  have h2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1-t by linarith)
  linarith

/-- Algebraic final step of the lasso threshold theorem (SC.08). -/
theorem block_violation {n j m a lam K ctx v : ℚ}
    (hj : 0 ≤ j) (hjmax : j ≤ m) (hv : v ≤ n*lam+K) :
    ctx+(n+j)*a-v ≥ n*(a-lam)+ctx-K+min 0 (m*a) := by
  have h : min 0 (m*a) ≤ j*a := by
    by_cases ha : 0 ≤ a
    · exact le_trans (min_le_left _ _) (mul_nonneg hj ha)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hjmax (le_of_not_ge ha))
  nlinarith

/-- Strict valuation-gap comparison abstracted to a totally ordered carrier.
    This is the algebraic transfer test; ultrametric exact equality is a separate
    valued-field obligation. -/
theorem threshold_conserved {x y t e : ℚ}
    (he : t < e) (hxy : min x e ≤ y) (hyx : min y e ≤ x) :
    (t ≤ x ↔ t ≤ y) := by
  constructor
  · intro hx
    exact le_trans (le_min hx (le_of_lt he)) hxy
  · intro hy
    exact le_trans (le_min hy (le_of_lt he)) hyx

end SpectralCertificates
