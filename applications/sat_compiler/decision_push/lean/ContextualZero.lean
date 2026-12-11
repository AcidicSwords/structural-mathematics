import SATFormal

/-!
Exact contextual zero equivalence for signed boundary signatures.
No polynomial acquisition or P-versus-NP claim is made.
-/
namespace ResolutionNext.ContextualZero

open scoped BigOperators

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

def pairing (f c : I → K) : K := ∑ i, f i * c i

def point (i : I) (a : K) : I → K := fun j => if j = i then a else 0

def pairProbe (i j : I) (a b : K) : I → K := fun k => point i a k + point j b k

@[simp] theorem pairing_point (f : I → K) (i : I) (a : K) :
    pairing f (point i a) = f i * a := by
  classical
  simp [pairing, point, mul_ite]

@[simp] theorem pairing_pairProbe (f : I → K) (i j : I) (a b : K) :
    pairing f (pairProbe i j a b) = f i * a + f j * b := by
  simp only [pairing, pairProbe, mul_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (pairing_point f i a) (pairing_point f j b)

/-- The preserved answer is just zero/nonzero, but every signed continuation
is permitted. -/
def SignedZeroEquivalent (f g : I → K) : Prop :=
  ∀ c, pairing f c = 0 ↔ pairing g c = 0

/-- These sparse contexts already characterize the full relation. -/
def PairZeroEquivalent (f g : I → K) : Prop :=
  ∀ i j a b, pairing f (pairProbe i j a b) = 0 ↔
    pairing g (pairProbe i j a b) = 0

/-- Nonzero scalar multiples are exactly the projective classes, with zero
included as its own class. -/
def ProjectivelyEqual (f g : I → K) : Prop :=
  ∃ a : K, a ≠ 0 ∧ ∀ i, g i = a * f i

theorem projective_preserves_signed_zero {f g : I → K}
    (h : ProjectivelyEqual f g) : SignedZeroEquivalent f g := by
  obtain ⟨a, ha, hfg⟩ := h
  intro c
  have he : pairing g c = a * pairing f c := by
    simp only [pairing, hfg, mul_assoc, Finset.mul_sum]
  rw [he]
  simp [ha]

theorem paired_tests_force_projective {f g : I → K}
    (h : PairZeroEquivalent f g) : ProjectivelyEqual f g := by
  classical
  by_cases hf : ∀ i, f i = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    intro i
    have hg := (h i i 1 0).mp (by simp [hf])
    simpa [hf] using hg
  · obtain ⟨j, hj⟩ := not_forall.mp hf
    have hgj : g j ≠ 0 := by
      intro hg
      have hz := (h j j 1 0).mpr (by simp [hg])
      exact hj (by simpa using hz)
    refine ⟨g j / f j, div_ne_zero hgj hj, ?_⟩
    intro i
    have hc : pairing f (pairProbe i j (f j) (-f i)) = 0 := by
      simp only [pairing_pairProbe]
      ring
    have hg := (h i j (f j) (-f i)).mp hc
    simp only [pairing_pairProbe] at hg
    apply mul_right_cancel₀ hj
    calc
      g i * f j = g j * f i := by linear_combination hg
      _ = g j / f j * f i * f j := by field_simp

/-- The exact quotient is projective; forgetting only coordinate zeros is
not generally a congruence for signed continuation. -/
theorem signed_zero_iff_projective (f g : I → K) :
    SignedZeroEquivalent f g ↔ ProjectivelyEqual f g := by
  constructor
  · intro h
    apply paired_tests_force_projective
    intro i j a b
    exact h _
  · exact projective_preserves_signed_zero

theorem sparse_tests_complete (f g : I → K) :
    PairZeroEquivalent f g ↔ SignedZeroEquivalent f g := by
  constructor
  · exact fun h => projective_preserves_signed_zero (paired_tests_force_projective h)
  · exact fun h i j a b => h _

/-- An explicit two-coordinate cancellation test, whenever the indicated
2-by-2 minor is nonzero. -/
theorem minor_separator (f g : I → K) (i j : I)
    (h : g i * f j - g j * f i ≠ 0) :
    pairing f (pairProbe i j (f j) (-f i)) = 0 ∧
      pairing g (pairProbe i j (f j) (-f i)) ≠ 0 := by
  constructor
  · simp only [pairing_pairProbe]
    ring
  · simpa [pairing_pairProbe, sub_eq_add_neg] using h

/-- Every failed projective identification has a sparse distinguishing
continuation. This is an existence statement, not an acquisition cost. -/
theorem exists_sparse_separator {f g : I → K}
    (h : ¬ ProjectivelyEqual f g) :
    ∃ i j a b, ¬ (pairing f (pairProbe i j a b) = 0 ↔
      pairing g (pairProbe i j a b) = 0) := by
  by_contra hn
  apply h
  apply paired_tests_force_projective
  simpa [PairZeroEquivalent] using hn

/-- A shared nonzero anchor fixes the otherwise invisible scalar. -/
theorem anchored_signed_zero_iff_equal (f g : I → K) (j : I)
    (hf : f j ≠ 0) (hanchor : g j = f j) :
    SignedZeroEquivalent f g ↔ f = g := by
  constructor
  · intro h
    obtain ⟨a, ha, hfg⟩ := (signed_zero_iff_projective f g).mp h
    have has : a = 1 := by
      have he : a * f j = 1 * f j := by rw [← hfg j, hanchor, one_mul]
      exact mul_right_cancel₀ hf he
    funext i
    rw [hfg i, has, one_mul]
  · rintro rfl c
    rfl

section Nonnegative

variable {J : Type*} [Fintype J] [DecidableEq J]

def NonnegativeZeroEquivalent (f g : J → ℚ) : Prop :=
  ∀ c : J → ℚ, (∀ i, 0 ≤ c i) → (pairing f c = 0 ↔ pairing g c = 0)

def SameSupport (f g : J → ℚ) : Prop := ∀ i, f i = 0 ↔ g i = 0

theorem nonnegative_pairing_zero_iff (f c : J → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hc : ∀ i, 0 ≤ c i) :
    pairing f c = 0 ↔ ∀ i, f i = 0 ∨ c i = 0 := by
  unfold pairing
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hf i) (hc i))]
  simp

/-- Positivity is a lawful alternative grammar: within it, support really is
the sufficient quotient. The signed theorem cannot drop this distinction. -/
theorem nonnegative_zero_iff_support (f g : J → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    NonnegativeZeroEquivalent f g ↔ SameSupport f g := by
  constructor
  · intro h i
    have hc : ∀ j, 0 ≤ point i (1 : ℚ) j := by
      intro j
      simp only [point]
      split <;> norm_num
    simpa using h (point i 1) hc
  · intro h c hc
    rw [nonnegative_pairing_zero_iff f c hf hc,
      nonnegative_pairing_zero_iff g c hg hc]
    exact forall_congr' (fun i => or_congr (h i) Iff.rfl)

end Nonnegative
end ResolutionNext.ContextualZero
