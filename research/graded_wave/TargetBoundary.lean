import Mathlib

/-!
# JP.10 / JP.14: field rigidity and elementary existential boundary rules

The field lemmas cover the scalar-functional and pointwise-linear-map
steps, and the bilinear instance of pure-input zero rigidity. The
arbitrary multilinear/chain-ring theorem, graph and complexity bounds,
and automatic Python reducer have separate written proofs and tests.
-/
namespace SpectralCertificates.TargetBoundary

section Field
variable {K V W : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A linear scalar consequence with kernel included in another's kernel
    determines the latter by one scalar multiplier. -/
theorem scalar_kernel_proportional (f g : V →ₗ[K] K)
    (x0 : V) (hf : f x0 ≠ 0)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∀ x, g x = (g x0 / f x0) * f x := by
  intro x
  let a := f x / f x0
  have ha : a * f x0 = f x := by
    dsimp [a]
    field_simp [hf]
  have hz : f (x - a • x0) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, ha, sub_self]
  have hg := h (x - a • x0) hz
  have he : g x = a * g x0 := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_smul, smul_eq_mul] using hg
  rw [he]
  dsimp [a]
  simp only [div_eq_mul_inv]
  ring

/-- Pointwise proportionality of two linear maps forces a global scalar
    when one image is nonzero. No finite-dimensionality is required. -/
theorem pointwise_scalar_global (A B : V →ₗ[K] W)
    (h : ∀ x, ∃ c : K, B x = c • A x)
    (x0 : V) (h0 : A x0 ≠ 0) :
    ∃ c : K, ∀ x, B x = c • A x := by
  classical
  obtain ⟨c, hc⟩ := h x0
  refine ⟨c, ?_⟩
  intro x
  by_cases hcol : ∃ d : K, A x = d • A x0
  · obtain ⟨d, ha⟩ := hcol
    have hz : A (x - d • x0) = 0 := by
      simp only [map_sub, map_smul, ha, sub_self]
    obtain ⟨e, he⟩ := h (x - d • x0)
    rw [hz, smul_zero] at he
    have hb : B x - d • B x0 = 0 := by
      simpa only [map_sub, map_smul] using he
    calc
      B x = d • B x0 := sub_eq_zero.mp hb
      _ = c • A x := by
        rw [hc, ha, smul_smul, smul_smul, mul_comm d c]
  · obtain ⟨d, hd⟩ := h x
    obtain ⟨e, he⟩ := h (x + x0)
    have hs : d • A x + c • A x0 = e • A x + e • A x0 := by
      simpa only [map_add, hd, hc, smul_add] using he
    have hdiff : (d - e) • A x = (e - c) • A x0 := by
      calc
        (d - e) • A x =
            (d • A x + c • A x0) - (e • A x + c • A x0) := by
          rw [sub_smul]
          abel
        _ = (e • A x + e • A x0) - (e • A x + c • A x0) := by
          rw [hs]
        _ = (e - c) • A x0 := by
          rw [sub_smul]
          abel
    by_cases hde : d = e
    · have hn : (e - c) • A x0 = 0 := by
        rw [← hdiff, hde, sub_self, zero_smul]
      by_cases hec : e = c
      · simpa only [hde, hec] using hd
      · have hne : e - c ≠ 0 := sub_ne_zero.mpr hec
        have hz : A x0 = 0 := by
          calc
            A x0 = (e - c)⁻¹ • ((e - c) • A x0) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            _ = 0 := by rw [hn, smul_zero]
        exact (h0 hz).elim
    · have hne : d - e ≠ 0 := sub_ne_zero.mpr hde
      have hax : A x = ((d - e)⁻¹ * (e - c)) • A x0 := by
        calc
          A x = (d - e)⁻¹ • ((d - e) • A x) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = _ := by rw [hdiff, smul_smul]
      exact (hcol ⟨_, hax⟩).elim

/-- Equality of the pure-input zero sets of two nonzero bilinear forms
    implies one common nonzero scalar multiple. -/
theorem bilinear_zero_rigidity (F G : V →ₗ[K] W →ₗ[K] K)
    (h : ∀ x y, F x y = 0 ↔ G x y = 0)
    (x0 : V) (y0 : W) (h0 : F x0 y0 ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ x y, G x y = c * F x y := by
  classical
  have hpoint : ∀ x, ∃ c : K, G x = c • F x := by
    intro x
    by_cases hx : ∃ y, F x y ≠ 0
    · obtain ⟨y, hy⟩ := hx
      refine ⟨G x y / F x y, ?_⟩
      apply LinearMap.ext
      intro z
      simp only [LinearMap.smul_apply, smul_eq_mul]
      exact scalar_kernel_proportional (F x) (G x) y hy
        (fun t ht => (h x t).mp ht) z
    · have hz : ∀ y, F x y = 0 := by
        intro y
        by_cases hy : F x y = 0
        · exact hy
        · exact (hx ⟨y, hy⟩).elim
      refine ⟨1, ?_⟩
      apply LinearMap.ext
      intro y
      simp only [LinearMap.smul_apply, smul_eq_mul]
      rw [hz y, (h x y).mp (hz y), mul_zero]
  have hF0 : F x0 ≠ 0 := by
    intro hz
    exact h0 (by simp [hz])
  obtain ⟨c, hc⟩ := pointwise_scalar_global F G hpoint x0 hF0
  have heq : ∀ x y, G x y = c * F x y := by
    intro x y
    rw [hc x]
    simp only [LinearMap.smul_apply, smul_eq_mul]
  refine ⟨c, ?_, heq⟩
  intro hz
  apply h0
  apply (h x0 y0).mpr
  rw [heq x0 y0, hz, zero_mul]

end Field

/-- Exact elimination of one private variable with opposite occurrences. -/
theorem opposite_private_resolution (A B : Prop) :
    (∃ x : Bool, (A ∨ x = true) ∧ (B ∨ x = false)) ↔ A ∨ B := by
  constructor
  · rintro ⟨x, ha, hb⟩
    cases x with
    | false => exact Or.inl (by simpa using ha)
    | true => exact Or.inr (by simpa using hb)
  · intro h
    rcases h with ha | hb
    · exact ⟨false, Or.inl ha, Or.inr rfl⟩
    · exact ⟨true, Or.inr rfl, Or.inl hb⟩

/-- After a spanning-tree merge, both signs of an extra private edge in
    the same disjunction make its existential response unconditional. -/
theorem merged_cycle_tautology (A : Prop) :
    ∃ x : Bool, A ∨ x = true ∨ x = false :=
  ⟨true, Or.inr (Or.inl rfl)⟩

#print axioms scalar_kernel_proportional
#print axioms pointwise_scalar_global
#print axioms bilinear_zero_rigidity
#print axioms opposite_private_resolution
#print axioms merged_cycle_tautology

end SpectralCertificates.TargetBoundary
