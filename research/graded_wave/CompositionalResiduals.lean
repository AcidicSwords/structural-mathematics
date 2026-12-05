import Mathlib
import SpectralCertificates.Horizon

/-!
# Coloured residual interaction, experimental CR.01–02

The maximal proper-subset modules are supplied, with the exact closure
minimality and invariance premises. Their sum is closed exactly when the
missing-colour images land back in that sum. No finite ring or finiteness
assumption is needed for this abstract implication.

The source word acquisition theorem, relative local horizon, port chart,
Smith profile and cubical homology remain separate formal obligations.
This is not part of the historical workbench ledger.
-/
namespace SpectralCertificates.CompositionalResiduals

variable {R V ι α β : Type*} [CommRing R]
variable [AddCommGroup V] [Module R V]

def Preserves (T : V →ₗ[R] V) (M : Submodule R V) : Prop :=
  ∀ x : V, x ∈ M → T x ∈ M

/-- It suffices to check the image of every constituent of a sum. -/
theorem iSup_preserved_of_images (T : V →ₗ[R] V)
    (M : ι → Submodule R V)
    (h : ∀ i x, x ∈ M i → T x ∈ (⨆ j, M j)) :
    Preserves T (⨆ i, M i) := by
  have hle : (⨆ i, M i) ≤ (⨆ j, M j).comap T := by
    apply iSup_le
    intro i x hx
    change T x ∈ (⨆ j, M j)
    exact h i x hx
  intro x hx
  exact hle hx

/-- The maximal proper-subset modules M_i contain the seed jointly.
    An operation of colour i preserves M_j when i ≠ j.
    C is the least closed module containing D for all the named actions.
    The only extra checks needed are the missing-colour images. -/
theorem first_entry_iff (D C : Submodule R V)
    (M : ι → Submodule R V)
    (A : ι → α → V →ₗ[R] V)
    (T : β → V →ₗ[R] V)
    (hContained : ∀ i, M i ≤ C)
    (hSeed : D ≤ (⨆ i, M i))
    (hOff : ∀ i j, j ≠ i → ∀ a, Preserves (A i a) (M j))
    (hBaseline : ∀ b i, Preserves (T b) (M i))
    (hClosed : ∀ i a, Preserves (A i a) C)
    (hLeast : ∀ X : Submodule R V, D ≤ X →
      (∀ b, Preserves (T b) X) →
      (∀ i a, Preserves (A i a) X) → C ≤ X) :
    C = (⨆ i, M i) ↔
      ∀ i a x, x ∈ M i → A i a x ∈ (⨆ j, M j) := by
  classical
  constructor
  · intro heq i a x hx
    rw [← heq]
    exact hClosed i a x (hContained i hx)
  · intro h
    apply le_antisymm
    · apply hLeast (⨆ i, M i) hSeed
      · intro b
        apply iSup_preserved_of_images
        intro i x hx
        exact (le_iSup M i) (hBaseline b i x hx)
      · intro i a
        apply iSup_preserved_of_images
        intro j x hx
        by_cases hji : j = i
        · subst j
          exact h i a x hx
        · exact (le_iSup M j) (hOff i j hji a x hx)
    · exact iSup_le hContained

/-- If the lower layer contains the seed and is invariant for the full
    grammar, the purported irreducible interaction is zero. This is the
    submodule equality needed by the quotient non-descent theorem. -/
theorem invariant_lower_eq (D L C : Submodule R V)
    (A : α → V →ₗ[R] V)
    (hSeed : D ≤ L) (hLower : L ≤ C)
    (hLeast : ∀ X : Submodule R V, D ≤ X →
      (∀ a, Preserves (A a) X) → C ≤ X)
    (hInvariant : ∀ a, Preserves (A a) L) : C = L :=
  le_antisymm (hLeast L hSeed hInvariant) hLower

#print axioms first_entry_iff
#print axioms invariant_lower_eq

/-! ## CR.07–08: relative and scaled invariance certificates -/

/-- Known invariant domain plus new generators: only the latter need testing.
    The quotient-dimension query count and rank-one adversary remain separate
    finite-dimensional arguments. -/
theorem frontier_invariance_iff (K M : Submodule R V)
    (F : Set V) (T : V →ₗ[R] V)
    (hKM : K ≤ M) (hSpan : K ⊔ Submodule.span R F = M)
    (hK : Preserves T K) :
    Preserves T M ↔ ∀ x ∈ F, T x ∈ M := by
  constructor
  · intro h x hx
    apply h x
    rw [← hSpan]
    exact (le_sup_right : Submodule.span R F ≤ K ⊔ Submodule.span R F)
      (Submodule.subset_span hx)
  · intro h
    have hk : K ≤ M.comap T := by
      intro x hx
      exact hKM (hK x hx)
    have hf : Submodule.span R F ≤ M.comap T := by
      apply Submodule.span_le.mpr
      intro x hx
      exact h x hx
    have hle : K ⊔ Submodule.span R F ≤ M.comap T := sup_le hk hf
    rw [hSpan] at hle
    intro x hx
    exact hle hx

/-- The rank-one update agrees on the known query domain, while its value
    at x violates the candidate invariant module. Separation and the
    dimension of a query domain are additional hypotheses in CR.07. -/
theorem rank_one_pointwise_breaker (H M : Submodule R V)
    (T : V →ₗ[R] V) (f : V →ₗ[R] R) (u x : V)
    (hKnown : ∀ z ∈ H, f z = 0) (hT : Preserves T M)
    (hx : x ∈ M) (hBreak : f x • u ∉ M) :
    (∀ z ∈ H, T z + f z • u = T z) ∧ T x + f x • u ∉ M := by
  constructor
  · intro z hz
    simp [hKnown z hz]
  · intro h
    have hs := M.sub_mem h (hT x hx)
    have he : T x + f x • u - T x = f x • u := by abel
    rw [he] at hs
    exact hBreak hs

/-- Exact arithmetic scaling: if the kernel of multiplication by a lies
    in M, checking a-scaled images suffices for unscaled invariance.
    This statement does not assume field arithmetic or a free submodule. -/
theorem scaled_invariance_iff (M : Submodule R V)
    (T : V →ₗ[R] V) (a : R)
    (hKernel : ∀ z : V, a • z = 0 → z ∈ M) :
    Preserves T M ↔
      ∀ x ∈ M, ∃ y ∈ M, a • T x = a • y := by
  constructor
  · intro h x hx
    exact ⟨T x, h x hx, rfl⟩
  · intro h x hx
    obtain ⟨y, hy, he⟩ := h x hx
    have hz : a • (T x - y) = 0 := by
      rw [smul_sub, he, sub_self]
    have hm := hKernel (T x - y) hz
    have hadd := M.add_mem hm hy
    simpa only [sub_add_cancel] using hadd

/-! ## CR.10 / SC.07: finite word lattice gives exact output submodule tests -/

section Scalar
variable {K W γ : Type*} [CommRing K] [IsLocalRing K]
variable {U : Type*} [AddCommGroup U] [Module K U]
variable [Module.Finite K U] [Module.Free K U]
variable [AddCommGroup W] [Module K W]

/-- On an already acquired finite free local word lattice, any linear
    output submodule test has the same strict intrinsic-rank horizon.
    In a valued extension the output submodule may be a fractional
    valuation lattice. Existence of the bounded normalized lattice and
    spectral/valuation transfer are not assumed proved by this lemma. -/
theorem short_output_submodule_iff
    (T : γ → U →ₗ[K] U) (S : Set U)
    (f : U →ₗ[K] W) (J : Submodule K W)
    (hGen : Submodule.span K
      (SpectralCertificates.Horizon.wordValues T S (fun _ => True)) = ⊤) :
    (∀ x ∈ S, ∀ w : List γ, w.length < Module.finrank K U →
      f (SpectralCertificates.run T x w) ∈ J) ↔
    (∀ x ∈ S, ∀ w : List γ,
      f (SpectralCertificates.run T x w) ∈ J) := by
  constructor
  · intro h x hx w
    have hle : SpectralCertificates.Horizon.layer T S
        (Module.finrank K U) ≤ J.comap f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s, hs, u, hu, rfl⟩
      exact h s hs u hu
    have htop := SpectralCertificates.Horizon.local_horizon T S hGen
    have hm : SpectralCertificates.run T x w ∈
        SpectralCertificates.Horizon.layer T S (Module.finrank K U) := by
      rw [htop]
      exact Submodule.mem_top
    exact hle hm
  · intro h x hx w _
    exact h x hx w

end Scalar

#print axioms frontier_invariance_iff
#print axioms rank_one_pointwise_breaker
#print axioms scaled_invariance_iff
#print axioms short_output_submodule_iff


/-! ## CR.12–14: boundary agreement and consequence-preserving lifts

The annihilator separation premise is explicit; its finite-ring Smith proof
and the optimal query and information count are not hidden inside these lemmas.
-/

/-- Every test annihilating M agrees on the two images of each x in M. -/
def BoundaryAgrees (M : Submodule R V) (T U : V →ₗ[R] V) : Prop :=
  ∀ x ∈ M, ∀ f : V →ₗ[R] R,
    (∀ y ∈ M, f y = 0) → f (T x) = f (U x)

/-- The exact quotient crossing is characterized by the boundary tests. -/
theorem boundary_agrees_iff (M : Submodule R V)
    (T U : V →ₗ[R] V)
    (hSep : ∀ z : V,
      (∀ f : V →ₗ[R] R, (∀ y ∈ M, f y = 0) → f z = 0) → z ∈ M) :
    BoundaryAgrees M T U ↔ ∀ x ∈ M, T x - U x ∈ M := by
  constructor
  · intro h x hx
    apply hSep
    intro f hf
    rw [map_sub, h x hx f hf, sub_self]
  · intro h x hx f hf
    have he := hf (T x - U x) (h x hx)
    rw [map_sub] at he
    exact sub_eq_zero.mp he

/-- One boundary vanishing contract is precisely invariance. -/
theorem boundary_zero_iff (M : Submodule R V)
    (T : V →ₗ[R] V)
    (hSep : ∀ z : V,
      (∀ f : V →ₗ[R] R, (∀ y ∈ M, f y = 0) → f z = 0) → z ∈ M) :
    Preserves T M ↔
      ∀ x ∈ M, ∀ f : V →ₗ[R] R,
        (∀ y ∈ M, f y = 0) → f (T x) = 0 := by
  constructor
  · intro h x hx f hf
    exact hf _ (h x hx)
  · intro h x hx
    exact hSep _ (fun f hf => h x hx f hf)

/-- Lifts of actual image cosets suffice to reconstruct the exact next
    additive module. Neither the lifts nor the supplied generators need
    be individually attained words. -/
theorem coset_lifts_span_eq (M : Submodule R V) (T : V →ₗ[R] V)
    (g l : ι → V) (hGen : Submodule.span R (Set.range g) = M)
    (hLift : ∀ i, T (g i) - l i ∈ M) :
    M ⊔ Submodule.span R (Set.range l) = M ⊔ M.map T := by
  have hg : ∀ i, g i ∈ M := by
    intro i
    rw [← hGen]
    exact Submodule.subset_span ⟨i, rfl⟩
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hright : M.map T ≤ M ⊔ M.map T := le_sup_right
    have hleft : M ≤ M ⊔ M.map T := le_sup_left
    have ht : T (g i) ∈ M ⊔ M.map T :=
      hright ⟨g i, hg i, rfl⟩
    have hd : T (g i) - l i ∈ M ⊔ M.map T :=
      hleft (hLift i)
    have hsub := (M ⊔ M.map T).sub_mem ht hd
    have he : T (g i) - (T (g i) - l i) = l i := by abel
    rw [he] at hsub
    exact hsub
  · apply sup_le le_sup_left
    have hc0 : Submodule.span R (Set.range g) ≤
        (M ⊔ Submodule.span R (Set.range l)).comap T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change T (g i) ∈ M ⊔ Submodule.span R (Set.range l)
      have hleft : M ≤ M ⊔ Submodule.span R (Set.range l) := le_sup_left
      have hright : Submodule.span R (Set.range l) ≤
          M ⊔ Submodule.span R (Set.range l) := le_sup_right
      have hd : T (g i) - l i ∈ M ⊔ Submodule.span R (Set.range l) :=
        hleft (hLift i)
      have hl : l i ∈ M ⊔ Submodule.span R (Set.range l) :=
        hright (Submodule.subset_span ⟨i, rfl⟩)
      simpa only [sub_add_cancel] using
        (M ⊔ Submodule.span R (Set.range l)).add_mem hd hl
    have hc : M ≤ (M ⊔ Submodule.span R (Set.range l)).comap T :=
      hGen.ge.trans hc0
    rintro _ ⟨x, hx, rfl⟩
    exact hc hx

#print axioms boundary_agrees_iff
#print axioms boundary_zero_iff
#print axioms coset_lifts_span_eq


/-! ## CR.17: generation after reduction to the residue field -/

section ResidueGeneration
open TensorProduct
variable {K W : Type*} [CommRing K] [IsLocalRing K]
variable [AddCommGroup W] [Module K W] [Module.Finite K W]

/-- The generation condition used by the exact image certificate is
    Nakayama on the candidate finite module itself, not on the full ambient
    free module. In particular the candidate may have torsion.
    The triangular rank check and optimal price theorem are separate. -/
theorem residue_generators_iff (S : Set W) :
    Submodule.span (IsLocalRing.ResidueField K)
      ((TensorProduct.mk K (IsLocalRing.ResidueField K) W
        (1 : IsLocalRing.ResidueField K)) '' S) = ⊤ ↔
    Submodule.span K S = ⊤ := by
  let κ := IsLocalRing.ResidueField K
  let g := TensorProduct.mk K κ W (1 : κ)
  change Submodule.span κ (g '' S) = ⊤ ↔ Submodule.span K S = ⊤
  rw [← Submodule.restrictScalars_eq_top_iff K, Submodule.restrictScalars_span K κ
    Ideal.Quotient.mk_surjective, ← Submodule.map_span]
  exact IsLocalRing.map_tensorProduct_mk_eq_top

end ResidueGeneration

#print axioms residue_generators_iff

end SpectralCertificates.CompositionalResiduals
