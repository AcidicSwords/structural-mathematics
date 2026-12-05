import Mathlib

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

end SpectralCertificates.CompositionalResiduals
