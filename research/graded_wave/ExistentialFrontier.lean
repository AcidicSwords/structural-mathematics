import Mathlib

/-!
# EX.01/03/04: exact choice, factored span, and existential deletion.

The lemmas check abstract algebraic/semantic steps. They do not formalize
the Python elimination implementation, graph-rank theorem, or P versus NP
implications. An actual finite source and its prefix certificates are
separate inputs to any application.
-/
namespace SpectralCertificates.ExistentialFrontier

section Span
variable {R V W Z : Type*} [CommSemiring R]
variable [AddCommMonoid V] [Module R V]
variable [AddCommMonoid W] [Module R W]
variable [AddCommMonoid Z] [Module R Z]

/-- Free binary choice is sum of image spans, not sum of path values. -/
theorem choice_span (S : Set V) (A B : V →ₗ[R] W) :
    Submodule.span R (A '' S ∪ B '' S) =
      (Submodule.span R S).map A ⊔ (Submodule.span R S).map B := by
  rw [Submodule.span_union, Submodule.map_span, Submodule.map_span]

/-- A nonzero scalar or linear observation on a generated span has a
    nonzero observation on an actual generator. -/
theorem nonzero_span_iff (f : V →ₗ[R] W) (S : Set V) :
    (∃ x ∈ Submodule.span R S, f x ≠ 0) ↔
      ∃ x ∈ S, f x ≠ 0 := by
  classical
  constructor
  · rintro ⟨x, hx, hn⟩
    by_contra h
    apply hn
    have hle : Submodule.span R S ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      intro y hy
      change f y = 0
      by_contra hne
      exact h ⟨y, hy, hne⟩
    exact LinearMap.mem_ker.mp (hle hx)
  · rintro ⟨x, hx, hn⟩
    exact ⟨x, Submodule.subset_span hx, hn⟩

/-- A bilinear product of two generating families need only be tested
    on their generating elements. This is the abstract Schur-chart step. -/
theorem bilinear_span_test (B : V →ₗ[R] W →ₗ[R] Z)
    (S : Set V) (T : Set W) (C : Submodule R Z)
    (h : ∀ x ∈ S, ∀ y ∈ T, B x y ∈ C)
    (x : V) (hx : x ∈ Submodule.span R S)
    (y : W) (hy : y ∈ Submodule.span R T) :
    B x y ∈ C := by
  have hs : ∀ a ∈ S, B a y ∈ C := by
    intro a ha
    have hle : Submodule.span R T ≤ C.comap (B a) := by
      apply Submodule.span_le.mpr
      intro b hb
      exact h a ha b hb
    exact hle hy
  have hle : Submodule.span R S ≤ C.comap (B.flip y) := by
    apply Submodule.span_le.mpr
    intro a ha
    exact hs a ha
  exact hle hx

end Span

section Logic
variable {X Y : Type*}

/-- The exact last-use rule: a constraint independent of the forgotten
    variable can be applied before or after existential projection. -/
theorem last_use (F : X → Y → Prop) (G : Y → Prop) (y : Y) :
    (∃ x, F x y ∧ G y) ↔ (∃ x, F x y) ∧ G y := by
  constructor
  · rintro ⟨x, hf, hg⟩
    exact ⟨⟨x, hf⟩, hg⟩
  · rintro ⟨⟨x, hf⟩, hg⟩
    exact ⟨x, hf, hg⟩

end Logic

#print axioms choice_span
#print axioms nonzero_span_iff
#print axioms bilinear_span_test
#print axioms last_use

end SpectralCertificates.ExistentialFrontier
