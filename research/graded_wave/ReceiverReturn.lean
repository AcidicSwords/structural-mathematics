import Mathlib

/-!
# Receiver-directed return closure (experimental FI.02 continuation)

The source has nominal operators `A`, a whole shared port `B`, and complete
return labels `C`.  The intermediate module `M` lives in the ambient state
space, not in the complete return-operator algebra.

Under the seed/closure obligations, the receiver-sufficient port suffix `S`
is invariant under every actual return `C_j A_w B`. Therefore all future
scalar responses factor through its evaluations.  These are abstract semantic
statements over any commutative ring. Finite modular HNF acquisition and
precise arithmetic cardinalities are checked separately by Python; this file
does not claim to formalize that implementation.
-/
namespace SpectralCertificates.ReceiverReturn

variable {R U V α J : Type*} [CommRing R]
variable [AddCommGroup U] [Module R U]
variable [AddCommGroup V] [Module R V]

/-- An ordinary nominal word, with the first listed letter on the left. -/
def nominal (A : α → V →ₗ[R] V) : List α → V →ₗ[R] V
  | [] => LinearMap.id
  | a :: w => (A a).comp (nominal A w)

/-- One *whole*, labelled finite-rank return, with no splitting into independent
    rank-one errors. -/
def returnOp (A : α → V →ₗ[R] V) (B : U →ₗ[R] V)
    (C : J → V →ₗ[R] U) (j : J) (w : List α) : U →ₗ[R] U :=
  (C j).comp ((nominal A w).comp B)

/-- Exactly the information that the ambient port intermediate module can
    present to the final port receiver. -/
def suffixSeeds (C : J → V →ₗ[R] U) (b : U)
    (M : Submodule R V) : Set U :=
  {u | u = b ∨ ∃ j v, v ∈ M ∧ C j v = u}

/-- A small receiver-sufficient chart. -/
def suffixChart (C : J → V →ₗ[R] U) (b : U)
    (M : Submodule R V) : Submodule R U :=
  Submodule.span R (suffixSeeds C b M)

theorem suffix_seed_mem (C : J → V →ₗ[R] U) (b : U)
    (M : Submodule R V) : b ∈ suffixChart C b M := by
  exact Submodule.subset_span (Or.inl rfl)

theorem suffix_image_mem (C : J → V →ₗ[R] U) (b : U)
    (M : Submodule R V) (j : J) {v : V} (hv : v ∈ M) :
    C j v ∈ suffixChart C b M := by
  exact Submodule.subset_span (Or.inr ⟨j,v,hv,rfl⟩)

/-- The critical source-to-port bridge: it is enough to check that `B` sends
    the receiver seed and every named error image back into the acquired
    ambient module. -/
theorem bridge_mem (B : U →ₗ[R] V) (C : J → V →ₗ[R] U) (b : U)
    (M : Submodule R V) (hb : B b ∈ M)
    (hc : ∀ (j : J) (v : V), v ∈ M → B (C j v) ∈ M)
    {u : U} (hu : u ∈ suffixChart C b M) : B u ∈ M := by
  have h : suffixChart C b M ≤ M.comap B := by
    apply Submodule.span_le.mpr
    intro u hs
    change B u ∈ M
    rcases hs with heq | ⟨j,v,hv,heq⟩
    · rw [heq]; exact hb
    · rw [← heq]; exact hc j v hv
  exact h hu

/-- Nominal invariance extends from the generating operators to every word. -/
theorem nominal_mem (A : α → V →ₗ[R] V) (M : Submodule R V)
    (ha : ∀ (a : α) (v : V), v ∈ M → A a v ∈ M)
    (w : List α) {v : V} (hv : v ∈ M) : nominal A w v ∈ M := by
  induction w with
  | nil => simpa [nominal] using hv
  | cons a w ih =>
      change A a (nominal A w v) ∈ M
      exact ha a _ ih

/-- All complete return letters preserve the receiver chart.  This is an
    all-word theorem, not a bounded testing assertion. -/
theorem return_closed (A : α → V →ₗ[R] V) (B : U →ₗ[R] V)
    (C : J → V →ₗ[R] U) (b : U) (M : Submodule R V)
    (hb : B b ∈ M)
    (ha : ∀ (a : α) (v : V), v ∈ M → A a v ∈ M)
    (hc : ∀ (j : J) (v : V), v ∈ M → B (C j v) ∈ M)
    (j : J) (w : List α) {u : U} (hu : u ∈ suffixChart C b M) :
    returnOp A B C j w u ∈ suffixChart C b M := by
  change C j (nominal A w (B u)) ∈ suffixChart C b M
  have hm := bridge_mem B C b M hb hc hu
  exact suffix_image_mem C b M j (nominal_mem A M ha w hm)

/-- A chronological return word. Each letter `(j,w)` is a complete operator. -/
def returnWord (A : α → V →ₗ[R] V) (B : U →ₗ[R] V)
    (C : J → V →ₗ[R] U) : List (J × List α) → U →ₗ[R] U
  | [] => LinearMap.id
  | (j,w) :: rest => (returnOp A B C j w).comp (returnWord A B C rest)

/-- The compiled chart is stable under every finite return word. -/
theorem returnWord_closed (A : α → V →ₗ[R] V) (B : U →ₗ[R] V)
    (C : J → V →ₗ[R] U) (b : U) (M : Submodule R V)
    (hb : B b ∈ M)
    (ha : ∀ (a : α) (v : V), v ∈ M → A a v ∈ M)
    (hc : ∀ (j : J) (v : V), v ∈ M → B (C j v) ∈ M)
    (xs : List (J × List α)) {u : U} (hu : u ∈ suffixChart C b M) :
    returnWord A B C xs u ∈ suffixChart C b M := by
  induction xs with
  | nil => simpa [returnWord] using hu
  | cons letter xs ih =>
      rcases letter with ⟨j,w⟩
      change returnOp A B C j w (returnWord A B C xs u) ∈ suffixChart C b M
      exact return_closed A B C b M hb ha hc j w ih

/-- Two receiver rows agreeing on the acquired chart agree on *every*
    future word, over any commutative coefficient ring. -/
theorem all_future_scalar (A : α → V →ₗ[R] V) (B : U →ₗ[R] V)
    (C : J → V →ₗ[R] U) (b : U) (M : Submodule R V)
    (hb : B b ∈ M)
    (ha : ∀ (a : α) (v : V), v ∈ M → A a v ∈ M)
    (hc : ∀ (j : J) (v : V), v ∈ M → B (C j v) ∈ M)
    (x y : U →ₗ[R] R)
    (same : ∀ u ∈ suffixChart C b M, x u = y u)
    (xs : List (J × List α)) :
    x (returnWord A B C xs b) = y (returnWord A B C xs b) := by
  apply same
  exact returnWord_closed A B C b M hb ha hc xs (suffix_seed_mem C b M)

end SpectralCertificates.ReceiverReturn