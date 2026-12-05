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



/-! ## Exact generated-source identity (no pre-acquired return algebra) -/

/-- The entire augmented action retains each complete port label `B ∘ C_j`. -/
def augmented (A : α → V →ₗ[R] V) (B : U →ₗ[R] V)
    (C : J → V →ₗ[R] U) : α ⊕ J → V →ₗ[R] V
  | .inl a => A a
  | .inr j => B.comp (C j)

def augmentedWord (A : α → V →ₗ[R] V) (B : U →ₗ[R] V)
    (C : J → V →ₗ[R] U) : List (α ⊕ J) → V →ₗ[R] V
  | [] => LinearMap.id
  | t :: w => (augmented A B C t).comp (augmentedWord A B C w)

/-- Acquired ambient source module: its seed is `B b`, not a full matrix. -/
def actualSource (A : α → V →ₗ[R] V) (B : U →ₗ[R] V)
    (C : J → V →ₗ[R] U) (b : U) : Submodule R V :=
  Submodule.span R (Set.range fun w : List (α ⊕ J) =>
    augmentedWord A B C w (B b))

/-- The complete receiver suffix, expressed using only actual words. -/
def actualSuffix (A : α → V →ₗ[R] V) (B : U →ₗ[R] V)
    (C : J → V →ₗ[R] U) (b : U) : Submodule R U :=
  Submodule.span R (Set.range fun w : List (J × List α) =>
    returnWord A B C w b)

private theorem actual_seed (A : α → V →ₗ[R] V) (B : U →ₗ[R] V)
    (C : J → V →ₗ[R] U) (b : U) :
    B b ∈ actualSource A B C b := by
  exact Submodule.subset_span ⟨[], rfl⟩

private theorem actual_nominal_closed (A : α → V →ₗ[R] V)
    (B : U →ₗ[R] V) (C : J → V →ₗ[R] U) (b : U)
    (a : α) {v : V} (hv : v ∈ actualSource A B C b) :
    A a v ∈ actualSource A B C b := by
  have h : actualSource A B C b ≤ (actualSource A B C b).comap (A a) := by
    apply Submodule.span_le.mpr
    rintro y ⟨w, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl a :: w, rfl⟩
  exact h hv

private theorem actual_mark_closed (A : α → V →ₗ[R] V)
    (B : U →ₗ[R] V) (C : J → V →ₗ[R] U) (b : U)
    (j : J) {v : V} (hv : v ∈ actualSource A B C b) :
    B (C j v) ∈ actualSource A B C b := by
  have h : actualSource A B C b ≤ (actualSource A B C b).comap (B.comp (C j)) := by
    apply Submodule.span_le.mpr
    rintro y ⟨w, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr j :: w, rfl⟩
  exact h hv

private theorem append_nominal (A : α → V →ₗ[R] V)
    (pre : List α) (a : α) (v : V) :
    nominal A pre (A a v) = nominal A (pre ++ [a]) v := by
  induction pre with
  | nil => rfl
  | cons h tail ih =>
      change A h (nominal A tail (A a v)) =
        A h (nominal A (tail ++ [a]) v)
      rw [ih]

/-- The actual suffix module is closed under prepending one lawful return. -/
private theorem actualSuffix_closed (A : α → V →ₗ[R] V)
    (B : U →ₗ[R] V) (C : J → V →ₗ[R] U) (b : U)
    (j : J) (pre : List α) {u : U}
    (hu : u ∈ actualSuffix A B C b) :
    returnOp A B C j pre u ∈ actualSuffix A B C b := by
  have h : actualSuffix A B C b ≤
      (actualSuffix A B C b).comap (returnOp A B C j pre) := by
    apply Submodule.span_le.mpr
    rintro y ⟨w, rfl⟩
    exact Submodule.subset_span ⟨(j, pre) :: w, rfl⟩
  exact h hu

/-- A source word with an initial named port is a sequence of *actual whole*
returns, even if its source word has internal nominal segments and marks. -/
private theorem source_to_suffix (A : α → V →ₗ[R] V)
    (B : U →ₗ[R] V) (C : J → V →ₗ[R] U) (b : U)
    (w : List (α ⊕ J)) :
    ∀ (j : J) (pre : List α),
      C j (nominal A pre (augmentedWord A B C w (B b))) ∈
        actualSuffix A B C b := by
  induction w with
  | nil =>
      intro j pre
      exact Submodule.subset_span ⟨[(j, pre)], rfl⟩
  | cons t rest ih =>
      intro j pre
      cases t with
      | inl a =>
          change C j (nominal A pre
            (A a (augmentedWord A B C rest (B b)))) ∈ actualSuffix A B C b
          rw [append_nominal]
          exact ih j (pre ++ [a])
      | inr j2 =>
          change returnOp A B C j pre
            (C j2 (augmentedWord A B C rest (B b))) ∈ actualSuffix A B C b
          have hk : C j2 (augmentedWord A B C rest (B b)) ∈
              actualSuffix A B C b := by
            simpa [nominal] using ih j2 []
          exact actualSuffix_closed A B C b j pre hk

/-- Main exactness theorem. The receiver interface is acquired from a
`d`-vector source orbit, *not* from the complete return matrix algebra. -/
theorem suffix_exact_from_source (A : α → V →ₗ[R] V)
    (B : U →ₗ[R] V) (C : J → V →ₗ[R] U) (b : U) :
    suffixChart C b (actualSource A B C b) = actualSuffix A B C b := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro u hu
    rcases hu with heq | ⟨j,v,hv,heq⟩
    · rw [heq]
      exact Submodule.subset_span ⟨[], rfl⟩
    · rw [← heq]
      have h : actualSource A B C b ≤
          (actualSuffix A B C b).comap (C j) := by
        apply Submodule.span_le.mpr
        rintro y ⟨w, rfl⟩
        simpa [nominal] using source_to_suffix A B C b w j []
      exact h hv
  · apply Submodule.span_le.mpr
    rintro u ⟨w, rfl⟩
    exact returnWord_closed A B C b (actualSource A B C b)
      (actual_seed A B C b)
      (fun a v hv => actual_nominal_closed A B C b a hv)
      (fun j v hv => actual_mark_closed A B C b j hv)
      w (suffix_seed_mem C b (actualSource A B C b))

/-- The actual all-word receiver relation is exactly equality on the compiled
source-generated suffix chart. No finite horizon, independent marks, or
additional full-algebra construction is assumed. -/
theorem all_future_iff_source_chart (A : α → V →ₗ[R] V)
    (B : U →ₗ[R] V) (C : J → V →ₗ[R] U) (b : U)
    (x y : U →ₗ[R] R) :
    (∀ w : List (J × List α),
      x (returnWord A B C w b) = y (returnWord A B C w b)) ↔
      ∀ u ∈ suffixChart C b (actualSource A B C b), x u = y u := by
  constructor
  · intro h u hu
    rw [suffix_exact_from_source A B C b] at hu
    have hker : actualSuffix A B C b ≤ LinearMap.ker (x - y) := by
      apply Submodule.span_le.mpr
      rintro z ⟨w, rfl⟩
      change (x - y) (returnWord A B C w b) = 0
      simp [LinearMap.sub_apply, h w]
    have hz := hker hu
    change x u - y u = 0 at hz
    exact sub_eq_zero.mp hz
  · intro h w
    exact all_future_scalar A B C b (actualSource A B C b)
      (actual_seed A B C b)
      (fun a v hv => actual_nominal_closed A B C b a hv)
      (fun j v hv => actual_mark_closed A B C b j hv)
      x y h w

end SpectralCertificates.ReceiverReturn