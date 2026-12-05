import Mathlib

/-!
# AG.01 and AG.05: exact joint images and nonlinear observer closure.

The row frame and the rectangular factorization are supplied. Existence and
the finite-ring pivot algorithm, the factorial grid, the raised-precision
mask, and the query-count theorem are separate obligations.
-/
namespace SpectralCertificates.AlgebraicObserver

section Port
variable {R n k s r : Type*} [Semiring R]
variable [Fintype n] [Fintype k] [Fintype s] [Fintype r]
variable [DecidableEq n] [DecidableEq k]

/-- The entire joint port image, not only each component separately, has
    an exact smaller parametrization when the frame and the row embedding
    identities hold. -/
theorem joint_port_range
    (P : Matrix n s R) (P0 : Matrix k s R)
    (U V : Matrix n n R) (J : Matrix n k R) (K : Matrix k n R)
    (hVU : V * U = 1) (hKJ : K * J = 1)
    (hPort : U * P = J * P0) :
    Set.range (fun Z : Matrix r n R => Z * P) =
      Set.range (fun Y : Matrix r k R => Y * P0) := by
  have hp : P = (V * J) * P0 := by
    calc
      P = (1 : Matrix n n R) * P := (Matrix.one_mul _).symm
      _ = (V * U) * P := by rw [hVU]
      _ = V * (U * P) := Matrix.mul_assoc _ _ _
      _ = V * (J * P0) := by rw [hPort]
      _ = (V * J) * P0 := (Matrix.mul_assoc _ _ _).symm
  ext W
  constructor
  · rintro ⟨Z, rfl⟩
    refine ⟨Z * (V * J), ?_⟩
    calc
      (Z * (V * J)) * P0 = Z * ((V * J) * P0) :=
        Matrix.mul_assoc _ _ _
      _ = Z * P := by rw [← hp]
  · rintro ⟨Y, rfl⟩
    refine ⟨(Y * K) * U, ?_⟩
    calc
      ((Y * K) * U) * P = (Y * K) * (U * P) :=
        Matrix.mul_assoc _ _ _
      _ = (Y * K) * (J * P0) := by rw [hPort]
      _ = ((Y * K) * J) * P0 := (Matrix.mul_assoc _ _ _).symm
      _ = (Y * (K * J)) * P0 := by rw [Matrix.mul_assoc Y K J]
      _ = Y * P0 := by rw [hKJ, Matrix.mul_one]

/-- Any shared observation of the joint image can be evaluated before or
    after the exact factor translation. -/
theorem joint_port_observation_iff
    {O : Type*} (P : Matrix n s R) (P0 : Matrix k s R)
    (U V : Matrix n n R) (J : Matrix n k R) (K : Matrix k n R)
    (hVU : V * U = 1) (hKJ : K * J = 1)
    (hPort : U * P = J * P0) (test : Matrix r s R → O)
    (property : O → Prop) :
    (∀ Z : Matrix r n R, property (test (Z * P))) ↔
      ∀ Y : Matrix r k R, property (test (Y * P0)) := by
  have hr := joint_port_range (r := r) P P0 U V J K hVU hKJ hPort
  constructor
  · intro h Y
    have hm : Y * P0 ∈ Set.range (fun Z : Matrix r n R => Z * P) := by
      rw [hr]
      exact ⟨Y, rfl⟩
    rcases hm with ⟨Z, hz⟩
    rw [← hz]
    exact h Z
  · intro h Z
    have hm : Z * P ∈ Set.range (fun Y : Matrix r k R => Y * P0) := by
      rw [← hr]
      exact ⟨Z, rfl⟩
    rcases hm with ⟨Y, hy⟩
    rw [← hy]
    exact h Y

end Port

section Semantic
variable {X Y A I O R : Type*}

/-- Chronological source words. -/
def run (T : A → X → X) : List A → X → X
  | [], x => x
  | a :: w, x => run T w (T a x)

def SameCode (f : I → X → R) (x y : X) : Prop :=
  ∀ i, f i x = f i y

theorem same_code_run (T : A → X → X) (f : I → X → R)
    (hStep : ∀ a x y, SameCode f x y → SameCode f (T a x) (T a y))
    (w : List A) {x y : X} (h : SameCode f x y) :
    SameCode f (run T w x) (run T w y) := by
  induction w generalizing x y with
  | nil => exact h
  | cons a w ih => exact ih (hStep a x y h)

/-- Functional rather than linear dependency suffices for exact
    contextual equality, provided retained tests have actual provenance. -/
theorem semantic_observer_iff (T : A → X → X)
    (o : O → X → R) (f : I → X → R)
    (hSeed : ∀ j x y, SameCode f x y → o j x = o j y)
    (hStep : ∀ a x y, SameCode f x y → SameCode f (T a x) (T a y))
    (hTag : ∀ i, ∃ (j : O) (w : List A), ∀ z : X, f i z = o j (run T w z))
    (x y : X) :
    SameCode f x y ↔ ∀ w j, o j (run T w x) = o j (run T w y) := by
  constructor
  · intro h w j
    exact hSeed j _ _ (same_code_run T f hStep w h)
  · intro h i
    obtain ⟨j, w, hi⟩ := hTag i
    rw [hi x, hi y]
    exact h w j

/-- Arbitrary certified decoders, including polynomial decoders, give
    execution directly in the code. Their values outside the attained
    image do not affect this theorem. -/
theorem decoded_word (T : A → X → X) (Q : X → Y)
    (D : A → Y → Y) (hStep : ∀ a x, Q (T a x) = D a (Q x))
    (w : List A) (x : X) :
    Q (run T w x) = run D w (Q x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
      change Q (run T w (T a x)) = run D w (D a (Q x))
      rw [ih, hStep]

end Semantic

#print axioms joint_port_range
#print axioms joint_port_observation_iff
#print axioms semantic_observer_iff
#print axioms decoded_word

end SpectralCertificates.AlgebraicObserver
