import Std

/-!
Logical kernel for the finite-interface certificate in common_structure.md.
This file checks transport through every finite word once actual generator
closure is supplied. It also checks an explicit finite-field counterexample
to inferring actual closure from a zero bilinear squared residual.
It does not formalize Hilbert-space positivity, spectral theory, or factoring.
-/

namespace CommonClosure

universe u v w z

/-- Letters are applied from the head of the list to its tail. -/
def run {S : Type u} {X : Type v} (A : S → X → X) : List S → X → X
  | [], x => x
  | j :: rest, x => run A rest (A j x)

/-- Actual closure of generators is sufficient for every finite continuation. -/
theorem embedding_transport {S : Type u} {X : Type v} {Y : Type w}
    (A : S → X → X) (B : S → Y → Y) (E : Y → X)
    (closed : ∀ j y, A j (E y) = E (B j y))
    (word : List S) (y : Y) :
    run A word (E y) = E (run B word y) := by
  induction word generalizing y with
  | nil => rfl
  | cons j rest ih =>
    simp only [run]
    rw [closed]
    exact ih (B j y)

theorem observation_transport {S : Type u} {X : Type v} {Y : Type w}
    {Z : Type z} (A : S → X → X) (B : S → Y → Y) (E : Y → X)
    (closed : ∀ j y, A j (E y) = E (B j y))
    (observe : X → Z) (word : List S) (y : Y) :
    observe (run A word (E y)) = observe (E (run B word y)) :=
  congrArg observe (embedding_transport A B E closed word y)

/-- The dual orientation: the quotient commutes with every continuation. -/
theorem quotient_transport {S : Type u} {X : Type v} {Y : Type w}
    (A : S → X → X) (B : S → Y → Y) (C : X → Y)
    (closed : ∀ j x, C (A j x) = B j (C x))
    (word : List S) (x : X) :
    C (run A word x) = run B word (C x) := by
  induction word generalizing x with
  | nil => rfl
  | cons j rest ih =>
    simp only [run]
    rw [ih, closed]

def FutureEq {S : Type u} {X : Type v} {Z : Type z}
    (A : S → X → X) (observe : X → Z) (x y : X) : Prop :=
  ∀ word : List S, observe (run A word x) = observe (run A word y)

theorem future_equivalence_stable {S : Type u} {X : Type v} {Z : Type z}
    (A : S → X → X) (observe : X → Z) {x y : X}
    (h : FutureEq A observe x y) (j : S) :
    FutureEq A observe (A j x) (A j y) := by
  intro word
  exact h (j :: word)

theorem equal_code_preserves_all_consequences
    {S : Type u} {X : Type v} {Y : Type w} {Z : Type z}
    (A : S → X → X) (B : S → Y → Y) (C : X → Y)
    (closed : ∀ j x, C (A j x) = B j (C x))
    (observe : X → Z) (decode : Y → Z)
    (factored : ∀ x, observe x = decode (C x))
    {x y : X} (h : C x = C y) : FutureEq A observe x y := by
  intro word
  rw [factored, factored,
      quotient_transport A B C closed word x,
      quotient_transport A B C closed word y, h]

theorem current_observation_need_not_be_stable :
    let observe : Bool × Bool → Bool := fun x => x.1
    let step : Bool × Bool → Bool × Bool := fun x => (x.2, x.1)
    let x := (false, false)
    let y := (false, true)
    observe x = observe y ∧ observe (step x) ≠ observe (step y) := by
  decide

structure Vector3 where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq

def zero3 : Vector3 := ⟨0, 0, 0⟩
def seed3 : Vector3 := ⟨1, 0, 0⟩

/-- The explicit symmetric matrix from the report, calculated modulo five. -/
def step5 (v : Vector3) : Vector3 :=
  ⟨(v.y + 2 * v.z) % 5, (v.x + v.y) % 5, (2 * v.x) % 5⟩

def dot5 (u v : Vector3) : Nat :=
  (u.x * v.x + u.y * v.y + u.z * v.z) % 5

def iterate5 : Nat → Vector3
  | 0 => seed3
  | n + 1 => step5 (iterate5 n)

def moment5 (n : Nat) : Nat := dot5 seed3 (iterate5 n)

theorem zero_squared_residual_does_not_force_zero :
    dot5 (step5 seed3) (step5 seed3) = 0 ∧ step5 seed3 ≠ zero3 := by
  decide

theorem exact_hankel_flatness_can_fail_to_propagate :
    moment5 0 = 1 ∧ moment5 1 = 0 ∧ moment5 2 = 0 ∧ moment5 3 = 1 := by
  decide

end CommonClosure
