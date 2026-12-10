import Std
/- Exact Boolean phase cancellation and Gaussian elimination. -/
namespace SpectralCertificates.PhaseSum

def sgn (b : Bool) : Int := if b then -1 else 1

def eqs : List Bool → Int
  | [] => 1
  | b :: bs => (sgn false + sgn b) * eqs bs

/-- Fourier multipliers impose every equation, including inconsistent lists. -/
theorem eqs_filter (bs : List Bool) :
    eqs bs = if bs.all (!·) then 2 ^ bs.length else 0 := by
  induction bs with
  | nil => simp [eqs]
  | cons b bs ih =>
    cases b <;> simp [eqs, sgn, ih, Int.pow_succ]
    split <;> simp [Int.mul_comm]

def pair (x y a b c : Bool) := (x && y) ^^ (x && a) ^^ (y && b) ^^ c
def eliminated (a b c : Bool) := (a && b) ^^ c

theorem one_pair (a b c : Bool) :
    sgn (pair false false a b c) + sgn (pair false true a b c) +
    sgn (pair true false a b c) + sgn (pair true true a b c)
    = 2 * sgn (eliminated a b c) := by
  cases a <;> cases b <;> cases c <;> decide

def evalSum {X : Type} (f : X → Int) : List X → Int
  | [] => 0
  | x :: xs => f x + evalSum f xs

/-- No independence assumption on A, B and C, which share the same state. -/
theorem shared_elimination {X : Type} (A B C : X → Bool) (xs : List X) :
    evalSum (fun x => sgn (pair false false (A x) (B x) (C x)) +
      sgn (pair false true (A x) (B x) (C x)) +
      sgn (pair true false (A x) (B x) (C x)) +
      sgn (pair true true (A x) (B x) (C x))) xs =
    2 * evalSum (fun x => sgn (eliminated (A x) (B x) (C x))) xs := by
  induction xs with
  | nil => simp [evalSum]
  | cons x xs ih => simp only [evalSum, one_pair] at *
                    omega

theorem consistent_weight {X : Type} (Q : X → List Bool) (m : Nat)
    (hm : ∀ x, (Q x).length = m) (xs : List X) :
    evalSum (fun x => eqs (Q x)) xs =
      2 ^ m * ((xs.filter (fun x => (Q x).all (!·))).length : Int) := by
  induction xs with
  | nil => simp [evalSum]
  | cons x xs ih =>
    simp only [evalSum, eqs_filter, hm, List.filter_cons] at *
    rw [ih]
    split <;> simp [Int.mul_add, Int.add_comm]

/-- A colliding pair is an actual nonzero candidate in a linear fiber. -/
theorem collision_direction {X Y : Type}
    (code : X → Y) (add : X → X → X) (z : X)
    (hz : ∀ u v, add u v = z → u = v)
    (hc : ∀ u v, code u = code v → code (add u v) = code z)
    (cheap : X → Prop) (bound : ∀ u, code u = code z → cheap u)
    (u v : X) (ne : u ≠ v) (same : code u = code v) :
    add u v ≠ z ∧ cheap (add u v) :=
  ⟨fun h => ne (hz u v h), bound _ (hc u v same)⟩
end SpectralCertificates.PhaseSum
