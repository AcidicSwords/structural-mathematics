import Std
namespace SignedVerifier

/-- The signs a and b give the two forbidden bits. -/
def avoids (x y a b : Bool) : Prop := ¬ (x = a ∧ y = b)

/-- In the child where the pivot hits its forbidden bit, the
    neighbor is forced. So a free neighbor survives at most once. -/
theorem free_once (a b : Bool)
    (left : ∀ y : Bool, avoids false y a b)
    (right : ∀ y : Bool, avoids true y a b) : False := by
  cases a
  · exact left b ⟨rfl, rfl⟩
  · exact right b ⟨rfl, rfl⟩

/-- A residual edge with such an endpoint cannot survive both children. -/
theorem edge_once (a b : Bool) (L R : Prop)
    (left : L → ∀ y : Bool, avoids false y a b)
    (right : R → ∀ y : Bool, avoids true y a b) : ¬ (L ∧ R) :=
  fun h => free_once a b (left h.1) (right h.2)

/-- Combine disjoint child counts for any fixed pivot on a common source. -/
def num {X : Type} (f : X → Bool) (xs : List X) :=
  (xs.filter f).length

theorem split_count {X : Type} (p f : X → Bool) (xs : List X) :
    num f xs = num (fun x => f x && !p x) xs + num (fun x => f x && p x) xs := by
  unfold num
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : f x <;> cases hp : p x <;> simp [hx,hp] at * <;> omega

/-- An empty child may also be a terminal leaf. -/
inductive Charge : Nat → Nat → Prop where
  | stop (e) : Charge e 1
  | step {e l r a b} (debit : l + r < e)
      (left : Charge l a) (right : Charge r b) : Charge e (a+b)

theorem leaf_bound {e n} (h : Charge e n) : n ≤ e + 1 := by
  induction h with
  | stop e => omega
  | step debit _ _ ih jh => omega

/-- The low-degree transitive consequence of two implication rows. -/
def failImp (x y : Bool) := x && !y
theorem transitive (x p y : Bool) :
    failImp x y = ((failImp x p && !y) ^^ (x && failImp p y)) := by
  cases x <;> cases p <;> cases y <;> decide

end SignedVerifier
