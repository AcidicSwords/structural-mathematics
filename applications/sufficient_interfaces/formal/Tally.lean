import Cover
import AffineCount

/-!
A count is assembled with one entry per leaf of a certified affine
partition. Empty leaves contribute zero. The cardinality statement is
about the original witness predicate, even after a change of frame.
-/
namespace Joint

variable {I J : Type}

inductive Tally (is : List I) : (Vec I → Prop) → Nat → Nat → Prop
  | blank {P} (empty : ¬ ∃ x, P x) : Tally is P 1 0
  | flat {P} (hp : Flat P) (ne : ∃ x, P x) :
      Tally is P 1 (2 ^ dim is (dir P))
  | join {P Q R} {k l n m : Nat} (left : Tally is P k n)
      (right : Tally is Q l m) (disj : ∀ x, P x → Q x → False)
      (union : ∀ x, R x ↔ P x ∨ Q x) : Tally is R (k+l) (n+m)

theorem cover_tally {is : List I} {P : Vec I → Prop} {k : Nat}
    (c : Cover P k) : ∃ n, Tally is P k n := by
  classical
  induction c with
  | @leaf P flat =>
    by_cases ne : ∃ x, P x
    · exact ⟨_,.flat flat ne⟩
    · exact ⟨_,.blank ne⟩
  | join _ _ disj union left right =>
    obtain ⟨_,l⟩ := left
    obtain ⟨_,r⟩ := right
    exact ⟨_,.join l r disj union⟩

theorem tally_cover {is : List I} {P : Vec I → Prop} {k n : Nat}
    (t : Tally is P k n) : Cover P k := by
  induction t with
  | blank empty => exact .leaf (fun x _ _ hx _ _ => False.elim (empty ⟨x,hx⟩))
  | flat hp _ => exact .leaf hp
  | join _ _ disj union left right => exact .join left right disj union

theorem tally_sound {is : List I} {P : Vec I → Prop} {k n : Nat}
    (cov : Covers is) (t : Tally is P k n) : HasCount P n := by
  induction t with
  | blank empty => exact hasCount_empty empty
  | flat hp ne => exact flat_count cov hp ne
  | join _ _ disj union left right => exact hasCount_join left right disj union

/-- Counts agree even if the two partitions have different shapes and sizes
and the coordinate lists use different orders or repeat coordinates. -/
theorem tally_unique {is js : List I} {P : Vec I → Prop} {k l n m : Nat}
    (ci : Covers is) (cj : Covers js) (t : Tally is P k n) (u : Tally js P l m) :
    n = m :=
  hasCount_unique (tally_sound ci t) (tally_sound cj u)

theorem hasCount_frame {P : Vec I → Prop} {Q : Vec J → Prop} {n : Nat}
    (f : Vec I → Vec J) (g : Vec J → Vec I)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y)
    (bind : ∀ x, P x ↔ Q (f x)) : HasCount P n ↔ HasCount Q n := by
  constructor
  · intro h
    apply hasCount_transport h f
    · intro x y _ _ he
      simpa only [gf] using congrArg g he
    · intro y
      constructor
      · intro hq
        exact ⟨g y, (bind _).mpr (by rwa [fg]), fg y⟩
      · rintro ⟨x,hx,rfl⟩
        exact (bind _).mp hx
  · intro h
    apply hasCount_transport h g
    · intro x y _ _ he
      simpa only [fg] using congrArg f he
    · intro x
      constructor
      · intro hp
        exact ⟨f x, (bind _).mp hp, gf x⟩
      · rintro ⟨y,hy,rfl⟩
        exact (bind _).mpr (by rwa [fg])

theorem tally_frame {P : Vec I → Prop} {Q : Vec J → Prop} {is : List J} {k n : Nat}
    (f : Vec I → Vec J) (g : Vec J → Vec I)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y)
    (bind : ∀ x, P x ↔ Q (f x)) (cov : Covers is) (t : Tally is Q k n) :
    HasCount P n :=
  (hasCount_frame f g gf fg bind).mpr (tally_sound cov t)

/-- The same inverse used to transport the count lifts each individual
transformed witness back to the source. -/
theorem frame_lift {P : Vec I → Prop} {Q : Vec J → Prop}
    (f : Vec I → Vec J) (g : Vec J → Vec I) (fg : ∀ y, f (g y) = y)
    (bind : ∀ x, P x ↔ Q (f x)) {y : Vec J} (hy : Q y) : P (g y) :=
  (bind _).mpr (by rwa [fg])

end Joint
