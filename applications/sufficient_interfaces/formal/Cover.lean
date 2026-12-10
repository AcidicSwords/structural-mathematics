import Space
namespace Joint

/-- A disjoint decomposition into affine pieces. Empty leaves are permitted
and still count toward the size bound. -/
inductive Cover {I : Type} : (Vec I → Prop) → Nat → Prop
  | leaf {P} (flat : Flat P) : Cover P 1
  | join {P Q R} {m n : Nat} (l : Cover P m) (r : Cover Q n)
      (disj : ∀ x, P x → Q x → False)
      (union : ∀ x, R x ↔ P x ∨ Q x) : Cover R (m+n)

theorem cover_positive {I : Type} {P : Vec I → Prop} {k : Nat} (cv : Cover P k) :
    0 < k := by
  induction cv <;> omega
end Joint
