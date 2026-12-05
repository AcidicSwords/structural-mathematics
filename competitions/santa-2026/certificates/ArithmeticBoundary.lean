import Mathlib

namespace SantaCompetition.ArithmeticBoundary

variable {V : Type*}

/-- An arbitrary exact arithmetic grammar; the relation includes all legal
operand and output constraints. This reachability forgets register capacity. -/
inductive Reached (E : V → V → V → Prop) (S A : Set V) : V → Prop
  | initial {v : V} : v ∈ S → Reached E S A v
  | write {a b v : V} : v ∈ A → Reached E S A a → Reached E S A b →
      E a b v → Reached E S A v

def Entry (E : V → V → V → Prop) (R : Set V) (v : V) : Prop :=
  v ∉ R ∧ ∃ a ∈ R, ∃ b ∈ R, E a b v

def TargetClosed (E : V → V → V → Prop) (T R : Set V) : Prop :=
  ∀ ⦃a b v : V⦄, v ∈ T → a ∈ R → b ∈ R → E a b v → v ∈ R

theorem reached_contained (E : V → V → V → Prop) (S A R : Set V)
    (hs : S ⊆ R) (hc : TargetClosed E A R) :
    ∀ ⦃v : V⦄, Reached E S A v → v ∈ R := by
  intro v hv
  induction hv with
  | initial hv => exact hs hv
  | write hv ha hb he ia ib => exact hc hv ia ib he

/-- Every successful auxiliary support hits every target-closed separating
boundary, and this condition is sufficient for actual rooted reachability. -/
theorem target_boundary_iff (E : V → V → V → Prop) (S T H : Set V) :
    T ⊆ {v | Reached E S (T ∪ H) v} ↔
      ∀ R : Set V, S ⊆ R → TargetClosed E T R → ¬ T ⊆ R →
        ∃ v ∈ H, Entry E R v := by
  classical
  constructor
  · intro h R hs hc hm
    by_contra hn
    have hclosed : TargetClosed E (T ∪ H) R := by
      intro a b v hv ha hb he
      rcases hv with ht | hh
      · exact hc ht ha hb he
      · by_contra hnot
        exact hn ⟨v, hh, hnot, a, ha, b, hb, he⟩
    apply hm
    intro v hv
    exact reached_contained E S (T ∪ H) R hs hclosed (h hv)
  · intro h
    let R : Set V := {v | Reached E S (T ∪ H) v}
    change T ⊆ R
    by_contra hbad
    have hs : S ⊆ R := by
      intro v hv
      exact Reached.initial hv
    have hc : TargetClosed E T R := by
      intro a b v hv ha hb he
      exact Reached.write (Or.inl hv) ha hb he
    obtain ⟨v, hv, hnot, a, ha, b, hb, he⟩ := h R hs hc hbad
    exact hnot (Reached.write (Or.inr hv) ha hb he)

#print axioms reached_contained
#print axioms target_boundary_iff

end SantaCompetition.ArithmeticBoundary
