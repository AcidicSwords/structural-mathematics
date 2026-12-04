import Mathlib

namespace SantaCompetition.CutInterfaces

variable {V : Type*}

noncomputable def flag (P : Prop) : ℤ := by
  classical
  exact if P then 1 else 0

/-- One unit whenever the producer belongs to the ideal and at least one consumer
lies outside it. Including the producer in the second term covers empty fanout. -/
noncomputable def liveAtom (v : V) (children A : Set V) : ℤ :=
  flag (v ∈ A) - flag (insert v children ⊆ A)

theorem liveAtom_submodular (v : V) (children A B : Set V) :
    liveAtom v children (A ∩ B) + liveAtom v children (A ∪ B) ≤
      liveAtom v children A + liveAtom v children B := by
  classical
  have hm : flag (v ∈ A ∩ B) + flag (v ∈ A ∪ B) =
      flag (v ∈ A) + flag (v ∈ B) := by
    by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> simp [flag, ha, hb]
  let K := insert v children
  have hs : flag (K ⊆ A) + flag (K ⊆ B) ≤
      flag (K ⊆ A ∩ B) + flag (K ⊆ A ∪ B) := by
    by_cases ha : K ⊆ A
    · have hu : K ⊆ A ∪ B := ha.trans Set.subset_union_left
      by_cases hb : K ⊆ B <;> simp [flag, Set.subset_inter_iff, ha, hb, hu]
    · by_cases hb : K ⊆ B
      · have hu : K ⊆ A ∪ B := hb.trans Set.subset_union_right
        simp [flag, Set.subset_inter_iff, ha, hb, hu]
      · by_cases hu : K ⊆ A ∪ B <;> simp [flag, Set.subset_inter_iff, ha, hb, hu]
  unfold liveAtom
  dsimp [K] at hs
  omega

/-- The uncrossing step for two successively pinned minimization problems.
Their intersection must be earlier-feasible and their union later-feasible.
Only the earlier minimizer needs to be the inclusion-smallest one. -/
theorem least_optimum_nested (f : Set V → ℤ) (earlier later : Set (Set V))
    (A B : Set V)
    (submod : f (A ∩ B) + f (A ∪ B) ≤ f A + f B)
    (meetOK : A ∩ B ∈ earlier) (joinOK : A ∪ B ∈ later)
    (firstMin : ∀ X ∈ earlier, f A ≤ f X)
    (secondMin : ∀ Y ∈ later, f B ≤ f Y)
    (firstLeast : ∀ X ∈ earlier, f X = f A → A ⊆ X) : A ⊆ B := by
  have hm := firstMin _ meetOK
  have hj := secondMin _ joinOK
  have heq : f (A ∩ B) = f A := by omega
  exact (firstLeast _ meetOK heq).trans Set.inter_subset_right

#print axioms liveAtom_submodular
#print axioms least_optimum_nested

end SantaCompetition.CutInterfaces
