import SourceDominance

/-!
# Exact twin quotient and its nontrivial counting fibers

Mutual source dominance gives identical positive roles and external exclusion
neighborhoods.  The internal exclusion is retained explicitly.  The OR quotient
has three lifts for a true quotient bit without an internal edge, and two with
an internal edge.  False has one lift.  No unweighted count preservation is
asserted.
-/

namespace HallPush.TwinQuotient

open PvsNP.CNF UniversalPush.TransversalBlocking
open CompatibilityPush.ClusterMatching HallPush.SourceDominance

variable {n b : Nat}

def Twins (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (keep drop : Fin n) : Prop :=
  Dominates blocks edges keep drop ∧ Dominates blocks edges drop keep

theorem twins_exact_repair (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (keep drop : Fin n)
    (ht : Twins blocks edges keep drop) (w : Fin n → Bool) :
    Sat w (source blocks edges) ↔
      Sat (repair keep drop w) (source blocks edges) ∧
        (Adjacent edges keep drop → ¬ (w keep = true ∧ w drop = true)) := by
  constructor
  · intro hw
    exact ⟨repair_preserves_source blocks edges keep drop ht.1 w hw,
      fun he => adjacent_not_both blocks edges w hw keep drop he⟩
  · rintro ⟨hr, hi⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨block, hb, rfl⟩ := List.mem_map.mp hc
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      obtain ⟨z, hz, hzt⟩ := source_block_true blocks edges (repair keep drop w) hr i
      obtain ⟨_, hzt | ⟨hzk, hdt⟩⟩ := (repair_true_iff keep drop z ht.1.1 w).mp hzt
      · exact (positive_sat_iff _ _).mpr ⟨z, hz, hzt⟩
      · subst z
        exact (positive_sat_iff _ _).mpr ⟨drop, ht.2.2.2.1 i hz, hdt⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      apply (edge_sat_iff _ _ _).mpr
      rintro ⟨ha, hb⟩
      by_cases had : e.1 = drop
      · have hbd : e.2 ≠ drop := by
          intro hbd
          exact ht.1.2.1 e he (had.trans hbd.symm)
        by_cases hbk : e.2 = keep
        · apply hi (Or.inr (by simpa only [← had, ← hbk] using he))
          exact ⟨hbk ▸ hb, had ▸ ha⟩
        · have hdrop : Adjacent edges drop e.2 := by
            left
            simpa only [← had] using he
          have hkeep := ht.2.2.2.2 e.2 hbd hbk hdrop
          apply adjacent_not_both blocks edges (repair keep drop w) hr keep e.2 hkeep
          exact ⟨(repair_true_iff keep drop keep ht.1.1 w).mpr
            ⟨ht.1.1, Or.inr ⟨rfl, had ▸ ha⟩⟩,
            (repair_true_iff keep drop e.2 ht.1.1 w).mpr ⟨hbd, Or.inl hb⟩⟩
      · by_cases hbd : e.2 = drop
        · by_cases hak : e.1 = keep
          · apply hi (Or.inl (by simpa only [← hak, ← hbd] using he))
            exact ⟨hak ▸ ha, hbd ▸ hb⟩
          · have hdrop : Adjacent edges drop e.1 := by
              right
              simpa only [← hbd] using he
            have hkeep := ht.2.2.2.2 e.1 had hak hdrop
            apply adjacent_not_both blocks edges (repair keep drop w) hr keep e.1 hkeep
            exact ⟨(repair_true_iff keep drop keep ht.1.1 w).mpr
              ⟨ht.1.1, Or.inr ⟨rfl, hbd ▸ hb⟩⟩,
              (repair_true_iff keep drop e.1 ht.1.1 w).mpr ⟨had, Or.inl ha⟩⟩
        · apply adjacent_not_both blocks edges (repair keep drop w) hr _ _ (Or.inl he)
          exact ⟨(repair_true_iff keep drop e.1 ht.1.1 w).mpr ⟨had, Or.inl ha⟩,
            (repair_true_iff keep drop e.2 ht.1.1 w).mpr ⟨hbd, Or.inl hb⟩⟩

def pairState (keep drop : Fin n) (outside : Fin n → Bool)
    (a c : Bool) (z : Fin n) : Bool :=
  if z = keep then a else if z = drop then c else outside z

theorem pairState_keep (keep drop : Fin n) (outside : Fin n → Bool) (a c : Bool) :
    pairState keep drop outside a c keep = a := by simp [pairState]

theorem pairState_drop (keep drop : Fin n) (hne : keep ≠ drop)
    (outside : Fin n → Bool) (a c : Bool) :
    pairState keep drop outside a c drop = c := by
  simp [pairState, Ne.symm hne]

theorem repair_pairState (keep drop : Fin n) (hne : keep ≠ drop)
    (outside : Fin n → Bool) (a c : Bool) :
    repair keep drop (pairState keep drop outside a c) =
      pairState keep drop outside (a || c) false := by
  funext z
  by_cases hk : z = keep
  · subst z; simp [repair, pairState, hne, Ne.symm hne]
  · by_cases hd : z = drop
    · subst z; simp [repair, pairState, Ne.symm hne]
    · simp [repair, pairState, hk, hd]

theorem pair_state_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (keep drop : Fin n)
    (ht : Twins blocks edges keep drop) (outside : Fin n → Bool) (a c : Bool) :
    Sat (pairState keep drop outside a c) (source blocks edges) ↔
      Sat (pairState keep drop outside (a || c) false) (source blocks edges) ∧
        (Adjacent edges keep drop → ¬ (a = true ∧ c = true)) := by
  rw [twins_exact_repair blocks edges keep drop ht,
    repair_pairState keep drop ht.1.1, pairState_keep, pairState_drop keep drop ht.1.1]

noncomputable def indicator (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

theorem indicator_true : indicator True = 1 := by simp [indicator]
theorem indicator_false : indicator False = 0 := by simp [indicator]

/-- Exactly four pair settings are inspected; `t` is the retained OR bit. -/
noncomputable def fiberCount (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (keep drop : Fin n)
    (outside : Fin n → Bool) (t : Bool) : Nat :=
  indicator ((false || false) = t ∧
    Sat (pairState keep drop outside false false) (source blocks edges)) +
  indicator ((false || true) = t ∧
    Sat (pairState keep drop outside false true) (source blocks edges)) +
  indicator ((true || false) = t ∧
    Sat (pairState keep drop outside true false) (source blocks edges)) +
  indicator ((true || true) = t ∧
    Sat (pairState keep drop outside true true) (source blocks edges))

theorem twin_fiber_count (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (keep drop : Fin n)
    (ht : Twins blocks edges keep drop) (outside : Fin n → Bool) (t : Bool) :
    fiberCount blocks edges keep drop outside t =
      indicator (Sat (pairState keep drop outside t false) (source blocks edges)) *
        (if t then if Adjacent edges keep drop then 2 else 3 else 1) := by
  classical
  have h01 : Sat (pairState keep drop outside false true) (source blocks edges) ↔
      Sat (pairState keep drop outside true false) (source blocks edges) := by
    simpa using pair_state_exact blocks edges keep drop ht outside false true
  have h11 : Sat (pairState keep drop outside true true) (source blocks edges) ↔
      Sat (pairState keep drop outside true false) (source blocks edges) ∧
        ¬ Adjacent edges keep drop := by
    simpa using pair_state_exact blocks edges keep drop ht outside true true
  unfold fiberCount
  simp only [h01, h11]
  cases t <;> by_cases he : Adjacent edges keep drop <;>
    by_cases hs0 : Sat (pairState keep drop outside false false) (source blocks edges) <;>
    by_cases hs1 : Sat (pairState keep drop outside true false) (source blocks edges) <;>
    simp [indicator, he, hs0, hs1]

end HallPush.TwinQuotient
