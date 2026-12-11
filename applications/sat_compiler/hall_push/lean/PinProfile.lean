import ConditionedMatching
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi

/-!
# Receiver-sufficient profiles for fully assigned pins

Once every coordinate of D is pinned, the exterior receiver needs to know
which positive blocks have been hit and which outside atoms are forbidden.
All outside atoms are included, even atoms with no positive-block owner.
Safety among selected pins remains an explicit condition.

These are terminal profiles.  They are not claimed to be congruent under
adding future pins: that operation also needs the blocked future coordinates.
No polynomial bound on profile count or profile acquisition is asserted.
-/

namespace CompatibilityPush.PinProfile

open PvsNP.CNF
open CompatibilityPush.ClusterMatching CompatibilityPush.ConditionedMatching

variable {n b : Nat}

def coveredBlocks (blocks : Fin b → List (Fin n)) (selected : Finset (Fin n)) : Finset (Fin b) :=
  Finset.univ.filter (fun i => ∃ v ∈ blocks i, v ∈ selected)

def outsideNeighbors (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun v => v ∉ deleted ∧ ∃ u ∈ selected, Adjacent edges u v)

def profile (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) : Finset (Fin b) × Finset (Fin n) :=
  (coveredBlocks blocks selected, outsideNeighbors edges deleted selected)

def Dominates (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted first second : Finset (Fin n)) : Prop :=
  coveredBlocks blocks first ⊆ coveredBlocks blocks second ∧
    outsideNeighbors edges deleted second ⊆ outsideNeighbors edges deleted first

theorem mem_coveredBlocks (blocks : Fin b → List (Fin n)) (selected : Finset (Fin n)) (i : Fin b) :
    i ∈ coveredBlocks blocks selected ↔ ∃ v ∈ blocks i, v ∈ selected := by
  simp [coveredBlocks]

theorem mem_outsideNeighbors (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (v : Fin n) :
    v ∈ outsideNeighbors edges deleted selected ↔
      v ∉ deleted ∧ ∃ u ∈ selected, Adjacent edges u v := by
  simp [outsideNeighbors]

theorem equal_profile_dominates (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted first second : Finset (Fin n))
    (he : profile blocks edges deleted first = profile blocks edges deleted second) :
    Dominates blocks edges deleted first second := by
  have hcovered := congrArg Prod.fst he
  have houtside := congrArg Prod.snd he
  change coveredBlocks blocks first = coveredBlocks blocks second at hcovered
  change outsideNeighbors edges deleted first = outsideNeighbors edges deleted second at houtside
  exact ⟨fun _ h => hcovered ▸ h, fun _ h => houtside.symm ▸ h⟩

def overwrite (deleted selected : Finset (Fin n)) (w : Fin n → Bool) : Fin n → Bool :=
  fun v => if v ∈ deleted then decide (v ∈ selected) else w v

theorem overwrite_inside (deleted selected : Finset (Fin n)) (w : Fin n → Bool)
    (v : Fin n) (hv : v ∈ deleted) :
    overwrite deleted selected w v = decide (v ∈ selected) := by
  simp [overwrite, hv]

theorem overwrite_outside (deleted selected : Finset (Fin n)) (w : Fin n → Bool)
    (v : Fin n) (hv : v ∉ deleted) : overwrite deleted selected w v = w v := by
  simp [overwrite, hv]

theorem overwrite_pins (deleted selected : Finset (Fin n)) (w : Fin n → Bool) :
    Pins deleted selected (overwrite deleted selected w) := by
  intro v hv
  exact overwrite_inside deleted selected w v hv

theorem overwrite_eq_self (deleted selected : Finset (Fin n)) (w : Fin n → Bool)
    (hp : Pins deleted selected w) : overwrite deleted selected w = w := by
  funext v
  by_cases hv : v ∈ deleted
  · exact (overwrite_inside deleted selected w v hv).trans (hp v hv).symm
  · exact overwrite_outside deleted selected w v hv

theorem overwrite_overwrite (deleted first second : Finset (Fin n)) (w : Fin n → Bool) :
    overwrite deleted first (overwrite deleted second w) = overwrite deleted first w := by
  funext v
  by_cases hv : v ∈ deleted <;> simp [overwrite, hv]

theorem source_model_forbids_outside_neighbors (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (ht : selected ⊆ deleted) (w : Fin n → Bool)
    (hw : Sat w (source blocks edges)) (hp : Pins deleted selected w)
    (v : Fin n) (hv : v ∈ outsideNeighbors edges deleted selected) : w v = false := by
  obtain ⟨_, u, hu, hadj⟩ := (mem_outsideNeighbors edges deleted selected v).mp hv
  cases he : w v with
  | false => rfl
  | true =>
      exact False.elim (adjacent_not_both blocks edges w hw u v hadj
        ⟨pinned_true ht hp hu, he⟩)

/-- No ownership, looplessness, or clique hypothesis is needed.  This theorem
transports every model, not just a normalized selector witness. -/
theorem dominant_pins_transport_model (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted first second : Finset (Fin n))
    (ht1 : first ⊆ deleted) (ht2 : second ⊆ deleted)
    (hs2 : SafePins edges second) (hd : Dominates blocks edges deleted first second)
    (w : Fin n → Bool) (hw : Sat w (source blocks edges)) (hp : Pins deleted first w) :
    Sat (overwrite deleted second w) (source blocks edges) ∧
      Pins deleted second (overwrite deleted second w) := by
  refine ⟨(source_semantics blocks edges _).mpr ?_, overwrite_pins deleted second w⟩
  have hsem := (source_semantics blocks edges w).mp hw
  constructor
  · intro i
    by_cases hi : i ∈ coveredBlocks blocks first
    · obtain ⟨v, hv, hsel⟩ := (mem_coveredBlocks blocks second i).mp (hd.1 hi)
      refine ⟨v, hv, ?_⟩
      rw [overwrite_inside deleted second w v (ht2 hsel)]
      simp [hsel]
    · obtain ⟨v, hv, htrue⟩ := hsem.1 i
      have hout : v ∉ deleted := by
        intro hdel
        have hsel : v ∈ first := by
          have he := hp v hdel
          rw [htrue] at he
          exact of_decide_eq_true he.symm
        exact hi ((mem_coveredBlocks blocks first i).mpr ⟨v, hv, hsel⟩)
      exact ⟨v, hv, (overwrite_outside deleted second w v hout).trans htrue⟩
  · intro e he hboth
    by_cases ha : e.1 ∈ deleted
    · have hsa : e.1 ∈ second := by
        have h := hboth.1
        rw [overwrite_inside deleted second w e.1 ha] at h
        exact of_decide_eq_true h
      by_cases hb : e.2 ∈ deleted
      · have hsb : e.2 ∈ second := by
          have h := hboth.2
          rw [overwrite_inside deleted second w e.2 hb] at h
          exact of_decide_eq_true h
        exact hs2 e he ⟨hsa, hsb⟩
      · have hneighbor := (mem_outsideNeighbors edges deleted second e.2).mpr
          ⟨hb, e.1, hsa, Or.inl he⟩
        have hfalse := source_model_forbids_outside_neighbors blocks edges deleted first ht1 w hw hp
          e.2 (hd.2 hneighbor)
        have h := hboth.2
        rw [overwrite_outside deleted second w e.2 hb, hfalse] at h
        cases h
    · by_cases hb : e.2 ∈ deleted
      · have hsb : e.2 ∈ second := by
          have h := hboth.2
          rw [overwrite_inside deleted second w e.2 hb] at h
          exact of_decide_eq_true h
        have hneighbor := (mem_outsideNeighbors edges deleted second e.1).mpr
          ⟨ha, e.2, hsb, Or.inr he⟩
        have hfalse := source_model_forbids_outside_neighbors blocks edges deleted first ht1 w hw hp
          e.1 (hd.2 hneighbor)
        have h := hboth.1
        rw [overwrite_outside deleted second w e.1 ha, hfalse] at h
        cases h
      · exact hsem.2 e he ⟨(overwrite_outside deleted second w e.1 ha).symm.trans hboth.1,
          (overwrite_outside deleted second w e.2 hb).symm.trans hboth.2⟩

def ExteriorInvariant (deleted : Finset (Fin n)) (goal : (Fin n → Bool) → Prop) : Prop :=
  ∀ w z, (∀ v, v ∉ deleted → w v = z v) → (goal w ↔ goal z)

theorem overwrite_preserves_exterior_goal (deleted selected : Finset (Fin n))
    (goal : (Fin n → Bool) → Prop) (hg : ExteriorInvariant deleted goal) (w : Fin n → Bool) :
    goal (overwrite deleted selected w) ↔ goal w :=
  hg _ w (fun v hv => overwrite_outside deleted selected w v hv)

theorem dominant_pins_transport_goal_model (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted first second : Finset (Fin n))
    (ht1 : first ⊆ deleted) (ht2 : second ⊆ deleted)
    (hs2 : SafePins edges second) (hd : Dominates blocks edges deleted first second)
    (goal : (Fin n → Bool) → Prop) (hg : ExteriorInvariant deleted goal)
    (w : Fin n → Bool) (hw : Sat w (source blocks edges)) (hp : Pins deleted first w) (hgoal : goal w) :
    Sat (overwrite deleted second w) (source blocks edges) ∧
      Pins deleted second (overwrite deleted second w) ∧ goal (overwrite deleted second w) := by
  have ht := dominant_pins_transport_model blocks edges deleted first second ht1 ht2 hs2 hd w hw hp
  exact ⟨ht.1, ht.2, (overwrite_preserves_exterior_goal deleted second goal hg w).mpr hgoal⟩

def Fiber (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (goal : (Fin n → Bool) → Prop) :=
  {w : Fin n → Bool // Sat w (source blocks edges) ∧ Pins deleted selected w ∧ goal w}

instance finiteFiber (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (goal : (Fin n → Bool) → Prop) :
    Finite (Fiber blocks edges deleted selected goal) := by
  unfold Fiber
  infer_instance

def transportFiber (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted first second : Finset (Fin n)) (ht1 : first ⊆ deleted) (ht2 : second ⊆ deleted)
    (hs2 : SafePins edges second) (hd : Dominates blocks edges deleted first second)
    (goal : (Fin n → Bool) → Prop) (hg : ExteriorInvariant deleted goal) :
    Fiber blocks edges deleted first goal → Fiber blocks edges deleted second goal := fun w =>
  ⟨overwrite deleted second w.val,
    dominant_pins_transport_goal_model blocks edges deleted first second ht1 ht2 hs2 hd goal hg
      w.val w.property.1 w.property.2.1 w.property.2.2⟩

theorem transportFiber_injective (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted first second : Finset (Fin n))
    (ht1 : first ⊆ deleted) (ht2 : second ⊆ deleted)
    (hs2 : SafePins edges second) (hd : Dominates blocks edges deleted first second)
    (goal : (Fin n → Bool) → Prop) (hg : ExteriorInvariant deleted goal) :
    Function.Injective (transportFiber blocks edges deleted first second ht1 ht2 hs2 hd goal hg) := by
  intro w z he
  apply Subtype.ext
  have hval := congrArg Subtype.val he
  change overwrite deleted second w.val = overwrite deleted second z.val at hval
  have hrecover := congrArg (overwrite deleted first) hval
  rw [overwrite_overwrite, overwrite_overwrite,
    overwrite_eq_self deleted first w.val w.property.2.1,
    overwrite_eq_self deleted first z.val z.property.2.1] at hrecover
  exact hrecover

theorem dominant_fiber_count_le (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted first second : Finset (Fin n))
    (ht1 : first ⊆ deleted) (ht2 : second ⊆ deleted)
    (hs2 : SafePins edges second) (hd : Dominates blocks edges deleted first second)
    (goal : (Fin n → Bool) → Prop) (hg : ExteriorInvariant deleted goal) :
    Nat.card (Fiber blocks edges deleted first goal) ≤ Nat.card (Fiber blocks edges deleted second goal) :=
  Nat.card_le_card_of_injective
    (transportFiber blocks edges deleted first second ht1 ht2 hs2 hd goal hg)
    (transportFiber_injective blocks edges deleted first second ht1 ht2 hs2 hd goal hg)

def equalProfileFiberEquiv (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted first second : Finset (Fin n)) (ht1 : first ⊆ deleted) (ht2 : second ⊆ deleted)
    (hs1 : SafePins edges first) (hs2 : SafePins edges second)
    (he : profile blocks edges deleted first = profile blocks edges deleted second)
    (goal : (Fin n → Bool) → Prop) (hg : ExteriorInvariant deleted goal) :
    Fiber blocks edges deleted first goal ≃ Fiber blocks edges deleted second goal where
  toFun := transportFiber blocks edges deleted first second ht1 ht2 hs2
    (equal_profile_dominates blocks edges deleted first second he) goal hg
  invFun := transportFiber blocks edges deleted second first ht2 ht1 hs1
    (equal_profile_dominates blocks edges deleted second first he.symm) goal hg
  left_inv w := by
    apply Subtype.ext
    change overwrite deleted first (overwrite deleted second w.val) = w.val
    rw [overwrite_overwrite]
    exact overwrite_eq_self deleted first w.val w.property.2.1
  right_inv w := by
    apply Subtype.ext
    change overwrite deleted second (overwrite deleted first w.val) = w.val
    rw [overwrite_overwrite]
    exact overwrite_eq_self deleted second w.val w.property.2.1

theorem equal_profile_conditional_counts (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted first second : Finset (Fin n))
    (ht1 : first ⊆ deleted) (ht2 : second ⊆ deleted)
    (hs1 : SafePins edges first) (hs2 : SafePins edges second)
    (he : profile blocks edges deleted first = profile blocks edges deleted second)
    (goal : (Fin n → Bool) → Prop) (hg : ExteriorInvariant deleted goal) :
    Nat.card (Fiber blocks edges deleted first goal) = Nat.card (Fiber blocks edges deleted second goal) :=
  Nat.card_congr (equalProfileFiberEquiv blocks edges deleted first second ht1 ht2 hs1 hs2 he goal hg)

theorem equal_profile_pinned_existence (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted first second : Finset (Fin n))
    (ht1 : first ⊆ deleted) (ht2 : second ⊆ deleted)
    (hs1 : SafePins edges first) (hs2 : SafePins edges second)
    (he : profile blocks edges deleted first = profile blocks edges deleted second) :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted first w) ↔
      ∃ w, Sat w (source blocks edges) ∧ Pins deleted second w := by
  constructor
  · rintro ⟨w, hw, hp⟩
    exact ⟨overwrite deleted second w,
      dominant_pins_transport_model blocks edges deleted first second ht1 ht2 hs2
        (equal_profile_dominates blocks edges deleted first second he) w hw hp⟩
  · rintro ⟨w, hw, hp⟩
    exact ⟨overwrite deleted first w,
      dominant_pins_transport_model blocks edges deleted second first ht2 ht1 hs1
        (equal_profile_dominates blocks edges deleted second first he.symm) w hw hp⟩

end CompatibilityPush.PinProfile
