import PinProfile

/-!
# Source-acquired prefix profiles and lawful dominance pruning

Terminal coverage/blocker profiles are not an extension congruence.  Prefix
profiles additionally record blocked unprocessed pins.  The resulting state
has exact source transitions, supports equality-based weighted merging, and
supports a stronger forward simulation for existence.  Dominance pruning does
not preserve multiplicities and must not be used as an unweighted count rule.
-/

namespace HallPush.PrefixProfile

open PvsNP.CNF UniversalPush.TransversalBlocking
open CompatibilityPush.ClusterMatching CompatibilityPush.ConditionedMatching
open CompatibilityPush.PinProfile

variable {n b : Nat}

def blockedIn (edges : List (Fin n × Fin n))
    (remaining selected : Finset (Fin n)) : Finset (Fin n) :=
  remaining.filter (fun v => ∃ u ∈ selected, Adjacent edges u v)

theorem mem_blockedIn (edges : List (Fin n × Fin n))
    (remaining selected : Finset (Fin n)) (v : Fin n) :
    v ∈ blockedIn edges remaining selected ↔
      v ∈ remaining ∧ ∃ u ∈ selected, Adjacent edges u v := by
  simp [blockedIn]

structure Key (n b : Nat) where
  covered : Finset (Fin b)
  future : Finset (Fin n)
  outside : Finset (Fin n)
  deriving DecidableEq

def sourceKey (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected : Finset (Fin n)) : Key n b :=
  ⟨coveredBlocks blocks selected, blockedIn edges remaining selected,
    outsideNeighbors edges deleted selected⟩

def extend (selected : Finset (Fin n)) (pin : Fin n) (take : Bool) : Finset (Fin n) :=
  if take then insert pin selected else selected

/-- `delta` is the key acquired from the singleton pin at the current layer. -/
def advance (pin : Fin n) (take : Bool) (delta q : Key n b) : Key n b :=
  if take then
    ⟨q.covered ∪ delta.covered, (q.future ∪ delta.future).erase pin,
      q.outside ∪ delta.outside⟩
  else ⟨q.covered, q.future.erase pin, q.outside⟩

def Allowed (q : Key n b) (pin : Fin n) (take : Bool) : Prop :=
  take = false ∨ pin ∉ q.future

theorem covered_insert (blocks : Fin b → List (Fin n))
    (selected : Finset (Fin n)) (pin : Fin n) :
    coveredBlocks blocks (insert pin selected) =
      coveredBlocks blocks selected ∪ coveredBlocks blocks {pin} := by
  ext i
  simp [coveredBlocks, and_or_left, exists_or, or_comm]

theorem outside_insert (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (pin : Fin n) :
    outsideNeighbors edges deleted (insert pin selected) =
      outsideNeighbors edges deleted selected ∪ outsideNeighbors edges deleted {pin} := by
  ext v
  simp [outsideNeighbors, or_and_right, exists_or, and_or_left, or_comm]

theorem blocked_insert (edges : List (Fin n × Fin n))
    (remaining selected : Finset (Fin n)) (pin : Fin n) :
    blockedIn edges remaining (insert pin selected) =
      blockedIn edges remaining selected ∪ blockedIn edges remaining {pin} := by
  ext v
  simp [blockedIn, or_and_right, exists_or, and_or_left, or_comm]

theorem blocked_erase_remaining (edges : List (Fin n × Fin n))
    (remaining selected : Finset (Fin n)) (pin : Fin n) :
    blockedIn edges (remaining.erase pin) selected =
      (blockedIn edges remaining selected).erase pin := by
  ext v
  simp [blockedIn, and_assoc]

theorem source_transition_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected : Finset (Fin n))
    (pin : Fin n) (take : Bool) :
    sourceKey blocks edges deleted (remaining.erase pin) (extend selected pin take) =
      advance pin take (sourceKey blocks edges deleted remaining {pin})
        (sourceKey blocks edges deleted remaining selected) := by
  cases take
  · simp [sourceKey, extend, advance, blocked_erase_remaining]
  · simp [sourceKey, extend, advance, covered_insert, outside_insert,
      blocked_erase_remaining, blocked_insert, Finset.erase_union_distrib]

theorem safe_insert_iff_unblocked (edges : List (Fin n × Fin n))
    (remaining selected : Finset (Fin n)) (pin : Fin n)
    (hl : Loopless edges) (hs : SafePins edges selected) (hp : pin ∈ remaining) :
    SafePins edges (insert pin selected) ↔ pin ∉ blockedIn edges remaining selected := by
  constructor
  · intro hsafe hblocked
    obtain ⟨_, u, hu, hadj⟩ := (mem_blockedIn edges remaining selected pin).mp hblocked
    rcases hadj with he | he
    · exact hsafe (u, pin) he ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _⟩
    · exact hsafe (pin, u) he ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu⟩
  · intro hblocked e he hboth
    rcases Finset.mem_insert.mp hboth.1 with ha | ha
    · rcases Finset.mem_insert.mp hboth.2 with hb | hb
      · exact hl e he (ha.trans hb.symm)
      · apply hblocked
        apply (mem_blockedIn edges remaining selected pin).mpr
        refine ⟨hp, e.2, hb, Or.inr ?_⟩
        simpa only [← ha] using he
    · rcases Finset.mem_insert.mp hboth.2 with hb | hb
      · apply hblocked
        apply (mem_blockedIn edges remaining selected pin).mpr
        refine ⟨hp, e.1, ha, Or.inl ?_⟩
        simpa only [← hb] using he
      · exact hs e he ⟨ha, hb⟩

theorem allowed_source_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected : Finset (Fin n))
    (pin : Fin n) (take : Bool) (hl : Loopless edges)
    (hs : SafePins edges selected) (hp : pin ∈ remaining) :
    Allowed (sourceKey blocks edges deleted remaining selected) pin take ↔
      SafePins edges (extend selected pin take) := by
  cases take
  · simp [Allowed, extend, hs]
  · simpa [Allowed, extend, sourceKey] using
      (safe_insert_iff_unblocked edges remaining selected pin hl hs hp).symm

theorem equal_prefix_key_allowed (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining first second : Finset (Fin n))
    (h : sourceKey blocks edges deleted remaining first =
      sourceKey blocks edges deleted remaining second) (pin : Fin n) (take : Bool) :
    Allowed (sourceKey blocks edges deleted remaining first) pin take ↔
      Allowed (sourceKey blocks edges deleted remaining second) pin take := by rw [h]

theorem equal_prefix_key_successors (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining first second : Finset (Fin n))
    (h : sourceKey blocks edges deleted remaining first =
      sourceKey blocks edges deleted remaining second) (pin : Fin n) (take : Bool) :
    sourceKey blocks edges deleted (remaining.erase pin) (extend first pin take) =
      sourceKey blocks edges deleted (remaining.erase pin) (extend second pin take) := by
  rw [source_transition_exact, source_transition_exact, h]

/-- `easier` can simulate every continuation available to `harder`. -/
def Simulates (easier harder : Key n b) : Prop :=
  harder.covered ⊆ easier.covered ∧ easier.future ⊆ harder.future ∧
    easier.outside ⊆ harder.outside

theorem simulates_refl (q : Key n b) : Simulates q q :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _⟩

theorem simulates_trans (first second third : Key n b)
    (h12 : Simulates first second) (h23 : Simulates second third) :
    Simulates first third :=
  ⟨Finset.Subset.trans h23.1 h12.1, Finset.Subset.trans h12.2.1 h23.2.1,
    Finset.Subset.trans h12.2.2 h23.2.2⟩

theorem simulates_allowed (easier harder : Key n b) (h : Simulates easier harder)
    (pin : Fin n) (take : Bool) (ha : Allowed harder pin take) : Allowed easier pin take := by
  rcases ha with ht | hp
  · exact Or.inl ht
  · exact Or.inr (fun he => hp (h.2.1 he))

theorem erase_subset_erase (first second : Finset (Fin n)) (h : first ⊆ second)
    (pin : Fin n) : first.erase pin ⊆ second.erase pin := by
  intro v hv
  obtain ⟨hvne, hvfirst⟩ := Finset.mem_erase.mp hv
  exact Finset.mem_erase.mpr ⟨hvne, h hvfirst⟩

theorem simulates_advance (easier harder : Key n b) (h : Simulates easier harder)
    (pin : Fin n) (take : Bool) (delta : Key n b) :
    Simulates (advance pin take delta easier) (advance pin take delta harder) := by
  cases take
  · exact ⟨h.1, erase_subset_erase _ _ h.2.1 pin, h.2.2⟩
  · exact ⟨Finset.union_subset_union h.1 (Finset.Subset.refl _),
      erase_subset_erase _ _ (Finset.union_subset_union h.2.1 (Finset.Subset.refl _)) pin,
      Finset.union_subset_union h.2.2 (Finset.Subset.refl _)⟩

structure Action (n b : Nat) where
  pin : Fin n
  take : Bool
  delta : Key n b

def run : List (Action n b) → Key n b → Key n b
  | [], q => q
  | action :: actions, q => run actions (advance action.pin action.take action.delta q)

def LegalRun : List (Action n b) → Key n b → Prop
  | [], _ => True
  | action :: actions, q => Allowed q action.pin action.take ∧
      LegalRun actions (advance action.pin action.take action.delta q)

theorem simulation_composes (actions : List (Action n b))
    (easier harder : Key n b) (h : Simulates easier harder) (hl : LegalRun actions harder) :
    LegalRun actions easier ∧ Simulates (run actions easier) (run actions harder) := by
  induction actions generalizing easier harder with
  | nil => exact ⟨trivial, h⟩
  | cons a actions ih =>
    have hnext := simulates_advance easier harder h a.pin a.take a.delta
    have hrest := ih _ _ hnext hl.2
    exact ⟨⟨simulates_allowed easier harder h a.pin a.take hl.1, hrest.1⟩, hrest.2⟩

theorem terminal_future_empty (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n)) :
    (sourceKey blocks edges deleted ∅ selected).future = ∅ := by
  simp [sourceKey, blockedIn]

theorem terminal_simulation_is_dominance (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted first second : Finset (Fin n))
    (h : Simulates (sourceKey blocks edges deleted ∅ second)
      (sourceKey blocks edges deleted ∅ first)) :
    CompatibilityPush.PinProfile.Dominates blocks edges deleted first second :=
  ⟨h.1, h.2.2⟩

/-- This is the endpoint used by existence pruning.  Every exterior-invariant
goal is transported.  It supplies no equality of raw counts. -/
theorem terminal_simulation_transports_goal (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted first second : Finset (Fin n))
    (ht1 : first ⊆ deleted) (ht2 : second ⊆ deleted) (hs2 : SafePins edges second)
    (h : Simulates (sourceKey blocks edges deleted ∅ second)
      (sourceKey blocks edges deleted ∅ first))
    (goal : (Fin n → Bool) → Prop) (hg : ExteriorInvariant deleted goal)
    (w : Fin n → Bool) (hw : Sat w (source blocks edges))
    (hp : Pins deleted first w) (hgoal : goal w) :
    Sat (overwrite deleted second w) (source blocks edges) ∧
      Pins deleted second (overwrite deleted second w) ∧ goal (overwrite deleted second w) :=
  dominant_pins_transport_goal_model blocks edges deleted first second ht1 ht2 hs2
    (terminal_simulation_is_dominance blocks edges deleted first second h) goal hg w hw hp hgoal

end HallPush.PrefixProfile
