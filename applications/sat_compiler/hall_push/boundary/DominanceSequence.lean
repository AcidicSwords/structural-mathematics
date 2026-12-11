import SourceDominance
import Mathlib.Data.Finset.Powerset

/-!
# Composing parameter repairs without reviving eliminated coordinates

Each step is source-checked.  A separate finite no-revival condition prevents a
later keeper from being a dropped parameter.  The number of remaining parameter
assignments is stated explicitly; a polynomial scan/repair bound is not promoted
to a polynomial bound for the unresolved existential matching readout.
-/

namespace HallPush.DominanceSequence

open PvsNP.CNF UniversalPush.TransversalBlocking
open CompatibilityPush.ClusterMatching CompatibilityPush.ConditionedMatching
open CompatibilityPush.SymbolicMatching HallPush.SourceDominance

variable {n b : Nat}

def applyPlan : List (Fin n × Fin n) → (Fin n → Bool) → (Fin n → Bool)
  | [], w => w
  | p :: ps, w => applyPlan ps (repair p.1 p.2 w)

def CheckedPlan (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (steps : List (Fin n × Fin n)) : Prop :=
  (∀ p ∈ steps, Dominates blocks edges p.1 p.2) ∧
    ∀ p ∈ steps, ∀ q ∈ steps, p.1 ≠ q.2

instance (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (steps : List (Fin n × Fin n)) :
    Decidable (CheckedPlan blocks edges steps) :=
  @instDecidableAnd
    (∀ p ∈ steps, Dominates blocks edges p.1 p.2)
    (∀ p ∈ steps, ∀ q ∈ steps, p.1 ≠ q.2)
    (@List.decidableBAll (Fin n × Fin n)
      (fun p => Dominates blocks edges p.1 p.2)
      (fun p => HallPush.SourceDominance.instDecidableDominates blocks edges p.1 p.2) steps)
    (@List.decidableBAll (Fin n × Fin n)
      (fun p => ∀ q ∈ steps, p.1 ≠ q.2)
      (fun p => @List.decidableBAll (Fin n × Fin n) (fun q => p.1 ≠ q.2)
        (fun _ => inferInstance) steps) steps)

def planCheck (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (steps : List (Fin n × Fin n)) : Bool :=
  decide (CheckedPlan blocks edges steps)

theorem planCheck_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (steps : List (Fin n × Fin n)) :
    planCheck blocks edges steps = true ↔ CheckedPlan blocks edges steps := by
  simp [planCheck]

theorem applyPlan_preserves_source (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (steps : List (Fin n × Fin n))
    (hs : ∀ p ∈ steps, Dominates blocks edges p.1 p.2)
    (w : Fin n → Bool) (hw : Sat w (source blocks edges)) :
    Sat (applyPlan steps w) (source blocks edges) := by
  induction steps generalizing w with
  | nil => exact hw
  | cons p ps ih =>
    apply ih (fun q hq => hs q (List.mem_cons_of_mem p hq))
    exact repair_preserves_source blocks edges p.1 p.2 (hs p (by simp)) w hw

theorem repair_preserves_false (keep drop z : Fin n) (w : Fin n → Bool)
    (hk : z ≠ keep) (hw : w z = false) : repair keep drop w z = false := by
  by_cases hd : z = drop
  · subst z; exact repair_drop keep drop w
  · exact (repair_outside keep drop z hk hd w).trans hw

theorem applyPlan_preserves_false (steps : List (Fin n × Fin n))
    (z : Fin n) (h : ∀ p ∈ steps, z ≠ p.1) (w : Fin n → Bool)
    (hw : w z = false) : applyPlan steps w z = false := by
  induction steps generalizing w with
  | nil => exact hw
  | cons p ps ih =>
    apply ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    exact repair_preserves_false p.1 p.2 z w (h p (by simp)) hw

theorem applyPlan_clears (steps : List (Fin n × Fin n))
    (h : ∀ p ∈ steps, ∀ q ∈ steps, p.1 ≠ q.2)
    (w : Fin n → Bool) : ∀ q ∈ steps, applyPlan steps w q.2 = false := by
  induction steps generalizing w with
  | nil => simp
  | cons p ps ih =>
    intro q hq
    rcases List.mem_cons.mp hq with heq | hq
    · subst q
      apply applyPlan_preserves_false ps p.2
      · intro r hr
        exact Ne.symm (h r (List.mem_cons_of_mem p hr) p (by simp))
      · exact repair_drop p.1 p.2 w
    · apply ih _ (repair p.1 p.2 w) q hq
      intro r hr s hs
      exact h r (List.mem_cons_of_mem p hr) s (List.mem_cons_of_mem p hs)

theorem applyPlan_preserves_receiver (steps : List (Fin n × Fin n))
    (receiver : (Fin n → Bool) → Prop)
    (h : ∀ p ∈ steps, RepairClosed p.1 p.2 receiver)
    (w : Fin n → Bool) (hw : receiver w) : receiver (applyPlan steps w) := by
  induction steps generalizing w with
  | nil => exact hw
  | cons p ps ih =>
    apply ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    exact h p (by simp) w hw

theorem checked_plan_receiver_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (steps : List (Fin n × Fin n))
    (hc : CheckedPlan blocks edges steps) (receiver : (Fin n → Bool) → Prop)
    (hr : ∀ p ∈ steps, RepairClosed p.1 p.2 receiver) :
    (∃ w, Sat w (source blocks edges) ∧ receiver w) ↔
      ∃ w, Sat w (source blocks edges) ∧ receiver w ∧
        ∀ p ∈ steps, w p.2 = false := by
  constructor
  · rintro ⟨w, hw, hq⟩
    exact ⟨applyPlan steps w, applyPlan_preserves_source blocks edges steps hc.1 w hw,
      applyPlan_preserves_receiver steps receiver hr w hq, applyPlan_clears steps hc.2 w⟩
  · rintro ⟨w, hw, hq, _⟩
    exact ⟨w, hw, hq⟩

def dropped (steps : List (Fin n × Fin n)) : Finset (Fin n) :=
  (steps.map Prod.snd).toFinset

theorem mem_dropped (steps : List (Fin n × Fin n)) (z : Fin n) :
    z ∈ dropped steps ↔ ∃ p ∈ steps, p.2 = z := by
  simp [dropped]

theorem checked_plan_symbolic_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (steps : List (Fin n × Fin n))
    (hplan : CheckedPlan blocks edges steps) (deleted : Finset (Fin n))
    (hdeleted : dropped steps ⊆ deleted) (label : Fin n → Fin n)
    (ho : Owners blocks) (hl : Loopless edges)
    (hc : OutsidePartition edges deleted label) :
    Satisfiable (source blocks edges) ↔
      ∃ selected, selected ⊆ deleted \ dropped steps ∧
        safeValue (compile blocks edges deleted label) selected = true ∧
        NetworkMatchingAt (compile blocks edges deleted label) selected := by
  constructor
  · rintro ⟨w, hw⟩
    let w' := applyPlan steps w
    have hw' : Sat w' (source blocks edges) :=
      applyPlan_preserves_source blocks edges steps hplan.1 w hw
    let selected := selectedOf deleted w'
    have ht : selected ⊆ deleted := selectedOf_subset deleted w'
    have hp := selectedOf_pins deleted w'
    have hremaining : selected ⊆ deleted \ dropped steps := by
      intro z hz
      refine Finset.mem_sdiff.mpr ⟨ht hz, ?_⟩
      intro hd
      obtain ⟨p, hpsteps, hpz⟩ := (mem_dropped steps z).mp hd
      have hfalse : w' z = false := hpz ▸ applyPlan_clears steps hplan.2 w p hpsteps
      have htrue : w' z = decide (z ∈ selected) := hp z (hdeleted hd)
      simp only [hz, decide_true] at htrue
      exact Bool.false_ne_true (hfalse.symm.trans htrue)
    obtain ⟨hsafe, hm⟩ :=
      (conditioned_symbolic_exact blocks edges deleted selected label ht ho hl hc).mp
        ⟨w', hw', hp⟩
    exact ⟨selected, hremaining, hsafe,
      (matching_iff_network blocks edges deleted selected label ht).mp hm⟩
  · rintro ⟨selected, ht, hsafe, hm⟩
    exact (source_iff_conditional_network blocks edges deleted label ho hl hc).mpr
      ⟨selected, fun _ hz => (Finset.mem_sdiff.mp (ht hz)).1, hsafe, hm⟩

/-- This is the exact remaining assignment count, not a polynomial claim. -/
theorem remaining_parameter_count (deleted : Finset (Fin n))
    (steps : List (Fin n × Fin n)) :
    ((deleted \ dropped steps).powerset).card =
      2 ^ (deleted \ dropped steps).card := Finset.card_powerset _

theorem remaining_parameter_count_of_subset (deleted : Finset (Fin n))
    (steps : List (Fin n × Fin n)) (h : dropped steps ⊆ deleted) :
    ((deleted \ dropped steps).powerset).card =
      2 ^ (deleted.card - (dropped steps).card) := by
  rw [Finset.card_powerset, Finset.card_sdiff_of_subset h]

end HallPush.DominanceSequence
