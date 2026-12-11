import SymbolicMatching

/-!
# Source-acquired parameter dominance

The checks below inspect positive block membership and negative binary source
edges.  They do not ask a SAT oracle.  The repair makes a dominated atom false
and transfers its truth to a dominating atom.  This is an existence projection,
not a model-count bijection.  Protected continuations must be repair-closed.
-/

namespace HallPush.SourceDominance

open PvsNP.CNF UniversalPush.TransversalBlocking
open CompatibilityPush.ClusterMatching CompatibilityPush.ConditionedMatching
open CompatibilityPush.SymbolicMatching

variable {n b : Nat}

/-- Every positive role of `drop` can be filled by `keep`; every external
conflict of `keep` was already a conflict of `drop`.  An edge between the two
atoms is allowed, because the repair always clears `drop`. -/
def Dominates (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (keep drop : Fin n) : Prop :=
  keep ≠ drop ∧ Loopless edges ∧
    (∀ i, drop ∈ blocks i → keep ∈ blocks i) ∧
    ∀ z, z ≠ keep → z ≠ drop →
      Adjacent edges keep z → Adjacent edges drop z

instance (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (keep drop : Fin n) :
    Decidable (Dominates blocks edges keep drop) :=
  inferInstanceAs (Decidable (keep ≠ drop ∧ (∀ e ∈ edges, e.1 ≠ e.2) ∧
    (∀ i, drop ∈ blocks i → keep ∈ blocks i) ∧
    ∀ z, z ≠ keep → z ≠ drop →
      Adjacent edges keep z → Adjacent edges drop z))

/-- Finite source checker.  `decide` here ranges over input vertices and
source membership only; it contains no quantifier over assignments. -/
def dominanceCheck (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (keep drop : Fin n) : Bool :=
  decide (Dominates blocks edges keep drop)

theorem dominanceCheck_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (keep drop : Fin n) :
    dominanceCheck blocks edges keep drop = true ↔
      Dominates blocks edges keep drop := by
  simp [dominanceCheck]

def repair (keep drop : Fin n) (w : Fin n → Bool) (z : Fin n) : Bool :=
  if z = drop then false else if z = keep then w keep || w drop else w z

theorem repair_drop (keep drop : Fin n) (w : Fin n → Bool) :
    repair keep drop w drop = false := by simp [repair]

theorem repair_keep (keep drop : Fin n) (h : keep ≠ drop)
    (w : Fin n → Bool) :
    repair keep drop w keep = (w keep || w drop) := by simp [repair, h]

theorem repair_outside (keep drop z : Fin n) (hk : z ≠ keep) (hd : z ≠ drop)
    (w : Fin n → Bool) : repair keep drop w z = w z := by
  simp [repair, hk, hd]

theorem repair_fixed (keep drop : Fin n) (w : Fin n → Bool)
    (h : w drop = false) : repair keep drop w = w := by
  funext z
  by_cases hd : z = drop
  · subst z; simp [repair, h]
  · by_cases hk : z = keep
    · subst z; simp [repair, hd, h]
    · simp [repair, hd, hk]

theorem repair_idempotent (keep drop : Fin n) (w : Fin n → Bool) :
    repair keep drop (repair keep drop w) = repair keep drop w :=
  repair_fixed keep drop _ (repair_drop keep drop w)

theorem repair_true_iff (keep drop z : Fin n) (h : keep ≠ drop)
    (w : Fin n → Bool) :
    repair keep drop w z = true ↔
      z ≠ drop ∧ (w z = true ∨ (z = keep ∧ w drop = true)) := by
  by_cases hd : z = drop
  · subst z; simp [repair]
  · by_cases hk : z = keep
    · subst z; simp [repair, h]
    · simp [repair, hd, hk]

theorem repair_preserves_source (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (keep drop : Fin n)
    (hd : Dominates blocks edges keep drop) (w : Fin n → Bool)
    (hw : Sat w (source blocks edges)) :
    Sat (repair keep drop w) (source blocks edges) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨block, hb, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨z, hz, hzt⟩ := source_block_true blocks edges w hw i
    by_cases hzd : z = drop
    · subst z
      exact (positive_sat_iff _ _).mpr
        ⟨keep, hd.2.2.1 i hz, by simp [repair_keep keep drop hd.1, hzt]⟩
    · exact (positive_sat_iff _ _).mpr
        ⟨z, hz, (repair_true_iff keep drop z hd.1 w).mpr ⟨hzd, Or.inl hzt⟩⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    apply (edge_sat_iff _ _ _).mpr
    rintro ⟨ha, hb⟩
    obtain ⟨had, ha | ⟨hak, hat⟩⟩ := (repair_true_iff keep drop e.1 hd.1 w).mp ha
    · obtain ⟨hbd, hb | ⟨hbk, hbt⟩⟩ := (repair_true_iff keep drop e.2 hd.1 w).mp hb
      · exact adjacent_not_both blocks edges w hw _ _ (Or.inl he) ⟨ha, hb⟩
      · have hak : e.1 ≠ keep := by
          intro hk
          exact hd.2.1 e he (hk.trans hbk.symm)
        have hkeep : Adjacent edges keep e.1 := by
          right
          simpa only [← hbk] using he
        exact adjacent_not_both blocks edges w hw drop e.1
          (hd.2.2.2 e.1 hak had hkeep) ⟨hbt, ha⟩
    · obtain ⟨hbd, hb | ⟨hbk, _⟩⟩ := (repair_true_iff keep drop e.2 hd.1 w).mp hb
      · have hbk : e.2 ≠ keep := by
          intro hk
          exact hd.2.1 e he (hak.trans hk.symm)
        have hkeep : Adjacent edges keep e.2 := by
          left
          simpa only [← hak] using he
        exact adjacent_not_both blocks edges w hw drop e.2
          (hd.2.2.2 e.2 hbk hbd hkeep) ⟨hat, hb⟩
      · exact hd.2.1 e he (hak.trans hbk.symm)

theorem source_iff_drop_false (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (keep drop : Fin n)
    (hd : Dominates blocks edges keep drop) :
    Satisfiable (source blocks edges) ↔
      ∃ w, Sat w (source blocks edges) ∧ w drop = false := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨repair keep drop w, repair_preserves_source blocks edges keep drop hd w hw,
      repair_drop keep drop w⟩
  · rintro ⟨w, hw, _⟩
    exact ⟨w, hw⟩

/-- The weakest receiver requirement used by this proof: accepted states stay
accepted after the explicit repair.  Syntactic sufficient checks follow. -/
def RepairClosed (keep drop : Fin n) (receiver : (Fin n → Bool) → Prop) : Prop :=
  ∀ w, receiver w → receiver (repair keep drop w)

theorem source_receiver_iff_drop_false (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (keep drop : Fin n)
    (hd : Dominates blocks edges keep drop) (receiver : (Fin n → Bool) → Prop)
    (hr : RepairClosed keep drop receiver) :
    (∃ w, Sat w (source blocks edges) ∧ receiver w) ↔
      ∃ w, Sat w (source blocks edges) ∧ receiver w ∧ w drop = false := by
  constructor
  · rintro ⟨w, hw, hq⟩
    exact ⟨repair keep drop w, repair_preserves_source blocks edges keep drop hd w hw,
      hr w hq, repair_drop keep drop w⟩
  · rintro ⟨w, hw, hq, _⟩
    exact ⟨w, hw, hq⟩

def SafeLiteral (keep drop : Fin n) : Literal (Fin n) → Prop
  | .pos z => z ≠ drop
  | .neg z => z ≠ keep

theorem safe_literal_preserved (keep drop : Fin n) (hne : keep ≠ drop)
    (w : Fin n → Bool) (l : Literal (Fin n)) (hl : SafeLiteral keep drop l)
    (hw : l.Sat w) : l.Sat (repair keep drop w) := by
  cases l with
  | pos z =>
    exact (repair_true_iff keep drop z hne w).mpr ⟨hl, Or.inl hw⟩
  | neg z =>
    change repair keep drop w z = false
    change z ≠ keep at hl
    change w z = false at hw
    by_cases hz : z = drop
    · subst z; exact repair_drop keep drop w
    · simpa only [repair_outside keep drop z hl hz] using hw

theorem safe_goals_repair_closed (keep drop : Fin n) (hne : keep ≠ drop)
    (goals : List (Literal (Fin n)))
    (hg : ∀ l ∈ goals, SafeLiteral keep drop l) :
    RepairClosed keep drop (fun w => ∀ l ∈ goals, l.Sat w) := by
  intro w hw l hl
  exact safe_literal_preserved keep drop hne w l (hg l hl) (hw l hl)

theorem safe_cnf_repair_closed (keep drop : Fin n) (hne : keep ≠ drop)
    (continuation : Formula (Fin n))
    (hc : ∀ c ∈ continuation, ∀ l ∈ c, SafeLiteral keep drop l) :
    RepairClosed keep drop (fun w => Sat w continuation) := by
  intro w hw c hcin
  obtain ⟨l, hl, hls⟩ := hw c hcin
  exact ⟨l, hl, safe_literal_preserved keep drop hne w l (hc c hcin l hl) hls⟩

/-- Arbitrary observations of all other coordinates are preserved exactly. -/
theorem outside_receiver_repair_closed (keep drop : Fin n)
    (receiver : (Fin n → Bool) → Prop)
    (hr : ∀ w w', (∀ z, z ≠ keep → z ≠ drop → w z = w' z) →
      receiver w → receiver w') : RepairClosed keep drop receiver := by
  intro w hw
  apply hr w (repair keep drop w) _ hw
  intro z hk hd
  exact (repair_outside keep drop z hk hd w).symm

theorem source_projection_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (keep drop : Fin n)
    (hd : Dominates blocks edges keep drop) (boundary : Fin n → Bool) :
    (∃ w, Sat w (source blocks edges) ∧
      ∀ z, z ≠ keep → z ≠ drop → w z = boundary z) ↔
    (∃ w, Sat w (source blocks edges) ∧
      (∀ z, z ≠ keep → z ≠ drop → w z = boundary z) ∧ w drop = false) := by
  apply source_receiver_iff_drop_false blocks edges keep drop hd
  intro w hw z hk hdrop
  rw [repair_outside keep drop z hk hdrop]
  exact hw z hk hdrop

/-- The source-level repair removes one live Boolean parameter from the exact
symbolic matching readout.  Ownership and the actual outside clique partition
are still required for the matching translation. -/
theorem symbolic_parameter_drop_false (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n))
    (label : Fin n → Fin n) (keep drop : Fin n)
    (hd : Dominates blocks edges keep drop) (hdrop : drop ∈ deleted)
    (ho : Owners blocks) (hc : OutsidePartition edges deleted label) :
    Satisfiable (source blocks edges) ↔
      ∃ selected, selected ⊆ deleted ∧ drop ∉ selected ∧
        safeValue (compile blocks edges deleted label) selected = true ∧
        NetworkMatchingAt (compile blocks edges deleted label) selected := by
  constructor
  · intro hs
    obtain ⟨w, hw, hfalse⟩ := (source_iff_drop_false blocks edges keep drop hd).mp hs
    let selected := selectedOf deleted w
    have ht : selected ⊆ deleted := selectedOf_subset deleted w
    have hp := selectedOf_pins deleted w
    have hn : drop ∉ selected := by
      intro hin
      have h : w drop = decide (drop ∈ selected) := hp drop hdrop
      simp only [show drop ∈ selected from hin, decide_true] at h
      exact Bool.false_ne_true (hfalse.symm.trans h)
    obtain ⟨hsafe, hm⟩ :=
      (conditioned_symbolic_exact blocks edges deleted selected label ht ho hd.2.1 hc).mp
        ⟨w, hw, hp⟩
    exact ⟨selected, ht, hn, hsafe,
      (matching_iff_network blocks edges deleted selected label ht).mp hm⟩
  · rintro ⟨selected, ht, _, hsafe, hm⟩
    apply (source_iff_conditional_network blocks edges deleted label ho hd.2.1 hc).mpr
    exact ⟨selected, ht, hsafe, hm⟩

end HallPush.SourceDominance
