import PairPorts
import SI17Audit
import GateFirstProof
import NetSolve
import RunCases
import SatSharp
import Near
import QuarterEdge
import Blind
import SignalSharp

/-!
A diagram of equivalences, not a time bound. An unsatisfiable formula
imposes no accuracy obligations on the marginal scores.
-/
namespace Joint.Exec
variable {I : Type} [DecidableEq I] {m : Nat}

theorem sat_translations (F : LitForm I m) {est : Picks → Fin 3 → Nat} (h : SignalAccurate F est) :
    (greedyCheck F (signalStep est) = true ↔ Sat F) ∧
    (Sat F ↔ ∃ k, Cover (Graph (conflict F)) k ∧ k ≤ 2^(2*m)) ∧
    (Sat F ↔ ∃ k, NoisyEdge (conflict F) (3*m) k ∧ k ≤ 2^(2*m)) ∧
    (Sat F → ∀ i, ∃ j, planAssignment F (greedy (signalStep est) m) (F i j).1 = (F i j).2) :=
  ⟨signal_decision F h,sat_price F,noisy_sat F,signal_witness F h⟩

/-- The two independently described extrema coincide. -/
theorem max_isotropic_score (F : LitForm I m) :
    ∃ x ws S, Score F x ws ∧ (∀ y zs, Score F y zs → zs.length ≤ ws.length) ∧
      Space S ∧ Isotropic (edgeMap (conflict F)) S ∧
      (∀ T, Space T → Isotropic (edgeMap (conflict F)) T → dim (slotList m) T ≤ dim (slotList m) S) ∧
      dim (slotList m) S = ws.length := by
  obtain ⟨x,ws,sc,high,c,lo⟩ := score_and_optimum F
  obtain ⟨S,sp,iso,best⟩ := best_isotropic (slotList m) (edgeMap (conflict F))
  obtain ⟨upper,lower,_⟩ := quadratic_optimum (slots_cover m) (slots_nd m) edge_quadratic sp iso best
  rw [←graph_eq] at upper lower
  have eq := Nat.le_antisymm (lo _ upper) (lower _ c)
  have a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq)
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq.symm)
  have d := dim_le (slotList m) S
  rw [slots_len] at a b d
  have := score_le sc
  exact ⟨x,ws,S,sc,high,sp,iso,best,by omega⟩

theorem sat_noisy_estimate (F : LitForm I m) (r z : Nat)
    (upper : ∃ k, NoisyEdge (copies (r+1) (conflict F)) ((r+1)*(3*m)) k ∧ k ≤ z)
    (factor : ∀ k, NoisyEdge (copies (r+1) (conflict F)) ((r+1)*(3*m)) k → z ≤ 2^r*k) :
    Sat F ↔ z ≤ 2^((r+1)*(2*m)+r) :=
  (sat_vertex F).trans ((max_vertex_iff F (2*m)).trans (noisy_estimate F (2*m) r z upper factor))
theorem assignment_iff_budget (F : LitForm I m) :
    (frontierAssignment F).isSome = true ↔
      ∃ k, NoisyEdge (conflict F) (3*m) k ∧ k ≤ 2^(2*m) :=
  (frontier_assignment_sat F).trans (noisy_sat F)

theorem assignment_iff_reference (F : LitForm I m) :
    (frontierAssignment F).isSome = true ↔
      greedyCheck F (signalStep (referenceEstimate F)) = true :=
  (frontier_assignment_sat F).trans (reference_decision F).symm
end Joint.Exec
