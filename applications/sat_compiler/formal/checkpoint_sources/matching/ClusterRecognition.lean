import ClusterMatching

/-!
# Completeness of the actual component recognizer

The materialized merge program preserves every Boolean fiber of a label that is
constant along source edges.  It cannot merge distinct certified components.
Consequently any valid clique partition certifies success of the source-derived
recognizer; the partition itself need not be supplied to its executable input.
-/

namespace CompatibilityPush.ClusterMatching

open UniversalPush UniversalPush.TransversalBlocking

variable {n b : Nat}

theorem representative_preserves_label {A : Type} [DecidableEq A]
    (edges : List (Fin n × Fin n)) (label : Fin n → A)
    (he : ∀ e ∈ edges, label e.1 = label e.2) (v : Fin n) :
    label (representative edges v) = label v := by
  let fiber : Fin n → Bool := fun x => decide (label x = label v)
  have hedge : ∀ a b, Adjacent edges a b → fiber a = fiber b := by
    intro a b hab
    have heq : label a = label b := by
      rcases hab with h | h
      · exact he (a,b) h
      · exact (he (b,a) h).symm
    simp only [fiber, heq]
  have hrun := FiniteEqualityMerge.acquire_preserves_values (edgeTest edges)
    (FiniteEqualityMerge.allPairs n) id fiber (fun _ => rfl)
    (fun a b _ hab => hedge a b (of_decide_eq_true hab)) v
  have htrue : fiber (FiniteEqualityMerge.representatives (edgeTest edges) v) = true := by
    exact hrun.trans (by simp [fiber])
  have hlabel : label (FiniteEqualityMerge.representatives (edgeTest edges) v) = label v :=
    of_decide_eq_true htrue
  unfold representative components
  rw [FiniteEqualityTable.run_spec]
  exact hlabel

theorem acquire_complete_from_label {A : Type} [DecidableEq A]
    (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (label : Fin n → A) (ho : Owners blocks) (hl : Loopless edges)
    (he : ∀ e ∈ edges, label e.1 = label e.2)
    (hc : ∀ u v, u ≠ v → label u = label v → Adjacent edges u v) :
    acquire blocks edges = some (components edges).table := by
  have hclique : CliqueComplete edges (representative edges) := by
    intro u v hne huv
    apply hc u v hne
    exact (representative_preserves_label edges label he u).symm.trans
      ((congrArg label huv).trans (representative_preserves_label edges label he v))
  simp [acquire, ho, (looplessCheck_spec edges).mpr hl, representative] at hclique ⊢
  exact hclique

theorem acquire_complete_certificate
    (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (rep : Fin n → Fin n) (h : SourceCertificate blocks edges rep) :
    acquire blocks edges = some (components edges).table :=
  acquire_complete_from_label blocks edges rep h.1 h.2.1 h.2.2.1 h.2.2.2

theorem acquire_iff_certificate_exists
    (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n)) :
    (acquire blocks edges).isSome = true ↔
      ∃ rep, SourceCertificate blocks edges rep := by
  constructor
  · intro h
    cases ha : acquire blocks edges with
    | none => simp [ha] at h
    | some table => exact ⟨table.get, acquire_sound blocks edges table ha⟩
  · rintro ⟨rep, h⟩
    rw [acquire_complete_certificate blocks edges rep h]
    rfl

end CompatibilityPush.ClusterMatching
