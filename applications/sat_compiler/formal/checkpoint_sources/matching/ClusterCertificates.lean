import ClusterMatching

/-! Executable certificate readout after source acquisition. Certificate
production by augmenting paths is separate from this checked verifier. -/

namespace CompatibilityPush.ClusterMatching

open PvsNP.CNF UniversalPush

variable {n b : Nat}

instance (blocks : Fin b → List (Fin n)) (rep : Fin n → Fin n)
    (pick : Fin b → Fin n) : Decidable (Selection blocks rep pick) :=
  inferInstanceAs (Decidable ((∀ i, pick i ∈ blocks i) ∧
    ∀ i j, rep (pick i) = rep (pick j) → i = j))

inductive Certificate (n b : Nat) where
  | matching (pick : Vector (Fin n) b)
  | hallCut (demand : Finset (Fin b))

inductive Outcome (n : Nat) where
  | unsupported
  | unsatisfiable
  | witness (values : Vector Bool n)

def Outcome.Sound (F : Formula (Fin n)) : Outcome n → Prop
  | .unsupported => True
  | .unsatisfiable => ¬ Satisfiable F
  | .witness values => Sat values.get F

def readCertificate (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (cert : Certificate n b) : Outcome n :=
  match acquire blocks edges with
  | none => .unsupported
  | some table =>
      match cert with
      | .matching pick =>
          if decide (Selection blocks table.get pick.get)
          then .witness (Vector.ofFn (assignment pick.get)) else .unsupported
      | .hallCut demand =>
          if (neighbors blocks table.get demand).card < demand.card
          then .unsatisfiable else .unsupported

theorem readCertificate_sound (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (cert : Certificate n b) :
    Outcome.Sound (source blocks edges) (readCertificate blocks edges cert) := by
  unfold readCertificate
  cases ha : acquire blocks edges with
  | none => trivial
  | some table =>
      have hs := acquire_sound blocks edges table ha
      cases cert with
      | matching pick =>
          dsimp only
          split_ifs with hp
          · have hsat := selection_satisfies blocks edges table.get hs pick.get
              (of_decide_eq_true hp)
            change Sat (Vector.ofFn (assignment pick.get)).get _
            have heq : (Vector.ofFn (assignment pick.get)).get = assignment pick.get := by
              funext i
              exact FiniteEqualityTable.vector_ofFn_get _ i
            simpa only [heq] using hsat
          · trivial
      | hallCut demand =>
          dsimp only
          split_ifs with hc
          · exact hall_cut_unsatisfiable blocks edges table.get hs demand hc
          · trivial

end CompatibilityPush.ClusterMatching
