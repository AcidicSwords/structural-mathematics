import BlockResidualProgram

/-! A finite syntactic gate for raw-source boundary decompositions.  A producer
may reorder and deduplicate clauses; this reader checks equality of the actual
clause sets before allowing the typed block-elimination theorem to be applied.
The accompanying executable discovers candidate blocks from source clauses.
-/

namespace CompatibilityPush.BoundaryReader

open PvsNP.CNF CompatibilityPush.BlockResidual

variable {n : Nat} {V : Type} [DecidableEq V]

def sameClauses (F G : Formula (Sum (Fin n) V)) : Bool :=
  decide (F.toFinset = G.toFinset)

theorem sameClauses_models (F G : Formula (Sum (Fin n) V))
    (h : sameClauses F G = true) (w : Sum (Fin n) V → Bool) :
    Sat w F ↔ Sat w G := by
  have he : F.toFinset = G.toFinset := of_decide_eq_true h
  have hm (c : Clause (Sum (Fin n) V)) : c ∈ F ↔ c ∈ G := by
    have := congrArg (fun s => c ∈ s) he
    simpa using this
  constructor
  · intro hf c hc
    exact hf c ((hm c).mpr hc)
  · intro hg c hc
    exact hg c ((hm c).mp hc)

structure Proposal (n : Nat) (V : Type) where
  outside : Formula V
  edges : List (Fin n × V)

def acquire (F : Formula (Sum (Fin n) V)) (p : Proposal n V) : Option (Expr V) :=
  if sameClauses F (source p.outside p.edges)
  then some (compileResidual p.edges) else none

theorem acquired_boundary_exact (F : Formula (Sum (Fin n) V)) (p : Proposal n V)
    (e : Expr V) (h : acquire F p = some e) (outside : V → Bool) :
    (∃ inside, Sat (join inside outside) F) ↔
      Sat outside p.outside ∧ 0 < e.eval outside := by
  unfold acquire at h
  split_ifs at h with hs
  · have he : compileResidual p.edges = e := Option.some.inj h
    subst e
    have hm : (∃ inside, Sat (join inside outside) F) ↔
        ∃ inside, Sat (join inside outside) (source p.outside p.edges) := by
      constructor
      · rintro ⟨inside, hi⟩
        exact ⟨inside, (sameClauses_models F (source p.outside p.edges) hs _).mp hi⟩
      · rintro ⟨inside, hi⟩
        exact ⟨inside, (sameClauses_models F (source p.outside p.edges) hs _).mpr hi⟩
    exact hm.trans (projected_source_exact p.outside p.edges outside)

theorem acquired_node_bound (F : Formula (Sum (Fin n) V)) (p : Proposal n V)
    (e : Expr V) (h : acquire F p = some e) :
    e.nodes = 2 * p.edges.length + 4 * n + 2 := by
  unfold acquire at h
  split_ifs at h
  · cases Option.some.inj h
    exact compileResidual_nodes p.edges

end CompatibilityPush.BoundaryReader
