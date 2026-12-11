import BoundaryComposition

/-!
A linear acquired boundary need not have a small equivalent CNF on the same
variables. One block with k options, each adjacent to its own pair of boundary
variables, yields OR_i (not p_i AND not q_i). Every exact CNF on those boundary
variables has at least 2^k clauses. Auxiliary variables and arithmetic/factored
representations are outside this restricted lower bound.
-/

namespace CompatibilityPush.BoundaryCNFLowerBound

open PvsNP.CNF PreservationPush.SourceHornClosure
open CompatibilityPush.BlockResidual

abbrev Atom (k : Nat) := Fin k × Bool

def Residual {k : Nat} (outside : Atom k → Bool) : Prop :=
  ∃ i, outside (i, false) = false ∧ outside (i, true) = false

def critical {k : Nat} (choice : Fin k → Bool) : Atom k → Bool :=
  fun p => decide (p.2 = choice p.1)

def freed {k : Nat} (choice : Fin k → Bool) (i : Fin k) : Atom k → Bool :=
  fun p => if p.1 = i then false else critical choice p

theorem critical_rejects {k : Nat} (choice : Fin k → Bool) :
    ¬ Residual (critical choice) := by
  rintro ⟨i, hf, ht⟩
  cases h : choice i <;> simp [critical, h] at hf ht

theorem freed_accepts {k : Nat} (choice : Fin k → Bool) (i : Fin k) :
    Residual (freed choice i) := by
  exact ⟨i, by simp [freed], by simp [freed]⟩

/-- A valid clause rejecting a one-hot exterior must mention every chosen bit negatively. -/
theorem critical_clause_contains {k : Nat} (C : Clause (Atom k))
    (valid : ∀ outside, Residual outside → Clause.Sat outside C)
    (choice : Fin k → Bool) (rejects : ¬ Clause.Sat (critical choice) C) (i : Fin k) :
    Literal.neg (i, choice i) ∈ C := by
  obtain ⟨literal, hl, hs⟩ := valid (freed choice i) (freed_accepts choice i)
  have hn : ¬ Literal.Sat (critical choice) literal := fun h => rejects ⟨literal, hl, h⟩
  cases literal with
  | pos p =>
    rcases p with ⟨j, b⟩
    by_cases hji : j = i
    · simp [Literal.Sat, freed, hji] at hs
    · exact False.elim (hn (by simpa [Literal.Sat, freed, hji] using hs))
  | neg p =>
    rcases p with ⟨j, b⟩
    by_cases hji : j = i
    · subst j
      have hbi : b = choice i := by
        simpa [Literal.Sat, critical] using hn
      simpa only [hbi] using hl
    · exact False.elim (hn (by simpa [Literal.Sat, freed, hji] using hs))

theorem clause_rejects_at_most_one {k : Nat} (C : Clause (Atom k))
    (valid : ∀ outside, Residual outside → Clause.Sat outside C)
    (a b : Fin k → Bool)
    (ha : ¬ Clause.Sat (critical a) C) (hb : ¬ Clause.Sat (critical b) C) : a = b := by
  funext i
  have hmem := critical_clause_contains C valid a ha i
  by_contra hne
  apply hb
  refine ⟨Literal.neg (i, a i), hmem, ?_⟩
  simp [Literal.Sat, critical, hne]

theorem rejecting_clause_exists {k : Nat} (G : Formula (Atom k))
    (exact : ∀ outside, Sat outside G ↔ Residual outside) (choice : Fin k → Bool) :
    ∃ C ∈ G, ¬ Clause.Sat (critical choice) C := by
  classical
  by_contra h
  apply critical_rejects choice
  apply (exact (critical choice)).mp
  intro C hc
  by_contra hn
  exact h ⟨C, hc, hn⟩

theorem same_variable_cnf_clause_lower_bound (k : Nat) (G : Formula (Atom k))
    (exact : ∀ outside, Sat outside G ↔ Residual outside) :
    2 ^ k ≤ G.length := by
  classical
  let pick : (Fin k → Bool) → G.toFinset := fun choice =>
    ⟨Classical.choose (rejecting_clause_exists G exact choice),
      List.mem_toFinset.mpr (Classical.choose_spec (rejecting_clause_exists G exact choice)).1⟩
  have hp (choice : Fin k → Bool) : ¬ Clause.Sat (critical choice) (pick choice).val :=
    (Classical.choose_spec (rejecting_clause_exists G exact choice)).2
  have hi : Function.Injective pick := by
    intro a b hab
    apply clause_rejects_at_most_one (pick a).val
    · intro outside hout
      exact (exact outside).mpr hout _ (List.mem_toFinset.mp (pick a).property)
    · exact hp a
    · simpa only [hab] using hp b
  have hc := Fintype.card_le_of_injective pick hi
  rw [Fintype.card_coe] at hc
  have hn : 2 ^ k ≤ G.toFinset.card := by simpa using hc
  exact hn.trans (List.toFinset_card_le G)

def pairEdges (k : Nat) : List (Fin k × Atom k) :=
  ((List.finRange k).map (fun i => (i, (i, false)))) ++
  ((List.finRange k).map (fun i => (i, (i, true))))

theorem pairEdges_length (k : Nat) : (pairEdges k).length = 2 * k := by
  simp [pairEdges]
  omega

theorem mem_pairEdges {k : Nat} (e : Fin k × Atom k) :
    e ∈ pairEdges k ↔ e.2.1 = e.1 := by
  rcases e with ⟨i, j, b⟩
  cases b <;> simp [pairEdges, eq_comm]

theorem pair_allowed {k : Nat} (outside : Atom k → Bool) (i : Fin k) :
    Allowed (pairEdges k) outside i ↔
      outside (i, false) = false ∧ outside (i, true) = false := by
  constructor
  · intro h
    exact ⟨h (i, (i, false)) ((mem_pairEdges _).mpr rfl) rfl,
      h (i, (i, true)) ((mem_pairEdges _).mpr rfl) rfl⟩
  · rintro ⟨hf, ht⟩ e he hi
    rcases e with ⟨j, l, b⟩
    have hlj : l = j := (mem_pairEdges _).mp he
    change j = i at hi
    subst l
    subst j
    cases b
    · exact hf
    · exact ht

theorem actual_block_projection (k : Nat) (outside : Atom k → Bool) :
    (∃ inside, Sat (join inside outside) (source ([] : Formula (Atom k)) (pairEdges k))) ↔
      Residual outside := by
  rw [eliminate_block]
  simp only [Sat, List.not_mem_nil, false_implies, forall_const, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (pair_allowed outside i).mp ((mem_allowed _ _ _).mp hi)⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (mem_allowed _ _ _).mpr ((pair_allowed outside i).mpr hi)⟩

theorem actual_block_size (k : Nat) :
    size (fragment (pairEdges k)) = 7 * k + 1 := by
  rw [fragment_size, pairEdges_length]
  omega

theorem compact_residual_nodes (k : Nat) :
    (compileResidual (pairEdges k)).nodes = 8 * k + 2 := by
  rw [compileResidual_nodes, pairEdges_length]
  omega

theorem compact_residual_exact (k : Nat) (outside : Atom k → Bool) :
    0 < (compileResidual (pairEdges k)).eval outside ↔ Residual outside := by
  have h := projected_source_exact ([] : Formula (Atom k)) (pairEdges k) outside
  have h0 : Sat outside ([] : Formula (Atom k)) := by simp [Sat]
  have hh : 0 < (compileResidual (pairEdges k)).eval outside ↔
      ∃ inside, Sat (join inside outside) (source ([] : Formula (Atom k)) (pairEdges k)) := by
    simpa only [h0, true_and] using h.symm
  exact hh.trans (actual_block_projection k outside)

end CompatibilityPush.BoundaryCNFLowerBound
