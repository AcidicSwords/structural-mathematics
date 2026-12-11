import MatchingFanout
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
The edge-pairing semantics in `MatchingFanout` agree exactly with Mathlib's
ordinary finite graph matchings.  This adapter excludes a surrogate matching
interpretation from the boundary-exchange and fanout-obstruction theorems.
-/

namespace MatchingFanout

universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

theorem Matchable.to_subgraph_matching {S : Finset V} (h : Matchable G.Adj S) :
    ∃ M : G.Subgraph, M.verts = (S : Set V) ∧ M.IsMatching := by
  induction h with
  | empty =>
      refine ⟨⊥, by simp, ?_⟩
      intro v hv
      simp at hv
  | @pair a b S hab ha hb hE hS ih =>
      obtain ⟨M, hverts, hM⟩ := ih
      let N := G.subgraphOfAdj hE
      have hN : N.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj hE
      have hdisj : Disjoint N.support M.support := by
        rw [hN.support_eq_verts, hM.support_eq_verts, hverts]
        rw [Set.disjoint_left]
        intro v hvN hvS
        simp only [N, SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hvN
        rcases hvN with rfl | rfl
        · exact ha hvS
        · exact hb hvS
      refine ⟨N ⊔ M, ?_, hN.sup hM hdisj⟩
      ext v
      simp [N, hverts, or_assoc]

set_option maxHeartbeats 1000000 in
theorem matchable_of_subgraph_matching {S : Finset V} {M : G.Subgraph}
    (hverts : M.verts = (S : Set V)) (hM : M.IsMatching) : Matchable G.Adj S := by
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
      by_cases hS : S = ∅
      · subst S
        exact Matchable.empty
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have haM : a ∈ M.verts := by rw [hverts]; exact ha
      obtain ⟨b, hab, huniq⟩ := hM haM
      have hb : b ∈ S := by
        change b ∈ (S : Set V)
        rw [← hverts]
        exact hab.snd_mem
      have hne : a ≠ b := (M.adj_sub hab).ne
      let T := (S.erase a).erase b
      let N := M.induce (T : Set V)
      have hN : N.IsMatching := by
        intro x hx
        have hxT : x ∈ T := hx
        have hxParts : x ≠ b ∧ x ≠ a ∧ x ∈ S := by
          simpa [T] using hxT
        have hxM : x ∈ M.verts := by rw [hverts]; exact hxParts.2.2
        obtain ⟨y, hxy, hxyuniq⟩ := hM hxM
        have hyS : y ∈ S := by
          change y ∈ (S : Set V)
          rw [← hverts]
          exact hxy.snd_mem
        have hya : y ≠ a := by
          intro heq
          subst y
          have hxb : b = x := hM.eq_of_adj_left hab hxy.symm
          exact hxParts.1 hxb.symm
        have hyb : y ≠ b := by
          intro heq
          subst y
          have hxa : a = x := hM.eq_of_adj_left hab.symm hxy.symm
          exact hxParts.2.1 hxa.symm
        have hyT : y ∈ T := by simp [T, hya, hyb, hyS]
        refine ⟨y, ⟨hxT, hyT, hxy⟩, ?_⟩
        intro z hz
        exact hxyuniq z hz.2.2
      have hsmall : T ⊂ S := by
        constructor
        · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        · intro h
          have := h ha
          simp [T] at this
      have hT : Matchable G.Adj T := ih T hsmall (M := N) rfl hN
      have hpair : Matchable G.Adj (insert a (insert b T)) :=
        Matchable.pair hne (by simp [T]) (by simp [T]) (M.adj_sub hab) hT
      have heq : insert a (insert b T) = S := by
        ext z
        by_cases hza : z = a
        · subst z; simp [ha]
        by_cases hzb : z = b
        · subst z; simp [hb]
        simp [T, hza, hzb]
      rwa [heq] at hpair

theorem matchable_iff_subgraph_matching {S : Finset V} :
    Matchable G.Adj S ↔
      ∃ M : G.Subgraph, M.verts = (S : Set V) ∧ M.IsMatching := by
  constructor
  · exact Matchable.to_subgraph_matching
  · rintro ⟨M, hverts, hM⟩
    exact matchable_of_subgraph_matching hverts hM

/-- The obstruction stated directly with Mathlib's graph-matching definition.
It permits arbitrary finite internal graphs and independent terminal bit flips. -/
theorem no_graph_antipodal_boundary {S T P : Finset V}
    (hT : T ⊆ S) (hP : P ⊆ T) (hcard : 2 < T.card) :
    ¬ (∀ D ⊆ T,
      (∃ M : G.Subgraph, M.verts = ((S \ D : Finset V) : Set V) ∧ M.IsMatching) ↔
      D = P ∨ D = T \ P) := by
  intro h
  apply no_antipodal_boundary_of_two_lt_card (E := G.Adj) (fun h ↦ h.symm) hT hP hcard
  intro D hD
  rw [matchable_iff_subgraph_matching]
  exact h D hD

end MatchingFanout
