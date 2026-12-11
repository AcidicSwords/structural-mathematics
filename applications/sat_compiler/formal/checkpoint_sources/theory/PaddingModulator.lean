import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image

/-!
The private padding paths force a linear cluster-deletion parameter before
their exact elimination. This is a structural lower bound for this parameter,
not for SAT decision. The path vertices for distinct occurrence identifiers
are disjoint by construction.
-/

namespace MatchingExtension.PaddingModulator

def ClusterOutside {V : Type*} (edge : V → V → Prop) (deleted : Finset V) : Prop :=
  ∀ a b c, a ∉ deleted → b ∉ deleted → c ∉ deleted →
    edge a b → edge b c → a = c ∨ edge a c

theorem each_private_path_hit {I : Type*} [DecidableEq I]
    (edge : (I × Fin 5) → (I × Fin 5) → Prop)
    (deleted : Finset (I × Fin 5))
    (hcluster : ClusterOutside edge deleted)
    (hfirst : ∀ i, edge (i,0) (i,1))
    (hsecond : ∀ i, edge (i,1) (i,3))
    (hmissing : ∀ i, ¬ edge (i,0) (i,3)) :
    ∀ i, (i,0) ∈ deleted ∨ (i,1) ∈ deleted ∨ (i,3) ∈ deleted := by
  intro i
  by_contra h
  have h0 : (i,0) ∉ deleted := fun h0 => h (.inl h0)
  have h1 : (i,1) ∉ deleted := fun h1 => h (.inr (.inl h1))
  have h3 : (i,3) ∉ deleted := fun h3 => h (.inr (.inr h3))
  rcases hcluster (i,0) (i,1) (i,3) h0 h1 h3 (hfirst i) (hsecond i) with heq | hedge
  · have bad : (0 : Fin 5) = 3 := congrArg Prod.snd heq
    exact (by decide : (0 : Fin 5) ≠ 3) bad
  · exact hmissing i hedge

theorem private_path_packing_lower_bound {I : Type*} [Fintype I] [DecidableEq I]
    (deleted : Finset (I × Fin 5))
    (hhit : ∀ i, (i,0) ∈ deleted ∨ (i,1) ∈ deleted ∨ (i,3) ∈ deleted) :
    Fintype.card I ≤ deleted.card := by
  have cover : (Finset.univ : Finset I) ⊆ deleted.image Prod.fst := by
    intro i hi
    rcases hhit i with h0 | h1 | h3
    · exact Finset.mem_image.mpr ⟨(i,0), h0, rfl⟩
    · exact Finset.mem_image.mpr ⟨(i,1), h1, rfl⟩
    · exact Finset.mem_image.mpr ⟨(i,3), h3, rfl⟩
  calc
    Fintype.card I = (Finset.univ : Finset I).card := (Finset.card_univ).symm
    _ ≤ (deleted.image Prod.fst).card := Finset.card_le_card cover
    _ ≤ deleted.card := Finset.card_image_le

theorem padded_cluster_modulator_lower_bound {I : Type*} [Fintype I] [DecidableEq I]
    (edge : (I × Fin 5) → (I × Fin 5) → Prop)
    (deleted : Finset (I × Fin 5))
    (hcluster : ClusterOutside edge deleted)
    (hfirst : ∀ i, edge (i,0) (i,1))
    (hsecond : ∀ i, edge (i,1) (i,3))
    (hmissing : ∀ i, ¬ edge (i,0) (i,3)) :
    Fintype.card I ≤ deleted.card :=
  private_path_packing_lower_bound deleted
    (each_private_path_hit edge deleted hcluster hfirst hsecond hmissing)

end MatchingExtension.PaddingModulator
