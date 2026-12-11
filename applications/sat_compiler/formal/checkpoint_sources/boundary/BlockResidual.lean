import SourceHornClosure
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
An exact source-acquired residual for one independent positive block.
The block may have several true atoms. Its conditional lift multiplicity is
therefore 2^r-1, where r is the number of options not excluded by the boundary.
No boundary truth table or supplied semantic compatibility oracle is used.
-/

namespace CompatibilityPush.BlockResidual

open PvsNP.CNF
open PreservationPush.SourceHornClosure

variable {n : Nat} {V : Type}

def join (inside : Fin n → Bool) (outside : V → Bool) : Sum (Fin n) V → Bool
  | .inl a => inside a
  | .inr v => outside v

def choiceClause (n : Nat) : Clause (Sum (Fin n) V) :=
  (List.finRange n).map (fun a => Literal.pos (.inl a))

def edgeClause (a : Fin n) (v : V) : Clause (Sum (Fin n) V) :=
  [.neg (.inl a), .neg (.inr v)]

def fragment (edges : List (Fin n × V)) : Formula (Sum (Fin n) V) :=
  choiceClause n :: edges.map (fun e => edgeClause e.1 e.2)

def source (outside : Formula V) (edges : List (Fin n × V)) : Formula (Sum (Fin n) V) :=
  mapAtoms Sum.inr outside ++ fragment edges

theorem choiceClause_sat (inside : Fin n → Bool) (outside : V → Bool) :
    Clause.Sat (join inside outside) (choiceClause n) ↔ ∃ a, inside a = true := by
  simp [choiceClause, Clause.Sat, Literal.Sat, join]

theorem edgeClause_sat (inside : Fin n → Bool) (outside : V → Bool) (a : Fin n) (v : V) :
    Clause.Sat (join inside outside) (edgeClause a v) ↔
      inside a = false ∨ outside v = false := by
  simp [edgeClause, join]

def Allowed (edges : List (Fin n × V)) (outside : V → Bool) (a : Fin n) : Prop :=
  ∀ e ∈ edges, e.1 = a → outside e.2 = false

def allowedCheck (edges : List (Fin n × V)) (outside : V → Bool) (a : Fin n) : Bool :=
  edges.all (fun e => decide (e.1 ≠ a) || !(outside e.2))

theorem allowedCheck_correct (edges : List (Fin n × V)) (outside : V → Bool) (a : Fin n) :
    allowedCheck edges outside a = true ↔ Allowed edges outside a := by
  simp only [allowedCheck, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Allowed]
  constructor
  · intro h e he hea
    exact (h e he).resolve_left (fun hne => hne hea)
  · intro h e he
    by_cases hea : e.1 = a
    · exact Or.inr (h e he hea)
    · exact Or.inl hea

def allowed (edges : List (Fin n × V)) (outside : V → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun a => allowedCheck edges outside a = true)

theorem mem_allowed (edges : List (Fin n × V)) (outside : V → Bool) (a : Fin n) :
    a ∈ allowed edges outside ↔ Allowed edges outside a := by
  simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and, allowedCheck_correct]

theorem fragment_sat (edges : List (Fin n × V))
    (inside : Fin n → Bool) (outside : V → Bool) :
    Sat (join inside outside) (fragment edges) ↔
      (∃ a, inside a = true) ∧ ∀ a, inside a = true → a ∈ allowed edges outside := by
  simp only [fragment, sat_cons, choiceClause_sat, sat_map, edgeClause_sat]
  constructor
  · rintro ⟨hne, he⟩
    refine ⟨hne, ?_⟩
    intro a ha
    apply (mem_allowed edges outside a).mpr
    intro e hem hea
    have hh := he e hem
    rw [hea, ha] at hh
    exact hh.resolve_left (by decide)
  · rintro ⟨hne, ha⟩
    refine ⟨hne, ?_⟩
    intro e he
    cases hi : inside e.1 with
    | false => exact Or.inl rfl
    | true =>
      exact Or.inr ((mem_allowed edges outside e.1).mp (ha e.1 hi) e he rfl)

theorem source_sat (F : Formula V) (edges : List (Fin n × V))
    (inside : Fin n → Bool) (outside : V → Bool) :
    Sat (join inside outside) (source F edges) ↔
      Sat outside F ∧ (∃ a, inside a = true) ∧
        ∀ a, inside a = true → a ∈ allowed edges outside := by
  rw [source, sat_append, sat_mapAtoms, fragment_sat]
  rfl

def singleton (a : Fin n) : Fin n → Bool := fun b => decide (b = a)

theorem singleton_fragment (edges : List (Fin n × V)) (outside : V → Bool)
    (a : Fin n) (ha : a ∈ allowed edges outside) :
    Sat (join (singleton a) outside) (fragment edges) := by
  apply (fragment_sat edges (singleton a) outside).mpr
  refine ⟨⟨a, by simp [singleton]⟩, ?_⟩
  intro b hb
  have he : b = a := by simpa [singleton] using hb
  exact he ▸ ha

theorem eliminate_block (F : Formula V) (edges : List (Fin n × V)) (outside : V → Bool) :
    (∃ inside, Sat (join inside outside) (source F edges)) ↔
      Sat outside F ∧ (allowed edges outside).Nonempty := by
  constructor
  · rintro ⟨inside, hs⟩
    obtain ⟨hf, ⟨a, ha⟩, hall⟩ := (source_sat F edges inside outside).mp hs
    exact ⟨hf, a, hall a ha⟩
  · rintro ⟨hf, a, ha⟩
    refine ⟨singleton a, (sat_append _ _ _).mpr ⟨?_, singleton_fragment edges outside a ha⟩⟩
    exact (sat_mapAtoms _ _ _).mpr hf

def firstAllowed (edges : List (Fin n × V)) (outside : V → Bool) : Option (Fin n) :=
  (List.finRange n).find? (allowedCheck edges outside)

theorem firstAllowed_some (edges : List (Fin n × V)) (outside : V → Bool) (a : Fin n)
    (h : firstAllowed edges outside = some a) : a ∈ allowed edges outside := by
  exact (mem_allowed edges outside a).mpr
    ((allowedCheck_correct edges outside a).mp (List.find?_some h))

theorem firstAllowed_none (edges : List (Fin n × V)) (outside : V → Bool) :
    firstAllowed edges outside = none ↔ allowed edges outside = ∅ := by
  simp only [firstAllowed, List.find?_eq_none, Finset.eq_empty_iff_forall_notMem]
  simp only [List.mem_finRange, true_implies, mem_allowed, ← allowedCheck_correct,
    Bool.not_eq_true]

theorem firstAllowed_witness (F : Formula V) (edges : List (Fin n × V))
    (outside : V → Bool) (a : Fin n) (hf : Sat outside F)
    (h : firstAllowed edges outside = some a) :
    Sat (join (singleton a) outside) (source F edges) := by
  apply (sat_append _ _ _).mpr
  exact ⟨(sat_mapAtoms _ _ _).mpr hf,
    singleton_fragment edges outside a (firstAllowed_some edges outside a h)⟩

theorem fragment_size (edges : List (Fin n × V)) :
    size (fragment edges) = n + 1 + 3 * edges.length := by
  rw [fragment, size_cons]
  have he : size (edges.map (fun e => edgeClause e.1 e.2)) = edges.length * 3 :=
    size_map_of_length edges (fun e => edgeClause e.1 e.2) 2 (fun _ _ => rfl)
  simp only [choiceClause, List.length_map, List.length_finRange, he]
  omega

theorem source_size (F : Formula V) (edges : List (Fin n × V)) :
    size (source F edges) = size F + n + 1 + 3 * edges.length := by
  rw [source, size_append, size_mapAtoms, fragment_size]
  omega

end CompatibilityPush.BlockResidual
