import Std

/-!
# Matching representations for disjoint choice blocks

The block ownership function is the disjointness certificate.  The component
function represents a partition into complete exclusion graphs; both directions
of its graph contract are retained.  This file proves the semantic representation
and executable witness reconstruction.  It does not assume that arbitrary
exclusion graphs admit such a certificate, nor does it assert a runtime bound for
searching for a matching.
-/

namespace MatchingExtension

universe u v w

variable {V : Type u} {B : Type v} {C : Type w}

/-- The actual disjoint-block / exclusion source semantics. -/
def Models (owner : V → B) (edge : V → V → Prop) (assignment : V → Bool) : Prop :=
  (∀ b, ∃ x, owner x = b ∧ assignment x = true) ∧
  (∀ x y, edge x y → assignment x = true → assignment y = true → False)

/-- Complete source-derived certificate for a union of exclusion cliques. -/
def CliqueCertificate (edge : V → V → Prop) (component : V → C) : Prop :=
  ∀ x y, edge x y ↔ x ≠ y ∧ component x = component y

/-- An incidence matching with an actual source vertex for each matched edge. -/
def IsMatching (owner : V → B) (component : V → C) (pick : B → V) : Prop :=
  (∀ b, owner (pick b) = b) ∧
  (∀ b c, component (pick b) = component (pick c) → b = c)

/-- Reconstruct a source assignment without an existential search for membership.
The ownership map determines the only selected vertex that could equal x. -/
def matchingAssignment [DecidableEq V] (owner : V → B) (pick : B → V) : V → Bool :=
  fun x => decide (pick (owner x) = x)

theorem matchingAssignment_true_iff [DecidableEq V]
    (owner : V → B) (pick : B → V) (x : V) :
    matchingAssignment owner pick x = true ↔ pick (owner x) = x := by
  simp [matchingAssignment]

theorem matchingAssignment_selected [DecidableEq V]
    {owner : V → B} {component : V → C} {pick : B → V}
    (h : IsMatching owner component pick) (b : B) :
    matchingAssignment owner pick (pick b) = true := by
  apply (matchingAssignment_true_iff owner pick (pick b)).mpr
  rw [h.1 b]

theorem matchingAssignment_models [DecidableEq V]
    {owner : V → B} {edge : V → V → Prop} {component : V → C} {pick : B → V}
    (certificate : CliqueCertificate edge component)
    (h : IsMatching owner component pick) :
    Models owner edge (matchingAssignment owner pick) := by
  constructor
  · intro b
    exact ⟨pick b, h.1 b, matchingAssignment_selected h b⟩
  · intro x y hxy hx hy
    obtain ⟨hne, hc⟩ := (certificate x y).mp hxy
    have ex : pick (owner x) = x := (matchingAssignment_true_iff owner pick x).mp hx
    have ey : pick (owner y) = y := (matchingAssignment_true_iff owner pick y).mp hy
    have hb : owner x = owner y := h.2 (owner x) (owner y) (by simpa [ex, ey] using hc)
    exact hne (ex.symm.trans ((congrArg pick hb).trans ey))

/-- Extraction from an arbitrary satisfying assignment.  The theorem permits
classical selection; a finite compiler supplies its actual first-true selector. -/
noncomputable def chooseOfModel {owner : V → B} {edge : V → V → Prop}
    {assignment : V → Bool} (h : Models owner edge assignment) (b : B) : V :=
  Classical.choose (h.1 b)

theorem chooseOfModel_owner {owner : V → B} {edge : V → V → Prop}
    {assignment : V → Bool} (h : Models owner edge assignment) (b : B) :
    owner (chooseOfModel h b) = b :=
  (Classical.choose_spec (h.1 b)).1

theorem chooseOfModel_selected {owner : V → B} {edge : V → V → Prop}
    {assignment : V → Bool} (h : Models owner edge assignment) (b : B) :
    assignment (chooseOfModel h b) = true :=
  (Classical.choose_spec (h.1 b)).2

theorem selected_choices_matching
    {owner : V → B} {edge : V → V → Prop} {component : V → C}
    {assignment : V → Bool} {pick : B → V}
    (certificate : CliqueCertificate edge component)
    (h : Models owner edge assignment)
    (hp : ∀ b, owner (pick b) = b)
    (hs : ∀ b, assignment (pick b) = true) :
    IsMatching owner component pick := by
  refine ⟨hp, ?_⟩
  intro b c hc
  by_cases he : pick b = pick c
  · exact (hp b).symm.trans ((congrArg owner he).trans (hp c))
  · exact False.elim (h.2 (pick b) (pick c)
      ((certificate (pick b) (pick c)).mpr ⟨he, hc⟩) (hs b) (hs c))

theorem chooseOfModel_matching
    {owner : V → B} {edge : V → V → Prop} {component : V → C}
    {assignment : V → Bool}
    (certificate : CliqueCertificate edge component)
    (h : Models owner edge assignment) :
    IsMatching owner component (chooseOfModel h) :=
  selected_choices_matching certificate h (chooseOfModel_owner h) (chooseOfModel_selected h)

theorem satisfiable_iff_matching [DecidableEq V]
    (owner : V → B) (edge : V → V → Prop) (component : V → C)
    (certificate : CliqueCertificate edge component) :
    (∃ assignment, Models owner edge assignment) ↔
      ∃ pick, IsMatching owner component pick := by
  constructor
  · rintro ⟨assignment, h⟩
    exact ⟨chooseOfModel h, chooseOfModel_matching certificate h⟩
  · rintro ⟨pick, h⟩
    exact ⟨matchingAssignment owner pick, matchingAssignment_models certificate h⟩

/-- A bipartite incidence edge retains a source vertex witnessing the intersection. -/
def Incidence (owner : V → B) (component : V → C) (b : B) (c : C) : Prop :=
  ∃ x, owner x = b ∧ component x = c

def IncidenceMatching (owner : V → B) (component : V → C) (route : B → C) : Prop :=
  (∀ b, Incidence owner component b (route b)) ∧
  (∀ b c, route b = route c → b = c)

theorem matching_to_incidence {owner : V → B} {component : V → C} {pick : B → V}
    (h : IsMatching owner component pick) :
    IncidenceMatching owner component (fun b => component (pick b)) :=
  ⟨fun b => ⟨pick b, h.1 b, rfl⟩, h.2⟩

noncomputable def pickOfIncidence {owner : V → B} {component : V → C} {route : B → C}
    (h : IncidenceMatching owner component route) (b : B) : V :=
  Classical.choose (h.1 b)

theorem incidence_to_matching {owner : V → B} {component : V → C} {route : B → C}
    (h : IncidenceMatching owner component route) :
    IsMatching owner component (pickOfIncidence h) := by
  constructor
  · intro b
    exact (Classical.choose_spec (h.1 b)).1
  · intro b c hc
    apply h.2 b c
    have hb : component (pickOfIncidence h b) = route b := (Classical.choose_spec (h.1 b)).2
    have hd : component (pickOfIncidence h c) = route c := (Classical.choose_spec (h.1 c)).2
    exact hb.symm.trans (hc.trans hd)

theorem satisfiable_iff_incidence_matching [DecidableEq V]
    (owner : V → B) (edge : V → V → Prop) (component : V → C)
    (certificate : CliqueCertificate edge component) :
    (∃ assignment, Models owner edge assignment) ↔
      ∃ route, IncidenceMatching owner component route := by
  rw [satisfiable_iff_matching owner edge component certificate]
  constructor
  · rintro ⟨pick, h⟩
    exact ⟨fun b => component (pick b), matching_to_incidence h⟩
  · rintro ⟨route, h⟩
    exact ⟨pickOfIncidence h, incidence_to_matching h⟩

/-- Abstract Hall certificate.  A finite cardinality inequality is one way to
establish no injection from the demanded blocks into their available components. -/
def NoInjection (S : Type u) (T : Type v) : Prop :=
  ∀ f : S → T, ¬ (∀ a b, f a = f b → a = b)

theorem hall_obstruction
    {owner : V → B} {component : V → C}
    (blocks : B → Prop) (neighbors : C → Prop)
    (covered : ∀ b, blocks b → ∀ c, Incidence owner component b c → neighbors c)
    (deficiency : NoInjection {b // blocks b} {c // neighbors c}) :
    ¬ ∃ route, IncidenceMatching owner component route := by
  rintro ⟨route, h⟩
  let restricted : {b // blocks b} → {c // neighbors c} :=
    fun b => ⟨route b.val, covered b.val b.property (route b.val) (h.1 b.val)⟩
  apply deficiency restricted
  intro a b hab
  apply Subtype.ext
  apply h.2 a.val b.val
  exact congrArg Subtype.val hab

theorem hall_obstruction_unsat [DecidableEq V]
    {owner : V → B} {edge : V → V → Prop} {component : V → C}
    (certificate : CliqueCertificate edge component)
    (blocks : B → Prop) (neighbors : C → Prop)
    (covered : ∀ b, blocks b → ∀ c, Incidence owner component b c → neighbors c)
    (deficiency : NoInjection {b // blocks b} {c // neighbors c}) :
    ¬ ∃ assignment, Models owner edge assignment := by
  intro h
  exact hall_obstruction blocks neighbors covered deficiency
    ((satisfiable_iff_incidence_matching owner edge component certificate).mp h)

end MatchingExtension
