import Mathlib
import SpectralCertificates.ResearchCalculus

/-!
# Goal-relative consequence planning

A source-to-goal translation with three distinct scopes:
1. a backward-closed fact set supports exact step projection for monotone Horn rules;
2. cut obstructions, combined with a nonovercharging budget, induce a Bellman potential;
3. a legal goal path attaining that potential is globally minimum cost.

The proof is about *declared* rules and prices. No assertion that their premises
have been mathematically established is made. The executable acquisition,
cut enumeration and source digests are separately checked in Python.
-/
namespace SpectralCertificates.GoalConsequence

section Paths
variable {State Act : Type*}

/-- Chronological actions; first symbol executed first. -/
def run (T : Act → State → State) (s : State) : List Act → State
  | [] => s
  | a :: rest => run T (T a s) rest

def wordCost (price : Act → ℕ) : List Act → ℕ
  | [] => 0
  | a :: rest => price a + wordCost price rest

/-- Feasible potentials are lower bounds on every successful execution. -/
theorem potential_word (T : Act → State → State) (price : Act → ℕ)
    (h : State → ℕ) (step : ∀ s a, h s ≤ price a + h (T a s))
    (s : State) (w : List Act) :
    h s ≤ wordCost price w + h (run T s w) := by
  induction w generalizing s with
  | nil => simp [wordCost, run]
  | cons a rest ih =>
      have first := step s a
      have suffix := ih (T a s)
      simp only [wordCost, run]
      omega

/-- A path with cost equal to a verified lower bound is optimal: this requires
no enumeration of competing paths. -/
theorem attaining_word_optimal (T : Act → State → State) (price : Act → ℕ)
    (h : State → ℕ) (step : ∀ s a, h s ≤ price a + h (T a s))
    (Goal : State → Prop) (zero : ∀ s, Goal s → h s = 0)
    (start : State) (witness : List Act)
    (hw : Goal (run T start witness))
    (attain : wordCost price witness = h start) :
    ∀ w : List Act, Goal (run T start w) →
        wordCost price witness ≤ wordCost price w := by
  intro w hgoal
  have lower := potential_word T price h step start w
  rw [zero _ hgoal] at lower
  simp only [Nat.add_zero] at lower
  omega

end Paths

section Backward
variable {F : Type*} [DecidableEq F]

/-- One monotone Horn action (no deletions). -/
structure Rule (F : Type*) where
  premises : Finset F
  conclusion : F

def backClosed (B : Finset F) (r : Rule F) : Prop :=
  r.conclusion ∈ B → r.premises ⊆ B

def projection (B s : Finset F) : Finset F := s ∩ B

/-- If a rule's conclusion matters, all its prerequisites matter. -/
theorem visible_step (B s : Finset F) (r : Rule F)
    (hb : backClosed B r) (hconcl : r.conclusion ∈ B)
    (henabled : r.premises ⊆ s) :
    r.premises ⊆ projection B s ∧
    projection B (insert r.conclusion s) =
      insert r.conclusion (projection B s) := by
  constructor
  · intro x hx
    exact Finset.mem_inter.mpr ⟨henabled hx, hb hconcl hx⟩
  · ext x
    simp only [projection, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h, hx⟩
      rcases h with h | h
      · left
        exact h
      · right
        exact ⟨h, hx⟩
    · intro h
      rcases h with h | ⟨hs, hx⟩
      · exact ⟨Or.inl h, by simpa [h] using hconcl⟩
      · exact ⟨Or.inr hs, hx⟩

/-- Irrelevant conclusions do not change the projected state. -/
theorem invisible_step (B s : Finset F) (r : Rule F)
    (hconcl : r.conclusion ∉ B) :
    projection B (insert r.conclusion s) = projection B s := by
  ext x
  simp only [projection, Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨h, hx⟩
    rcases h with h | h
    · exfalso
      subst x
      exact hconcl hx
    · exact ⟨h, hx⟩
  · rintro ⟨h, hx⟩
    exact ⟨Or.inr h, hx⟩

end Backward

section Cuts
variable {State Act I : Type*} [Fintype I] [DecidableEq Act]

/-- A family of Boolean obstructions: true means the goal cannot be reached
without at least one action in this cut. -/
def cutPotential (blocked : I → State → Bool)
    (w : I → ℕ) (s : State) : ℕ :=
  ∑ i : I, if blocked i s then w i else 0

/-- A cut can stop blocking a state only when the next action hits the cut.
This implication is checked source-wise by Horn closure in the implementation. -/
theorem cut_component_bound
    (T : Act → State → State)
    (blocked : I → State → Bool) (cut : I → Finset Act) (w : I → ℕ)
    (switch : ∀ i s a, blocked i s = true →
      blocked i (T a s) = false → a ∈ cut i)
    (i : I) (s : State) (a : Act) :
    (if blocked i s then w i else 0) ≤
      (if blocked i (T a s) then w i else 0) +
      (if a ∈ cut i then w i else 0) := by
  classical
  cases h0 : blocked i s <;> cases h1 : blocked i (T a s)
  · simp [h0, h1]
  · simp [h0, h1]
  · have hc : a ∈ cut i := switch i s a h0 h1
    simp [h0, h1, hc]
  · simp [h0, h1]

/-- The allocated cut prices translate into a valid global Bellman potential.
They may overlap, but an action is never charged more than its declared cost. -/
theorem cut_potential_step
    (T : Act → State → State) (price : Act → ℕ)
    (blocked : I → State → Bool) (cut : I → Finset Act) (w : I → ℕ)
    (switch : ∀ i s a, blocked i s = true →
      blocked i (T a s) = false → a ∈ cut i)
    (budget : ∀ a, (∑ i : I, if a ∈ cut i then w i else 0) ≤ price a)
    (s : State) (a : Act) :
    cutPotential blocked w s ≤ price a + cutPotential blocked w (T a s) := by
  classical
  have each : ∀ i : I,
      (if blocked i s then w i else 0) ≤
      (if blocked i (T a s) then w i else 0) +
      (if a ∈ cut i then w i else 0) :=
    fun i => cut_component_bound T blocked cut w switch i s a
  have summed := Finset.sum_le_sum
    (s := (Finset.univ : Finset I))
    (fun i (_ : i ∈ (Finset.univ : Finset I)) => each i)
  rw [Finset.sum_add_distrib] at summed
  change cutPotential blocked w s ≤
    cutPotential blocked w (T a s) +
      (∑ i : I, if a ∈ cut i then w i else 0) at summed
  have priceBound := budget a
  omega

end Cuts
section NegativeCertificates
variable {F : Type*}

/-- Exact refutation rather than an exhausted search budget. An invariant
closed under the admitted rules and containing the seeds cannot omit a
reachable target. -/
theorem closed_obstruction
    (rules : Set (ResearchCalculus.Rule F)) (seeds Z : Set F) (g : F)
    (hSeeds : seeds ⊆ Z) (hClosed : ResearchCalculus.Closed rules Z)
    (hNo : g ∉ Z) : ¬ ResearchCalculus.Derives rules seeds g := by
  intro derivation
  have value : g ∈ Z :=
    ResearchCalculus.semantic_soundness hClosed
      (fun _ hp => hSeeds hp) derivation
  exact hNo value

/-- Complete positive/negative duality for the declared Horn grammar.
A failed capped search is not a refutation; a closed invariant is. -/
theorem not_derivable_iff_closed_obstruction
    (rules : Set (ResearchCalculus.Rule F)) (seeds : Set F) (g : F) :
    (¬ ResearchCalculus.Derives rules seeds g) ↔
      ∃ Z : Set F, seeds ⊆ Z ∧
        ResearchCalculus.Closed rules Z ∧ g ∉ Z := by
  constructor
  · intro h
    refine ⟨ResearchCalculus.closure rules seeds, ?_, ?_, ?_⟩
    · exact ResearchCalculus.subset_closure rules seeds
    · exact ResearchCalculus.closure_closed rules seeds
    · exact h
  · rintro ⟨Z, hs, hc, hn⟩
    exact closed_obstruction rules seeds Z g hs hc hn

end NegativeCertificates

end SpectralCertificates.GoalConsequence
