import SpectralCertificates.ResearchBoundary
import SpectralCertificates.CorpusReplay

/-! Replay of finite, source-bound lists of old rule indices. Each accepted step
adds a fresh conclusion justified by facts already in the candidate's own trace. -/

namespace SpectralCertificates.ResearchMacroReplay

open ResearchCalculus
variable {F : Type} [DecidableEq F]

/-- A failed premise, repeated conclusion, or out-of-range reference invalidates
the trace. All indices refer to the original palette. -/
def replay (old : List (Rule F)) (known : Finset F) : List Nat → Option (Finset F)
  | [] => some known
  | i :: tail => do
    let r ← old[i]?
    if r.premises ⊆ known ∧ r.conclusion ∉ known then
      replay old (insert r.conclusion known) tail
    else none

theorem replay_derives (old : List (Rule F)) (seeds : Set F)
    (known final : Finset F) (trace : List Nat)
    (hKnown : ∀ p ∈ known, Derives {r | r ∈ old} seeds p)
    (hReplay : replay old known trace = some final) :
    ∀ p ∈ final, Derives {r | r ∈ old} seeds p := by
  induction trace generalizing known with
  | nil =>
    have e : known = final := Option.some.inj hReplay
    exact e ▸ hKnown
  | cons i tail ih =>
    cases hr : old[i]? with
    | none => simp [replay, hr] at hReplay
    | some r =>
      by_cases hp : r.premises ⊆ known ∧ r.conclusion ∉ known
      · apply ih (insert r.conclusion known)
        · intro p h
          rcases Finset.mem_insert.mp h with rfl | h
          · exact Derives.rule (List.mem_of_getElem? hr) (fun q hq => hKnown q (hp.1 hq))
          · exact hKnown p h
        · simpa [replay, hr, hp] using hReplay
      · simp [replay, hr, hp] at hReplay

private def number (text : String) : Option Nat :=
  match text.toList with
  | [] => none
  | '0' :: _ :: _ => none
  | digits => digits.foldlM (fun n c =>
      if '0' ≤ c ∧ c ≤ '9' then some (n * 10 + (c.toNat - '0'.toNat)) else none) 0

private def numbers (text : String) : Option (List Nat) :=
  if text = "" then some [] else (CorpusReplay.fields ',' text).mapM number

/-- Each macro stores the source and corpus capability text verbatim. The
reserved delimiter cannot occur inside either field of a valid certificate. -/
def delimiter : Char := '~'

def decode (facts : List F) (source capability text : String) :
    Option (Rule F × List Nat) := do
  let [version, s, c, inputs, output, trace] := CorpusReplay.fields delimiter text | none
  if version ≠ "macro-v1" ∨ s ≠ source ∨ c ≠ capability then none else do
    let ids : List Nat ← numbers inputs
    let ps : List F ← ids.mapM (fun i => facts[i]?)
    if ¬ps.Nodup then none else do
      let out ← number output
      let goal ← facts[out]?
      let path ← numbers trace
      return (⟨ps.toFinset, goal⟩, path)

/-- Both the source and the desired rule are supplied by the consumer. -/
def check (old : List (Rule F)) (facts : List F) (source capability text : String)
    (requested : Rule F) : Bool :=
  match decode facts source capability text with
  | none => false
  | some (candidate, trace) =>
    candidate == requested &&
      match replay old candidate.premises trace with
      | none => false
      | some reached => decide (candidate.conclusion ∈ reached)

/-- The source-bound serialized rule is derivable in the old palette from its
own declared hypotheses, for every vocabulary and every old rule list. -/
theorem checked_derivation (old : List (Rule F)) (facts : List F)
    (source capability text : String) (requested : Rule F)
    (h : check old facts source capability text requested = true) :
    Derives {r | r ∈ old} (↑requested.premises : Set F) requested.conclusion := by
  cases hd : decode facts source capability text with
  | none => simp [check, hd] at h
  | some p =>
    obtain ⟨candidate, trace⟩ := p
    cases ht : replay old candidate.premises trace with
    | none => simp [check, hd, ht] at h
    | some reached =>
      simp [check, hd, ht] at h
      rcases h with ⟨rfl, hGoal⟩
      exact replay_derives old _ _ _ trace (fun _ hp => Derives.seed hp) ht _ hGoal

/-- The reusable macro preserves every derivable goal for arbitrary new seeds. -/
theorem checked_conservative (old : List (Rule F)) (facts : List F)
    (source capability text : String) (requested : Rule F)
    (h : check old facts source capability text requested = true) (seeds : Set F) (q : F) :
    Derives ({r | r ∈ old} ∪ {requested}) seeds q ↔ Derives {r | r ∈ old} seeds q := by
  apply derived_extension_conservative
  intro r hr
  rw [show r = requested from hr]
  exact checked_derivation old facts source capability text requested h

/-- Reuse followed by discharge of K gives precisely the same conditional
answers as a fresh query in the old palette from K and the remaining inputs. -/
theorem checked_residual (old : List (Rule F)) (facts : List F)
    (source capability text : String) (requested : Rule F)
    (h : check old facts source capability text requested = true) (corpus : Set F)
    (q : F) (P K B : Finset F) (hk : K ⊆ P) (hb : B ⊆ P) :
    ResearchBoundary.accepts
      (ResearchBoundary.residual (ResearchBoundary.supports P
        (ResearchBoundary.consequence ({r | r ∈ old} ∪ {requested}) corpus q)) K) B ↔
        Derives {r | r ∈ old} (corpus ∪ ↑(K ∪ B)) q := by
  rw [ResearchBoundary.residual_supports_correct P _
    (ResearchBoundary.consequence_monotone _ _ _) hk hb]
  exact checked_conservative old facts source capability text requested h _ _

open CorpusAdmission

/-- These positions name the facts and the two previously checked CO.03 rules. -/
def observationFacts : List Fact := [.coordinates, .protected, .pullback, .generated, .short, .future]
def observationRules : List (Rule Fact) := [prefixRule, horizonRule]
def observationMacro : Rule Fact := ⟨premiseSeeds, .future⟩

/-- Apply the decoded macro itself to the checked facts for the actual parsed
source, state pair and common witness. -/
theorem observation_application (source capability text : String)
    (hCorpus : CorpusReplay.Accepted source capability)
    (hMacro : check observationRules observationFacts source capability text observationMacro = true) :
    CorpusReplay.Conclusion source := by
  have hd := checked_derivation _ _ _ _ _ _ hMacro
  have hr : {r | r ∈ observationRules} = (↑primitiveRules : Set (Rule Fact)) := by
    ext r
    simp [observationRules, primitiveRules]
  rw [hr] at hd
  obtain ⟨q, b, hq, _, _, _, hSeeds⟩ := CorpusReplay.accepted_data _ _ hCorpus
  rw [CorpusReplay.Conclusion, hq]
  exact semantic_soundness (meaning := Meaning q.source b.witness q.left q.right)
    (primitive_sound _ _ _ _) hSeeds hd

def retainedBytes : String := include_str "../../evidence/research_macro.co03"

set_option maxRecDepth 8192 in
theorem retained_checked : check observationRules observationFacts
    CorpusReplay.retainedRequestBytes CorpusReplay.retainedBundleBytes retainedBytes
    observationMacro = true := by decide

theorem retained_observation : CorpusReplay.Conclusion CorpusReplay.retainedRequestBytes :=
  observation_application _ _ _ CorpusReplay.retained_accepted retained_checked

end SpectralCertificates.ResearchMacroReplay
