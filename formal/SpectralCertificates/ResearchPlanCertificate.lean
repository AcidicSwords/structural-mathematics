import SpectralCertificates.CorpusReplay
import SpectralCertificates.Robust

/-! Finite monotone plans, with declared acquisition costs and kernel-checked
lower bounds. The executable palette specializes the shared-capability RC.04
example to the actual observation proof admitted by RC.05. -/

namespace SpectralCertificates.ResearchPlanCertificate

open ResearchCalculus

section Walks

variable {F : Type*} [DecidableEq F]

structure PaidRule (F : Type*) where
  rule : Rule F
  cost : Nat
  deriving DecidableEq

/-- An execution takes its entire enabled hyperedge, retains prior facts, and pays its declared cost. -/
inductive Walk (palette : List (PaidRule F)) :
    Finset F → List (PaidRule F) → Finset F → Nat → Prop where
  | nil (s : Finset F) : Walk palette s [] s 0
  | cons {s t : Finset F} {a : PaidRule F} {rest : List (PaidRule F)} {c : Nat}
      (listed : a ∈ palette) (enabled : a.rule.premises ⊆ s)
      (tail : Walk palette (insert a.rule.conclusion s) rest t c) :
      Walk palette s (a :: rest) t (a.cost + c)

/-- Partial replay rejects an altered price or a rule lacking any required premise. -/
def replay (palette : List (PaidRule F)) (s : Finset F) :
    List (PaidRule F) → Option (Finset F × Nat)
  | [] => some (s, 0)
  | a :: rest =>
    if a ∈ palette ∧ a.rule.premises ⊆ s then
      (replay palette (insert a.rule.conclusion s) rest).map fun p => (p.1, a.cost + p.2)
    else none

theorem replay_walk {palette : List (PaidRule F)} {s t : Finset F} {path : List (PaidRule F)}
    {c : Nat} (h : replay palette s path = some (t, c)) : Walk palette s path t c := by
  induction path generalizing s t c with
  | nil =>
    simp only [replay, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil _
  | cons a rest ih =>
    by_cases enabled : a ∈ palette ∧ a.rule.premises ⊆ s
    · cases ht : replay palette (insert a.rule.conclusion s) rest with
      | none => simp [replay, enabled, ht] at h
      | some pair =>
        rcases pair with ⟨last, n⟩
        simp only [replay, if_pos enabled, ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .cons enabled.1 enabled.2 (ih ht)
    · simp [replay, enabled] at h

/-- Conversely every legal priced walk is reproduced by the executable state transition. -/
theorem walk_replay {palette : List (PaidRule F)} {s t : Finset F} {path : List (PaidRule F)}
    {c : Nat} (w : Walk palette s path t c) : replay palette s path = some (t, c) := by
  induction w with
  | nil => rfl
  | cons listed enabled _ ih => simp [replay, listed, enabled, ih]

/-- Every reached fact has its stated meaning if the actual initial facts and actions do. -/
theorem walk_preserves {palette : List (PaidRule F)} {s t : Finset F} {path : List (PaidRule F)}
    {c : Nat} (w : Walk palette s path t c) (meaning : F → Prop)
    (actions : ∀ a ∈ palette, (∀ f ∈ a.rule.premises, meaning f) → meaning a.rule.conclusion)
    (initial : ∀ f ∈ s, meaning f) : ∀ f ∈ t, meaning f := by
  induction w with
  | nil => exact initial
  | cons listed enabled _ ih =>
    apply ih
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | already
    · exact actions _ listed (fun p hp => initial p (enabled hp))
    · exact initial f already

/-- A closed superset of the actual initial state witnesses palette-relative unreachability. -/
theorem unreachable_of_closed {palette : List (PaidRule F)} {s closed : Finset F} {goal : F}
    (initial : s ⊆ closed) (absent : goal ∉ closed)
    (actions : ∀ a ∈ palette, a.rule.premises ⊆ closed → a.rule.conclusion ∈ closed) :
    ∀ {path t c}, Walk palette s path t c → goal ∉ t := by
  intro path t c w present
  exact absent (walk_preserves w (· ∈ closed) (fun a ha hp => actions a ha (fun {_} => hp _))
    (fun f hf => initial hf) goal present)

private def visits (s : Finset F) : List (PaidRule F) → List (Finset F)
  | [] => []
  | a :: rest => let t := insert a.rule.conclusion s; t :: visits t rest

private def dropWeight (label : Finset F → Nat) (s t : Finset F) : ℚ :=
  max 0 ((label s : ℚ) - label t)

/-- The total graph weight charges the nonnegative drop of a proposed potential.
On each real enabled rule this weight is bounded by that very rule's declared cost. -/
private theorem walk_drop {palette : List (PaidRule F)} {s t : Finset F} {path : List (PaidRule F)}
    {c : Nat} (w : Walk palette s path t c) (label : Finset F → Nat)
    (localBound : ∀ s a, a ∈ palette → a.rule.premises ⊆ s →
      label s ≤ a.cost + label (insert a.rule.conclusion s)) :
    pathEnd s (visits s path) = t ∧ pathWeight (dropWeight label) s (visits s path) ≤ (c : ℚ) := by
  induction w with
  | nil => simp [visits, pathEnd, pathWeight]
  | @cons s t a rest cost listed enabled tail ih =>
    obtain ⟨finish, budget⟩ := ih
    refine ⟨finish, ?_⟩
    have paid : (label s : ℚ) ≤ (a.cost : ℚ) + label (insert a.rule.conclusion s) := by
      exact_mod_cast localBound s a listed enabled
    have drop : dropWeight label s (insert a.rule.conclusion s) ≤ (a.cost : ℚ) :=
      max_le (Nat.cast_nonneg _) (by linarith)
    simpa [visits, pathWeight] using add_le_add drop budget

/-- The project's rational potential-path inequality proves a lower bound for every
actual trace, including loops, parallel rules and zero costs. -/
theorem walk_lower_bound {palette : List (PaidRule F)} {s t : Finset F} {path : List (PaidRule F)}
    {c : Nat} (w : Walk palette s path t c) (label : Finset F → Nat)
    (localBound : ∀ s a, a ∈ palette → a.rule.premises ⊆ s →
      label s ≤ a.cost + label (insert a.rule.conclusion s)) (terminal : label t = 0) :
    label s ≤ c := by
  have bounds := walk_drop w label localBound
  have hp := potential_path (dropWeight label) (fun v => -(label v : ℚ))
    (fun u v => by dsimp [dropWeight]; rw [neg_sub_neg]; exact le_max_right _ _) s (visits s path)
  rw [bounds.1, terminal] at hp
  have result : (label s : ℚ) ≤ (c : ℚ) := by
    have total := hp.trans bounds.2
    simpa using total
  exact_mod_cast result

end Walks

open CorpusAdmission CorpusReplay

/-- The retained RC.04 shared-work graph, interpreted by actual observation obligations. -/
inductive Capability where
  | seed | a | b | h | target
  deriving DecidableEq, Fintype

inductive Action where
  | directA | directB | shared | reuseA | reuseB | finish
  deriving DecidableEq

def Action.obligation : Action → Rule Capability
  | .directA => ⟨{.seed}, .a⟩
  | .directB => ⟨{.seed}, .b⟩
  | .shared => ⟨{.seed}, .h⟩
  | .reuseA => ⟨{.h}, .a⟩
  | .reuseB => ⟨{.h}, .b⟩
  | .finish => ⟨{.a, .b}, .target⟩

private def StartMeaning (q : Request) (w : Witness) :=
  w.interpret.mulVec q.left = w.interpret.mulVec q.right ∧ ProtectedEquation q.source w

/-- The priced capabilities distinguish the two checked obligations and their joint result. -/
def capabilityMeaning (q : Request) (w : Witness) : Capability → Prop
  | .seed => StartMeaning q w
  | .a => StartMeaning q w ∧ PullbackEquations q.source w
  | .b => GenerationEquations w
  | .h => (StartMeaning q w ∧ PullbackEquations q.source w) ∧ GenerationEquations w
  | .target => AllWords q.source q.left q.right

private theorem action_sound (q : Request) (w : Witness)
    (pull : PullbackEquations q.source w) (gen : GenerationEquations w) (a : Action)
    (pre : ∀ f ∈ a.obligation.premises, capabilityMeaning q w f) :
    capabilityMeaning q w a.obligation.conclusion := by
  cases a with
  | directA => exact ⟨pre .seed (by decide), pull⟩
  | directB => exact gen
  | shared => exact ⟨⟨pre .seed (by decide), pull⟩, gen⟩
  | reuseA => exact (pre .h (by decide)).1
  | reuseB => exact (pre .h (by decide)).2
  | finish =>
    have a := pre .a (by decide)
    exact checked_replay _ _ _ _ a.1.2 a.2 (pre .b (by decide)) a.1.1


structure Offer where
  action : Action
  cost : Nat
  deriving DecidableEq

def Offer.paid (a : Offer) : PaidRule Capability := ⟨a.action.obligation, a.cost⟩

structure Model where
  goal : Capability
  offers : List Offer

def Model.palette (m : Model) := m.offers.map Offer.paid

def initial : Finset Capability := {.seed}

private def Capability.bit : Capability → Nat
  | .seed => 0 | .a => 1 | .b => 2 | .h => 3 | .target => 4

/-- Least significant bit first: seed, a, b, h, target. -/
def mask (s : Finset Capability) : Fin 32 :=
  ⟨(if .seed ∈ s then 1 else 0) + (if .a ∈ s then 2 else 0) +
    (if .b ∈ s then 4 else 0) + (if .h ∈ s then 8 else 0) + (if .target ∈ s then 16 else 0), by
    split <;> split <;> split <;> split <;> split <;> decide⟩

def stateOfMask (n : Nat) : Finset Capability := Finset.univ.filter fun p => n.testBit p.bit

inductive Claim where
  | feasible (steps : List Offer) (cost : Nat)
  | minimum (steps : List Offer) (cost : Nat) (labels : Fin 32 → Nat)
  | unreachable (closed : Finset Capability)

structure Proposal where
  requestBytes : String
  capabilityBytes : String
  modelBytes : String
  claim : Claim

private def parseCap : String → Option Capability
  | "seed" => some .seed | "a" => some .a | "b" => some .b | "h" => some .h
  | "target" => some .target | _ => none

private def parseAction : String → Option Action
  | "direct_a" => some .directA | "direct_b" => some .directB | "shared" => some .shared
  | "reuse_a" => some .reuseA | "reuse_b" => some .reuseB | "finish" => some .finish
  | _ => none

private def parseNat (s : String) : Option Nat := do
  match s.toList with
  | [] | '0' :: _ :: _ => none
  | chars =>
    let digits ← chars.mapM fun c =>
      if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none
    return digits.foldl (fun n d => 10 * n + d) 0

private def parseOffers (s : String) : Option (List Offer) :=
  if s = "-" then some [] else (fields ',' s).mapM fun cell => do
    let [name, price] := fields ':' cell | none
    return ⟨← parseAction name, ← parseNat price⟩

def parseModel (wire : String) : Option Model := do
  let ["RC.04/1", goal, actions] := fields '|' wire | none
  let offers ← parseOffers actions
  guard ((offers.map Offer.action).Nodup)
  return ⟨← parseCap goal, offers⟩

private def parseClaim : List String → Option Claim
  | ["feasible", steps, cost, "-"] => do return .feasible (← parseOffers steps) (← parseNat cost)
  | ["minimum", steps, cost, table] => do
    let labels ← (fields ',' table).mapM parseNat
    if h : labels.length = 32 then
      return .minimum (← parseOffers steps) (← parseNat cost) (fun i => labels.get (i.cast h.symm))
    else none
  | ["unreachable", "-", "-", closed] => do
    let n ← parseNat closed
    guard (n < 32)
    return .unreachable (stateOfMask n)
  | _ => none

def parseProposal (wire : String) : Option Proposal := do
  let "PLAN/1" :: request :: capability :: model :: claim := fields '^' wire | none
  return ⟨request, capability, model, ← parseClaim claim⟩

private def Successful (m : Model) (offers : List Offer) (c : Nat) : Prop :=
  match replay m.palette initial (offers.map Offer.paid) with
  | some (last, actual) => m.goal ∈ last ∧ actual = c
  | none => False

private instance (m : Model) (offers : List Offer) (c : Nat) : Decidable (Successful m offers c) := by
  unfold Successful
  split <;> infer_instance

private def labelOf (table : Fin 32 → Nat) (s : Finset Capability) : Nat := table (mask s)

private def Lower (m : Model) (c : Nat) (table : Fin 32 → Nat) : Prop :=
  labelOf table initial = c ∧
  (∀ s : Finset Capability, m.goal ∈ s → labelOf table s = 0) ∧
  (∀ s : Finset Capability, ∀ a ∈ m.palette, a.rule.premises ⊆ s →
    labelOf table s ≤ a.cost + labelOf table (insert a.rule.conclusion s))

private instance (m : Model) (c : Nat) (table : Fin 32 → Nat) : Decidable (Lower m c table) := by
  unfold Lower
  infer_instance

private def Closed (m : Model) (closed : Finset Capability) : Prop :=
  initial ⊆ closed ∧ m.goal ∉ closed ∧
    ∀ a ∈ m.palette, a.rule.premises ⊆ closed → a.rule.conclusion ∈ closed

private instance (m : Model) (closed : Finset Capability) : Decidable (Closed m closed) := by
  unfold Closed
  infer_instance

private def Checks (m : Model) : Claim → Prop
  | .feasible steps c => Successful m steps c
  | .minimum steps c table => Successful m steps c ∧ Lower m c table
  | .unreachable closed => Closed m closed

private instance (m : Model) (claim : Claim) : Decidable (Checks m claim) := by
  cases claim <;> unfold Checks <;> infer_instance

/-- The independently supplied source, reviewed capability, target and palette must match the
exact claims paid for by this trace. -/
def PlanAccepted (request capability model proposal : String) : Prop :=
  Accepted request capability ∧
  match parseModel model, parseProposal proposal with
  | some m, some p =>
      p.requestBytes = request ∧ p.capabilityBytes = capability ∧ p.modelBytes = model ∧ Checks m p.claim
  | _, _ => False

instance (request capability model proposal : String) :
    Decidable (PlanAccepted request capability model proposal) := by
  unfold PlanAccepted
  split <;> infer_instance

/-- The named trace pays precisely c and actually reaches the requested target. -/
def Executed (m : Model) (steps : List (PaidRule Capability)) (c : Nat) : Prop :=
  ∃ last, Walk m.palette initial steps last c ∧ m.goal ∈ last

/-- Every lower bound quantifies over all traces in the actual palette. -/
def Attains (m : Model) (c : Nat) : Prop := ∃ steps, Executed m steps c

def Verdict (q : Request) (w : Witness) (m : Model) : Claim → Prop
  | .feasible steps c => Executed m (steps.map Offer.paid) c ∧ capabilityMeaning q w m.goal
  | .minimum steps c _ => (Executed m (steps.map Offer.paid) c ∧ capabilityMeaning q w m.goal) ∧
      ∀ k, Attains m k → c ≤ k
  | .unreachable _ => ∀ k, ¬ Attains m k

private theorem successful_sound (q : Request) (w : Witness) (m : Model) (steps : List Offer) (c : Nat)
    (seeds : ∀ p ∈ premiseSeeds, Meaning q.source w q.left q.right p)
    (hs : Successful m steps c) : Executed m (steps.map Offer.paid) c ∧ capabilityMeaning q w m.goal := by
  cases result : replay m.palette initial (steps.map Offer.paid) with
  | none => simp [Successful, result] at hs
  | some p =>
    rcases p with ⟨last, actual⟩
    have hit : m.goal ∈ last ∧ actual = c := by simpa only [Successful, result] using hs
    obtain ⟨goal, rfl⟩ := hit
    have walk := replay_walk result
    refine ⟨⟨last, walk, goal⟩, walk_preserves walk (capabilityMeaning q w) ?_ ?_ _ goal⟩
    · intro a ha
      obtain ⟨offer, _, rfl⟩ := List.mem_map.mp ha
      exact action_sound q w (seeds .pullback (by decide)) (seeds .generated (by decide)) offer.action
    · intro f hf
      have key : f = .seed := by simpa [initial] using hf
      subst f
      exact ⟨seeds .coordinates (by decide), seeds .protected (by decide)⟩

private theorem checks_verdict (q : Request) (w : Witness) (m : Model) (claim : Claim)
    (seeds : ∀ p ∈ premiseSeeds, Meaning q.source w q.left q.right p)
    (h : Checks m claim) : Verdict q w m claim := by
  cases claim with
  | feasible steps cost => exact successful_sound q w m steps cost seeds h
  | minimum steps cost table =>
    obtain ⟨replayed, atStart, atTarget, edges⟩ := h
    refine ⟨successful_sound q w m steps cost seeds replayed, ?_⟩
    rintro k ⟨path, last, walked, goal⟩
    rw [← atStart]
    exact walk_lower_bound walked (labelOf table) edges (atTarget last goal)
  | unreachable closed =>
    obtain ⟨start, absent, closedUnder⟩ := h
    rintro k ⟨path, last, walked, goal⟩
    exact unreachable_of_closed start absent closedUnder walked goal

/-- The parsed claim carries the exact paid trace and its mathematical consequence,
its matching universal lower bound, or the verified obstruction within the palette. -/
def ParsedVerdict (request capability model proposal : String) : Prop :=
  match parseRequest request, parseBundle capability, parseModel model, parseProposal proposal with
  | some q, some b, some m, some p => Verdict q b.witness m p.claim
  | _, _, _, _ => False

theorem plan_sound (request capability model proposal : String)
    (h : PlanAccepted request capability model proposal) : ParsedVerdict request capability model proposal := by
  obtain ⟨admission, binding⟩ := h
  obtain ⟨q, b, hq, hb, _, _, seeds⟩ := accepted_data request capability admission
  cases hm : parseModel model <;> cases hp : parseProposal proposal <;>
    simp only [ParsedVerdict, hq, hb, hm, hp] at binding ⊢
  exact checks_verdict _ _ _ _ seeds binding.2.2.2

end SpectralCertificates.ResearchPlanCertificate
