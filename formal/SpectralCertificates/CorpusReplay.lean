import SpectralCertificates.CorpusAdmission

/-! Replay the serialized `CO.03` request and its two-step `RC.05` derivation.
Both inputs use a closed ASCII grammar. Matrix entries are row-major canonical
digits of `ZMod 8`. The same parsed witness supplies all four obligations.
-/

namespace SpectralCertificates.CorpusReplay

open CorpusAdmission

/-- Single-character fields use structural list recursion so literal inputs reduce in the kernel. -/
def fields (separator : Char) (wire : String) : List String :=
  (wire.toList.splitOnP (· == separator)).map String.mk

private def digit (c : Char) : Option R :=
  if '0' ≤ c ∧ c ≤ '7' then some ((c.toNat - '0'.toNat : Nat) : R) else none

private def vector (size : Nat) (s : String) : Option (Fin size → R) := do
  let values ← s.toList.mapM digit
  if h : values.length = size then
    return fun i => values.get (i.cast h.symm)
  else none

private def matrix (rows cols : Nat) (s : String) : Option (Matrix (Fin rows) (Fin cols) R) := do
  let values ← vector (rows * cols) s
  return fun i j => values ⟨i.val * cols + j.val, by
    calc i.val * cols + j.val < i.val * cols + cols := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * cols := (Nat.succ_mul _ _).symm
      _ ≤ rows * cols := Nat.mul_le_mul_right _ i.isLt⟩

/-- The source and ground query supplied independently of the proposed proof. -/
structure Request where
  source : Source
  left : State
  right : State
  deriving DecidableEq

/-- Exactly four state coordinates, two actions, one protected observation and two queried states. -/
def parseRequest (wire : String) : Option Request := do
  let ["CO.03/Z8", a, b, o, x, y] := fields '|' wire | none
  let source := Source.mk (← matrix 4 4 a) (← matrix 4 4 b) (← vector 4 o)
  return ⟨source, ← vector 4 x, ← vector 4 y⟩

private def parseWitness (wire : String) : Option Witness := do
  let [a, b, j, f] := fields '|' wire | none
  return ⟨← matrix 2 2 a, ← matrix 2 2 b, ← matrix 2 4 j, ← vector 2 f⟩

/-- A decoded proposal retains the exact request it was issued against. -/
structure Bundle where
  requestBytes : String
  request : Request
  witness : Witness

/-- Decode precisely the indexed two-rule program and its protected conclusion. -/
def parseBundle (wire : String) : Option Bundle := do
  let ["RC.05/1", requestBytes, witnessBytes, "coordinates@w,protected@w,pullback@w,generated@w",
      "prefixRule,horizonRule", "future@w"] := fields ';' wire | none
  return ⟨requestBytes, ← parseRequest requestBytes, ← parseWitness witnessBytes⟩

private def Valid (wire : String) (q : Request) (b : Bundle) : Prop :=
  b.requestBytes = wire ∧ b.request = q ∧ ProtectedEquation q.source b.witness ∧
  PullbackEquations q.source b.witness ∧ GenerationEquations b.witness ∧
  b.witness.interpret.mulVec q.left = b.witness.interpret.mulVec q.right

private instance (wire : String) (q : Request) (b : Bundle) : Decidable (Valid wire q b) := by
  unfold Valid
  infer_instance

/-- Acceptance checks source identity, the exact grammar and all algebraic premises. -/
def Accepted (expected supplied : String) : Prop :=
  match parseRequest expected, parseBundle supplied with
  | some q, some b => Valid expected q b
  | _, _ => False

instance (expected supplied : String) : Decidable (Accepted expected supplied) := by
  unfold Accepted
  split <;> infer_instance

/-- Recover the actual parsed input and every proved ground premise for use by downstream rules. -/
theorem accepted_data (expected supplied : String) (h : Accepted expected supplied) :
    ∃ (q : Request) (b : Bundle), parseRequest expected = some q ∧ parseBundle supplied = some b ∧
      b.requestBytes = expected ∧ b.request = q ∧
      ∀ p ∈ premiseSeeds, Meaning q.source b.witness q.left q.right p := by
  cases hq : parseRequest expected with
  | none => simp [Accepted, hq] at h
  | some q =>
    cases hb : parseBundle supplied with
    | none => simp [Accepted, hq, hb] at h
    | some b =>
      have hv : Valid expected q b := by simpa only [Accepted, hq, hb] using h
      obtain ⟨bytes, source, protectedEq, pullback, generation, coordinates⟩ := hv
      refine ⟨q, b, rfl, rfl, bytes, source, ?_⟩
      intro p hp
      cases p <;> first | exact coordinates | exact protectedEq | exact pullback | exact generation |
        simp [premiseSeeds] at hp

/-- Protected all-word observation equality for the ground states in the independent request. -/
def Conclusion (expected : String) : Prop :=
  match parseRequest expected with
  | some q => AllWords q.source q.left q.right
  | none => False

/-- Exact observational equivalence for all states, using the actual supplied interpretation. -/
def Characterization (expected supplied : String) : Prop :=
  match parseRequest expected, parseBundle supplied with
  | some q, some b => ∀ x y : State, AllWords q.source x y ↔
      b.witness.interpret.mulVec x = b.witness.interpret.mulVec y
  | _, _ => False

/-- Closed grammar and equation checks yield the protected observation for the parsed ground pair. -/
theorem replay_sound (expected supplied : String) (h : Accepted expected supplied) :
    Conclusion expected := by
  cases hq : parseRequest expected <;> cases hb : parseBundle supplied <;>
    simp only [Accepted, Conclusion, hq, hb] at h ⊢
  obtain ⟨_, _, protectedEq, pullback, generation, coordinates⟩ := h
  exact checked_replay _ _ _ _ protectedEq pullback generation coordinates

/-- Every accepted proposal also characterizes all state pairs on its independently supplied source. -/
theorem replay_characterization (expected supplied : String) (h : Accepted expected supplied) :
    Characterization expected supplied := by
  cases hq : parseRequest expected <;> cases hb : parseBundle supplied <;>
    simp only [Accepted, Characterization, hq, hb] at h ⊢
  obtain ⟨_, _, protectedEq, pullback, generation, _⟩ := h
  exact checked_characterization _ _ protectedEq pullback generation

def retainedRequestBytes : String := include_str "../../evidence/corpus/mod8.request"
def retainedBundleBytes : String := include_str "../../evidence/corpus/mod8.rule"

/-- This proof evaluates the same parser and admission predicate used on new inputs. -/
theorem retained_accepted : Accepted retainedRequestBytes retainedBundleBytes := by decide

def retainedRequest : Request := (parseRequest retainedRequestBytes).get (by decide)
private def retainedBundle : Bundle := (parseBundle retainedBundleBytes).get (by decide)

private theorem retained_parseRequest : parseRequest retainedRequestBytes = some retainedRequest := rfl
private theorem retained_parseBundle : parseBundle retainedBundleBytes = some retainedBundle := rfl

/-- At modulus eight, equality of every future protected output is precisely equality of
the first coordinate and of four times the second, for arbitrary four-coordinate inputs. -/
theorem retained_coordinate_characterization (x y : State) :
    AllWords retainedRequest.source x y ↔ x 0 = y 0 ∧ 4 * x 1 = 4 * y 1 := by
  have h := replay_characterization retainedRequestBytes retainedBundleBytes retained_accepted
  rw [Characterization, retained_parseRequest, retained_parseBundle] at h
  exact (h x y).trans (coordinate_rows_iff retainedBundle.witness (by decide) x y)

/-- Two states can agree at the current observation and be separated by a future word. -/
theorem retained_current_output_insufficient :
    ∃ x y : State, x 0 = y 0 ∧ ¬ AllWords retainedRequest.source x y := by
  let x : State := ![0, 0, 0, 0]
  let y : State := ![0, 1, 0, 0]
  refine ⟨x, y, by decide, fun h => ?_⟩
  exact (by decide : 4 * x 1 ≠ 4 * y 1) ((retained_coordinate_characterization x y).mp h).2

/-- The ground request preserves every protected word while the second coordinate differs. -/
theorem retained_stronger_consumer_fails :
    AllWords retainedRequest.source retainedRequest.left retainedRequest.right ∧
      retainedRequest.left 1 ≠ retainedRequest.right 1 := by
  have h := replay_sound retainedRequestBytes retainedBundleBytes retained_accepted
  rw [Conclusion, retained_parseRequest] at h
  exact ⟨h, by decide⟩

end SpectralCertificates.CorpusReplay
