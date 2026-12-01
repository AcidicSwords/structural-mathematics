import SpectralCertificates.CompilerCodes
import Lean

/-! The elaborator opens both external files and quotes their decoded data.
The kernel subsequently checks their arithmetic and proves the applied result. -/

namespace SpectralCertificates.CompilerFrontend

open Lean
open CompilerCertificate
open scoped Matrix
open Std.Internal.Parsec Std.Internal.Parsec.String

/- The format uses JSON objects, arrays, strings, null and integer tokens.
Accept standard JSON string escapes and whitespace, and reject duplicate keys. -/
mutual
  private partial def value : Parser Json := do
    ws
    let c ← peek!
    let result ← match c with
      | '{' => do
        skip; ws
        if (← peek!) == '}' then skip; pure (Json.mkObj []) else object []
      | '[' => do
        skip; ws
        if (← peek!) == ']' then skip; pure (.arr #[]) else array #[]
      | '"' => do skip; pure (.str (← Json.Parser.str))
      | 'n' => do skipString "null"; pure .null
      | _ => do
        let sign ← Json.Parser.numSign
        let n ← Json.Parser.nat
        pure (.num (.fromInt (sign * n)))
    ws
    return result
  private partial def object (pairs : List (String × Json)) : Parser Json := do
    skipString "\""
    let key ← Json.Parser.str
    if pairs.any (fun p => p.1 == key) then fail s!"duplicate field '{key}'"
    ws; skipString ":"
    let entry ← value
    let next := (key, entry) :: pairs
    match ← any with
    | '}' => return Json.mkObj next
    | ',' => do ws; object next
    | _ => fail "expected ',' or '}'"
  private partial def array (acc : Array Json) : Parser Json := do
    let next := acc.push (← value)
    match ← any with
    | ']' => return .arr next
    | ',' => array next
    | _ => fail "expected ',' or ']'"
end

private def document (s : String) : Except String Json := (value <* eof).run s

private def keys (j : Json) (names : List String) : Except String Unit := do
  let obj ← j.getObj?
  unless obj.fold (fun n _ _ => n + 1) 0 == names.length do
    throw s!"expected exactly fields {names}"
  for name in names do
    discard <| j.getObjVal? name

private def eqText (j : Json) (field text : String) : Except String Unit := do
  unless (← (← j.getObjVal? field).getStr?) == text do throw s!"unsupported {field}"

private def readList (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

private def entry (j : Json) : Except String Entry := do
  match j with
  | .num n =>
    if n.exponent != 0 then throw "expected an integer"
    return ⟨n.mantissa, 1⟩
  | .str text =>
    let [num, den] := text.splitOn "/" | throw "expected a reduced rational"
    let some n := num.toInt? | throw "invalid rational numerator"
    let some d := den.toNat? | throw "invalid rational denominator"
    unless toString n == num && toString d == den && d > 1 && n.natAbs.Coprime d do
      throw "expected canonical reduced numerator/denominator"
    return ⟨n, d⟩
  | _ => throw "expected an integer or reduced rational"

private def rawMatrix := readList (readList entry)

private def uncertainty : Json → Except String (Option Uncertainty)
  | .null => pure none
  | j => do
    keys j ["rows","cols","probes","choice","nominal"]
    eqText j "choice" "independent"
    return some ⟨← (← j.getObjVal? "rows").getNat?, ← (← j.getObjVal? "cols").getNat?,
      ← (← j.getObjVal? "probes").getNat?, ← rawMatrix (← j.getObjVal? "nominal")⟩

private def source (j : Json) : Except String Source := do
  keys j ["version","prime","precision","dimension","outputs","actions","output","uncertainty"]
  eqText j "version" "operator-observation/1"
  return ⟨← (← j.getObjVal? "prime").getNat?, ← (← j.getObjVal? "precision").getNat?,
    ← (← j.getObjVal? "dimension").getNat?, ← (← j.getObjVal? "outputs").getNat?,
    ← readList rawMatrix (← j.getObjVal? "actions"), ← rawMatrix (← j.getObjVal? "output"),
    ← uncertainty (← j.getObjVal? "uncertainty")⟩

private def tag (j : Json) : Except String Tag := do
  keys j ["word","output"]
  return ⟨← readList Json.getNat? (← j.getObjVal? "word"), ← (← j.getObjVal? "output").getNat?⟩

private def smith (j : Json) : Except String Smith := do
  keys j ["left","left_inverse","right","right_inverse","exponents"]
  return ⟨← rawMatrix (← j.getObjVal? "left"), ← rawMatrix (← j.getObjVal? "left_inverse"),
    ← rawMatrix (← j.getObjVal? "right"), ← rawMatrix (← j.getObjVal? "right_inverse"),
    ← readList Json.getNat? (← j.getObjVal? "exponents")⟩

private def alphabet : Json → Except String (Option Alphabet)
  | .null => pure none
  | j => do
    keys j ["polynomial","generators"]
    return some ⟨← readList Json.getNat? (← j.getObjVal? "polynomial"),
      ← readList rawMatrix (← j.getObjVal? "generators")⟩

private def certificate (j : Json) : Except String Certificate := do
  keys j ["version","source","rank","tags","basis","reduced_actions","reduced_output","smith","alphabet"]
  eqText j "version" "operator-observation-certificate/1"
  return ⟨← source (← j.getObjVal? "source"), ← (← j.getObjVal? "rank").getNat?,
    ← readList tag (← j.getObjVal? "tags"), ← rawMatrix (← j.getObjVal? "basis"),
    ← readList rawMatrix (← j.getObjVal? "reduced_actions"), ← rawMatrix (← j.getObjVal? "reduced_output"),
    ← smith (← j.getObjVal? "smith"), ← alphabet (← j.getObjVal? "alphabet")⟩

structure Ground where
  query : Query
  codes : Option Codes
  deriving Lean.ToExpr

private def query (j : Json) : Except String Ground := do
  let codes ← match j.getObjVal? "initial_code", j.getObjVal? "final_code" with
    | .error _, .error _ => do keys j ["state","word","output"]; pure none
    | .ok initial, .ok final => do
      keys j ["state","word","output","initial_code","final_code"]
      pure (some ⟨← readList Json.getNat? initial, ← readList Json.getNat? final⟩)
    | _, _ => throw "initial_code and final_code must be supplied together"
  let q : Query := ⟨← readList entry (← j.getObjVal? "state"), ← readList Json.getNat? (← j.getObjVal? "word"),
    ← readList Json.getNat? (← j.getObjVal? "output")⟩
  return ⟨q, codes⟩

private def loadJob (s c : String) (q : Option String) : Except String (Source × Certificate × Option Ground) := do
  let ground ← q.mapM fun text => do query (← document text)
  return (← source (← document s), ← certificate (← document c), ground)

structure Case where
  input : Option (Source × Certificate × Option Ground)
  expect : Bool
  deriving Lean.ToExpr

private def readText (path : String) : IO (Except String String) := do
  let bytes ← IO.FS.readBinFile path
  return match String.fromUTF8? bytes with
    | some text => .ok text
    | none => .error "input is not UTF-8"

open Lean Elab Term in
elab "compilerFiles%" : term => do
  let some path ← IO.getEnv "STRUCTURAL_COMPILER_REPLAY_INPUTS" | throwError "missing replay manifest"
  let jobs ← Lean.ofExcept <| Json.parse (← IO.FS.readFile path)
  let mut rows : List Case := []
  for job in (← Lean.ofExcept jobs.getArr?) do
    let sp ← Lean.ofExcept <| job.getObjValAs? String "source"
    let cp ← Lean.ofExcept <| job.getObjValAs? String "certificate"
    let expected ← Lean.ofExcept <| job.getObjValAs? Bool "expected"
    let src ← readText sp
    let cert ← readText cp
    let queryText ← match job.getObjVal? "query" with
      | .ok field => do pure ((← readText (← Lean.ofExcept field.getStr?)).map some)
      | .error _ => pure (.ok none)
    let result := do loadJob (← src) (← cert) (← queryText)
    match result with
    | .ok pair => rows := ⟨some pair, expected⟩ :: rows
    | .error err =>
      if expected then throwError "invalid compiler input: {err}"
      rows := ⟨none, expected⟩ :: rows
  if rows.isEmpty then throwError "empty replay manifest"
  return toExpr rows.reverse

def ExtraOK (s : Source) (c : Certificate) : Option Ground → Prop
  | some ⟨q,some k⟩ => CodesOK s c q k
  | _ => True

instance (s c g) : Decidable (ExtraOK s c g) := by unfold ExtraOK; split <;> infer_instance

def ExtraClaim (s : Source) (c : Certificate) : Option Ground → Prop
  | some ⟨q,some k⟩ => CodesConclusion s c q k
  | _ => True

private theorem extra_sound (s : Source) (c : Certificate) (g : Option Ground)
    (hc : Accepted s c) (hq : QueryOK s c (g.map Ground.query))
    (hk : ExtraOK s c g) : ExtraClaim s c g := by
  cases g with
  | none => trivial
  | some pair =>
    obtain ⟨q, k⟩ := pair
    cases k with
    | none => trivial
    | some k => exact codes_sound s c q k hc hq hk

def Case.checked (c : Case) : Bool := match c.input with
  | none => !c.expect
  | some (s, b, g) => decide (Accepted s b ∧ QueryOK s b (g.map Ground.query) ∧ ExtraOK s b g) == c.expect

def Case.result (c : Case) : Prop := match c.input with
  | none => c.expect = false
  | some (s,b,g) => if c.expect then
      (Conclusion ℚ s b Entry.rational ∧ Conclusion (ZMod s.modulus) s b (Entry.residue s.modulus)) ∧
      Conclusion (ZMod s.modulus) s b (Entry.fraction s.modulus) ∧ OptionalConclusion s b ∧
      (Nat.card {z // ∃ x, x ᵥ* (interpret (Entry.residue s.modulus) s b).P = z} =
        s.prime ^ ∑ i, (s.precision - exponent b i)) ∧
      (Nat.card (Quotient (Setoid.ker (sourceObservations s))) = s.prime ^ ∑ i, (s.precision - exponent b i)) ∧
      QueryClaim s b (g.map Ground.query) ∧ ExtraClaim s b g
    else ¬ (Accepted s b ∧ QueryOK s b (g.map Ground.query) ∧ ExtraOK s b g)

theorem Case.sound (row : Case) (h : row.checked = true) : row.result := by
  obtain ⟨input, expected⟩ := row
  cases input with
  | none => cases expected <;> simp_all [checked, result]
  | some pair =>
    obtain ⟨s,b,g⟩ := pair
    cases expected with
    | false =>
      change (decide (Accepted s b ∧ QueryOK s b (g.map Ground.query) ∧ ExtraOK s b g) == false) = true at h
      exact of_decide_eq_false (eq_of_beq h)
    | true =>
      change (decide (Accepted s b ∧ QueryOK s b (g.map Ground.query) ∧ ExtraOK s b g) == true) = true at h
      obtain ⟨hc, hq, hk⟩ := of_decide_eq_true (eq_of_beq h)
      exact ⟨accepted_sound s b hc, accepted_canonical s b hc, accepted_uncertainty s b hc,
        accepted_count s b hc, accepted_observation_classes s b hc,
        optional_query_sound s b _ hc hq, extra_sound s b g hc hq hk⟩

def casesOnDisk : List Case := compilerFiles%

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem disk_checks : casesOnDisk.all Case.checked = true := by with_unfolding_all rfl

theorem replayed (row : Case) (h : row ∈ casesOnDisk) : row.result :=
  row.sound (List.all_eq_true.mp disk_checks _ h)

#print axioms replayed
end SpectralCertificates.CompilerFrontend
