import Mathlib.Data.Fintype.Prod
import Lean

/-! Finite portion of OC.04–05 for record 8 (zero-based). The elaborator quotes
only the input numbers. Each mathematical conclusion below requires a kernel proof.
The file is run directly so that it reads the current fixture on each replay. -/

namespace SpectralCertificates.Fixture

abbrev Row := Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "retainedRows% " field:str : term => do
  let path ← IO.FS.realPath (← getFileName)
  let some parent := path.parent | throwError "missing formal directory"
  let data ← IO.FS.readFile (parent / ".." / "evidence" / "compression_certificates.json")
  let json ← Lean.ofExcept (Json.parse data)
  let record ← Lean.ofExcept (json.getArrVal? 8)
  unless (← Lean.ofExcept (record.getObjValAs? String "kind")) == "anisotropic" do
    throwError "expected an anisotropic certificate"
  for (key, expected) in [("p", 2), ("a", 2), ("b", 2), ("k", 1), ("e", 1)] do
    unless (← Lean.ofExcept (record.getObjValAs? Nat key)) == expected do
      throwError "unexpected {key} in certificate 8"
  let rows ← Lean.ofExcept (record.getObjValAs? (List (List Nat)) field.getString)
  let vectors : List Row ← rows.mapM fun row => do
    let [a, b, c, d] := row | throwError "expected four row-major entries"
    return (a, b, c, d)
  return toExpr vectors

def source : List Row := retainedRows% "source"
def directions : List Row := retainedRows% "directions"
def inside : List Row := retainedRows% "inside"
def hull : List Row := retainedRows% "hull"
def globalRows : List Row := retainedRows% "global"

private def zeroRow : Row := (0, 0, 0, 0)

private def dot (u v : Row) : Nat :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

/-- The integer outer product lifts a factorizable residue test modulo four. -/
def test (x y : Fin 4 × Fin 4) : Row :=
  (x.1.val * y.1.val, x.1.val * y.2.val, x.2.val * y.1.val, x.2.val * y.2.val)

def primitive (z : Row) : Bool :=
  [z.1, z.2.1, z.2.2.1, z.2.2.2].any fun t => t % 2 == 1

/-- Normalize the pairings with the actual source basis. Its sandwich bounds
the common 2-adic order for a primitive test by one. -/
def direction (z : Row) : Row :=
  let pairings := source.map (dot z)
  let divisor := if pairings.any (fun t => t % 2 == 1) then 1 else 2
  let bit := fun i => pairings[i]?.getD 0 / divisor % 2
  (bit 0, bit 1, bit 2, bit 3)

/-- Both reported bases are diag(1,2,2,2) in row-major coordinates.
In particular they contain twice each coordinate vector. -/
theorem fixture_bases :
    source = [(1,0,0,0), (0,2,0,0), (0,0,2,0), (0,0,0,2)] ∧ hull = source := by decide

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Every primitive factor test has a listed nonzero direction and every listed
direction has a pair of actual factors. Over F₂ no projective rescaling is needed. -/
theorem fixture_directions :
    (∀ x y : Fin 4 × Fin 4, primitive (test x y) = true →
      direction (test x y) ≠ zeroRow ∧ direction (test x y) ∈ directions) ∧
    (∀ i : Fin directions.length, ∃ x y : Fin 4 × Fin 4,
      primitive (test x y) = true ∧ direction (test x y) = directions[i]) := by
  constructor
  · have cover : ∀ x y : Fin 4 × Fin 4,
        (if primitive (test x y) then
          decide (direction (test x y) ≠ zeroRow ∧ direction (test x y) ∈ directions)
        else true) = true := by decide
    intro x y hp
    simpa [hp] using cover x y
  · decide

abbrev Bits := Fin 2 × Fin 2 × Fin 2 × Fin 2

def representative (t : Bits) : Row := (t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.val)

def hitsEveryDirection (rows : List Row) : Bool :=
  directions.all fun d => rows.any fun w => dot w d % 2 == 1

/-- Both reported candidates attain two; the empty family and every possible
one-row coefficient family over F₂ miss a direction. -/
theorem fixture_minimum :
    inside.length = 2 ∧ hitsEveryDirection inside = true ∧ globalRows = inside ∧
    hitsEveryDirection [] = false ∧
    ∀ t : Bits, hitsEveryDirection [representative t] = false := by decide

private def addBits (x y : Row) : Row :=
  ((x.1+y.1)%2, (x.2.1+y.2.1)%2, (x.2.2.1+y.2.2.1)%2, (x.2.2.2+y.2.2.2)%2)

/-- All binary linear combinations, by excluding or including each row. -/
def residueSpan : List Row → List Row
  | [] => [zeroRow]
  | r :: rest =>
    let rows := residueSpan rest
    rows ++ rows.map (addBits r)

def probe (x : Fin 2 × Fin 2) (A : Row) : Nat × Nat :=
  ((x.1.val*A.1 + x.2.val*A.2.2.1)%2, (x.1.val*A.2.1 + x.2.val*A.2.2.2)%2)

/-- For each of the 16 matrix residues, hull membership equals inclusion in the
actual source image at every shared binary row probe. -/
theorem fixture_hull :
    ∀ t : Bits, representative t ∈ residueSpan hull ↔
      ∀ x : Fin 2 × Fin 2, probe x (representative t) ∈ (residueSpan source).map (probe x) := by
  decide

#print source
#print directions
#print inside
#print hull
#print globalRows
#check fixture_bases
#print axioms fixture_bases
#check fixture_directions
#print axioms fixture_directions
#check fixture_minimum
#print axioms fixture_minimum
#check fixture_hull
#print axioms fixture_hull

open Lean in
run_cmd
  let env ← getEnv
  for name in [``fixture_bases, ``fixture_directions, ``fixture_minimum, ``fixture_hull] do
    let some info := env.find? name | throwError "missing fixture proof {name}"
    let deps := info.getUsedConstantsAsSet.toList.filter
      (fun n => (`SpectralCertificates.Fixture).isPrefixOf n)
    logInfo m!"project-deps {name} {deps.mergeSort Name.lt}"

end SpectralCertificates.Fixture
