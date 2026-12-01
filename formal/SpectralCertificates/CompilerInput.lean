import Mathlib

/-! Shared parsed data and exact coefficient interpretations for compiler replay. -/

namespace SpectralCertificates.CompilerCertificate

structure Entry where
  num : Int
  den : Nat
  deriving DecidableEq, Lean.ToExpr, Inhabited

abbrev RawMatrix := List (List Entry)

structure Tag where
  word : List Nat
  output : Nat
  deriving DecidableEq, Lean.ToExpr, Inhabited

structure Uncertainty where
  rows : Nat
  cols : Nat
  probes : Nat
  nominal : RawMatrix
  deriving DecidableEq, Lean.ToExpr

structure Source where
  prime : Nat
  precision : Nat
  dimension : Nat
  outputs : Nat
  actions : List RawMatrix
  output : RawMatrix
  uncertainty : Option Uncertainty
  deriving DecidableEq, Lean.ToExpr

structure Smith where
  left : RawMatrix
  leftInverse : RawMatrix
  right : RawMatrix
  rightInverse : RawMatrix
  exponents : List Nat
  deriving DecidableEq, Lean.ToExpr

structure Alphabet where
  polynomial : List Nat
  generators : List RawMatrix
  deriving DecidableEq, Lean.ToExpr

structure Certificate where
  source : Source
  rank : Nat
  tags : List Tag
  basis : RawMatrix
  reducedActions : List RawMatrix
  reducedOutput : RawMatrix
  smith : Smith
  alphabet : Option Alphabet
  deriving DecidableEq, Lean.ToExpr

def Entry.rational (x : Entry) : ℚ := Rat.divInt x.num x.den

private def inverseStep : Nat → Nat → Nat → Int → Int → Int
  | 0, _, _, _, _ => 0
  | fuel + 1, a, b, u, v =>
    if b = 0 then u else inverseStep fuel b (a % b) v (u - (a / b : Nat) * v)

/-- Euclidean discovery is accompanied by a separate, kernel-reduced unit identity. -/
def inverseWitness (q d : Nat) : Int :=
  if d = 1 then 1 else inverseStep (q + d + 1) d q 1 0

def Entry.inverseOK (q : Nat) (e : Entry) : Prop :=
  (e.den : ZMod q) * (inverseWitness q e.den : ZMod q) = 1

instance (q : Nat) (e : Entry) : Decidable (e.inverseOK q) := by unfold Entry.inverseOK; infer_instance

def Entry.residue (q : Nat) (x : Entry) : ZMod q :=
  (x.num : ZMod q) * (inverseWitness q x.den : ZMod q)

/-- The ordinary mathematical reduction of a rational with invertible denominator. -/
noncomputable def Entry.fraction (q : Nat) (x : Entry) : ZMod q :=
  (x.num : ZMod q) * (x.den : ZMod q)⁻¹

theorem entry_residue_eq (q : Nat) (x : Entry) (h : x.inverseOK q) (hc : x.den.Coprime q) :
    x.residue q = x.fraction q := by
  apply congrArg (fun z : ZMod q => (x.num : ZMod q) * z)
  symm
  calc
    (x.den : ZMod q)⁻¹ = 1 * (x.den : ZMod q)⁻¹ := (one_mul _).symm
    _ = ((x.den : ZMod q) * (inverseWitness q x.den : ZMod q)) * (x.den : ZMod q)⁻¹ := by rw [h]
    _ = (inverseWitness q x.den : ZMod q) * ((x.den : ZMod q) * (x.den : ZMod q)⁻¹) := by ring
    _ = _ := by rw [ZMod.coe_mul_inv_eq_one _ hc, mul_one]

abbrev Source.modulus (s : Source) := s.prime ^ s.precision

def matrix {R : Type*} (conv : Entry → R) {d r : Nat} (values : RawMatrix) :
    Matrix (Fin d) (Fin r) R :=
  fun i j => conv (((values[i.val]?.getD [])[j.val]?).getD ⟨0,1⟩)

def entriesOK (p d r : Nat) (rows : RawMatrix) : Bool :=
  rows.length == d && rows.all (fun row =>
    row.length == r && row.all (fun x =>
      decide (0 < x.den ∧ x.den.Coprime p ∧ x.num.natAbs.Coprime x.den)))

def inversesOK (q : Nat) (rows : RawMatrix) : Bool :=
  rows.all (fun row => row.all (fun x => decide (x.inverseOK q)))

/-- Every interpreted coordinate of a checked raw matrix agrees with the usual
fraction in the residue ring, including the empty-array cases. -/
theorem matrix_residue_eq (p n d r : Nat) (rows : RawMatrix)
    (ok : entriesOK p d r rows = true) (hinv : inversesOK (p^n) rows = true) :
    matrix (Entry.residue (p^n)) (d := d) (r := r) rows = matrix (Entry.fraction (p^n)) rows := by
  have zero : (⟨0,1⟩ : Entry).residue (p^n) = (⟨0,1⟩ : Entry).fraction (p^n) := by
    simp [Entry.residue, Entry.fraction]
  simp only [entriesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  simp only [inversesOK, List.all_eq_true, decide_eq_true_eq] at hinv
  funext i j
  unfold matrix
  cases hrow : rows[i.val]? with
  | none => exact zero
  | some row =>
    change (row[j.val]?.getD ⟨0,1⟩).residue (p^n) = (row[j.val]?.getD ⟨0,1⟩).fraction (p^n)
    cases hel : row[j.val]? with
    | none => exact zero
    | some x =>
      have hm := List.mem_of_getElem? hrow
      have hx := List.mem_of_getElem? hel
      exact entry_residue_eq _ x (hinv row hm x hx) (Nat.Coprime.pow_right n ((ok.2 row hm).2 x hx).2.1)

end SpectralCertificates.CompilerCertificate
