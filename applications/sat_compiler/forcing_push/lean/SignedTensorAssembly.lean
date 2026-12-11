import SignedClauseGadgets
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Exact signed tensor assembly for finite CNF

All primitive signatures in this file are the already evaluated, actual
weighted-pairing gadgets.  Boolean sums below are mathematical tensor
contractions.  They are not claimed to be polynomial-time evaluations.

The file separates three constructions:
* a chain of EQ4 cells and an EQ2 end wire realizes arbitrary even fanout;
* a product of OR3 and OR2 cells is a functional Boolean OR gate;
* a contracted chain of those functional gates realizes an arbitrary clause,
  with no extra satisfying-witness multiplicity.

The final source contraction is exactly the number of models of a concrete
finite CNF.  Raw graph gluing is a separate theorem, not a premise smuggled
into this tensor statement.
-/

namespace SignedTensorAssembly

open SignedMatchingEscape (normalizedSignature)
open SignedClauseGadgets
open scoped BigOperators

/-- Each additional pair of external ports adds one EQ4 cell.  The two end
ports are a and b.  The empty chain is the actual EQ2 edge gadget. -/
def fanout (a b : Bool) : List (Bool × Bool) → ℚ
  | [] => eq2Signature a b
  | (x, y) :: rest =>
      ∑ t : Bool, normalizedSignature a t x y * fanout t b rest

/-- All internal chain wires are eliminated exactly, including their
multiplicities.  A list of d-1 pairs gives 2d external ports and d-1 EQ4 cells. -/
theorem fanout_exact (a b : Bool) (pairs : List (Bool × Bool)) :
    fanout a b pairs =
      if (a == b) && pairs.all (fun p => (p.1 == a) && (p.2 == a)) then 1 else 0 := by
  induction pairs generalizing a b with
  | nil => simpa [fanout] using eq2_exact a b
  | cons p rest ih =>
      rcases p with ⟨x, y⟩
      simp only [fanout, Fintype.sum_bool, ih,
        SignedMatchingEscape.normalized_signature_is_eq4]
      cases a <;> cases b <;> cases x <;> cases y <;> simp

/-- Fanout on an explicitly listed set of independently assigned port pairs.
There is no paired-input promise: each component of each pair is free. -/
theorem fanout_on_set {O : Type*} [DecidableEq O]
    (s : Finset O) (w : O → Bool × Bool) (a : Bool) :
    fanout a a (s.toList.map w) =
      if ∀ o ∈ s, w o = (a, a) then 1 else 0 := by
  classical
  rw [fanout_exact]
  have h : (s.toList.map w).all (fun p => (p.1 == a) && (p.2 == a)) = true ↔
      ∀ o ∈ s, w o = (a, a) := by
    simp only [List.all_eq_true, List.mem_map, Finset.mem_toList,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro h o ho
      have hp := h (w o) ⟨o, ho, rfl⟩
      exact Prod.ext hp.1 hp.2
    · intro h p hp
      obtain ⟨o, ho, rfl⟩ := hp
      rw [h o ho]
      exact ⟨rfl, rfl⟩
  simp only [beq_self_eq_true, Bool.true_and, h]

/-- Group the actual source-occurrence ports by their owner variable. -/
noncomputable def copyLayer {O : Type*} [Fintype O] [DecidableEq O]
    {n : Nat} (owner : O → Fin n) (a : Fin n → Bool) (w : O → Bool × Bool) : ℚ :=
  ∏ i : Fin n, fanout (a i) (a i)
    (((Finset.univ.filter fun o => owner o = i).toList).map w)

def copiedState {O : Type*} {n : Nat} (owner : O → Fin n)
    (a : Fin n → Bool) : O → Bool × Bool := fun o => (a (owner o), a (owner o))

/-- Every invalid pair and every inconsistent copy has zero weight in the
actual EQ4-chain product.  This is a statement over all physical port states. -/
theorem copyLayer_exact {O : Type*} [Fintype O] [DecidableEq O]
    {n : Nat} (owner : O → Fin n) (a : Fin n → Bool) (w : O → Bool × Bool) :
    copyLayer owner a w = if w = copiedState owner a then 1 else 0 := by
  classical
  by_cases hw : w = copiedState owner a
  · subst w
    simp only [ite_true]
    unfold copyLayer
    apply Finset.prod_eq_one
    intro i hi
    rw [fanout_on_set]
    apply ite_eq_left
    intro o ho
    have hoi : owner o = i := by simpa using ho
    simp [copiedState, hoi]
  · rw [ite_eq_right hw]
    have hex : ∃ o, w o ≠ (a (owner o), a (owner o)) := by
      by_contra h
      apply hw
      funext o
      simpa [copiedState] using not_exists.mp h o
    obtain ⟨o, ho⟩ := hex
    unfold copyLayer
    apply Finset.prod_eq_zero (Finset.mem_univ (owner o))
    rw [fanout_on_set]
    apply ite_eq_right
    intro hall
    exact ho (hall o (by simp))

/-- Complete elimination of every independently assigned occurrence port,
for an arbitrary receiver on those ports.  No property of the receiver at
invalid/unpaired inputs is assumed. -/
theorem copyLayer_eliminate {O : Type*} [Fintype O] [DecidableEq O]
    {n : Nat} (owner : O → Fin n) (a : Fin n → Bool)
    (receiver : (O → Bool × Bool) → ℚ) :
    (∑ w : O → Bool × Bool, copyLayer owner a w * receiver w) =
      receiver (copiedState owner a) := by
  classical
  simp [copyLayer_exact]

/-- Closing the two end ports of each chain by the same summed variable
index gives a full Boolean-wire contraction.  Variables with no occurrences
still contribute their two possible values, as required for model counting. -/
noncomputable def physicalCopyContraction {O : Type*} [Fintype O] [DecidableEq O]
    {n : Nat} (owner : O → Fin n) (receiver : (O → Bool × Bool) → ℚ) : ℚ :=
  ∑ a : Fin n → Bool, ∑ w : O → Bool × Bool,
    copyLayer owner a w * receiver w

theorem physicalCopyContraction_exact {O : Type*} [Fintype O] [DecidableEq O]
    {n : Nat} (owner : O → Fin n) (receiver : (O → Bool × Bool) → ℚ) :
    physicalCopyContraction owner receiver =
      ∑ a : Fin n → Bool, receiver (copiedState owner a) := by
  classical
  simp only [physicalCopyContraction, copyLayer_eliminate]

/-- The closed construction contains exactly one EQ4 cell per paired
occurrence, plus one EQ2 end wire per variable. -/
theorem copyLayer_eq4_count {O : Type*} [Fintype O] [DecidableEq O]
    {n : Nat} (owner : O → Fin n) :
    (∑ i : Fin n, (Finset.univ.filter fun o => owner o = i).card) = Fintype.card O := by
  classical
  simpa using (Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset O)) (t := (Finset.univ : Finset (Fin n)))
    (f := owner) (by simp)).symm

/-- The exact functional OR relation, built from the stable signed clause
gadgets: z = x OR y.  This is parsimonious in z. -/
def orGate (x y z : Bool) : ℚ :=
  or3Signature x y (!z) * or2Signature (!x) z * or2Signature (!y) z

theorem orGate_exact (x y z : Bool) :
    orGate x y z = if z == (x || y) then 1 else 0 := by
  cases x <;> cases y <;> cases z <;>
    norm_num [orGate, or3_exact, or2_exact]

/-- A functional gate has one legal output, so contracting it contributes
neither a multiplicity factor nor a merely existential equivalence. -/
theorem orGate_eliminate (x y : Bool) (receiver : Bool → ℚ) :
    (∑ z : Bool, orGate x y z * receiver z) = receiver (x || y) := by
  rw [Fintype.sum_bool]
  cases x <;> cases y <;> simp [orGate_exact]

def literalWire (negated x y : Bool) : ℚ :=
  if negated then neq2Signature x y else eq2Signature x y

def literalValue (negated x : Bool) : Bool := if negated then !x else x

/-- Both copied ports of a signed literal are transported by actual EQ2 or
NEQ2 gadgets.  The arbitrary receiver need not factor over its two ports. -/
theorem paired_literal_eliminate (negated x : Bool) (receiver : Bool → Bool → ℚ) :
    (∑ u : Bool, ∑ v : Bool,
      literalWire negated x u * literalWire negated x v * receiver u v) =
      receiver (literalValue negated x) (literalValue negated x) := by
  simp only [Fintype.sum_bool]
  cases negated <;> cases x <;>
    simp [literalWire, literalValue, eq2_exact, neq2_exact]

/-- A carry chain ends in the actual OR1 gadget, which forces its final
output to true.  Each other step contracts one functional OR gate. -/
def clauseTail (carry : Bool) : List Bool → ℚ
  | [] => or1Signature carry
  | x :: rest => ∑ z : Bool, orGate carry x z * clauseTail z rest

theorem clauseTail_exact (carry : Bool) (values : List Bool) :
    clauseTail carry values = if carry || values.any id then 1 else 0 := by
  induction values generalizing carry with
  | nil => simpa [clauseTail] using or1_exact carry
  | cons x rest ih =>
      change (∑ z : Bool, orGate carry x z * clauseTail z rest) = _
      rw [orGate_eliminate, ih]
      simp [Bool.or_assoc]

/-- An empty clause is the scalar zero.  A nonempty clause uses a functional
OR chain and its final OR1 pin. -/
def clauseTensor : List Bool → ℚ
  | [] => 0
  | x :: rest => clauseTail x rest

theorem clauseTensor_exact (values : List Bool) :
    clauseTensor values = if values.any id then 1 else 0 := by
  cases values with
  | nil => simp [clauseTensor]
  | cons x rest => simpa [clauseTensor] using clauseTail_exact x rest

/-- Concrete source literals.  No width-three restriction is imposed. -/
structure Literal (n : Nat) where
  var : Fin n
  negated : Bool
  deriving DecidableEq

abbrev Clause (n : Nat) := List (Literal n)
abbrev CNF (n : Nat) := List (Clause n)
abbrev Assignment (n : Nat) := Fin n → Bool

def evalLiteral {n : Nat} (a : Assignment n) (l : Literal n) : Bool :=
  literalValue l.negated (a l.var)

def evalClause {n : Nat} (a : Assignment n) (c : Clause n) : Bool :=
  (c.map (evalLiteral a)).any id

def evalCNF {n : Nat} (a : Assignment n) (f : CNF n) : Bool :=
  f.all (evalClause a)

/-- This is a product of the actual recursively contracted signed clause
gadgets.  Source variables are the shared external tensor indices. -/
def sourceTensor {n : Nat} (f : CNF n) (a : Assignment n) : ℚ :=
  (f.map fun c => clauseTensor (c.map (evalLiteral a))).prod

private theorem indicator_and (p q : Bool) :
    ((if p then 1 else 0) * (if q then 1 else 0) : ℚ) =
      if p && q then 1 else 0 := by
  cases p <;> cases q <;> norm_num

private theorem product_indicators (values : List Bool) :
    (values.map fun b => (if b then 1 else 0 : ℚ)).prod =
      if values.all id then 1 else 0 := by
  induction values with
  | nil => simp
  | cons b rest ih =>
      cases b <;> simp [ih]

theorem sourceTensor_exact {n : Nat} (f : CNF n) (a : Assignment n) :
    sourceTensor f a = if evalCNF a f then 1 else 0 := by
  have hmap : (f.map fun c => clauseTensor (c.map (evalLiteral a))) =
      ((f.map (evalClause a)).map fun b => (if b then 1 else 0 : ℚ)) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro c hc
    exact clauseTensor_exact _
  unfold sourceTensor
  rw [hmap, product_indicators]
  simp [evalCNF]

def contraction {n : Nat} (f : CNF n) : ℚ :=
  ∑ a : Assignment n, sourceTensor f a

def modelCount {n : Nat} (f : CNF n) : Nat :=
  (Finset.univ.filter fun a : Assignment n => evalCNF a f = true).card

/-- Exact counting, not only satisfiability: no multiplicity from clause
chain intermediates survives the contraction. -/
theorem contraction_eq_modelCount {n : Nat} (f : CNF n) :
    contraction f = (modelCount f : ℚ) := by
  simp only [contraction, sourceTensor_exact, modelCount]
  simp

/-- Primitive OR-cell counts of the recursive clause construction.  Empty
clauses are scalar zero; the zero scalar can be implemented by one isolated
internal vertex if a raw matching graph is required. -/
def clauseCells : Nat → Nat
  | 0 => 0
  | k + 1 => 3 * k + 1

def clauseInternalWires : Nat → Nat
  | 0 => 0
  | k + 1 => k

def sourceCells {n : Nat} (f : CNF n) : Nat :=
  (f.map fun c => clauseCells c.length).sum

def sourceInternalWires {n : Nat} (f : CNF n) : Nat :=
  (f.map fun c => clauseInternalWires c.length).sum

def literalOccurrences {n : Nat} (f : CNF n) : Nat :=
  (f.map List.length).sum

theorem source_cell_bound {n : Nat} (f : CNF n) :
    sourceCells f ≤ 3 * literalOccurrences f := by
  induction f with
  | nil => simp [sourceCells, literalOccurrences]
  | cons c rest ih =>
      have hc : clauseCells c.length ≤ 3 * c.length := by
        cases c.length <;> simp [clauseCells]
      simp only [sourceCells, literalOccurrences, List.map_cons, List.sum_cons] at *
      omega

theorem source_internal_wire_bound {n : Nat} (f : CNF n) :
    sourceInternalWires f ≤ literalOccurrences f := by
  induction f with
  | nil => simp [sourceInternalWires, literalOccurrences]
  | cons c rest ih =>
      have hc : clauseInternalWires c.length ≤ c.length := by
        cases c.length <;> simp [clauseInternalWires]
      simp only [sourceInternalWires, literalOccurrences, List.map_cons, List.sum_cons] at *
      omega

end SignedTensorAssembly

#print axioms SignedTensorAssembly.fanout_exact
#print axioms SignedTensorAssembly.copyLayer_exact
#print axioms SignedTensorAssembly.physicalCopyContraction_exact
#print axioms SignedTensorAssembly.copyLayer_eq4_count
#print axioms SignedTensorAssembly.orGate_eliminate
#print axioms SignedTensorAssembly.paired_literal_eliminate
#print axioms SignedTensorAssembly.clauseTensor_exact
#print axioms SignedTensorAssembly.contraction_eq_modelCount
#print axioms SignedTensorAssembly.source_cell_bound
#print axioms SignedTensorAssembly.source_internal_wire_bound
