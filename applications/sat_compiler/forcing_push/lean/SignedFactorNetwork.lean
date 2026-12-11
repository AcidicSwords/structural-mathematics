import SignedTensorAssembly

/-!
# Full Boolean-port assembly of the signed clause dictionary

Unlike a paired-domain evaluation, `network` sums over every assignment to
both ports of every occurrence and every literal-transport wire.  The actual
EQ4 copy layer forces the paired states before an OR signature table is used.
This is a tensor theorem.  Identifying this contraction with one raw graph's
matching partition still requires the independent graph-gluing theorem.
-/

namespace SignedFactorNetwork

open SignedMatchingEscape (partition)
open SignedClauseGadgets
open SignedTensorAssembly
open scoped BigOperators

def signedPorts {O : Type*} (negated : O → Bool) (w : O → Bool × Bool) :
    O → Bool × Bool := fun o =>
  (literalValue (negated o) (w o).1, literalValue (negated o) (w o).2)

theorem literalWire_exact (negated x y : Bool) :
    literalWire negated x y = if y = literalValue negated x then 1 else 0 := by
  cases negated <;> cases x <;> cases y <;>
    norm_num [literalWire, literalValue, eq2_exact, neq2_exact]

noncomputable def wireLayer {O : Type*} [Fintype O] (negated : O → Bool)
    (w v : O → Bool × Bool) : ℚ :=
  ∏ o : O, literalWire (negated o) (w o).1 (v o).1 *
    literalWire (negated o) (w o).2 (v o).2

private theorem pair_wire_exact (negated : Bool) (w v : Bool × Bool) :
    literalWire negated w.1 v.1 * literalWire negated w.2 v.2 =
      if v = (literalValue negated w.1, literalValue negated w.2) then 1 else 0 := by
  rcases w with ⟨w₀, w₁⟩
  rcases v with ⟨v₀, v₁⟩
  cases negated <;> cases w₀ <;> cases w₁ <;> cases v₀ <;> cases v₁ <;>
    norm_num [literalWire_exact, literalValue]

theorem wireLayer_exact {O : Type*} [Fintype O] (negated : O → Bool)
    (w v : O → Bool × Bool) :
    wireLayer negated w v = if v = signedPorts negated w then 1 else 0 := by
  classical
  by_cases hv : v = signedPorts negated w
  · subst v
    simp [wireLayer, literalWire_exact, signedPorts]
  · rw [ite_eq_right hv]
    have hex : ∃ o, v o ≠ signedPorts negated w o := by
      by_contra h
      apply hv
      funext o
      simpa using not_exists.mp h o
    obtain ⟨o, ho⟩ := hex
    unfold wireLayer
    apply Finset.prod_eq_zero (Finset.mem_univ o)
    rw [pair_wire_exact]
    exact ite_eq_right ho

theorem wireLayer_eliminate {O : Type*} [Fintype O] [DecidableEq O] (negated : O → Bool)
    (w : O → Bool × Bool) (receiver : (O → Bool × Bool) → ℚ) :
    (∑ v : O → Bool × Bool, wireLayer negated w v * receiver v) =
      receiver (signedPorts negated w) := by
  classical
  simp [wireLayer_exact]

/-- Complete Boolean-port contraction, with both literal transport and
variable fanout implemented by the concrete matching signatures. -/
noncomputable def network {O : Type*} [Fintype O] [DecidableEq O]
    {n : Nat} (owner : O → Fin n) (negated : O → Bool)
    (receiver : (O → Bool × Bool) → ℚ) : ℚ :=
  ∑ a : Fin n → Bool, ∑ w : O → Bool × Bool,
    copyLayer owner a w *
      (∑ v : O → Bool × Bool, wireLayer negated w v * receiver v)

/-- The receiver is unrestricted at unpaired inputs.  All those inputs have
been eliminated by the concrete copy and transport layers, not omitted from
the summation domain. -/
theorem network_exact {O : Type*} [Fintype O] [DecidableEq O]
    {n : Nat} (owner : O → Fin n) (negated : O → Bool)
    (receiver : (O → Bool × Bool) → ℚ) :
    network owner negated receiver =
      ∑ a : Fin n → Bool, receiver (signedPorts negated (copiedState owner a)) := by
  classical
  simp only [network, wireLayer_eliminate, copyLayer_eliminate]

def rawOr1 (p : Bool × Bool) : ℚ :=
  partition or1Weight (port 0 p.1 ++ port 1 p.2)

def rawOr2 (p q : Bool × Bool) : ℚ :=
  partition or2Weight (port 0 p.1 ++ port 1 p.2 ++ port 2 q.1 ++ port 3 q.2)

def rawOr3 (p q r : Bool × Bool) : ℚ :=
  partition or3Weight
    (port 0 p.1 ++ port 1 p.2 ++ port 2 q.1 ++ port 3 q.2 ++
      port 4 r.1 ++ port 5 r.2)

theorem rawOr1_paired (x : Bool) : rawOr1 (x, x) = or1Signature x := by
  cases x <;> rfl

theorem rawOr2_paired (x y : Bool) : rawOr2 (x, x) (y, y) = or2Signature x y := by
  cases x <;> cases y <;> rfl

theorem rawOr3_paired (x y z : Bool) :
    rawOr3 (x, x) (y, y) (z, z) = or3Signature x y z := by
  cases x <;> cases y <;> cases z <;> rfl

/-- A concrete source dictionary, including empty clauses. -/
inductive Cell (n : Nat) where
  | zero
  | one (x : Literal n)
  | two (x y : Literal n)
  | three (x y z : Literal n)

abbrev Cell.arity {n : Nat} : Cell n → Nat
  | .zero => 0
  | .one _ => 1
  | .two _ _ => 2
  | .three _ _ _ => 3

def Cell.slot {n : Nat} : (c : Cell n) → Fin c.arity → Literal n
  | .zero, i => nomatch i
  | .one x, _ => x
  | .two x y, i => if i.val = 0 then x else y
  | .three x y z, i => if i.val = 0 then x else if i.val = 1 then y else z

def Cell.eval {n : Nat} (a : Assignment n) : Cell n → Bool
  | .zero => false
  | .one x => evalLiteral a x
  | .two x y => evalLiteral a x || evalLiteral a y
  | .three x y z => evalLiteral a x || evalLiteral a y || evalLiteral a z

def Cell.raw {n : Nat} : (c : Cell n) → (Fin c.arity → Bool × Bool) → ℚ
  | .zero, _ => 0
  | .one _, w => rawOr1 (w 0)
  | .two _ _, w => rawOr2 (w 0) (w 1)
  | .three _ _ _, w => rawOr3 (w 0) (w 1) (w 2)

theorem Cell.raw_paired {n : Nat} (c : Cell n) (a : Assignment n) :
    c.raw (fun i => (evalLiteral a (c.slot i), evalLiteral a (c.slot i))) =
      if c.eval a then 1 else 0 := by
  cases c <;> simp [Cell.raw, Cell.slot, Cell.eval,
    rawOr1_paired, rawOr2_paired, rawOr3_paired, or1_exact, or2_exact, or3_exact]
  split_ifs <;> simp_all

abbrev Program (n m : Nat) := Fin m → Cell n
abbrev Occurrence {n m : Nat} (p : Program n m) := Σ j : Fin m, Fin (p j).arity

def occurrenceLiteral {n m : Nat} (p : Program n m) (o : Occurrence p) : Literal n :=
  (p o.1).slot o.2

def owner {n m : Nat} (p : Program n m) (o : Occurrence p) : Fin n :=
  (occurrenceLiteral p o).var

def negated {n m : Nat} (p : Program n m) (o : Occurrence p) : Bool :=
  (occurrenceLiteral p o).negated

noncomputable def receiver {n m : Nat} (p : Program n m)
    (w : Occurrence p → Bool × Bool) : ℚ :=
  ∏ j : Fin m, (p j).raw (fun i => w ⟨j, i⟩)

def programEval {n m : Nat} (p : Program n m) (a : Assignment n) : Bool :=
  (List.ofFn fun j => (p j).eval a).all id

noncomputable def programNetwork {n m : Nat} (p : Program n m) : ℚ :=
  network (owner p) (negated p) (receiver p)

def programModelCount {n m : Nat} (p : Program n m) : Nat :=
  (Finset.univ.filter fun a : Assignment n => programEval p a = true).card

theorem receiver_copied {n m : Nat} (p : Program n m) (a : Assignment n) :
    receiver p (signedPorts (negated p) (copiedState (owner p) a)) =
      if programEval p a then 1 else 0 := by
  classical
  have hp : ∀ j : Fin m,
      (p j).raw (fun i => signedPorts (negated p) (copiedState (owner p) a) ⟨j, i⟩) =
        if (p j).eval a then 1 else 0 := by
    intro j
    simpa [signedPorts, copiedState, owner, negated, occurrenceLiteral, evalLiteral]
      using (p j).raw_paired a
  unfold receiver
  simp only [hp]
  by_cases h : ∀ j, (p j).eval a = true
  · simp [programEval, h]
  · have hz : ∃ j, (p j).eval a = false := by
      simpa using not_forall.mp h
    obtain ⟨j, hj⟩ := hz
    have hprod : (∏ j : Fin m, (if (p j).eval a then 1 else 0 : ℚ)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hj]
    rw [hprod]
    simp [programEval, List.all_eq_true, h]

/-- Every source in the concrete width-at-most-three dictionary has an exact
full-port signed tensor representation.  Existence and counting are both
preserved, including unused variables and empty clauses. -/
theorem programNetwork_eq_modelCount {n m : Nat} (p : Program n m) :
    programNetwork p = (programModelCount p : ℚ) := by
  classical
  simp only [programNetwork, network_exact, receiver_copied, programModelCount]
  simp

theorem occurrence_count {n m : Nat} (p : Program n m) :
    Fintype.card (Occurrence p) = ∑ j : Fin m, (p j).arity := by
  simp [Occurrence, Fintype.card_sigma]

theorem occurrence_bound {n m : Nat} (p : Program n m) :
    Fintype.card (Occurrence p) ≤ 3 * m := by
  rw [occurrence_count]
  calc
    (∑ j : Fin m, (p j).arity) ≤ ∑ _j : Fin m, 3 := by
      apply Finset.sum_le_sum
      intro j hj
      cases p j <;> simp [Cell.arity]
    _ = 3 * m := by simp [Nat.mul_comm]

/-- Actual dictionary-cell count: one EQ4 per paired occurrence, one EQ2 end
wire per source variable, two EQ2/NEQ2 transport cells per occurrence, and one
clause cell per source cell. -/
def networkCells {n m : Nat} (p : Program n m) : Nat :=
  3 * Fintype.card (Occurrence p) + n + m

theorem network_cell_bound {n m : Nat} (p : Program n m) :
    networkCells p ≤ 10 * m + n := by
  have h := occurrence_bound p
  unfold networkCells
  omega

/-- Summing local gadget-vertex counts gives this pre-gluing size bound:
six vertices per EQ4, two per end wire, at most three per transport cell,
and at most six per clause cell (including the isolated zero scalar gadget).
This counts descriptions; it does not assert a graph-gluing correspondence. -/
def localVertices {n m : Nat} (p : Program n m) : Nat :=
  12 * Fintype.card (Occurrence p) + 2 * n + 6 * m

theorem local_vertex_bound {n m : Nat} (p : Program n m) :
    localVertices p ≤ 42 * m + 2 * n := by
  have h := occurrence_bound p
  unfold localVertices
  omega

end SignedFactorNetwork

#print axioms SignedFactorNetwork.wireLayer_exact
#print axioms SignedFactorNetwork.network_exact
#print axioms SignedFactorNetwork.programNetwork_eq_modelCount
#print axioms SignedFactorNetwork.network_cell_bound
#print axioms SignedFactorNetwork.local_vertex_bound
