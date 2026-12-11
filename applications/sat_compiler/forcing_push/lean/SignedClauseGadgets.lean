import SignedMatchingEscape

/-!
# Exact signed matching gadgets for clauses of width at most three

Each logical input uses two boundary vertices.  A true input deletes both
vertices; a false input retains both.  On this explicitly stated valid-input
encoding, the weighted matching sum is exactly the Boolean OR value.

For width three the underlying graph is a six-cycle: internal pair edges have
weight one, and the alternating cross edges have weights one, one, minus one.
At the all-false input its two perfect matchings cancel.  Every nonempty paired
deletion leaves a unique matching, of weight one.  Width two uses a four-cycle;
width one uses two isolated boundary vertices.

These local tables do not yet prove a global SAT-to-graph translation or a
polynomial algorithm for reading the resulting signed matching sum.
-/

namespace SignedClauseGadgets

open SignedMatchingEscape (partition)

/-- The signed weight of one undirected edge, zero elsewhere. -/
def edge (u v : Nat) (q : ℚ) (a b : Nat) : ℚ :=
  if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then q else 0

theorem edge_symmetric (u v : Nat) (q : ℚ) (a b : Nat) :
    edge u v q a b = edge u v q b a := by
  simp [edge, and_comm, or_comm]

/-- The pair for one logical input, retained exactly when that input is false. -/
def inputPair (i : Nat) (x : Bool) : List Nat :=
  if x then [] else [2 * i, 2 * i + 1]

def or3Weight (a b : Nat) : ℚ :=
  edge 0 1 1 a b + edge 2 3 1 a b + edge 4 5 1 a b +
  edge 1 2 1 a b + edge 3 4 1 a b + edge 5 0 (-1) a b

def or2Weight (a b : Nat) : ℚ :=
  edge 0 1 1 a b + edge 2 3 1 a b +
  edge 1 2 1 a b + edge 3 0 (-1) a b

def or1Weight (_a _b : Nat) : ℚ := 0

theorem or3Weight_symmetric (a b : Nat) : or3Weight a b = or3Weight b a := by
  simp only [or3Weight, edge_symmetric]

theorem or2Weight_symmetric (a b : Nat) : or2Weight a b = or2Weight b a := by
  simp only [or2Weight, edge_symmetric]

def or3Signature (x y z : Bool) : ℚ :=
  partition or3Weight (inputPair 0 x ++ inputPair 1 y ++ inputPair 2 z)

def or2Signature (x y : Bool) : ℚ :=
  partition or2Weight (inputPair 0 x ++ inputPair 1 y)

def or1Signature (x : Bool) : ℚ :=
  partition or1Weight (inputPair 0 x)

theorem or3_inputs_nodup (x y z : Bool) :
    (inputPair 0 x ++ inputPair 1 y ++ inputPair 2 z).Nodup := by
  cases x <;> cases y <;> cases z <;> decide

theorem or2_inputs_nodup (x y : Bool) :
    (inputPair 0 x ++ inputPair 1 y).Nodup := by
  cases x <;> cases y <;> decide

theorem or1_inputs_nodup (x : Bool) : (inputPair 0 x).Nodup := by
  cases x <;> decide

/-- All eight valid paired boundary states realize OR3 exactly. -/
theorem or3_exact (x y z : Bool) :
    or3Signature x y z = if x || y || z then 1 else 0 := by
  cases x <;> cases y <;> cases z <;>
    norm_num [or3Signature, inputPair, partition, or3Weight, edge, List.erase]

/-- All four valid paired boundary states realize OR2 exactly. -/
theorem or2_exact (x y : Bool) :
    or2Signature x y = if x || y then 1 else 0 := by
  cases x <;> cases y <;>
    norm_num [or2Signature, inputPair, partition, or2Weight, edge, List.erase]

/-- Both valid paired boundary states realize OR1 exactly. -/
theorem or1_exact (x : Bool) :
    or1Signature x = if x then 1 else 0 := by
  cases x <;> norm_num [or1Signature, inputPair, partition, or1Weight, List.erase]

/-- A one-port list used by the equality and negation wire gadgets. -/
def port (i : Nat) (x : Bool) : List Nat := if x then [] else [i]

def eq2Signature (x y : Bool) : ℚ :=
  partition (edge 0 1 1) (port 0 x ++ port 1 y)

def neq2Weight (a b : Nat) : ℚ := edge 0 2 1 a b + edge 1 2 1 a b

def neq2Signature (x y : Bool) : ℚ :=
  partition neq2Weight (port 0 x ++ port 1 y ++ [2])

/-- An ordinary edge realizes two-way equality at its deletion boundary. -/
theorem eq2_exact (x y : Bool) :
    eq2Signature x y = if x == y then 1 else 0 := by
  cases x <;> cases y <;>
    norm_num [eq2Signature, port, partition, edge, List.erase]

/-- A length-two path realizes negation between its two boundary vertices.
Its middle vertex remains internal and must always be matched. -/
theorem neq2_exact (x y : Bool) :
    neq2Signature x y = if x != y then 1 else 0 := by
  cases x <;> cases y <;>
    norm_num [neq2Signature, port, partition, neq2Weight, edge, List.erase]

end SignedClauseGadgets

#print axioms SignedClauseGadgets.or3_exact
#print axioms SignedClauseGadgets.or2_exact
#print axioms SignedClauseGadgets.or1_exact
#print axioms SignedClauseGadgets.eq2_exact
#print axioms SignedClauseGadgets.neq2_exact
