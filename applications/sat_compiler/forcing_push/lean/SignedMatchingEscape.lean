import Mathlib.Algebra.Field.Rat
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum

/-!
# A six-vertex signed matching sum defeats support exchange

This is an exact finite example.  It is not a fast algorithm for arbitrary
weighted matching sums.  The four boundary vertices are 0,1,2,3 and the two
internal vertices are 4,5.  Every distinct pair is an edge.  Boundary-boundary
edges have weight -2; every other edge has weight 1.

The ordinary graph has perfect matchings after every even boundary deletion.
Its signed matching sum nevertheless vanishes after every two-point deletion.
Thus ordinary feasibility and nonzero signed partition sum are different
semantics, even on this constant-size graph.
-/

namespace SignedMatchingEscape

/-- Enumerate weighted pairings by pairing the first vertex with each
remaining vertex in turn.  On a list of distinct vertices, every perfect
matching contributes once. -/
def partition (weight : Nat → Nat → ℚ) (vertices : List Nat) : ℚ :=
  match vertices with
  | [] => 1
  | a :: rest =>
      (rest.map fun b => weight a b * partition weight (rest.erase b)).sum
termination_by vertices.length
decreasing_by exact Nat.lt_succ_of_le List.length_erase_le

def weight (a b : Nat) : ℚ :=
  if a = b then 0 else if a < 4 ∧ b < 4 then -2 else 1

theorem weight_symmetric (a b : Nat) : weight a b = weight b a := by
  simp [weight, eq_comm, and_comm]

/-- True means that this boundary vertex is deleted. -/
def remaining (d₀ d₁ d₂ d₃ : Bool) : List Nat :=
  (if d₀ then [] else [0]) ++
  (if d₁ then [] else [1]) ++
  (if d₂ then [] else [2]) ++
  (if d₃ then [] else [3]) ++ [4, 5]

def signature (d₀ d₁ d₂ d₃ : Bool) : ℚ :=
  partition weight (remaining d₀ d₁ d₂ d₃)

theorem remaining_nodup (d₀ d₁ d₂ d₃ : Bool) :
    (remaining d₀ d₁ d₂ d₃).Nodup := by
  cases d₀ <;> cases d₁ <;> cases d₂ <;> cases d₃ <;> decide

/-- Kernel-checked evaluation of every one of the sixteen boundary values.
With no deletion, the sum is 3*(-2)^2 + 12*(-2) = -12.  With two deletions,
it is -2 + 1 + 1 = 0.  With four deletions, it is 1. -/
theorem signature_table (d₀ d₁ d₂ d₃ : Bool) :
    signature d₀ d₁ d₂ d₃ =
      if d₀ && d₁ && d₂ && d₃ then 1
      else if !d₀ && !d₁ && !d₂ && !d₃ then -12 else 0 := by
  cases d₀ <;> cases d₁ <;> cases d₂ <;> cases d₃ <;>
    norm_num [signature, remaining, partition, weight, List.erase]

/-- The nonzero signed support is exactly EQ4.  This is not the ordinary
matching-feasibility support of the underlying complete graph. -/
theorem signed_support_is_eq4 (d₀ d₁ d₂ d₃ : Bool) :
    signature d₀ d₁ d₂ d₃ ≠ 0 ↔
      (d₀ = false ∧ d₁ = false ∧ d₂ = false ∧ d₃ = false) ∨
      (d₀ = true ∧ d₁ = true ∧ d₂ = true ∧ d₃ = true) := by
  rw [signature_table]
  cases d₀ <;> cases d₁ <;> cases d₂ <;> cases d₃ <;> norm_num

/-- One explicit cancellation boundary still contains the actual nonzero
matching {(2,3),(4,5)}.  The other two matchings cancel its weight. -/
theorem cancellation_despite_nonzero_matching :
    signature true true false false = 0 ∧ weight 2 3 * weight 4 5 ≠ 0 := by
  norm_num [signature_table, weight]

/-- Scale each edge incident with boundary vertex zero.  Every matching
containing that vertex uses exactly one such edge.  This changes -12 to 1
at the empty deletion and preserves every zero boundary value. -/
def normalizedWeight (a b : Nat) : ℚ :=
  weight a b * (if a = 0 ∨ b = 0 then -1 / 12 else 1)

theorem normalizedWeight_symmetric (a b : Nat) :
    normalizedWeight a b = normalizedWeight b a := by
  simp [normalizedWeight, weight_symmetric a b, or_comm]

def normalizedSignature (d₀ d₁ d₂ d₃ : Bool) : ℚ :=
  partition normalizedWeight (remaining d₀ d₁ d₂ d₃)

/-- A six-vertex rational signed graph realizes EQ4 exactly as a weighted
perfect-matching sum, not merely up to its support.  This is an explicit
escape from unweighted exchange, not a polynomial evaluator for general
signed matching sums. -/
theorem normalized_signature_is_eq4 (d₀ d₁ d₂ d₃ : Bool) :
    normalizedSignature d₀ d₁ d₂ d₃ =
      if (d₀ == d₁) && (d₁ == d₂) && (d₂ == d₃) then 1 else 0 := by
  cases d₀ <;> cases d₁ <;> cases d₂ <;> cases d₃ <;>
    norm_num [normalizedSignature, remaining, partition,
      normalizedWeight, weight, List.erase]

end SignedMatchingEscape

#print axioms SignedMatchingEscape.signature_table
#print axioms SignedMatchingEscape.signed_support_is_eq4
#print axioms SignedMatchingEscape.cancellation_despite_nonzero_matching
#print axioms SignedMatchingEscape.normalized_signature_is_eq4
