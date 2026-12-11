import BalancedClosureGrowth
import PvsNP.SAT.CNF

/-!
# Every CNF has a small balanced composition schedule

This module discharges the input-coverage side of balanced composition. Each
actual clause is indexed by `Fin F.length`, and padding is the separate
`Option.none` identity with semantics `True`. An empty clause is never used
as padding. Empty formulas and empty variable types are included.

The resulting exact representation/readout theorem and explicit charged-work
bound preserve the acquisition, conjunction, readout, and local cost
hypotheses. They do not construct a universally efficient representation or
prove the charges realized by an actual Turing machine.
-/

namespace ResolutionPush.BalancedCNFComposition

open PvsNP.CNF
open BalancedClosureGrowth

variable {A R X V : Type}

/-- Build a balanced tree from an indexed block of `2^h` leaves. -/
def tabulate : (h : Nat) → (Nat → A) → Nat → Tree A h
  | 0, lookup, start => .leaf (lookup start)
  | h + 1, lookup, start => .node (tabulate h lookup start)
      (tabulate h lookup (start + 2 ^ h))

theorem tabulate_exact (source : A → X → Prop) (h : Nat)
    (lookup : Nat → A) (start : Nat) (x : X) :
    relation source (tabulate h lookup start) x ↔
      ∀ i, start ≤ i → i < start + 2 ^ h → source (lookup i) x := by
  induction h generalizing start with
  | zero =>
    simp only [tabulate, relation, Nat.pow_zero]
    constructor
    · intro hs i hlo hhi
      have hi : i = start := by omega
      simpa [hi] using hs
    · intro hs
      exact hs start (Nat.le_refl _) (by omega)
  | succ h ih =>
    simp only [tabulate, relation, ih, Nat.pow_succ]
    constructor
    · rintro ⟨hl, hr⟩ i hlo hhi
      by_cases hleft : i < start + 2 ^ h
      · exact hl i hlo hleft
      · exact hr i (by omega) (by omega)
    · intro hs
      constructor
      · intro i hlo hhi
        exact hs i hlo (by omega)
      · intro i hlo hhi
        exact hs i (by omega) (by omega)

/-- The height is logarithmic, including when the original formula is empty. -/
def sourceHeight (m : Nat) : Nat := Nat.log2 (m + 1) + 1

theorem sourceHeight_covers (m : Nat) : m ≤ 2 ^ sourceHeight m := by
  have h : m + 1 < 2 ^ (Nat.log2 (m + 1) + 1) := Nat.lt_log2_self
  exact Nat.le_trans (by omega) (Nat.le_of_lt h)

theorem sourceHeight_leaves_le (m : Nat) :
    2 ^ sourceHeight m ≤ 2 * (m + 1) := by
  have h : 2 ^ Nat.log2 (m + 1) ≤ m + 1 := Nat.log2_self_le (by omega)
  simpa [sourceHeight, Nat.pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 h

/-- Out-of-range positions produce the true identity, not an empty clause. -/
def sourceIndex (m i : Nat) : Option (Fin m) :=
  if hi : i < m then some ⟨i, hi⟩ else none

def sourceTree (F : Formula V) : Tree (Option (Fin F.length)) (sourceHeight F.length) :=
  tabulate (sourceHeight F.length) (sourceIndex F.length) 0

def clauseMeaning (F : Formula V) : Option (Fin F.length) → (V → Bool) → Prop
  | none, _ => True
  | some i, x => Clause.Sat x F[i]

/-- All source clauses, and only their conjunction, are represented by the padded tree. -/
theorem sourceTree_exact (F : Formula V) (x : V → Bool) :
    relation (clauseMeaning F) (sourceTree F) x ↔ Sat x F := by
  rw [sourceTree, tabulate_exact]
  constructor
  · intro ht c hc
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hc
    have hcover := sourceHeight_covers F.length
    have h := ht i (by omega) (by omega)
    simpa [sourceIndex, hi, clauseMeaning, heq] using h
  · intro hsat i _ _
    by_cases hi : i < F.length
    · simpa [sourceIndex, hi, clauseMeaning] using hsat F[i] (List.getElem_mem hi)
    · simp [sourceIndex, hi, clauseMeaning]

/-- The actual source schedules contain at most a linear number of nodes. -/
theorem sourceTree_nodes_le (F : Formula V) :
    nodeCount (sourceTree F) ≤ 4 * (F.length + 1) := by
  have hnode := nodeCount_exact (sourceTree F)
  have hleaves := sourceHeight_leaves_le F.length
  rw [Nat.pow_succ] at hnode
  omega

/-- Every CNF is covered once the representation operations satisfy their semantic laws. -/
theorem every_cnf_readout_exact (F : Formula V)
    (acquire : Option (Fin F.length) → R) (join : R → R → R)
    (denote : R → (V → Bool) → Prop) (readout : R → Bool)
    (hAcquire : ∀ a x, denote (acquire a) x ↔ clauseMeaning F a x)
    (hJoin : ∀ a b x, denote (join a b) x ↔ denote a x ∧ denote b x)
    (hReadout : ∀ r, readout r = true ↔ ∃ x, denote r x) :
    readout (compile acquire join (sourceTree F)) = true ↔ Satisfiable F := by
  rw [readout_exact acquire join (clauseMeaning F) denote readout hAcquire hJoin hReadout]
  exact exists_congr fun x => sourceTree_exact F x

/-- An explicit uniform-shape polynomial bound for every CNF, including zero clauses. -/
theorem every_cnf_charged_work_bound (F : Formula V)
    (acquire : Option (Fin F.length) → R) (join : R → R → R)
    (weight : R → Nat) (acquireCost : Option (Fin F.length) → Nat)
    (joinCost : R → R → Nat) (readoutCost : R → Nat) (S c d A₀ K e L f : Nat)
    (hAcquire : ∀ a, weight (acquire a) ≤ S)
    (hJoin : ∀ a b, weight (join a b) ≤ c * (weight a + weight b))
    (hFactor : 2 * c ≤ 2 ^ d)
    (hAcquireCost : ∀ a, acquireCost a ≤ A₀)
    (hJoinCost : ∀ a b, joinCost a b ≤ K * (weight a + weight b) ^ e)
    (hReadoutCost : ∀ r, readoutCost r ≤ L * weight r ^ f) :
    work acquire join acquireCost joinCost (sourceTree F) +
        readoutCost (compile acquire join (sourceTree F)) ≤
      (4 * (F.length + 1)) *
          (A₀ + K * (2 * (S * (2 * (F.length + 1)) ^ d)) ^ e) +
        L * (S * (2 * (F.length + 1)) ^ d) ^ f := by
  have hN := sourceHeight_leaves_le F.length
  have hSize := Nat.mul_le_mul_left S (Nat.pow_le_pow_left hN d)
  have hJoinCharge := Nat.mul_le_mul_left K
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hSize) e)
  have hNodeFactor : 2 * 2 ^ sourceHeight F.length ≤ 4 * (F.length + 1) := by omega
  have hMain := Nat.mul_le_mul hNodeFactor (Nat.add_le_add_left hJoinCharge A₀)
  have hReadCharge := Nat.mul_le_mul_left L (Nat.pow_le_pow_left hSize f)
  exact Nat.le_trans (total_work_polynomial_bound acquire join weight acquireCost joinCost
    readoutCost S c d A₀ K e L f hAcquire hJoin hFactor hAcquireCost hJoinCost
      hReadoutCost (sourceTree F)) (Nat.add_le_add hMain hReadCharge)

end ResolutionPush.BalancedCNFComposition
