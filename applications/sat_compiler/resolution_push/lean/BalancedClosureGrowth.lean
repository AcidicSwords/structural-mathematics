import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas

/-!
# Exact balanced composition and the growth needed for a polynomial total bound

Constant-factor additive representation growth, together with polynomial local
work and polynomial final readout, suffices for polynomial total charged work
along a balanced tree. Merely polynomial output growth per merge does not:
multiplying two child sizes yields size `2^(2^h)` from `2^h` leaves of size two.

The work measure below explicitly includes every leaf acquisition and every
join. It is an abstract charged computation, not an unproved realization by a
Turing machine. To use the theorem for P versus NP one must instantiate its
operations uniformly on all source instances, justify their charges by actual
machine runs, and provide the exact final readout with its stated cost.
-/

namespace ResolutionPush.BalancedClosureGrowth

/-- A fully balanced binary tree, indexed by its height. -/
inductive Tree (A : Type) : Nat → Type where
  | leaf : A → Tree A 0
  | node {h : Nat} : Tree A h → Tree A h → Tree A (h + 1)

variable {A R X : Type}

def compile (acquire : A → R) (join : R → R → R) : {h : Nat} → Tree A h → R
  | _, .leaf a => acquire a
  | _, .node l r => join (compile acquire join l) (compile acquire join r)

def relation (source : A → X → Prop) : {h : Nat} → Tree A h → X → Prop
  | _, .leaf a => source a
  | _, .node l r => fun x => relation source l x ∧ relation source r x

/-- Conjunction is lawful only under the exact semantics of the acquired leaves and joins. -/
theorem compile_exact (acquire : A → R) (join : R → R → R)
    (source : A → X → Prop) (denote : R → X → Prop)
    (hAcquire : ∀ a x, denote (acquire a) x ↔ source a x)
    (hJoin : ∀ a b x, denote (join a b) x ↔ denote a x ∧ denote b x)
    {h : Nat} (t : Tree A h) (x : X) :
    denote (compile acquire join t) x ↔ relation source t x := by
  induction t with
  | leaf a => exact hAcquire a x
  | node l r ihl ihr =>
    exact (hJoin _ _ x).trans (and_congr ihl ihr)

/-- A final existence readout is a separate hypothesis from exact representation. -/
theorem readout_exact (acquire : A → R) (join : R → R → R)
    (source : A → X → Prop) (denote : R → X → Prop) (readout : R → Bool)
    (hAcquire : ∀ a x, denote (acquire a) x ↔ source a x)
    (hJoin : ∀ a b x, denote (join a b) x ↔ denote a x ∧ denote b x)
    (hReadout : ∀ r, readout r = true ↔ ∃ x, denote r x)
    {h : Nat} (t : Tree A h) :
    readout (compile acquire join t) = true ↔ ∃ x, relation source t x := by
  rw [hReadout]
  exact exists_congr fun x => compile_exact acquire join source denote hAcquire hJoin t x

def nodeCount : {h : Nat} → Tree A h → Nat
  | _, .leaf _ => 1
  | _, .node l r => nodeCount l + nodeCount r + 1

theorem nodeCount_exact {h : Nat} (t : Tree A h) :
    nodeCount t + 1 = 2 ^ (h + 1) := by
  induction t with
  | leaf a => rfl
  | @node h l r ihl ihr =>
    simp only [nodeCount, Nat.pow_succ]
    rw [Nat.pow_succ] at ihl ihr
    omega

/-- `weight` may be instantiated as encoded size plus one. -/
theorem compile_weight (acquire : A → R) (join : R → R → R) (weight : R → Nat)
    (S c : Nat) (hAcquire : ∀ a, weight (acquire a) ≤ S)
    (hJoin : ∀ a b, weight (join a b) ≤ c * (weight a + weight b))
    {h : Nat} (t : Tree A h) :
    weight (compile acquire join t) ≤ S * (2 * c) ^ h := by
  induction t with
  | leaf a => simpa [compile] using hAcquire a
  | @node h l r ihl ihr =>
    calc
      weight (compile acquire join (.node l r))
          ≤ c * (weight (compile acquire join l) + weight (compile acquire join r)) :=
        hJoin _ _
      _ ≤ c * (S * (2 * c) ^ h + S * (2 * c) ^ h) :=
        Nat.mul_le_mul_left c (Nat.add_le_add ihl ihr)
      _ = S * (2 * c) ^ (h + 1) := by
        simp [Nat.pow_succ, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm,
          Nat.mul_assoc, Nat.two_mul]

/-- A fixed factor at each logarithmic level becomes a fixed polynomial exponent. -/
theorem compile_weight_polynomial (acquire : A → R) (join : R → R → R)
    (weight : R → Nat) (S c d : Nat)
    (hAcquire : ∀ a, weight (acquire a) ≤ S)
    (hJoin : ∀ a b, weight (join a b) ≤ c * (weight a + weight b))
    (hFactor : 2 * c ≤ 2 ^ d) {h : Nat} (t : Tree A h) :
    weight (compile acquire join t) ≤ S * (2 ^ h) ^ d := by
  calc
    weight (compile acquire join t) ≤ S * (2 * c) ^ h :=
      compile_weight acquire join weight S c hAcquire hJoin t
    _ ≤ S * (2 ^ d) ^ h := Nat.mul_le_mul_left S (Nat.pow_le_pow_left hFactor h)
    _ = S * (2 ^ h) ^ d := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm d h]

/-- Charge every acquisition and every join once. -/
def work (acquire : A → R) (join : R → R → R)
    (acquireCost : A → Nat) (joinCost : R → R → Nat) : {h : Nat} → Tree A h → Nat
  | _, .leaf a => acquireCost a
  | _, .node l r => work acquire join acquireCost joinCost l +
      work acquire join acquireCost joinCost r +
      joinCost (compile acquire join l) (compile acquire join r)

/-- The global cost is bounded using the actual largest intermediate size. -/
theorem work_bound (acquire : A → R) (join : R → R → R)
    (weight : R → Nat) (acquireCost : A → Nat) (joinCost : R → R → Nat)
    (S c d A₀ K e : Nat)
    (hAcquire : ∀ a, weight (acquire a) ≤ S)
    (hJoin : ∀ a b, weight (join a b) ≤ c * (weight a + weight b))
    (hFactor : 2 * c ≤ 2 ^ d)
    (hAcquireCost : ∀ a, acquireCost a ≤ A₀)
    (hJoinCost : ∀ a b, joinCost a b ≤ K * (weight a + weight b) ^ e)
    {h : Nat} (t : Tree A h) (H : Nat) (hHeight : h ≤ H) :
    work acquire join acquireCost joinCost t ≤
      nodeCount t * (A₀ + K * (2 * (S * (2 ^ H) ^ d)) ^ e) := by
  induction t with
  | leaf a =>
    simpa [work, nodeCount] using
      Nat.le_trans (hAcquireCost a) (Nat.le_add_right A₀ _)
  | @node h l r ihl ihr =>
    have hSub : h ≤ H := by omega
    have hGrow : S * (2 ^ h) ^ d ≤ S * (2 ^ H) ^ d :=
      Nat.mul_le_mul_left S (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hSub) d)
    have hLeft : weight (compile acquire join l) ≤ S * (2 ^ H) ^ d :=
      Nat.le_trans (compile_weight_polynomial acquire join weight S c d
        hAcquire hJoin hFactor l) hGrow
    have hRight : weight (compile acquire join r) ≤ S * (2 ^ H) ^ d :=
      Nat.le_trans (compile_weight_polynomial acquire join weight S c d
        hAcquire hJoin hFactor r) hGrow
    have hSum : weight (compile acquire join l) + weight (compile acquire join r) ≤
        2 * (S * (2 ^ H) ^ d) := by omega
    have hCost : joinCost (compile acquire join l) (compile acquire join r) ≤
        K * (2 * (S * (2 ^ H) ^ d)) ^ e :=
      Nat.le_trans (hJoinCost _ _) (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hSum e))
    have hBoth := Nat.add_le_add (ihl hSub) (ihr hSub)
    have hFinal := Nat.add_le_add hBoth hCost
    simp only [work, nodeCount]
    calc
      _ ≤ nodeCount l * (A₀ + K * (2 * (S * (2 ^ H) ^ d)) ^ e) +
          nodeCount r * (A₀ + K * (2 * (S * (2 ^ H) ^ d)) ^ e) +
          K * (2 * (S * (2 ^ H) ^ d)) ^ e := hFinal
      _ ≤ (nodeCount l + nodeCount r + 1) *
          (A₀ + K * (2 * (S * (2 ^ H) ^ d)) ^ e) := by
        simp only [Nat.add_mul, Nat.one_mul]
        omega

/-- An explicit polynomial bound in the number `2^h` of leaves. -/
theorem total_work_polynomial_bound (acquire : A → R) (join : R → R → R)
    (weight : R → Nat) (acquireCost : A → Nat) (joinCost : R → R → Nat)
    (readoutCost : R → Nat) (S c d A₀ K e L f : Nat)
    (hAcquire : ∀ a, weight (acquire a) ≤ S)
    (hJoin : ∀ a b, weight (join a b) ≤ c * (weight a + weight b))
    (hFactor : 2 * c ≤ 2 ^ d)
    (hAcquireCost : ∀ a, acquireCost a ≤ A₀)
    (hJoinCost : ∀ a b, joinCost a b ≤ K * (weight a + weight b) ^ e)
    (hReadoutCost : ∀ r, readoutCost r ≤ L * weight r ^ f)
    {h : Nat} (t : Tree A h) :
    work acquire join acquireCost joinCost t + readoutCost (compile acquire join t) ≤
      (2 * 2 ^ h) * (A₀ + K * (2 * (S * (2 ^ h) ^ d)) ^ e) +
        L * (S * (2 ^ h) ^ d) ^ f := by
  have hW := work_bound acquire join weight acquireCost joinCost S c d A₀ K e
    hAcquire hJoin hFactor hAcquireCost hJoinCost t h (Nat.le_refl h)
  have hNodes : nodeCount t ≤ 2 * 2 ^ h := by
    have hN := nodeCount_exact t
    rw [Nat.pow_succ, Nat.mul_comm] at hN
    omega
  have hWB := Nat.le_trans hW (Nat.mul_le_mul_right _ hNodes)
  have hRead := Nat.le_trans (hReadoutCost _) (Nat.mul_le_mul_left L
    (Nat.pow_le_pow_left (compile_weight_polynomial acquire join weight S c d
      hAcquire hJoin hFactor t) f))
  exact Nat.add_le_add hWB hRead

/-- The quadratic local growth recurrence that defeats a naive balanced-tree argument. -/
def productGrowth : Nat → Nat
  | 0 => 2
  | h + 1 => productGrowth h * productGrowth h

theorem productGrowth_exact (h : Nat) : productGrowth h = 2 ^ (2 ^ h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [productGrowth, ih, Nat.pow_succ]
    rw [← Nat.pow_add]
    congr 1
    omega

/-- Each local merge has a degree-two upper bound; that condition alone is insufficient. -/
theorem product_merge_is_locally_quadratic (a b : Nat) :
    a * b ≤ (a + b) ^ 2 := by
  have h := Nat.mul_le_mul (Nat.le_add_right a b) (Nat.le_add_left b a)
  simpa [Nat.pow_succ, Nat.mul_one] using h

/-- Materialize the Cartesian product of two Boolean-word tables. -/
def productTable (left right : List (List Bool)) : List (List Bool) :=
  left.flatMap fun x => right.map fun y => x ++ y

theorem productTable_length (left right : List (List Bool)) :
    (productTable left right).length = left.length * right.length := by
  induction left with
  | nil => simp [productTable]
  | cons x xs ih =>
    change ((right.map fun y => x ++ y) ++ productTable xs right).length =
      (x :: xs).length * right.length
    rw [List.length_append, List.length_map, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

/-- The actual rows of the full assignment table for `2^h` free Boolean coordinates. -/
def fullAssignmentTable : Nat → List (List Bool)
  | 0 => [[false], [true]]
  | h + 1 => productTable (fullAssignmentTable h) (fullAssignmentTable h)

/-- Exponential growth is in materialized list entries, not a binary integer's numeric value. -/
theorem fullAssignmentTable_length (h : Nat) :
    (fullAssignmentTable h).length = 2 ^ (2 ^ h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [fullAssignmentTable, productTable_length, ih, ← Nat.pow_add, Nat.pow_succ]
    congr 1
    omega

theorem fullAssignmentTable_row_length {h : Nat} {row : List Bool}
    (hrow : row ∈ fullAssignmentTable h) : row.length = 2 ^ h := by
  induction h generalizing row with
  | zero =>
    simp only [fullAssignmentTable, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl <;> rfl
  | succ h ih =>
    simp only [fullAssignmentTable, productTable, List.mem_flatMap, List.mem_map] at hrow
    obtain ⟨left, hleft, right, hright, rfl⟩ := hrow
    simp only [List.length_append, ih hleft, ih hright, Nat.pow_succ]
    omega

end ResolutionPush.BalancedClosureGrowth
