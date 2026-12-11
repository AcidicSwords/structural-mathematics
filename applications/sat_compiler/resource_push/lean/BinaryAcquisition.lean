import BinaryImplication

/-!
# Materialized finite Warshall acquisition from the actual source graph

Each update constructs a new vector of m vectors of Boolean cells.  The loop
carries that materialized table, rather than recursively nesting relation
functions.  The schedule theorem counts m³ update cells and m² initial cells;
it is not a claim about Lean evaluation, Python operations, or machine ticks.
-/

namespace ResourcePush.BinaryAcquisition

open UniversalPush

variable {m : Nat}

abbrev Table (m : Nat) := Vector (Vector Bool m) m

def entry (table : Table m) (a b : Fin m) : Bool := (table.get a).get b

def Reach (table : Table m) (a b : Fin m) : Prop := entry table a b = true

instance (table : Table m) : DecidableRel (Reach table) :=
  fun a b => inferInstanceAs (Decidable (entry table a b = true))

def initial (edge : Fin m → Fin m → Prop) [DecidableRel edge] : Table m :=
  Vector.ofFn (fun a => Vector.ofFn (fun b => decide (a = b) || decide (edge a b)))

def update (middle : Fin m) (table : Table m) : Table m :=
  Vector.ofFn (fun a => Vector.ofFn (fun b =>
    entry table a b || (entry table a middle && entry table middle b)))

theorem entry_initial (edge : Fin m → Fin m → Prop) [DecidableRel edge]
    (a b : Fin m) : entry (initial edge) a b =
      (decide (a = b) || decide (edge a b)) := by
  simp only [entry, initial, FiniteEqualityTable.vector_ofFn_get]

theorem entry_update (middle : Fin m) (table : Table m) (a b : Fin m) :
    entry (update middle table) a b =
      (entry table a b || (entry table a middle && entry table middle b)) := by
  simp only [entry, update, FiniteEqualityTable.vector_ofFn_get]

theorem reach_initial (edge : Fin m → Fin m → Prop) [DecidableRel edge]
    (a b : Fin m) : Reach (initial edge) a b ↔ a = b ∨ edge a b := by
  simp only [Reach, entry_initial, Bool.or_eq_true, decide_eq_true_eq]

theorem reach_update (middle : Fin m) (table : Table m) (a b : Fin m) :
    Reach (update middle table) a b ↔
      Reach table a b ∨ (Reach table a middle ∧ Reach table middle b) := by
  simp only [Reach, entry_update, Bool.or_eq_true, Bool.and_eq_true]

def ClosedAt (table : Table m) (middle : Fin m) : Prop :=
  ∀ a b, Reach table a middle → Reach table middle b → Reach table a b

theorem update_preserves_reach (middle : Fin m) (table : Table m) (a b : Fin m)
    (h : Reach table a b) : Reach (update middle table) a b :=
  (reach_update middle table a b).mpr (Or.inl h)

theorem update_closed_self (middle : Fin m) (table : Table m) :
    ClosedAt (update middle table) middle := by
  intro a b ha hb
  have ha' : Reach table a middle := by
    rcases (reach_update middle table a middle).mp ha with h | h
    · exact h
    · exact h.1
  have hb' : Reach table middle b := by
    rcases (reach_update middle table middle b).mp hb with h | h
    · exact h
    · exact h.2
  exact (reach_update middle table a b).mpr (Or.inr ⟨ha', hb'⟩)

/-- Every earlier middle remains closed after the next materialized update. -/
theorem update_preserves_closed (middle old : Fin m) (table : Table m)
    (closed : ClosedAt table old) : ClosedAt (update middle table) old := by
  intro a b ha hb
  rcases (reach_update middle table a old).mp ha with ha | ⟨ha, hmo⟩ <;>
    rcases (reach_update middle table old b).mp hb with hb | ⟨hom, hb⟩
  · exact (reach_update middle table a b).mpr (Or.inl (closed a b ha hb))
  · exact (reach_update middle table a b).mpr (Or.inr ⟨closed a middle ha hom, hb⟩)
  · exact (reach_update middle table a b).mpr (Or.inr ⟨ha, closed middle b hmo hb⟩)
  · exact (reach_update middle table a b).mpr (Or.inr ⟨ha, hb⟩)

def run : List (Fin m) → Table m → Table m
  | [], table => table
  | middle :: rest, table => run rest (update middle table)

theorem run_preserves_reach (middles : List (Fin m)) (table : Table m)
    (a b : Fin m) (h : Reach table a b) : Reach (run middles table) a b := by
  induction middles generalizing table with
  | nil => exact h
  | cons middle rest ih => exact ih _ (update_preserves_reach middle table a b h)

theorem run_preserves_closed (middles : List (Fin m)) (table : Table m)
    (old : Fin m) (closed : ClosedAt table old) : ClosedAt (run middles table) old := by
  induction middles generalizing table with
  | nil => exact closed
  | cons middle rest ih => exact ih _ (update_preserves_closed middle old table closed)

theorem run_closed_of_mem (middles : List (Fin m)) (table : Table m)
    (middle : Fin m) (h : middle ∈ middles) : ClosedAt (run middles table) middle := by
  induction middles generalizing table with
  | nil => simp at h
  | cons first rest ih =>
    rcases List.mem_cons.mp h with h | h
    · subst first
      exact run_preserves_closed rest (update middle table) middle (update_closed_self middle table)
    · exact ih _ h

theorem initial_sound (edge : Fin m → Fin m → Prop) [DecidableRel edge]
    (a b : Fin m) (h : Reach (initial edge) a b) : Relation.ReflTransGen edge a b := by
  rcases (reach_initial edge a b).mp h with h | h
  · subst b
    exact .refl
  · exact Relation.ReflTransGen.single h

theorem update_sound (edge : Fin m → Fin m → Prop)
    (middle : Fin m) (table : Table m)
    (sound : ∀ a b, Reach table a b → Relation.ReflTransGen edge a b)
    (a b : Fin m) (h : Reach (update middle table) a b) :
    Relation.ReflTransGen edge a b := by
  rcases (reach_update middle table a b).mp h with h | ⟨ha, hb⟩
  · exact sound a b h
  · exact (sound a middle ha).trans (sound middle b hb)

theorem run_sound (edge : Fin m → Fin m → Prop) (middles : List (Fin m))
    (table : Table m)
    (sound : ∀ a b, Reach table a b → Relation.ReflTransGen edge a b) :
    ∀ a b, Reach (run middles table) a b → Relation.ReflTransGen edge a b := by
  induction middles generalizing table with
  | nil => exact sound
  | cons middle rest ih => exact ih _ (update_sound edge middle table sound)

def acquire (edge : Fin m → Fin m → Prop) [DecidableRel edge] : Table m :=
  run (List.finRange m) (initial edge)

theorem acquired_reflexive (edge : Fin m → Fin m → Prop) [DecidableRel edge]
    (a : Fin m) : Reach (acquire edge) a a :=
  run_preserves_reach _ _ a a ((reach_initial edge a a).mpr (Or.inl rfl))

theorem acquired_contains (edge : Fin m → Fin m → Prop) [DecidableRel edge]
    (a b : Fin m) (h : edge a b) : Reach (acquire edge) a b :=
  run_preserves_reach _ _ a b ((reach_initial edge a b).mpr (Or.inr h))

theorem acquired_transitive (edge : Fin m → Fin m → Prop) [DecidableRel edge]
    (a b c : Fin m) (hab : Reach (acquire edge) a b) (hbc : Reach (acquire edge) b c) :
    Reach (acquire edge) a c :=
  run_closed_of_mem (List.finRange m) (initial edge) b (List.mem_finRange b) a c hab hbc

theorem acquired_sound (edge : Fin m → Fin m → Prop) [DecidableRel edge]
    (a b : Fin m) (h : Reach (acquire edge) a b) : Relation.ReflTransGen edge a b :=
  run_sound edge (List.finRange m) (initial edge) (initial_sound edge) a b h

theorem acquired_complete (edge : Fin m → Fin m → Prop) [DecidableRel edge]
    (a b : Fin m) (h : Relation.ReflTransGen edge a b) : Reach (acquire edge) a b := by
  induction h with
  | refl => exact acquired_reflexive edge _
  | tail _ hstep ih => exact acquired_transitive edge _ _ _ ih (acquired_contains edge _ _ hstep)

theorem acquired_exact (edge : Fin m → Fin m → Prop) [DecidableRel edge]
    (a b : Fin m) : Reach (acquire edge) a b ↔ Relation.ReflTransGen edge a b :=
  ⟨acquired_sound edge a b, acquired_complete edge a b⟩

open PvsNP.CNF BinaryImplication

variable {n : Nat}

def sourceTable (F : Formula (Fin n)) : Table (2 * n) := acquire (Edge F)

/-- This is constructed from the source; an accepted external table is no
longer a hypothesis of the binary receiver. -/
theorem sourceCertificate (F : Formula (Fin n)) : ClosureCertificate F (Reach (sourceTable F)) where
  reflexive := acquired_reflexive (Edge F)
  transitive := acquired_transitive (Edge F)
  contains := acquired_contains (Edge F)
  sound := acquired_sound (Edge F)

theorem acquired_source_sat_iff (F : Formula (Fin n)) (binary : Binary F) :
    Satisfiable F ↔ [] ∉ F ∧ NoContradiction (Reach (sourceTable F)) literalOpposite :=
  source_sat_iff F _ (sourceCertificate F) binary

def acquiredAssignment (F : Formula (Fin n)) : Fin n → Bool :=
  canonicalAssignment F _ (sourceCertificate F)

theorem acquired_assignment_satisfies (F : Formula (Fin n)) (binary : Binary F)
    (noempty : [] ∉ F)
    (consistent : NoContradiction (Reach (sourceTable F)) literalOpposite) :
    Sat (acquiredAssignment F) F :=
  canonicalAssignment_satisfies F _ (sourceCertificate F) binary noempty consistent

def cellSchedule (m : Nat) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap (fun a => (List.finRange m).map (fun b => (a, b)))

def updateSchedule : List (Fin m) → List (Fin m × Fin m × Fin m)
  | [] => []
  | middle :: rest => (cellSchedule m).map (fun pair => (middle, pair.1, pair.2)) ++
      updateSchedule rest

theorem cellSchedule_length (m : Nat) : (cellSchedule m).length = m * m := by
  simp [cellSchedule, List.length_flatMap]

theorem updateSchedule_length (middles : List (Fin m)) :
    (updateSchedule middles).length = middles.length * (m * m) := by
  induction middles with
  | nil => simp [updateSchedule]
  | cons middle rest ih => simp [updateSchedule, ih, cellSchedule_length, Nat.add_mul, Nat.add_comm]

/-- Exactly m stages, each with m² cells, in the declared materialization
schedule. This does not identify a schedule cell with a machine tick. -/
theorem acquired_update_cells (m : Nat) :
    (updateSchedule (List.finRange m)).length = m ^ 3 := by
  rw [updateSchedule_length]
  simp [pow_succ, Nat.mul_assoc]

theorem acquired_initial_and_update_cells (m : Nat) :
    (cellSchedule m).length + (updateSchedule (List.finRange m)).length = m ^ 2 + m ^ 3 := by
  rw [cellSchedule_length, acquired_update_cells]
  simp [pow_two]

end ResourcePush.BinaryAcquisition
