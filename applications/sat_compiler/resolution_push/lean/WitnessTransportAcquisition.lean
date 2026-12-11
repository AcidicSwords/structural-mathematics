import PvsNP.SAT.BinaryEncoding
import Init.Data.List.OfFn

/-!
# Requested directional witness transport retains SAT

For an arbitrary source CNF `F`, `guardedSource F` is the actual CNF
`⋀ C ∈ F, (¬b ∨ C)` over a fresh branch atom `b`. Its false branch is
unconditionally satisfiable. Its true branch is exactly `F`.

A total map transporting every false-branch witness to the true branch exists
iff `F` is satisfiable. On every positive instance a constant map suffices;
over `Fin n` it has a code consisting of exactly `n` Boolean values. Thus
small existential representations do not by themselves supply an acquisition
algorithm. The transformation adds one literal per source clause.

This is a theorem about an arbitrarily requested direction. A solver is not
required to perform this direction: it can retain the easy false branch.
Nothing here establishes an unrestricted deterministic-time lower bound.
-/

namespace ResolutionPush.WitnessTransportAcquisition

open PvsNP.CNF

variable {V : Type}

/-- The fresh atom is `none`; original source atoms become `some v`. -/
def guardedSource (F : Formula V) : Formula (Option V) :=
  guard [.pos none] (mapAtoms some F)

/-- Extend a source assignment by the fresh branch value. -/
def extend (branch : Bool) (x : V → Bool) : Option V → Bool
  | none => branch
  | some v => x v

@[simp] theorem extend_none (branch : Bool) (x : V → Bool) :
    extend branch x none = branch := rfl

@[simp] theorem extend_some (branch : Bool) (x : V → Bool) (v : V) :
    extend branch x (some v) = x v := rfl

/-- Exact semantics, including both branch values and every source formula. -/
theorem guardedSource_sat (F : Formula V) (branch : Bool) (x : V → Bool) :
    Sat (extend branch x) (guardedSource F) ↔ (branch = true → Sat x F) := by
  rw [guardedSource, sat_guard, sat_mapAtoms]
  simp [extend, Function.comp_def]

/-- Every assignment to the original atoms extends through the false branch. -/
theorem false_fiber_sat (F : Formula V) (x : V → Bool) :
    Sat (extend false x) (guardedSource F) := by
  exact (guardedSource_sat F false x).mpr (by simp)

/-- The true branch is exactly the original source relation. -/
theorem true_fiber_sat_iff (F : Formula V) (x : V → Bool) :
    Sat (extend true x) (guardedSource F) ↔ Sat x F := by
  simpa using guardedSource_sat F true x

/-- This source itself is always satisfiable, even when `F` is not. -/
theorem guardedSource_satisfiable (F : Formula V) :
    Satisfiable (guardedSource F) :=
  ⟨extend false (fun _ => false), false_fiber_sat F _⟩

/-- A specifically requested false-to-true witness transport. -/
def Transports (F : Formula V) (repair : (V → Bool) → (V → Bool)) : Prop :=
  ∀ x, Sat (extend false x) (guardedSource F) →
    Sat (extend true (repair x)) (guardedSource F)

/-- Since the input fiber is universal, transport means outputting source witnesses. -/
theorem transports_iff (F : Formula V) (repair : (V → Bool) → (V → Bool)) :
    Transports F repair ↔ ∀ x, Sat (repair x) F := by
  constructor
  · intro h x
    exact (true_fiber_sat_iff F (repair x)).mp (h x (false_fiber_sat F x))
  · intro h x _
    exact (true_fiber_sat_iff F (repair x)).mpr (h x)

/-- A constant transport has a particularly small representation. -/
def constantRepair (w : V → Bool) : (V → Bool) → (V → Bool) := fun _ => w

/-- A supplied constant transport is valid exactly when its stored word satisfies `F`. -/
theorem constant_transport_iff (F : Formula V) (w : V → Bool) :
    Transports F (constantRepair w) ↔ Sat w F := by
  rw [transports_iff]
  constructor
  · intro h
    exact h (fun _ => false)
  · intro h _
    exact h

/-- Exact acquisition obstruction: deciding existence of this requested map decides SAT. -/
theorem transport_exists_iff_sat (F : Formula V) :
    (∃ repair, Transports F repair) ↔ Satisfiable F := by
  constructor
  · rintro ⟨repair, hrepair⟩
    exact ⟨repair (fun _ => false), (transports_iff F repair).mp hrepair _⟩
  · rintro ⟨w, hw⟩
    exact ⟨constantRepair w, (constant_transport_iff F w).mpr hw⟩

/-- The implication already holds for the subclass of constant maps. -/
theorem constant_transport_exists_iff_sat (F : Formula V) :
    (∃ w, Transports F (constantRepair w)) ↔ Satisfiable F := by
  simp only [constant_transport_iff, Satisfiable]

/-- Guarding leaves the number of clauses unchanged. -/
theorem guardedSource_length (F : Formula V) :
    (guardedSource F).length = F.length := by
  simp [guardedSource, PvsNP.CNF.guard, mapAtoms]

/-- Guarding contributes exactly one literal occurrence per source clause. -/
theorem guardedSource_size (F : Formula V) :
    size (guardedSource F) = size F + F.length := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    change size ((.neg none :: c.map (Literal.map some)) :: guardedSource F) =
      size (c :: F) + (c :: F).length
    simp only [size_cons, List.length_cons, List.length_map, ih]
    omega

/-- The actual source-size growth is at most a factor of two. -/
theorem guardedSource_size_le (F : Formula V) :
    size (guardedSource F) ≤ 2 * size F := by
  rw [guardedSource_size]
  have h := length_le_size F
  omega

/-- Serialize a constant transport by its output word. -/
def constantCode {n : Nat} (w : Fin n → Bool) : List Bool := List.ofFn w

theorem constantCode_length {n : Nat} (w : Fin n → Bool) :
    (constantCode w).length = n := by
  simp [constantCode]

/-- Reading the stored output word recovers the corresponding constant map. -/
def decodeCode {n : Nat} (word : List Bool) (hLength : word.length = n) : Fin n → Bool :=
  fun i => word[i.val]'(by have hi := i.isLt; omega)

theorem decode_constantCode {n : Nat} (w : Fin n → Bool) :
    decodeCode (constantCode w) (constantCode_length w) = w := by
  funext i
  simp [decodeCode, constantCode]

theorem decoded_constant_transport_iff {n : Nat} (F : Formula (Fin n))
    (word : List Bool) (hLength : word.length = n) :
    Transports F (constantRepair (decodeCode word hLength)) ↔
      Sat (decodeCode word hLength) F :=
  constant_transport_iff F _

/-- Every positive instance has a valid constant transport with an `n`-bit code. -/
theorem sat_iff_n_bit_constant_transport {n : Nat} (F : Formula (Fin n)) :
    Satisfiable F ↔ ∃ w, Transports F (constantRepair w) ∧
      (constantCode w).length = n := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, (constant_transport_iff F w).mpr hw, constantCode_length w⟩
  · rintro ⟨w, hw, _⟩
    exact ⟨w, (constant_transport_iff F w).mp hw⟩

/-- A finite negative control: an empty original clause forbids the requested direction. -/
theorem empty_clause_has_no_transport :
    ¬ ∃ repair, Transports ([[]] : Formula Unit) repair := by
  rw [transport_exists_iff_sat]
  simp [Satisfiable]

namespace Binary

open PvsNP.CNFCode

/-- An actual binary-encodable source uses atom zero as the fresh branch. -/
def source (F : Formula Nat) : Formula Nat :=
  PvsNP.CNF.guard [.pos 0] (mapAtoms Nat.succ F)

def extendNat (branch : Bool) (x : Nat → Bool) : Nat → Bool
  | 0 => branch
  | v + 1 => x v

theorem source_sat (F : Formula Nat) (branch : Bool) (x : Nat → Bool) :
    Sat (extendNat branch x) (source F) ↔ (branch = true → Sat x F) := by
  rw [source, sat_guard, sat_mapAtoms]
  simp [extendNat, Function.comp_def]

/-- The fresh-zero implementation realizes the same two exact fibers. -/
theorem source_sat_iff_guardedSource (F : Formula Nat) (branch : Bool) (x : Nat → Bool) :
    Sat (extendNat branch x) (source F) ↔ Sat (extend branch x) (guardedSource F) := by
  rw [source_sat, guardedSource_sat]

theorem source_transport_exists_iff_sat (F : Formula Nat) :
    (∃ repair : (Nat → Bool) → (Nat → Bool),
      ∀ x, Sat (extendNat false x) (source F) →
        Sat (extendNat true (repair x)) (source F)) ↔ Satisfiable F := by
  simp only [source_sat_iff_guardedSource]
  exact transport_exists_iff_sat F

theorem shifted_literal_code_length (l : Literal Nat) :
    (encodeLiteral (l.map Nat.succ)).length = (encodeLiteral l).length + 1 := by
  cases l <;> simp [Literal.map, length_encodeLiteral, literalIndex]

theorem shifted_clause_code_length (c : Clause Nat) :
    (encodeClause (c.map (Literal.map Nat.succ))).length =
      (encodeClause c).length + c.length := by
  induction c with
  | nil => simp
  | cons l c ih =>
    rw [List.map_cons, encodeClause_cons, encodeClause_cons]
    simp only [List.length_cons, List.length_append, shifted_literal_code_length, ih]
    omega

/-- Exact bit length in the project's actual binary CNF language. -/
theorem source_code_length (F : Formula Nat) :
    (encode (source F)).length = (encode F).length + size F + 2 * F.length := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    change (encode ((.neg 0 :: c.map (Literal.map Nat.succ)) :: source F)).length =
      (encode (c :: F)).length + size (c :: F) + 2 * (c :: F).length
    rw [encode_cons, encode_cons, encodeClause_cons]
    simp only [List.length_cons, List.length_append, shifted_clause_code_length, ih,
      size_cons, length_encodeLiteral, literalIndex]
    omega

theorem clause_length_le_code_length (c : Clause Nat) :
    c.length + 1 ≤ (encodeClause c).length := by
  induction c with
  | nil => exact Nat.le_refl _
  | cons l c ih =>
    rw [encodeClause_cons]
    simp only [List.length_cons, List.length_append, length_encodeLiteral]
    omega

theorem source_size_le_code_length (F : Formula Nat) : size F + 1 ≤ (encode F).length := by
  induction F with
  | nil => exact Nat.le_refl _
  | cons c F ih =>
    rw [encode_cons]
    have hc := clause_length_le_code_length c
    simp only [List.length_cons, List.length_append, size_cons]
    omega

/-- The source-to-source map has linear output length over the binary alphabet. -/
theorem source_code_length_le (F : Formula Nat) :
    (encode (source F)).length ≤ 4 * (encode F).length := by
  rw [source_code_length]
  have hSize := source_size_le_code_length F
  have hClauses := length_le_size F
  omega

end Binary

end ResolutionPush.WitnessTransportAcquisition
