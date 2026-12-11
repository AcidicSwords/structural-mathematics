import BlockResidualCount
import Init.Data.Vector.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin

/-!
The residual is acquired as a factored arithmetic expression, not a table over
all boundary assignments. Its tree has exactly 2|E|+4n+2 nodes. Acquisition
visits n|E| incidence entries in the stated simple table-building algorithm.
-/

namespace CompatibilityPush.BlockResidual

open PvsNP.CNF

variable {n : Nat} {V : Type}

def neighbors : List (Fin n × V) → Fin n → List V
  | [], _ => []
  | e :: edges, a =>
      if e.1 = a then e.2 :: neighbors edges a else neighbors edges a

theorem mem_neighbors (edges : List (Fin n × V)) (a : Fin n) (v : V) :
    v ∈ neighbors edges a ↔ (a, v) ∈ edges := by
  induction edges with
  | nil => simp [neighbors]
  | cons e edges ih =>
    obtain ⟨b, w⟩ := e
    by_cases h : b = a
    · subst b
      simp [neighbors, ih]
    · simp [neighbors, h, ih, Ne.symm h]

def availableIn (ns : List V) (outside : V → Bool) : Bool := ns.all (fun v => !(outside v))

theorem availableIn_correct (edges : List (Fin n × V)) (a : Fin n) (outside : V → Bool) :
    availableIn (neighbors edges a) outside = true ↔ Allowed edges outside a := by
  simp only [availableIn, List.all_eq_true, Bool.not_eq_true', mem_neighbors, Allowed]
  constructor
  · intro h e he hea
    obtain ⟨b, v⟩ := e
    change b = a at hea
    subst b
    exact h v he
  · intro h v hv
    exact h (a, v) hv rfl

theorem availableIn_eq (edges : List (Fin n × V)) (a : Fin n) (outside : V → Bool) :
    availableIn (neighbors edges a) outside = allowedCheck edges outside a := by
  apply Bool.eq_iff_iff.mpr
  exact (availableIn_correct edges a outside).trans (allowedCheck_correct edges outside a).symm

theorem total_neighbor_entries (edges : List (Fin n × V)) :
    (∑ a : Fin n, (neighbors edges a).length) = edges.length := by
  induction edges with
  | nil => simp [neighbors]
  | cons e edges ih =>
    obtain ⟨b, v⟩ := e
    have h (a : Fin n) : (neighbors ((b, v) :: edges) a).length =
        (neighbors edges a).length + if a = b then 1 else 0 := by
      by_cases ha : a = b
      · subst a; simp [neighbors]
      · simp [neighbors, ha, Ne.symm ha]
    simp only [h, Finset.sum_add_distrib, ih, List.length_cons]
    simp

def acquire (edges : List (Fin n × V)) : Vector (List V) n := Vector.ofFn (neighbors edges)

theorem acquire_get (edges : List (Fin n × V)) (a : Fin n) :
    (acquire edges).get a = neighbors edges a := by
  simp [acquire, Vector.get]
  congr 1

theorem acquired_payload (edges : List (Fin n × V)) :
    (∑ a : Fin n, ((acquire edges).get a).length) = edges.length := by
  simp only [acquire_get, total_neighbor_entries]

def neighborsCounted : List (Fin n × V) → Fin n → List V × Nat
  | [], _ => ([], 0)
  | e :: edges, a =>
      let t := neighborsCounted edges a
      (if e.1 = a then e.2 :: t.1 else t.1, t.2 + 1)

theorem neighborsCounted_value (edges : List (Fin n × V)) (a : Fin n) :
    (neighborsCounted edges a).1 = neighbors edges a := by
  induction edges with
  | nil => rfl
  | cons e edges ih => simp [neighborsCounted, neighbors, ih]

theorem neighborsCounted_visits (edges : List (Fin n × V)) (a : Fin n) :
    (neighborsCounted edges a).2 = edges.length := by
  induction edges with
  | nil => rfl
  | cons e edges ih => simp [neighborsCounted, ih]

theorem acquire_visit_budget (edges : List (Fin n × V)) :
    (∑ a : Fin n, (neighborsCounted edges a).2) = n * edges.length := by
  simp [neighborsCounted_visits]

inductive Expr (V : Type) where
  | one
  | negAtom (v : V)
  | add (left right : Expr V)
  | mul (left right : Expr V)
  | pred (child : Expr V)

def Expr.eval (outside : V → Bool) : Expr V → Nat
  | .one => 1
  | .negAtom v => if outside v then 0 else 1
  | .add a b => a.eval outside + b.eval outside
  | .mul a b => a.eval outside * b.eval outside
  | .pred a => a.eval outside - 1

def Expr.nodes : Expr V → Nat
  | .one => 1
  | .negAtom _ => 1
  | .add a b => a.nodes + b.nodes + 1
  | .mul a b => a.nodes + b.nodes + 1
  | .pred a => a.nodes + 1

def negativeProduct : List V → Expr V
  | [] => .one
  | v :: ns => .mul (.negAtom v) (negativeProduct ns)

def optionFactor (ns : List V) : Expr V := .add .one (negativeProduct ns)

def optionProduct : List (List V) → Expr V
  | [] => .one
  | ns :: rest => .mul (optionFactor ns) (optionProduct rest)

def compileResidual (edges : List (Fin n × V)) : Expr V :=
  .pred (optionProduct ((List.finRange n).map fun a => (acquire edges).get a))

theorem negativeProduct_eval (ns : List V) (outside : V → Bool) :
    (negativeProduct ns).eval outside = if availableIn ns outside then 1 else 0 := by
  induction ns with
  | nil => rfl
  | cons v ns ih =>
    simp only [availableIn] at ih
    cases hv : outside v <;> simp [negativeProduct, Expr.eval, availableIn, hv, ih]

theorem optionFactor_eval (ns : List V) (outside : V → Bool) :
    (optionFactor ns).eval outside = if availableIn ns outside then 2 else 1 := by
  rw [optionFactor, Expr.eval, Expr.eval, negativeProduct_eval]
  cases availableIn ns outside <;> rfl

theorem optionProduct_eval (ns : List (List V)) (outside : V → Bool) :
    (optionProduct ns).eval outside =
      (ns.map (fun s => if availableIn s outside then 2 else 1)).prod := by
  induction ns with
  | nil => rfl
  | cons s ns ih => simp [optionProduct, Expr.eval, optionFactor_eval, ih]

theorem compileResidual_eval (edges : List (Fin n × V)) (outside : V → Bool) :
    (compileResidual edges).eval outside = residualCount edges outside := by
  rw [compileResidual, Expr.eval, optionProduct_eval]
  simp only [List.map_map, Function.comp_def, acquire_get, availableIn_eq]
  rw [← List.ofFn_eq_map, List.prod_ofFn]
  exact arithmeticFactor_correct edges outside

theorem negativeProduct_nodes (ns : List V) : (negativeProduct ns).nodes = 2 * ns.length + 1 := by
  induction ns with
  | nil => rfl
  | cons v ns ih => simp [negativeProduct, Expr.nodes, ih]; omega

theorem optionProduct_nodes (ns : List (List V)) :
    (optionProduct ns).nodes = 2 * (ns.map List.length).sum + 4 * ns.length + 1 := by
  induction ns with
  | nil => rfl
  | cons s ns ih =>
    simp only [optionProduct, Expr.nodes, optionFactor, negativeProduct_nodes, ih,
      List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem compileResidual_nodes (edges : List (Fin n × V)) :
    (compileResidual edges).nodes = 2 * edges.length + 4 * n + 2 := by
  rw [compileResidual, Expr.nodes, optionProduct_nodes]
  simp only [List.map_map, Function.comp_def, acquire_get, List.length_map, List.length_finRange]
  rw [← List.ofFn_eq_map, List.sum_ofFn, total_neighbor_entries]

theorem compileResidual_nodes_le_source (edges : List (Fin n × V)) :
    (compileResidual edges).nodes ≤ 4 * size (fragment edges) := by
  rw [compileResidual_nodes, fragment_size]
  omega

theorem projected_source_exact (F : Formula V) (edges : List (Fin n × V)) (outside : V → Bool) :
    (∃ inside, Sat (join inside outside) (source F edges)) ↔
      Sat outside F ∧ 0 < (compileResidual edges).eval outside := by
  rw [compileResidual_eval, source_exists_iff_positive]

end CompatibilityPush.BlockResidual
