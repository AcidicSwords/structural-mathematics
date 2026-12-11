import ContextualZero

/-!
Sparse distinguishing continuations are not merely arbitrary dense dual tables.
This construction uses one arbitrary weighted four-vertex path, an EQ4 fanout,
and at most two pin/transport cells per boundary bit. Every internal physical
pair is summed independently. Graph allocation remains separate from this
explicit tensor construction, as in the existing source network.
-/
namespace ResolutionNext.SparseContinuation

open SignedMatchingEscape (partition)
open SignedClauseGadgets
open SignedTensorAssembly
open scoped BigOperators

def unaryWeight (a b : ℚ) (u v : Nat) : ℚ :=
  edge 0 2 a u v + edge 2 3 b u v + edge 3 1 1 u v

theorem unaryWeight_symmetric (a b : ℚ) (u v : Nat) :
    unaryWeight a b u v = unaryWeight a b v u := by
  simp only [unaryWeight, edge_symmetric]

/-- Two boundary vertices 0,1 and internal vertices 2,3. The graph is a
four-vertex path (zero weighted edges may be absent). -/
def unarySignature (a b : ℚ) (u v : Bool) : ℚ :=
  partition (unaryWeight a b) (port 0 u ++ port 1 v ++ [2, 3])

theorem unary_signature_exact (a b : ℚ) (u v : Bool) :
    unarySignature a b u v = if u = v then (if u then b else a) else 0 := by
  cases u <;> cases v <;>
    simp [unarySignature, port, partition, unaryWeight, edge, List.erase]

theorem unary_vertices_nodup (u v : Bool) :
    (port 0 u ++ port 1 v ++ [2,3]).Nodup := by
  cases u <;> cases v <;> decide

def pin (s : Bool) (u v : Bool) : ℚ :=
  unarySignature (if s then 0 else 1) (if s then 1 else 0) u v

theorem pin_exact (s u v : Bool) :
    pin s u v = if (u,v) = (s,s) then 1 else 0 := by
  cases s <;> cases u <;> cases v <;> simp [pin, unary_signature_exact]

/-- When both desired outputs agree, close the unused copy pair by EQ2 and
attach a pin; otherwise transport each physical port by EQ2 or NEQ2. -/
def selectorCell (s t : Bool) (w x : Bool × Bool) : ℚ :=
  if s = t then eq2Signature w.1 w.2 * pin s x.1 x.2
  else literalWire s w.1 x.1 * literalWire s w.2 x.2

theorem selectorCell_paired (s t q : Bool) (x : Bool × Bool) :
    selectorCell s t (q,q) x =
      if x = (if q then (t,t) else (s,s)) then 1 else 0 := by
  rcases x with ⟨u,v⟩
  cases s <;> cases t <;> cases q <;> cases u <;> cases v <;>
    simp [selectorCell, literalWire, eq2_exact, neq2_exact, pin_exact]

variable {I : Type*} [Fintype I] [DecidableEq I]

def paired (s : I → Bool) : I → Bool × Bool := fun i => (s i, s i)

theorem paired_injective : Function.Injective (paired (I := I)) := by
  intro s t h
  funext i
  exact congrArg Prod.fst (congrFun h i)

noncomputable def selectorReceiver (s t : I → Bool)
    (x w : I → Bool × Bool) : ℚ := ∏ i, selectorCell (s i) (t i) (w i) (x i)

theorem selectorReceiver_paired (s t : I → Bool) (x : I → Bool × Bool) (q : Bool) :
    selectorReceiver s t x (fun _ => (q,q)) =
      if x = (if q then paired t else paired s) then 1 else 0 := by
  classical
  unfold selectorReceiver
  simp only [selectorCell_paired]
  by_cases h : x = (if q then paired t else paired s)
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro i hi
    apply ite_eq_left
    rw [h]
    cases q <;> rfl
  · rw [ite_eq_right h]
    have hi : ∃ i, x i ≠ (if q then (t i,t i) else (s i,s i)) := by
      by_contra hh
      apply h
      funext i
      have h' := not_exists.mp hh i
      cases q <;> simpa [paired] using h'
    obtain ⟨i, hi⟩ := hi
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

theorem fanout_all_eliminate (q : Bool) (r : (I → Bool × Bool) → ℚ) :
    (∑ w : I → Bool × Bool,
      fanout q q (Finset.univ.toList.map w) * r w) = r (fun _ => (q,q)) := by
  classical
  simp only [fanout_on_set, Finset.mem_univ, forall_const]
  have hh (w : I → Bool × Bool) : (∀ i, w i = (q,q)) ↔ w = (fun _ => (q,q)) :=
    funext_iff.symm
  simp only [hh]
  simp

/-- All selector anchor and fanout ports are independent physical bits. -/
noncomputable def selectorNetwork (s t : I → Bool) (a b : ℚ)
    (x : I → Bool × Bool) : ℚ :=
  ∑ u : Bool, ∑ v : Bool, unarySignature a b u v *
    (∑ w : I → Bool × Bool,
      fanout u v (Finset.univ.toList.map w) * selectorReceiver s t x w)

/-- Compact physical-port realization of a two-point signed continuation,
including the coincident-point and empty-boundary cases. -/
theorem selectorNetwork_exact (s t : I → Bool) (a b : ℚ)
    (x : I → Bool × Bool) :
    selectorNetwork s t a b x =
      (if x = paired s then a else 0) + (if x = paired t then b else 0) := by
  classical
  simp only [selectorNetwork, Fintype.sum_bool, unary_signature_exact]
  norm_num only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, zero_mul,
    add_zero, zero_add]
  rw [fanout_all_eliminate, fanout_all_eliminate]
  simp only [selectorReceiver_paired, Bool.false_eq_true, ite_false, ite_true]
  split_ifs <;> ring

/-- On logical boundary assignments, this is exactly the sparse test used
in the projective classification theorem. -/
theorem selectorNetwork_is_pairProbe (s t x : I → Bool) (a b : ℚ) :
    selectorNetwork s t a b (paired x) =
      ContextualZero.pairProbe s t a b x := by
  rw [selectorNetwork_exact]
  simp only [ContextualZero.pairProbe, ContextualZero.point,
    (paired_injective (I := I)).eq_iff]

/-- Requiring correct zero answers for this concrete selector family already
forces projective equality of complete logical signatures. -/
theorem selector_contexts_force_projective (f g : (I → Bool) → ℚ)
    (h : ∀ s t a b,
      (∑ x, f x * selectorNetwork s t a b (paired x)) = 0 ↔
      (∑ x, g x * selectorNetwork s t a b (paired x)) = 0) :
    ContextualZero.ProjectivelyEqual f g := by
  apply ContextualZero.paired_tests_force_projective
  intro s t a b
  simpa only [selectorNetwork_is_pairProbe, ContextualZero.pairing] using h s t a b

/-- Structural budget: one EQ4 per copied bit, one EQ2 chain end, one weighted
unary cell, and two pin/transport cells per bit. No contraction-time claim. -/
def selectorCells (n : Nat) : Nat := n + 1 + 1 + 2*n

theorem selector_cell_budget (n : Nat) : selectorCells n = 3*n + 2 := by
  unfold selectorCells
  omega

end ResolutionNext.SparseContinuation
