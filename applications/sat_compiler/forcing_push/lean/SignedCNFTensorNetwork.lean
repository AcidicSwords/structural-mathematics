import SignedFactorNetwork

/-!
# A full-port signed tensor network for every finite CNF

An open three-variable network of concrete matching signatures realizes the
functional OR gate on paired ports.  Crucially, an unpaired output has zero
weight.  Arbitrary clauses are assembled by summing over both independent
output-port bits of each such gate.  The outer source network also sums over
every occurrence port and every transport port.

Thus the final theorem is not restricted to a paired summation domain.  It
is still a tensor contraction theorem; raw graph gluing and the concrete
renaming of every gadget vertex remain separate representation obligations.
-/

namespace SignedCNFTensorNetwork

open SignedClauseGadgets
open SignedTensorAssembly
open SignedFactorNetwork
open scoped BigOperators

noncomputable def openCopyLayer {O : Type*} [Fintype O] [DecidableEq O]
    {n : Nat} (owner : O → Fin n) (ports : Fin n → Bool × Bool)
    (w : O → Bool × Bool) : ℚ :=
  ∏ i : Fin n, fanout (ports i).1 (ports i).2
    (((Finset.univ.filter fun o => owner o = i).toList).map w)

theorem openCopyLayer_zero {O : Type*} [Fintype O] [DecidableEq O]
    {n : Nat} (owner : O → Fin n) (ports : Fin n → Bool × Bool)
    (w : O → Bool × Bool) (i : Fin n) (h : (ports i).1 ≠ (ports i).2) :
    openCopyLayer owner ports w = 0 := by
  classical
  unfold openCopyLayer
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [fanout_exact, h]

noncomputable def openProgram {n m : Nat} (p : Program n m)
    (ports : Fin n → Bool × Bool) : ℚ :=
  ∑ w : Occurrence p → Bool × Bool,
    openCopyLayer (owner p) ports w *
      (∑ v : Occurrence p → Bool × Bool, wireLayer (negated p) w v * receiver p v)

theorem openProgram_paired {n m : Nat} (p : Program n m) (a : Assignment n) :
    openProgram p (fun i => (a i, a i)) = if programEval p a then 1 else 0 := by
  classical
  change (∑ w : Occurrence p → Bool × Bool,
    copyLayer (owner p) a w *
      (∑ v : Occurrence p → Bool × Bool, wireLayer (negated p) w v * receiver p v)) = _
  simp only [wireLayer_eliminate, copyLayer_eliminate, receiver_copied]

theorem openProgram_zero {n m : Nat} (p : Program n m)
    (ports : Fin n → Bool × Bool) (i : Fin n) (h : (ports i).1 ≠ (ports i).2) :
    openProgram p ports = 0 := by
  classical
  unfold openProgram
  apply Finset.sum_eq_zero
  intro w hw
  rw [openCopyLayer_zero (owner p) ports w i h]
  simp

def orProgram : Program 3 3 := ![
  .three ⟨0, false⟩ ⟨1, false⟩ ⟨2, true⟩,
  .two ⟨0, true⟩ ⟨2, false⟩,
  .two ⟨1, true⟩ ⟨2, false⟩]

/-- Six actual external ports, with all internal port assignments contracted
inside the open EQ4/EQ2/NEQ2/OR network. -/
noncomputable def rawOrGate (x y z : Bool × Bool) : ℚ :=
  openProgram orProgram ![x, y, z]

theorem rawOrGate_paired (x y z : Bool) :
    rawOrGate (x, x) (y, y) (z, z) = orGate x y z := by
  have hports : ![(x, x), (y, y), (z, z)] =
      (fun i => ((![x, y, z]) i, (![x, y, z]) i)) := by
    funext i
    fin_cases i <;> rfl
  unfold rawOrGate
  rw [hports, openProgram_paired]
  cases x <;> cases y <;> cases z <;>
    norm_num [programEval, orProgram, Cell.eval, evalLiteral, literalValue,
      orGate_exact, List.ofFn_succ]

theorem rawOrGate_unpaired_output (x y : Bool × Bool) (u v : Bool) (h : u ≠ v) :
    rawOrGate x y (u, v) = 0 :=
  openProgram_zero orProgram ![x, y, (u, v)] 2 h

/-- All four independently assigned output-pair states are summed.  The
two unpaired states vanish by actual fanout, and the functional gate leaves
one paired state with weight exactly one. -/
theorem rawOrGate_eliminate (x y : Bool) (next : (Bool × Bool) → ℚ) :
    (∑ z : Bool × Bool, rawOrGate (x, x) (y, y) z * next z) =
      next (x || y, x || y) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [rawOrGate_paired, rawOrGate_paired]
  rw [rawOrGate_unpaired_output _ _ true false (by decide),
    rawOrGate_unpaired_output _ _ false true (by decide)]
  cases x <;> cases y <;> simp [orGate_exact]

noncomputable def rawClauseTail (carry : Bool × Bool) : List (Bool × Bool) → ℚ
  | [] => rawOr1 carry
  | x :: rest => ∑ z : Bool × Bool, rawOrGate carry x z * rawClauseTail z rest

theorem rawClauseTail_paired (carry : Bool) (values : List Bool) :
    rawClauseTail (carry, carry) (values.map fun x => (x, x)) =
      if carry || values.any id then 1 else 0 := by
  induction values generalizing carry with
  | nil => simpa [rawClauseTail, rawOr1_paired] using or1_exact carry
  | cons x rest ih =>
      change (∑ z : Bool × Bool,
        rawOrGate (carry, carry) (x, x) z *
          rawClauseTail z (rest.map fun x => (x, x))) = _
      rw [rawOrGate_eliminate, ih]
      simp [Bool.or_assoc]

noncomputable def rawClause : List (Bool × Bool) → ℚ
  | [] => 0
  | x :: rest => rawClauseTail x rest

theorem rawClause_paired (values : List Bool) :
    rawClause (values.map fun x => (x, x)) = if values.any id then 1 else 0 := by
  cases values with
  | nil => simp [rawClause]
  | cons x rest => simpa [rawClause] using rawClauseTail_paired x rest

abbrev SourceOccurrence {n : Nat} (f : CNF n) :=
  Σ j : Fin f.length, Fin (f.get j).length

def sourceLiteral {n : Nat} (f : CNF n) (o : SourceOccurrence f) : Literal n :=
  (f.get o.1).get o.2

def sourceOwner {n : Nat} (f : CNF n) (o : SourceOccurrence f) : Fin n :=
  (sourceLiteral f o).var

def sourceNegated {n : Nat} (f : CNF n) (o : SourceOccurrence f) : Bool :=
  (sourceLiteral f o).negated

noncomputable def sourceReceiver {n : Nat} (f : CNF n)
    (w : SourceOccurrence f → Bool × Bool) : ℚ :=
  ∏ j : Fin f.length, rawClause (List.ofFn fun i => w ⟨j, i⟩)

noncomputable def fullCNFNetwork {n : Nat} (f : CNF n) : ℚ :=
  network (sourceOwner f) (sourceNegated f) (sourceReceiver f)

theorem sourceReceiver_paired {n : Nat} (f : CNF n) (a : Assignment n) :
    sourceReceiver f
      (signedPorts (sourceNegated f) (copiedState (sourceOwner f) a)) =
        if evalCNF a f then 1 else 0 := by
  classical
  have hlist (j : Fin f.length) :
      (List.ofFn fun i => signedPorts (sourceNegated f)
        (copiedState (sourceOwner f) a) ⟨j, i⟩) =
      (((f.get j).map (evalLiteral a)).map fun x => (x, x)) := by
    simpa only [signedPorts, copiedState, sourceOwner, sourceNegated,
      sourceLiteral, evalLiteral, List.get_eq_getElem, List.map_map,
      Function.comp_def] using
      (List.ofFn_getElem_eq_map (f.get j) (fun l => (evalLiteral a l, evalLiteral a l)))
  have hlocal (j : Fin f.length) :
      rawClause (List.ofFn fun i => signedPorts (sourceNegated f)
        (copiedState (sourceOwner f) a) ⟨j, i⟩) =
      if evalClause a (f.get j) then 1 else 0 := by
    rw [hlist, rawClause_paired]
    rfl
  unfold sourceReceiver
  simp only [hlocal]
  by_cases h : ∀ j : Fin f.length, evalClause a (f.get j) = true
  · have hf : evalCNF a f = true := by
      simpa [evalCNF, List.all_eq_true, List.mem_iff_get] using h
    rw [hf]
    simp only [ite_true]
    apply Finset.prod_eq_one
    intro j hj
    exact ite_eq_left (h j)
  · have hz : ∃ j : Fin f.length, evalClause a (f.get j) = false := by
      simpa using not_forall.mp h
    obtain ⟨j, hj⟩ := hz
    have hprod : (∏ j : Fin f.length, (if evalClause a (f.get j) then 1 else 0 : ℚ)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [hj]
      rfl
    rw [hprod]
    have hf : evalCNF a f = false := by
      rw [Bool.eq_false_iff]
      intro hall
      have hall' : ∀ c ∈ f, evalClause a c = true := by
        simpa [evalCNF, List.all_eq_true] using hall
      have := hall' (f.get j) (List.get_mem _ _)
      rw [hj] at this
      contradiction
    simp [hf]

/-- Every finite CNF, of arbitrary clause width, has an exact signed tensor
contraction built from the concrete local matching dictionary.  All physical
occurrence ports, transport ports, fanout-chain wires, and clause-output pairs
are included in the sums and eliminated exactly. -/
theorem fullCNFNetwork_eq_modelCount {n : Nat} (f : CNF n) :
    fullCNFNetwork f = (modelCount f : ℚ) := by
  classical
  simp only [fullCNFNetwork, network_exact, sourceReceiver_paired, modelCount]
  simp

/-- The signed global contraction is nonzero exactly when the source has a
model.  This follows from the stronger exact-count theorem, not from local
matching existence or an assumption that cancellation cannot occur. -/
theorem fullCNFNetwork_nonzero_iff {n : Nat} (f : CNF n) :
    fullCNFNetwork f ≠ 0 ↔ ∃ a : Assignment n, evalCNF a f = true := by
  rw [fullCNFNetwork_eq_modelCount]
  simp [modelCount]

theorem source_occurrence_count {n : Nat} (f : CNF n) :
    Fintype.card (SourceOccurrence f) = literalOccurrences f := by
  simp only [SourceOccurrence, Fintype.card_sigma, Fintype.card_fin]
  rw [← List.sum_ofFn]
  have hlist : (List.ofFn fun j : Fin f.length => (f.get j).length) =
      f.map List.length := by
    simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map f List.length
  rw [hlist]
  rfl

/-- Each functional OR uses an open copy network with seven EQ4 cells,
three EQ2 end wires, fourteen EQ2/NEQ2 transports, and three OR cells. -/
theorem orProgram_occurrences : Fintype.card (Occurrence orProgram) = 7 := by
  rw [occurrence_count]
  norm_num [orProgram, Cell.arity, Fin.sum_univ_succ]

theorem orProgram_cells : networkCells orProgram = 27 := by
  unfold networkCells
  rw [orProgram_occurrences]

theorem orProgram_vertices : localVertices orProgram = 108 := by
  unfold localVertices
  rw [orProgram_occurrences]

def rawClauseCells : Nat → Nat
  | 0 => 1
  | k + 1 => 27 * k + 1

def rawClauseVertices : Nat → Nat
  | 0 => 1
  | k + 1 => 108 * k + 2

def fullCells {n : Nat} (f : CNF n) : Nat :=
  3 * literalOccurrences f + n + (f.map fun c => rawClauseCells c.length).sum

def fullLocalVertices {n : Nat} (f : CNF n) : Nat :=
  12 * literalOccurrences f + 2 * n + (f.map fun c => rawClauseVertices c.length).sum

theorem full_cell_bound {n : Nat} (f : CNF n) :
    fullCells f ≤ 30 * literalOccurrences f + n + f.length := by
  have h : (f.map fun c => rawClauseCells c.length).sum ≤
      27 * literalOccurrences f + f.length := by
    induction f with
    | nil => simp [literalOccurrences]
    | cons c rest ih =>
        have hc : rawClauseCells c.length ≤ 27 * c.length + 1 := by
          cases c.length <;> simp [rawClauseCells]
        simp only [List.map_cons, List.sum_cons, literalOccurrences, List.length_cons] at *
        omega
  unfold fullCells
  omega

theorem full_local_vertex_bound {n : Nat} (f : CNF n) :
    fullLocalVertices f ≤ 120 * literalOccurrences f + 2 * n + 2 * f.length := by
  have h : (f.map fun c => rawClauseVertices c.length).sum ≤
      108 * literalOccurrences f + 2 * f.length := by
    induction f with
    | nil => simp [literalOccurrences]
    | cons c rest ih =>
        have hc : rawClauseVertices c.length ≤ 108 * c.length + 2 := by
          cases c.length <;> simp [rawClauseVertices]
        simp only [List.map_cons, List.sum_cons, literalOccurrences, List.length_cons] at *
        omega
  unfold fullLocalVertices
  omega

end SignedCNFTensorNetwork

#print axioms SignedCNFTensorNetwork.rawOrGate_eliminate
#print axioms SignedCNFTensorNetwork.rawClause_paired
#print axioms SignedCNFTensorNetwork.fullCNFNetwork_eq_modelCount
#print axioms SignedCNFTensorNetwork.fullCNFNetwork_nonzero_iff
#print axioms SignedCNFTensorNetwork.source_occurrence_count
#print axioms SignedCNFTensorNetwork.full_cell_bound
#print axioms SignedCNFTensorNetwork.full_local_vertex_bound
