import Mathlib.Data.Matrix.Rank
import Mathlib.Data.List.ChainOfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

namespace SpectralCertificates.HamiltonianAggregate

open Matrix Submodule
open scoped Matrix

variable {n : ℕ}

/-- Coordinate zero initializes the walk. Coordinate j+1 tests the edge j → i. -/
def incoming (G : Fin n → Fin n → Prop) [DecidableRel G] (i : Fin n) : Fin (n+1) → ℤ :=
  Fin.cons 1 (fun j => if G j i then 1 else 0)

/-- The rank-one input letter v_i e_{i+1}ᵀ in dimension n+1. -/
def vertexMatrix (G : Fin n → Fin n → Prop) [DecidableRel G] (i : Fin n) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.vecMulVec (incoming G i) (Pi.single i.succ 1)

/-- The initial observation row is e₀ᵀ and the terminal column is all ones. -/
def observation (G : Fin n → Fin n → Prop) [DecidableRel G] (w : List (Fin n)) : ℤ :=
  Pi.single (0 : Fin (n+1)) 1 ⬝ᵥ ((w.map (vertexMatrix G)).prod *ᵥ (fun _ => 1))

private theorem vertex_action (G : Fin n → Fin n → Prop) [DecidableRel G] (i : Fin n) (x) :
    vertexMatrix G i *ᵥ x = x i.succ • incoming G i := by
  funext j
  change (∑ l, (incoming G i j * (Pi.single i.succ 1 : Fin (n+1) → ℤ) l) * x l) = x i.succ * incoming G i j
  simp only [mul_assoc,← Finset.mul_sum]
  change incoming G i j * (Pi.single i.succ 1 ⬝ᵥ x) = _
  simp [single_dotProduct,mul_comm]

/-- Every input letter has entries zero or one and its integral image is the free
rank-one span of the displayed incoming-edge column. -/
theorem graph_matrix_rank (G : Fin n → Fin n → Prop) [DecidableRel G] (i : Fin n) :
    (∀ j k, vertexMatrix G i j k = 0 ∨ vertexMatrix G i j k = 1) ∧
    LinearMap.range (vertexMatrix G i).mulVecLin = span ℤ {incoming G i} ∧
    (vertexMatrix G i).rank = 1 := by
  classical
  have rangeEq : LinearMap.range (vertexMatrix G i).mulVecLin = span ℤ {incoming G i} := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [Matrix.mulVecLin_apply,vertex_action]
      exact (span ℤ {incoming G i}).smul_mem _ (subset_span (Set.mem_singleton _))
    · apply span_le.mpr
      rintro _ (rfl : _ = _)
      refine ⟨Pi.single i.succ 1,?_⟩
      rw [Matrix.mulVecLin_apply,vertex_action,Pi.single_eq_same,one_smul]
  refine ⟨?_,rangeEq,?_⟩
  · intro j k
    change incoming G i j * (Pi.single i.succ 1 : Fin (n+1) → ℤ) k = 0 ∨ incoming G i j * (Pi.single i.succ 1 : Fin (n+1) → ℤ) k = 1
    by_cases hk : k = i.succ
    · subst k
      simp only [Pi.single_eq_same,mul_one]
      refine Fin.cases ?_ (fun t => ?_) j
      · exact Or.inr rfl
      · change (if G t i then (1 : ℤ) else 0) = 0 ∨ (if G t i then (1 : ℤ) else 0) = 1
        split <;> simp
    · exact Or.inl (by simp [Pi.single_apply,hk,Ne.symm hk])
  · have nz : incoming G i ≠ 0 := fun h => by
      have bad := congrFun h 0
      norm_num [incoming] at bad
    have li : LinearIndependent ℤ (fun _ : Unit => incoming G i) := linearIndependent_unique _ nz
    rw [Matrix.rank,rangeEq]
    have rg : Set.range (fun _ : Unit => incoming G i) = {incoming G i} := by ext x; simp
    rw [← rg]
    simpa using finrank_span_eq_card li

private theorem suffix_indicator (G : Fin n → Fin n → Prop) [DecidableRel G]
    (w : List (Fin n)) (i : Fin n) :
    ((w.map (vertexMatrix G)).prod *ᵥ (fun _ => 1)) i.succ =
      if (i::w).Chain' G then 1 else 0 := by
  induction w generalizing i with
  | nil => simp
  | cons j w ih =>
    simp only [List.map_cons,List.prod_cons,← Matrix.mulVec_mulVec,vertex_action,
      Pi.smul_apply,smul_eq_mul,ih,incoming,Fin.cons_succ,List.chain'_cons]
    by_cases edge : G i j <;> by_cases tail : (j::w).Chain' G <;> simp [edge,tail]

/-- At every word, including the empty word, the actual matrix observation equals
the indicator that each consecutive pair is a directed edge. -/
theorem word_indicator (G : Fin n → Fin n → Prop) [DecidableRel G] (w : List (Fin n)) :
    observation G w = if w.Chain' G then 1 else 0 := by
  cases w with
  | nil => simp [observation,single_dotProduct]
  | cons i w =>
    simp only [observation,single_dotProduct,one_mul,List.map_cons,List.prod_cons,
      ← Matrix.mulVec_mulVec,vertex_action,Pi.smul_apply,smul_eq_mul,incoming,Fin.cons_zero,mul_one]
    exact suffix_indicator G w i

/-- This finite set counts directed Hamiltonian paths with their orientations and
their labelled ordering. At n=0 its only element is the empty permutation. -/
def hamiltonianPaths (G : Fin n → Fin n → Prop) [DecidableRel G] : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ => (List.ofFn σ).Chain' G)

/-- Summing the integer observations over all labelled permutations counts each directed
Hamiltonian path exactly once. The number of dense matrix entries supplied is n(n+1)². -/
theorem aggregate_path_count (G : Fin n → Fin n → Prop) [DecidableRel G] :
    (∑ σ : Equiv.Perm (Fin n), observation G (List.ofFn σ)) = ((hamiltonianPaths G).card : ℤ) := by
  classical
  simp only [word_indicator,hamiltonianPaths,Finset.sum_boole]

/-- Even an oracle specialized to zero/one, rank-one integer letters and our fixed
boundary vectors computes the directed Hamiltonian-path count. The matrix-entry index
set has n(n+1)² elements, each obtained from at most one graph adjacency test. -/
theorem graph_oracle_transfer
    (oracle : (s : ℕ) → (Fin s → Matrix (Fin (s+1)) (Fin (s+1)) ℤ) → ℤ)
    (correct : ∀ s T, (∀ i, (T i).rank = 1) →
      (∀ i j k, T i j k = 0 ∨ T i j k = 1) →
      oracle s T = ∑ σ : Equiv.Perm (Fin s),
        Pi.single (0 : Fin (s+1)) 1 ⬝ᵥ (((List.ofFn σ).map T).prod *ᵥ (fun _ => 1)))
    (G : Fin n → Fin n → Prop) [DecidableRel G] :
    oracle n (vertexMatrix G) = ((hamiltonianPaths G).card : ℤ) ∧
    Fintype.card (Fin n × Fin (n+1) × Fin (n+1)) = n*(n+1)^2 := by
  constructor
  · rw [correct n (vertexMatrix G) (fun i => (graph_matrix_rank G i).2.2)
      (fun i => (graph_matrix_rank G i).1)]
    exact aggregate_path_count G
  · simp [pow_two]


section RootSplit

private def collapse (i : Fin (n+2)) : Fin (n+1) := Fin.lastCases 0 id i

/-- Split root 0 into a source (coordinate 0) and a new sink (the final coordinate).
An original root loop gives a direct source-to-sink edge. -/
def splitGraph (G : Fin (n+1) → Fin (n+1) → Prop) (i j : Fin (n+2)) : Prop :=
  i ≠ Fin.last (n+1) ∧ j ≠ 0 ∧ G (collapse i) (collapse j)

instance splitDecidable (G : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel G] :
    DecidableRel (splitGraph G) := fun _ _ => by unfold splitGraph; infer_instance

/-- A directed cycle is counted once by listing all vertices beginning with distinguished
vertex 0 and requiring the last-to-first edge. Reversal is not identified. -/
def rootedCycles (G : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel G] :
    Finset (Equiv.Perm (Fin (n+1))) :=
  Finset.univ.filter (fun σ => σ 0 = 0 ∧ (List.ofFn σ).Chain' G ∧ G (σ (Fin.last n)) 0)

private theorem adjacent {X : Type*} (R : X → X → Prop) (f : Fin (n+1) → X) :
    (List.ofFn f).Chain' R ↔ ∀ i : Fin n, R (f i.castSucc) (f i.succ) := by
  rw [List.chain'_ofFn]
  exact ⟨fun h i => h i.val (Nat.succ_lt_succ i.isLt),fun h i hi => h ⟨i,by omega⟩⟩

/-- Every Hamiltonian path in the split graph starts at the source and ends at the sink. -/
theorem forced_endpoints (G : Fin (n+1) → Fin (n+1) → Prop) (τ : Equiv.Perm (Fin (n+2)))
    (path : (List.ofFn τ).Chain' (splitGraph G)) : τ 0 = 0 ∧ τ (Fin.last (n+1)) = Fin.last (n+1) := by
  have adj := (adjacent _ _).1 path
  have first (u : Fin (n+2)) : τ u = 0 → u = 0 := by
    refine Fin.cases (fun _ => rfl) (fun j eq => ?_) u
    exact ((adj j).2.1 eq).elim
  have last (u : Fin (n+2)) : τ u = Fin.last (n+1) → u = Fin.last (n+1) := by
    refine Fin.lastCases (fun _ => rfl) (fun j eq => ?_) u
    exact ((adj j).1 eq).elim
  have a := first (τ.symm 0) (τ.apply_symm_apply 0)
  have b := last (τ.symm (Fin.last (n+1))) (τ.apply_symm_apply _)
  exact ⟨by rw [← a,τ.apply_symm_apply,a],by rw [← b,τ.apply_symm_apply,b]⟩

private def extendLast (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (σ.symm i).castSucc)
  left_inv i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private theorem inner_extend (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendLast σ i.castSucc = (σ i).castSucc := by simp [extendLast]

private theorem last_extend (σ : Equiv.Perm (Fin n)) :
    extendLast σ (Fin.last n) = Fin.last n := by simp [extendLast]

private theorem extend_injective : Function.Injective (extendLast (n := n)) := by
  intro σ τ h
  apply Equiv.Perm.ext
  intro i
  apply Fin.castSucc_injective n
  simpa only [inner_extend] using congrArg (fun e : Equiv.Perm (Fin (n+1)) => e i.castSucc) h

private theorem restrict_last (τ : Equiv.Perm (Fin (n+1))) (fix : τ (Fin.last n) = Fin.last n) :
    ∃ σ : Equiv.Perm (Fin n), extendLast σ = τ := by
  let f (i : Fin n) := (τ i.castSucc).castPred (fun h => Fin.castSucc_ne_last i (τ.injective (h.trans fix.symm)))
  have incl (i : Fin n) : (f i).castSucc = τ i.castSucc := Fin.castSucc_castPred _ _
  have inject : Function.Injective f := by
    intro i j h
    apply Fin.castSucc_injective n
    apply τ.injective
    rw [← incl,← incl,h]
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inject)
  refine ⟨σ,Equiv.Perm.ext fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
  · exact (last_extend σ).trans fix.symm
  · exact (inner_extend σ j).trans (incl j)

private theorem extended_path (G : Fin (n+1) → Fin (n+1) → Prop) (σ : Equiv.Perm (Fin (n+1)))
    (root : σ 0 = 0) :
    (List.ofFn (extendLast σ)).Chain' (splitGraph G) ↔
      (List.ofFn σ).Chain' G ∧ G (σ (Fin.last n)) 0 := by
  rw [adjacent,adjacent]
  have mid (j : Fin n) : splitGraph G (extendLast σ j.castSucc.castSucc)
      (extendLast σ j.castSucc.succ) ↔ G (σ j.castSucc) (σ j.succ) := by
    have nz : (σ j.succ).castSucc ≠ 0 := fun eq => Fin.succ_ne_zero j
      (σ.injective ((Fin.castSucc_injective _ eq).trans root.symm))
    simp [Fin.succ_castSucc,inner_extend,splitGraph,collapse,Fin.castSucc_ne_last,nz]
  have finalEdge : splitGraph G (extendLast σ (Fin.last n).castSucc)
      (extendLast σ (Fin.last n).succ) ↔ G (σ (Fin.last n)) 0 := by
    have nz : Fin.last (n+1) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
    simp [inner_extend,Fin.succ_last,last_extend,splitGraph,collapse,Fin.castSucc_ne_last,nz]
  constructor
  · intro h
    exact ⟨fun j => (mid j).1 (h j.castSucc),finalEdge.1 (h _)⟩
  · rintro ⟨h,hend⟩ j
    exact Fin.lastCases (finalEdge.2 hend) (fun i => (mid i).2 (h i)) j

/-- A rooted directed Hamiltonian cycle is equivalent, without multiplicity, to an
ordinary Hamiltonian path of the split graph. The equivalence appends the sink. -/
noncomputable def rooted_cycle_equiv (G : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel G] :
    ↥(rootedCycles G) ≃ ↥(hamiltonianPaths (splitGraph G)) := by
  let f (x : ↥(rootedCycles G)) : ↥(hamiltonianPaths (splitGraph G)) := by
    have hx := (Finset.mem_filter.mp x.property).2
    exact ⟨extendLast x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(extended_path G _ hx.1).2 hx.2⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    exact Subtype.ext (extend_injective (congrArg Subtype.val h))
  · intro y
    have path := (Finset.mem_filter.mp y.property).2
    obtain ⟨hs,ht⟩ := forced_endpoints G y.val path
    obtain ⟨σ,extend⟩ := restrict_last y.val ht
    have start : σ 0 = 0 := by
      apply Fin.castSucc_injective _
      calc
        (σ 0).castSucc = extendLast σ (0 : Fin (n+1)).castSucc := (inner_extend σ 0).symm
        _ = _ := by rw [extend]; exact hs
    have old := (extended_path G σ start).1 (extend ▸ path)
    exact ⟨⟨σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,start,old⟩⟩,Subtype.ext extend⟩

/-- The original rooted cycle count is the integer matrix aggregate for the split graph. -/
theorem rooted_cycle_split_count (G : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel G] :
    (∑ σ : Equiv.Perm (Fin (n+2)), observation (splitGraph G) (List.ofFn σ)) =
      ((rootedCycles G).card : ℤ) := by
  rw [aggregate_path_count]
  exact_mod_cast (by simpa using (Fintype.card_congr (rooted_cycle_equiv G)).symm :
    (hamiltonianPaths (splitGraph G)).card = (rootedCycles G).card)

/-- With a single original vertex the cycle and its split path exist precisely for a loop. -/
theorem singleton_cycle_count (G : Fin 1 → Fin 1 → Prop) [DecidableRel G] :
    (rootedCycles (n := 0) G).card = if G 0 0 then 1 else 0 := by
  classical
  have card : rootedCycles (n := 0) G = if G 0 0 then {Equiv.refl _} else ∅ := by
    ext σ
    have eq : σ = Equiv.refl _ := by
      apply Equiv.Perm.ext
      intro i
      apply Fin.ext
      have := i.isLt
      have := (σ i).isLt
      change (σ i).val = i.val
      omega
    subst σ
    by_cases h : G 0 0 <;> simp [rootedCycles,List.ofFn_succ,h,Equiv.Perm.one_def]
  rw [card]
  split <;> simp

end RootSplit


end SpectralCertificates.HamiltonianAggregate
