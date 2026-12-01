import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.ChainOfFn
import SpectralCertificates.PermutationAverage

noncomputable section

namespace SpectralCertificates.MatrixUnitPaths

open Matrix PermutationAverage

variable {d n k : ℕ}

/-- A strictly upper-triangular matrix unit is labelled by its tail and head. -/
structure Edge (d : ℕ) where
  tail : Fin d
  head : Fin d
  rising : tail < head
  deriving DecidableEq

def unit (e : Edge d) : Matrix (Fin d) (Fin d) ℚ := Matrix.stdBasisMatrix e.tail e.head 1

abbrev Chains (w : List (Edge d)) := w.Chain' (fun e f => e.head = f.tail)

/-- The empty path gives the identity. A nonempty path gives its endpoint unit. -/
def pathValue (w : List (Edge d)) : Matrix (Fin d) (Fin d) ℚ := by
  classical
  exact match w with
  | [] => 1
  | e::s => if Chains (e::s) then stdBasisMatrix e.tail ((e::s).getLast (by simp)).head 1 else 0

/-- Multiplication of the actual units detects every broken adjacency. -/
theorem path_product (w : List (Edge d)) : (w.map unit).prod = pathValue w := by
  classical
  induction w with
  | nil => rfl
  | cons e w ih =>
    cases w with
    | nil => simp [pathValue,Chains,unit]
    | cons f w =>
      change unit e * ((f::w).map unit).prod = _
      rw [ih]
      by_cases chain : Chains (f::w)
      · by_cases link : e.head = f.tail
        · simp [pathValue,Chains,List.chain'_cons,chain,unit,link]
        · have broken : ¬Chains (e::f::w) := fun h => link (List.chain'_cons.mp h).1
          simp only [pathValue,if_pos chain,if_neg broken,unit]
          exact Matrix.StdBasisMatrix.mul_of_ne _ _ _ _ link _
      · have broken : ¬Chains (e::f::w) := fun h => chain (List.chain'_cons.mp h).2
        simp [pathValue,chain,broken]

private theorem zero_if_broken {w : List (Edge d)} (broken : ¬Chains w) : pathValue w = 0 := by
  cases w with
  | nil => exact (broken trivial).elim
  | cons e s => simp [pathValue,broken]

/-- At positive length the product is nonzero precisely when the edges chain. -/
theorem nonzero_path_iff (e : Edge d) (s : List (Edge d)) :
    ((e::s).map unit).prod ≠ 0 ↔ Chains (e::s) := by
  classical
  rw [path_product]
  by_cases h : Chains (e::s)
  · simp only [h,iff_true]
    rw [pathValue,if_pos h]
    intro bad
    have eq := congrFun (congrFun bad e.tail) ((e::s).getLast (by simp)).head
    simp at eq
  · simp [zero_if_broken h,h]

def orderEdges (v : Fin n → Edge d) (σ : Equiv.Perm (Fin n)) : List (Edge d) :=
  List.ofFn fun i => v (σ i)

def sortEdges (v : Fin n → Edge d) := Tuple.sort (fun i => (v i).tail)

private theorem strict_ends (v : Fin n → Edge d) (σ : Equiv.Perm (Fin n))
    (path : Chains (orderEdges v σ)) :
    StrictMono (fun i => (v (σ i)).tail) ∧ StrictMono (fun i => (v (σ i)).head) := by
  cases n with
  | zero => exact ⟨fun i => i.elim0,fun i => i.elim0⟩
  | succ n =>
    have adj (i : Fin n) : (v (σ i.castSucc)).head = (v (σ i.succ)).tail :=
      List.chain'_ofFn.mp path i.val (Nat.succ_lt_succ i.isLt)
    exact ⟨Fin.strictMono_iff_lt_succ.mpr (fun i => (v (σ i.castSucc)).rising.trans_eq (adj i)),
      Fin.strictMono_iff_lt_succ.mpr (fun i => (adj i).trans_lt (v (σ i.succ)).rising)⟩

/-- A labelled permutation forming a path must be the particular permutation sorting its tails. -/
theorem unique_path_order (v : Fin n → Edge d) (σ : Equiv.Perm (Fin n))
    (path : Chains (orderEdges v σ)) : σ = sortEdges v := by
  have strict := (strict_ends v σ path).1
  exact Tuple.eq_sort_iff.mpr ⟨strict.monotone,fun _ _ lt eq => ((strict lt).ne eq).elim⟩

private theorem ordered_value (v : Fin n → Edge d) (σ : Equiv.Perm (Fin n)) :
    ordered (fun i => unit (v i)) σ = pathValue (orderEdges v σ) := by
  rw [← path_product]
  simp [ordered,orderEdges,List.map_ofFn,Function.comp_def]

/-- The exact average over all labelled orders is the single sorted path's endpoint
unit divided by k!, or zero for a broken sorted path. At length zero it equals the identity. -/
theorem path_average (v : Fin n → Edge d) :
    symProduct unit (multiplicities v) = (n.factorial : ℚ)⁻¹ • pathValue (orderEdges v (sortEdges v)) := by
  classical
  rw [← average_eq_symProduct,average]
  congr 1
  calc
    (∑ σ, ordered (fun i => unit (v i)) σ) = ordered (fun i => unit (v i)) (sortEdges v) := by
      apply Finset.sum_eq_single (sortEdges v)
      · intro σ _ hσ
        rw [ordered_value]
        exact zero_if_broken (fun h => hσ (unique_path_order v σ h))
      · simp
    _ = _ := ordered_value _ _

/-- A genuine path of k+1 labelled edges contributes its explicit endpoint unit divided
by (k+1)!, even when the input tuple was supplied in another order. -/
theorem path_coefficient (v : Fin (k+1) → Edge d) (σ : Equiv.Perm (Fin (k+1)))
    (path : Chains (orderEdges v σ)) :
    symProduct unit (multiplicities v) = ((k+1).factorial : ℚ)⁻¹ •
      Matrix.stdBasisMatrix (v (σ 0)).tail (v (σ (Fin.last k))).head 1 := by
  classical
  have headPath := path
  rw [orderEdges,List.ofFn_succ] at headPath
  have last := List.getLast_ofFn_succ (fun i => v (σ i))
  simp only [List.ofFn_succ] at last
  rw [path_average,← unique_path_order v σ path]
  simp only [orderEdges,List.ofFn_succ,pathValue,if_pos headPath,last]

theorem empty_path_average :
    symProduct (unit (d := d)) 0 = (1 : Matrix (Fin d) (Fin d) ℚ) := by
  simp [symProduct]

private theorem zero_without_order (v : Fin n → Edge d)
    (none : ∀ σ, ¬Chains (orderEdges v σ)) : symProduct unit (multiplicities v) = 0 := by
  rw [path_average,zero_if_broken (none _),smul_zero]

/-- At positive length the multiset average survives exactly when one labelled path
order exists. Strict increase makes that labelled order unique. -/
theorem path_support (v : Fin (k+1) → Edge d) :
    symProduct unit (multiplicities v) ≠ 0 ↔ ∃! σ, Chains (orderEdges v σ) := by
  classical
  by_cases valid : Chains (orderEdges v (sortEdges v))
  · refine ⟨fun _ => ⟨sortEdges v,valid,fun σ h => unique_path_order v σ h⟩,fun _ => ?_⟩
    rw [path_coefficient v (sortEdges v) valid]
    intro zero
    have entry := congrFun (congrFun zero (v (sortEdges v 0)).tail) (v (sortEdges v (Fin.last k))).head
    simp at entry
    exact Nat.factorial_ne_zero _ entry
  · have none (σ) (h : Chains (orderEdges v σ)) : False :=
      valid (unique_path_order v σ h ▸ h)
    simp only [zero_without_order v none,ne_eq,not_true_eq_false,false_iff]
    exact fun ⟨σ,h,_⟩ => none σ h

/-- A cut separating two used vertices and crossed by no edge precludes every ordering. -/
theorem disconnected_path_zero (v : Fin n → Edge d) (S : Set (Fin d))
    (noCross : ∀ i, (v i).tail ∈ S ↔ (v i).head ∈ S)
    (inside : ∃ i, (v i).tail ∈ S) (outside : ∃ j, (v j).tail ∉ S) :
    symProduct unit (multiplicities v) = 0 := by
  apply zero_without_order
  intro σ path
  cases n with
  | zero =>
    obtain ⟨i,_⟩ := inside
    exact i.elim0
  | succ n =>
    have aligned (i : Fin (n+1)) : (v (σ 0)).tail ∈ S ↔ (v (σ i)).tail ∈ S := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih =>
        have link : (v (σ j.castSucc)).head = (v (σ j.succ)).tail :=
          List.chain'_ofFn.mp path j.val (Nat.succ_lt_succ j.isLt)
        exact ih.trans ((noCross _).trans (by rw [link]))
    obtain ⟨i,hi⟩ := inside
    obtain ⟨j,hj⟩ := outside
    have hi' := aligned (σ.symm i)
    have hj' := aligned (σ.symm j)
    simp only [Equiv.apply_symm_apply] at hi' hj'
    exact hj (hj'.mp (hi'.mpr hi))

/-- Any selected subfamily of a viable multiset has distinct heads and tails and
fits within every upper bound on the length of a path in the full edge support. -/
theorem subfamily_pruning (v : Fin n → Edge d) (pick : Fin k ↪ Fin n) (L : ℕ)
    (cap : ∀ w : List (Edge d), (∀ e ∈ w, e ∈ Set.range v) → Chains w → w.length ≤ L)
    (bad : ¬Function.Injective (fun i => (v (pick i)).tail) ∨
      ¬Function.Injective (fun i => (v (pick i)).head) ∨ L < k) :
    symProduct unit (multiplicities v) = 0 := by
  apply zero_without_order
  intro σ path
  obtain ⟨tail,head⟩ := strict_ends v σ path
  have injective (f : Edge d → Fin d) (strict : StrictMono (fun i => f (v (σ i)))) :
      Function.Injective (fun i => f (v (pick i))) := by
    intro i j h
    have eq : σ.symm (pick i) = σ.symm (pick j) := strict.injective (by simpa using h)
    exact pick.injective (σ.symm.injective eq)
  have length := cap (orderEdges v σ) (fun e he => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact ⟨σ i,rfl⟩) path
  have count : k ≤ n := by simpa using Fintype.card_le_of_injective pick pick.injective
  simp only [orderEdges,List.length_ofFn] at length
  rcases bad with repeatTail|repeatHead|tooLong
  · exact repeatTail (injective Edge.tail tail)
  · exact repeatHead (injective Edge.head head)
  · omega

/-- A path in d coordinates uses at most d−1 edges, including the empty ambient space. -/
theorem strict_path_length (w : List (Edge d)) (path : Chains w) : w.length ≤ d-1 := by
  have h : Chains (orderEdges w.get (Equiv.refl _)) := by simpa [orderEdges] using path
  have inject := (strict_ends _ _ h).1.injective
  let f (i : Fin w.length) : Fin (d-1) :=
    ⟨(w.get i).tail.val,by
      have e := (w.get i).rising
      have hh := (w.get i).head.isLt
      change (w.get i).tail.val < (w.get i).head.val at e
      omega⟩
  have inj : Function.Injective f := fun i j he => inject (Fin.ext (congrArg (fun z : Fin (d-1) => z.val) he))
  simpa using Fintype.card_le_of_injective f inj

/-- Duplicate tails or duplicate heads in any subset of labelled occurrences force
the entire symmetrized product to vanish, independently of every remaining occurrence. -/
theorem duplicate_endpoint_zero (v : Fin n → Edge d) (pick : Fin k ↪ Fin n)
    (bad : ¬Function.Injective (fun i => (v (pick i)).tail) ∨
      ¬Function.Injective (fun i => (v (pick i)).head)) :
    symProduct unit (multiplicities v) = 0 :=
  subfamily_pruning v pick (d-1) (fun w _ h => strict_path_length w h)
    (bad.imp_right Or.inl)

/-- A disconnected intermediate edge set can be completed by a bridge. Rejecting it
during coefficient accumulation would lose a genuine nonzero contribution of weight 1/6. -/
theorem disconnected_prefix_recovers :
    let e01 : Edge 4 := ⟨0,1,by decide⟩
    let e12 : Edge 4 := ⟨1,2,by decide⟩
    let e23 : Edge 4 := ⟨2,3,by decide⟩
    let subsetEdges : Fin 2 → Edge 4 := ![e01,e23]
    let full : Fin 3 → Edge 4 := ![e01,e12,e23]
    symProduct unit (multiplicities subsetEdges) = 0 ∧
      symProduct unit (multiplicities full) = (6 : ℚ)⁻¹ •
        (Matrix.stdBasisMatrix (0 : Fin 4) (3 : Fin 4) 1 : Matrix (Fin 4) (Fin 4) ℚ) ∧
      symProduct unit (multiplicities full) ≠ 0 := by
  intro e01 e12 e23 subsetEdges full
  have path : Chains (orderEdges full (Equiv.refl _)) := by decide
  refine ⟨disconnected_path_zero subsetEdges {0,1} ?_ ⟨0,by decide⟩ ⟨1,by decide⟩,?_,?_⟩
  · decide
  · simpa using path_coefficient full (Equiv.refl _) path
  · exact (path_support full).2 ⟨_,path,fun σ h => (unique_path_order full σ h).trans
      (unique_path_order full (Equiv.refl _) path).symm⟩

end SpectralCertificates.MatrixUnitPaths

end

namespace SpectralCertificates.MatrixUnitPaths

open Matrix PermutationAverage

instance {d : ℕ} : Fintype (Edge d) :=
  Fintype.ofEquiv {ij : Fin d × Fin d // ij.1 < ij.2}
    { toFun := fun x => ⟨x.val.1,x.val.2,x.property⟩
      invFun := fun e => ⟨(e.tail,e.head),e.rising⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem strict_expansion {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) (a : ℚ)
    (diagonal : ∀ i, M i i = a) (below : ∀ i j, j < i → M i j = 0) :
    a • (1 : Matrix (Fin d) (Fin d) ℚ) + ∑ e : Edge d, M e.tail e.head • unit e = M := by
  classical
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.sum_apply,smul_eq_mul,unit,
    Matrix.stdBasisMatrix,Matrix.of_apply]
  by_cases lt : i < j
  · let e : Edge d := ⟨i,j,lt⟩
    rw [Finset.sum_eq_single e]
    · simp [e,lt.ne]
    · intro f _ ne
      have distinct : ¬ (f.tail = i ∧ f.head = j) := by
        rintro ⟨h,q⟩
        apply ne
        cases f
        exact (by dsimp at h q; subst_vars; rfl)
      simp [distinct]
    · simp
  · have kill (e : Edge d) : ¬ (e.tail = i ∧ e.head = j) := by
      rintro ⟨rfl,rfl⟩
      exact lt e.rising
    simp only [if_neg (kill _),mul_zero,Finset.sum_const_zero,add_zero]
    by_cases eq : i=j
    · subst j
      simp [diagonal]
    · simp [eq,below i j (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm eq))]

/-- The sparse unit formula applies directly to every rational upper triangular input
with a scalar diagonal. Its commutative polynomial uses the entries of those matrices,
and each surviving coefficient reads the endpoint unit of its unique path. -/
theorem scalar_diagonal_chart {n d : ℕ} (T : Fin n → Matrix (Fin d) (Fin d) ℚ) (a : Fin n → ℚ)
    (diagonal : ∀ i j, T i j j = a i) (below : ∀ i u v, v < u → T i u v = 0) :
    let P := coefficientChart a (fun i (e : Edge d) => T i e.tail e.head)
    average T = ∑ q ∈ P.support.filter (fun q => q.toMultiset.card ≤ d-1),
      P.coeff q • symProduct unit q.toMultiset := by
  have kills (w : List (Edge d)) (h : w.length = d-1+1) : (w.map unit).prod = 0 := by
    rw [path_product]
    apply zero_if_broken
    intro chain
    have := strict_path_length w chain
    omega
  have chart := nilpotent_permutation_chart a (fun i (e : Edge d) => T i e.tail e.head) unit (d-1) kills
  simpa only [strict_expansion _ _ (diagonal _) (below _)] using chart

end SpectralCertificates.MatrixUnitPaths
