import SpectralCertificates.ObservableSpan

/-! The integral detector lattice of a finite-dimensional matrix system. -/

namespace SpectralCertificates.DetectorLattice

open Matrix
open scoped Matrix

variable {R d m ι : Type*} [CommRing R] [Fintype d]
variable (A : ι → Matrix d d R) (B : Matrix d m R)

/-- The actual column orbit is taken over the coefficient ring of the input. -/
def lattice : Submodule R (d → R) :=
  Submodule.span R (Horizon.wordValues (fun a => (A a).mulVecLin) (Set.range B.col) (fun _ => True))

/-- Reversal converts chronological detector updates to the source product in state order. -/
theorem run_eq_product_column [DecidableEq d] (j : m) (w : List ι) :
    run (fun a => (A a).mulVecLin) (B.col j) w.reverse = (((w.map A).prod * B).col j) := by
  induction w with
  | nil => simp [run]
  | cons a w ih =>
    simp only [List.reverse_cons, Horizon.run_append, run, ih, List.map_cons,
      List.prod_cons, Matrix.mul_assoc]
    rfl

theorem lattice_eq_span_columns [DecidableEq d] :
    lattice A B = Submodule.span R (Set.range fun t : List ι × m => (((t.1.map A).prod * B).col t.2)) := by
  unfold lattice
  congr 1
  ext c
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, w, _, rfl⟩
    exact ⟨(w.reverse, j), by simpa using (run_eq_product_column A B j w.reverse).symm⟩
  · rintro ⟨⟨w, j⟩, rfl⟩
    exact ⟨B.col j, ⟨j, rfl⟩, w.reverse, trivial, run_eq_product_column A B j w⟩

/-- All words strictly shorter than the bound over a supplied finite action list. -/
def wordsBelow (letters : List ι) : ℕ → List (List ι)
  | 0 => []
  | n+1 => [] :: letters.flatMap fun a => (wordsBelow letters n).map (a :: ·)

private theorem mem_wordsBelow (letters : List ι) (cover : ∀ a, a ∈ letters) (n : ℕ) (w : List ι) :
    w ∈ wordsBelow letters n ↔ w.length < n := by
  induction n generalizing w with
  | zero => simp [wordsBelow]
  | succ n ih =>
    cases w with
    | nil => simp [wordsBelow]
    | cons a w => simp [wordsBelow, List.mem_flatMap, List.mem_map, ih, cover]

/-- Enumerate exactly the bounded columns when all actions and output indices have
finite explicit listings. The size-zero bound yields the empty list. -/
def finiteColumns [DecidableEq d] (letters : List ι) (outputs : List m) (n : ℕ) : List (d → R) :=
  (wordsBelow letters n).flatMap fun w => outputs.map fun j => (((w.map A).prod * B).col j)

theorem finite_columns_exact [DecidableEq d] (letters : List ι) (outputs : List m)
    (ha : ∀ a, a ∈ letters) (hb : ∀ j, j ∈ outputs) (n : ℕ) (c : d → R) :
    c ∈ finiteColumns A B letters outputs n ↔
      ∃ (w : List ι) (j : m), w.length < n ∧ (((w.map A).prod * B).col j) = c := by
  simp only [finiteColumns, List.mem_flatMap, List.mem_map, mem_wordsBelow letters ha, hb,
    true_and]
  aesop

/-- The empty word supplies each source output column. -/
def seed (j : m) : lattice A B :=
  ⟨B.col j, Submodule.subset_span ⟨B.col j, ⟨j, rfl⟩, [], trivial, rfl⟩⟩

theorem invariant (a : ι) (v : d → R) (hv : v ∈ lattice A B) :
    (A a).mulVecLin v ∈ lattice A B := by
  apply span_invariant (fun b => (A b).mulVecLin) _ _ a v hv
  rintro b _ ⟨x, hx, w, _, rfl⟩
  exact Submodule.subset_span ⟨x, hx, w ++ [b], trivial, by simp [Horizon.run_append, run]⟩

def action (a : ι) : lattice A B →ₗ[R] lattice A B :=
  (A a).mulVecLin.restrict (invariant A B a)

theorem coe_run (v : lattice A B) (w : List ι) :
    (run (action A B) v w).val = run (fun a => (A a).mulVecLin) v.val w := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => exact ih (action A B a v)

/-- Generation of the restricted module follows from actual tagged words in both directions. -/
theorem generated :
    Submodule.span R (Horizon.wordValues (action A B) (Set.range (seed A B)) (fun _ => True)) = ⊤ := by
  apply Submodule.map_injective_of_injective (f := (lattice A B).subtype) Subtype.val_injective
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  conv_rhs => unfold lattice
  congr 1
  ext c
  constructor
  · rintro ⟨_, ⟨_, ⟨j, rfl⟩, w, _, rfl⟩, rfl⟩
    exact ⟨B.col j, ⟨j, rfl⟩, w, trivial, (coe_run A B (seed A B j) w).symm⟩
  · rintro ⟨_, ⟨j, rfl⟩, w, _, rfl⟩
    exact ⟨run (action A B) (seed A B j) w, ⟨_, ⟨j, rfl⟩, w, trivial, rfl⟩,
      coe_run A B (seed A B j) w⟩

/-- Evaluate an actual detector column at an actual row state. -/
def interpret : lattice A B →ₗ[R] ((d → R) →ₗ[R] R) where
  toFun c := {
    toFun := fun x => dotProduct x c.val
    map_add' := fun x y => add_dotProduct x y c.val
    map_smul' := fun a x => smul_dotProduct a x c.val }
  map_add' c e := LinearMap.ext fun x => dotProduct_add x c.val e.val
  map_smul' a c := LinearMap.ext fun x => dotProduct_smul a x c.val

theorem equivariant (a : ι) (c : lattice A B) :
    interpret A B (action A B a c) = (interpret A B c).comp (A a).vecMulLinear :=
  LinearMap.ext fun x => Matrix.dotProduct_mulVec x (A a) c.val

variable [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R]

/-- For PID local coefficients, submodule finiteness and torsion-freeness give the
intrinsic free-module horizon for the actual output matrix, at every ideal. -/
theorem actual_future_horizon (I : Ideal R) (x y : d → R) :
    (∀ (j : m) (w : List ι), w.length < Module.finrank R (lattice A B) →
      ((run (fun a => (A a).vecMulLinear) x w) ᵥ* B) j -
      ((run (fun a => (A a).vecMulLinear) y w) ᵥ* B) j ∈ I) ↔
    (∀ (j : m) (w : List ι),
      ((run (fun a => (A a).vecMulLinear) x w) ᵥ* B) j -
      ((run (fun a => (A a).vecMulLinear) y w) ᵥ* B) j ∈ I) := by
  have h := ObservableSpan.uniform_future_horizon (fun a => (A a).vecMulLinear)
    (action A B) (Set.range (seed A B)) (interpret A B) (equivariant A B) (generated A B) I x y
  simpa only [Set.forall_mem_range] using h

theorem zero_rank_outputs (h : Module.finrank R (lattice A B) = 0) (x : d → R) (j : m) :
    (x ᵥ* B) j = 0 := by
  haveI : Subsingleton (lattice A B) := Module.finrank_zero_iff.mp h
  have hc : B.col j = 0 := congrArg Subtype.val (Subsingleton.elim (seed A B j) 0)
  change dotProduct x (B.col j) = 0
  rw [hc, dotProduct_zero]

end SpectralCertificates.DetectorLattice
