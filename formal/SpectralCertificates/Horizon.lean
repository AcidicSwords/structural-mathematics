import SpectralCertificates.Core

/-! The intrinsic finite word-span horizon in RR.01 and SC.01. The module here
is the actual generated lattice. Existence of that lattice from an ambient
valuation bound is a separate part of SC.01. -/

namespace SpectralCertificates
namespace Horizon

section Words

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Actual chronological word values from any seed, subject to a length or language filter. -/
def wordValues (T : ι → M →ₗ[R] M) (S : Set M) (P : List ι → Prop) : Set M :=
  {y | ∃ x ∈ S, ∃ w, P w ∧ run T x w = y}

/-- The strict bound makes the zero-dimensional layer contain no words. -/
def layer (T : ι → M →ₗ[R] M) (S : Set M) (n : ℕ) : Submodule R M :=
  Submodule.span R (wordValues T S (fun w => w.length < n))

theorem run_append (T : ι → M →ₗ[R] M) (x : M) (u v : List ι) :
    run T x (u ++ v) = run T (run T x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (T a x)

theorem layer_mono (T : ι → M →ₗ[R] M) (S : Set M) : Monotone (layer T S) := by
  intro m n h
  apply Submodule.span_mono
  rintro _ ⟨x, hx, w, hw, rfl⟩
  exact ⟨x, hx, w, lt_of_lt_of_le hw h, rfl⟩

/-- One extra letter acts on the whole previous span. -/
theorem step_mem (T : ι → M →ₗ[R] M) (S : Set M) (n : ℕ) (a : ι)
    {x : M} (hx : x ∈ layer T S n) : T a x ∈ layer T S (n + 1) := by
  have h : layer T S n ≤ (layer T S (n + 1)).comap (T a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, w, hw, rfl⟩
    apply Submodule.subset_span (R := R) (s := wordValues T S (fun v => v.length < n + 1))
    exact ⟨s, hs, w ++ [a], by simpa using Nat.succ_lt_succ hw, by simp [run_append, run]⟩
  exact h hx

/-- A plateau contains all seeds and is invariant, including a plateau at layer zero. -/
theorem top_of_plateau (T : ι → M →ₗ[R] M) (S : Set M) (n : ℕ)
    (hGen : Submodule.span R (wordValues T S (fun _ => True)) = ⊤)
    (hEq : layer T S n = layer T S (n + 1)) : layer T S n = ⊤ := by
  apply top_unique
  rw [← hGen]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, hs, w, _, rfl⟩
  apply run_mem T (layer T S n) (fun a x hx => hEq.ge (step_mem T S n a hx))
  rw [hEq]
  exact Submodule.subset_span ⟨s, hs, [], Nat.zero_lt_succ n, rfl⟩

end Words

/-- Over a field the word span of length strictly below the dimension already fills the space. -/
theorem field_horizon {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (T : ι → V →ₗ[F] V) (S : Set V)
    (hGen : Submodule.span F (wordValues T S (fun _ => True)) = ⊤) :
    layer T S (Module.finrank F V) = ⊤ := by
  let r := Module.finrank F V
  change layer T S r = ⊤
  by_contra hShort
  have hGrowth (i : ℕ) (hi : i < r) :
      Module.finrank F (layer T S i) < Module.finrank F (layer T S (i + 1)) := by
    apply Submodule.finrank_lt_finrank_of_lt
    apply lt_of_le_of_ne (layer_mono T S (Nat.le_succ i))
    intro hEq
    have hTop := top_of_plateau T S i hGen hEq
    exact hShort (top_unique (hTop ▸ layer_mono T S hi.le))
  have hCount : ∀ i ≤ r, i ≤ Module.finrank F (layer T S i) := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro hi
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (hGrowth i (by omega)))
  exact hShort (Submodule.eq_top_of_finrank_eq
    ((Submodule.finrank_le (layer T S r)).antisymm (hCount r le_rfl)))

open TensorProduct

/-- The finite lattice horizon for any finite free module over a commutative local ring.
In a DVR the residue-field reduction is reduction modulo a uniformizer. Includes
multiple seeds, zero rank, and shared actions on all word values. -/
theorem local_horizon {R M ι : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
    (T : ι → M →ₗ[R] M) (S : Set M)
    (hGen : Submodule.span R (wordValues T S (fun _ => True)) = ⊤) :
    layer T S (Module.finrank R M) = ⊤ := by
  let κ := IsLocalRing.ResidueField R
  let g := TensorProduct.mk R κ M (1 : κ)
  let U := fun i => (T i).baseChange κ
  have hRun (x : M) (w : List ι) : run U (g x) w = g (run T x w) := by
    induction w generalizing x with
    | nil => rfl
    | cons i w ih => exact ih (T i x)
  have hValues (P : List ι → Prop) :
      wordValues U (g '' S) P = g '' wordValues T S P := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, w, hw, rfl⟩
      exact ⟨_, ⟨x, hx, w, hw, rfl⟩, (hRun x w).symm⟩
    · rintro ⟨_, ⟨x, hx, w, hw, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, w, hw, hRun x w⟩
  have hLift (D : Set M) : Submodule.span κ (g '' D) = ⊤ ↔ Submodule.span R D = ⊤ := by
    rw [← Submodule.restrictScalars_eq_top_iff R, Submodule.restrictScalars_span R κ
      Ideal.Quotient.mk_surjective, ← Submodule.map_span]
    exact IsLocalRing.map_tensorProduct_mk_eq_top
  have hGen' : Submodule.span κ (wordValues U (g '' S) (fun _ => True)) = ⊤ := by
    rw [hValues]
    exact (hLift _).2 hGen
  have hShort := field_horizon U (g '' S) hGen'
  rw [layer, hValues, Module.finrank_baseChange, hLift] at hShort
  exact hShort

end Horizon
end SpectralCertificates
