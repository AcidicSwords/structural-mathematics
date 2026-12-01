import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.Ring

/-! Finite-residue replay of the block-lattice recurrence in RR.06. -/

namespace SpectralCertificates.FiniteResidueProfile

open Submodule
open scoped Pointwise

variable {R L Q ι : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup Q] [Module R Q] {r b : ℕ}

/-- Sum of the actual linear images of a module, including the empty family. -/
def step (A : ι → L →ₗ[R] L) (S : Submodule R L) : Submodule R L := ⨆ a, S.map (A a)

private theorem step_le_of_span_le {κ : Type*} (F : ι → L →ₗ[R] L) (G : κ → L →ₗ[R] L)
    (S : Submodule R L) (h : span R (Set.range F) ≤ span R (Set.range G)) :
    step F S ≤ step G S := by
  apply iSup_le
  intro a
  rintro _ ⟨x,hx,rfl⟩
  let ev : (L →ₗ[R] L) →ₗ[R] L := LinearMap.applyₗ x
  have closed : span R (Set.range G) ≤ (step G S).comap ev := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change G j x ∈ ⨆ k, S.map (G k)
    exact (le_iSup (fun k => S.map (G k)) j) (Submodule.mem_map_of_mem hx)
  exact closed (h (subset_span ⟨a,rfl⟩))

/-- A basis of the integral span of the block operators gives precisely the same transition. -/
theorem step_eq_of_span_eq {κ : Type*} (A : ι → L →ₗ[R] L) (C : κ → L →ₗ[R] L)
    (S : Submodule R L) (equal : span R (Set.range A) = span R (Set.range C)) :
    step A S = step C S :=
  le_antisymm (step_le_of_span_le A C S equal.le) (step_le_of_span_le C A S equal.ge)

/-- Coordinate reduction of a lattice in its given basis. -/
noncomputable def reduce (B : Basis (Fin r) R L) (I : Ideal R) :
    L →ₗ[R] (Fin r → R ⧸ I) := LinearMap.pi fun i => I.mkQ.comp (B.coord i)

theorem reduce_surjective (B : Basis (Fin r) R L) (I : Ideal R) :
    Function.Surjective (reduce B I) := by
  intro x
  choose y hy using fun i => I.mkQ_surjective (x i)
  refine ⟨B.equivFun.symm y,?_⟩
  funext i
  change I.mkQ (B.equivFun (B.equivFun.symm y) i) = x i
  rw [B.equivFun.apply_symm_apply,hy]

/-- Two lattice vectors reduce equally exactly when their difference belongs to the precision module. -/
theorem ker_reduce (B : Basis (Fin r) R L) (I : Ideal R) :
    LinearMap.ker (reduce B I) = I • (⊤ : Submodule R L) := by
  apply le_antisymm
  · intro x hx
    rw [← B.sum_repr x]
    apply Submodule.sum_mem
    intro i hi
    exact smul_mem_smul ((Submodule.Quotient.mk_eq_zero I).mp
      (congrFun (LinearMap.mem_ker.mp hx) i)) trivial
  · apply Submodule.smul_le.mpr
    intro a ha x hx
    apply LinearMap.mem_ker.mpr
    funext i
    change I.mkQ (B.coord i (a • x)) = 0
    rw [map_smul]
    exact (Submodule.Quotient.mk_eq_zero I).mpr (I.mul_mem_right (B.coord i x) ha)

theorem ker_reduce_power (B : Basis (Fin r) R L) (π : R) (N : ℕ) :
    LinearMap.ker (reduce B (Ideal.span {π} ^ N)) = (π^N) • (⊤ : Submodule R L) := by
  rw [ker_reduce,Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul]

/-- Equality of stored complete residue modules is precisely equality after adding the precision lattice. -/
theorem reduced_eq_iff (B : Basis (Fin r) R L) (I : Ideal R) (S T : Submodule R L) :
    S.map (reduce B I) = T.map (reduce B I) ↔
      S ⊔ I • (⊤ : Submodule R L) = T ⊔ I • (⊤ : Submodule R L) := by
  let q := reduce B I
  have pre (D : Submodule R L) : (D.map q).comap q = D ⊔ I • (⊤ : Submodule R L) := by
    rw [Submodule.comap_map_eq,ker_reduce]
  constructor
  · intro h
    rw [← pre S,← pre T,h]
  · intro h
    rw [← pre S,← pre T] at h
    have surj : Function.Surjective q := reduce_surjective B I
    simpa only [Submodule.map_comap_eq_of_surjective surj] using
      congrArg (Submodule.map q) h

/-- The entries of the original action in the supplied basis act on residue coordinates. -/
noncomputable def reducedAction (B : Basis (Fin r) R L) (I : Ideal R) (A : L →ₗ[R] L) :
    (Fin r → R ⧸ I) →ₗ[R] (Fin r → R ⧸ I) :=
  LinearMap.pi fun i => ∑ j, B.coord i (A (B j)) • LinearMap.proj j

theorem reduce_action (B : Basis (Fin r) R L) (I : Ideal R) (A : L →ₗ[R] L) (x : L) :
    reduce B I (A x) = reducedAction B I A (reduce B I x) := by
  funext i
  change I.mkQ (B.coord i (A x)) = (∑ j, B.coord i (A (B j)) • LinearMap.proj j) (reduce B I x)
  conv_lhs => rw [← B.sum_repr x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply]
  apply Finset.sum_congr rfl
  intro j hj
  change I.mkQ ((B.repr x j) * B.coord i (A (B j))) = B.coord i (A (B j)) • I.mkQ (B.repr x j)
  rw [mul_comm]
  exact I.mkQ.map_smul _ _

theorem reduce_step (B : Basis (Fin r) R L) (I : Ideal R) (A : ι → L →ₗ[R] L)
    (S : Submodule R L) :
    (step A S).map (reduce B I) =
      step (fun a => reducedAction B I (A a)) (S.map (reduce B I)) := by
  simp only [step,Submodule.map_iSup,← Submodule.map_comp]
  congr 1
  funext a
  congr 1
  ext x i
  exact congrFun (reduce_action B I (A a) x) i

/-- Lift the submodule to the PID, take a basis there, and pad its image with zeros to rank r. -/
theorem residue_generators [IsDomain R] [IsPrincipalIdealRing R]
    (B : Basis (Fin r) R L) (q : L →ₗ[R] Q) (hq : Function.Surjective q) (S : Submodule R Q) :
    ∃ g : Fin r → Q, span R (Set.range g) = S := by
  classical
  let U := S.comap q
  obtain ⟨n,F⟩ := U.smithNormalForm B
  let image : Fin n → S := fun i => ⟨q (F.bN i), (F.bN i).property⟩
  let padded : Fin r → S := Function.extend F.f image (fun _ => 0)
  let g : Fin r → Q := fun i => padded i
  refine ⟨g,le_antisymm (span_le.mpr (Set.range_subset_iff.mpr fun i => (padded i).property)) ?_⟩
  have all : (⊤ : Submodule R U) ≤ (span R (Set.range g)).comap (q.comp U.subtype) := by
    rw [← F.bN.span_eq]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change q (F.bN i) ∈ span R (Set.range g)
    apply subset_span
    exact ⟨F.f i,congrArg Subtype.val (F.f.injective.extend_apply image (fun _ => 0) i)⟩
  intro x hx
  obtain ⟨y,rfl⟩ := hq x
  exact all (show (⟨y,hx⟩ : U) ∈ (⊤ : Submodule R U) from trivial)

private theorem residue_card [IsDomain R] [IsPrincipalIdealRing R] (P : Ideal R) [P.IsPrime]
    (hp : P ≠ ⊥) (N : ℕ) : Nat.card (R ⧸ P^N) = Nat.card (R ⧸ P)^N := by
  simpa only [Submodule.cardQuot_apply] using (cardQuot_pow_of_prime hp (i:=N))

/-- Count all b-tuples, without assuming a classification of the submodules of the finite ring. -/
theorem state_card [IsDomain R] [IsPrincipalIdealRing R] (P : Ideal R) [P.IsPrime]
    (hp : P ≠ ⊥) [Finite (R ⧸ P)] (N r b : ℕ) :
    Nat.card (Fin b → Submodule R (Fin r → R ⧸ P^N)) ≤ Nat.card (R ⧸ P)^(N*r^2*b) := by
  classical
  letI : Finite (R ⧸ P^N) := Nat.finite_of_card_ne_zero (by
    rw [residue_card P hp N]; exact pow_ne_zero _ Nat.card_pos.ne')
  let B := Pi.basisFun R (Fin r)
  let q := reduce B (P^N)
  let assemble (g : Fin b → Fin r → Fin r → R ⧸ P^N) := fun j => span R (Set.range (g j))
  have onto : Function.Surjective assemble := by
    intro T
    choose g hg using fun j => residue_generators B q (reduce_surjective B (P^N)) (T j)
    exact ⟨g,funext hg⟩
  refine (Nat.card_le_card_of_surjective assemble onto).trans_eq ?_
  have cardFin (t : ℕ) : Nat.card (Fin t) = t := by rw [Nat.card_eq_fintype_card,Fintype.card_fin]
  simp only [Nat.card_fun,cardFin,residue_card P hp N,← pow_mul]
  congr 1
  ring

/-- A complete repeated tuple certifies every subsequent equality by exact transition replay. -/
theorem replay (B : Basis (Fin r) R L) (I : Ideal R) (A : ι → L →ₗ[R] L)
    (U : ℕ → Fin b → Submodule R L) (next : ∀ n j, U (n+1) j = step A (U n j))
    {n₀ T : ℕ} (same : ∀ j, (U (n₀+T) j).map (reduce B I) = (U n₀ j).map (reduce B I)) :
    ∀ n ≥ n₀, ∀ j, (U (n+T) j).map (reduce B I) = (U n j).map (reduce B I) := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact same
  | succ k hk ih =>
    intro j
    rw [show k+1+T=k+T+1 by omega,next,next,reduce_step,reduce_step,ih j]

/-- The full state repeats by the stated residue-alphabet bound, and replays at all later blocks. -/
theorem finite_replay [IsDomain R] [IsPrincipalIdealRing R] (B : Basis (Fin r) R L)
    (P : Ideal R) [P.IsPrime] (hp : P ≠ ⊥) [Finite (R ⧸ P)] (N : ℕ)
    (A : ι → L →ₗ[R] L) (U : ℕ → Fin b → Submodule R L)
    (next : ∀ n j, U (n+1) j = step A (U n j)) :
    ∃ n₀ T : ℕ, 0 < T ∧ n₀+T ≤ Nat.card (R ⧸ P)^(N*r^2*b) ∧
      ∀ n ≥ n₀, ∀ j, (U (n+T) j).map (reduce B (P^N)) = (U n j).map (reduce B (P^N)) := by
  classical
  let bound := Nat.card (R ⧸ P)^(N*r^2*b)
  letI : Finite (R ⧸ P^N) := Nat.finite_of_card_ne_zero (by
    rw [residue_card P hp N]; exact pow_ne_zero _ Nat.card_pos.ne')
  let State := Fin b → Submodule R (Fin r → R ⧸ P^N)
  letI : Fintype State := Fintype.ofFinite _
  let s (n : ℕ) : State := fun j => (U n j).map (reduce B (P^N))
  have card : Fintype.card State ≤ bound := by
    rw [← Nat.card_eq_fintype_card]
    exact state_card P hp N r b
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (bound+1) => s i)
    (by simpa only [Fintype.card_fin] using Nat.lt_succ_of_le card)
  have usePair (u v : Fin (bound+1)) (lt : u < v) (same : s u = s v) :
      ∃ n₀ T : ℕ, 0 < T ∧ n₀+T ≤ bound ∧ ∀ n ≥ n₀, ∀ j,
        (U (n+T) j).map (reduce B (P^N)) = (U n j).map (reduce B (P^N)) := by
    have order : u.val ≤ v.val := lt.le
    refine ⟨u.val,v.val-u.val,Nat.sub_pos_of_lt lt,by omega,replay B (P^N) A U next ?_⟩
    rw [Nat.add_sub_of_le order]
    exact fun j => congrFun same.symm j
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact usePair i j lt eq
  · exact usePair j i gt eq.symm

end SpectralCertificates.FiniteResidueProfile

