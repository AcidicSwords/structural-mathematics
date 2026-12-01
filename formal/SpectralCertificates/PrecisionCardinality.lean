import SpectralCertificates.PrecisionQuotient
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! Count the attained observation-image quotient using integral Smith coordinates. -/

namespace SpectralCertificates.PrecisionCardinality

open scoped Matrix
open PrecisionQuotient

variable {R k : Type*} [CommRing R] [Fintype k]

/-- An ambient integral change of coordinates characterizes the actual lattice
by the divisibility of its Smith coordinates. -/
structure Chart (L : Submodule R (k → R)) (π : R) (s : k → Nat) where
  ambient : (k → R) ≃ₗ[R] (k → R)
  diagonal : ∀ z, z ∈ L ↔ ∀ i, π ^ s i ∣ ambient z i

abbrev cut (L : Submodule R (k → R)) (I : Ideal R) := (precision I).comap L.subtype

/-- Every integral linear map carries coordinatewise ideal precision into itself. -/
private theorem integral_map (f : (k → R) →ₗ[R] (k → R)) (I : Ideal R) (z : k → R)
    (h : ∀ i, z i ∈ I) : ∀ i, f z i ∈ I := by
  classical
  intro i
  rw [← Matrix.toLin'_toMatrix' f, Matrix.toLin'_apply]
  exact I.sum_mem (fun j _ => I.mul_mem_left _ (h j))

theorem chart_preserves_precision (e : (k → R) ≃ₗ[R] (k → R)) (I : Ideal R) (z : k → R) :
    (∀ i, z i ∈ I) ↔ ∀ i, e z i ∈ I := by
  refine ⟨integral_map e.toLinearMap I z, fun hz => ?_⟩
  simpa using integral_map e.symm.toLinearMap I (e z) hz

private def scale (π : R) (s : k → Nat) : (k → R) →ₗ[R] (k → R) :=
  LinearMap.pi fun i => π ^ s i • LinearMap.proj i

omit [Fintype k] in
private theorem scale_apply (π : R) (s : k → Nat) (v : k → R) (i : k) :
    scale π s v i = π ^ s i * v i := rfl

private def Chart.lift {L : Submodule R (k → R)} {π : R} {s : k → Nat}
    (C : Chart L π s) : (k → R) →ₗ[R] L :=
  (C.ambient.symm.toLinearMap.comp (scale π s)).codRestrict L fun v =>
    (C.diagonal _).2 fun i => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, scale_apply]
      exact dvd_mul_right _ _

omit [Fintype k] in
private theorem Chart.coordinates {L : Submodule R (k → R)} {π : R} {s : k → Nat}
    (C : Chart L π s) (v : k → R) (i : k) :
    C.ambient (C.lift v : k → R) i = π ^ s i * v i := by
  simp [Chart.lift, scale_apply]

omit [Fintype k] in
private theorem Chart.onto {L : Submodule R (k → R)} {π : R} {s : k → Nat}
    (C : Chart L π s) : Function.Surjective C.lift := by
  rintro ⟨z, hz⟩
  choose v hv using (C.diagonal z).1 hz
  refine ⟨v, Subtype.ext (C.ambient.injective (funext fun i => ?_))⟩
  exact (C.coordinates v i).trans (hv i).symm

/-- A rectangular image certificate supplies an integral change of ambient coordinates and its
inverse, together with both directions of generation for the diagonal image. -/
structure MatrixWitness (R k d : Type*) where
  forward : Matrix k k R
  inverse : Matrix k k R
  coefficients : Matrix k d R
  generators : Matrix d k R

section MatrixCertificate

variable {d : Type*} [Fintype d] [DecidableEq k]

def MatrixWitness.Checks (W : MatrixWitness R k d) (M : Matrix k d R) (π : R) (s : k → Nat) : Prop :=
  W.forward * W.inverse = 1 ∧ W.inverse * W.forward = 1 ∧
  W.forward * M = Matrix.diagonal (fun i => π ^ s i) * W.coefficients ∧
  (W.forward * M) * W.generators = Matrix.diagonal (fun i => π ^ s i)

instance [DecidableEq R] (W : MatrixWitness R k d) (M : Matrix k d R) (π : R) (s : k → Nat) :
    Decidable (W.Checks M π s) := by unfold MatrixWitness.Checks; infer_instance

/-- Replaying the four matrix identities proves that this very matrix has the supplied image
chart. The forward inclusion and actual preimages of every diagonal generator are both checked. -/
def checked_chart (M : Matrix k d R) (π : R) (s : k → Nat)
    (W : MatrixWitness R k d) (valid : W.Checks M π s) :
    Chart (LinearMap.range M.mulVecLin) π s := by
  obtain ⟨right, left, within, onto⟩ := valid
  let e : (k → R) ≃ₗ[R] (k → R) := {
    W.forward.mulVecLin with
    invFun := W.inverse.mulVec
    left_inv := fun z => by
      change W.inverse *ᵥ (W.forward *ᵥ z) = z
      rw [Matrix.mulVec_mulVec, left, Matrix.one_mulVec]
    right_inv := fun z => by
      change W.forward *ᵥ (W.inverse *ᵥ z) = z
      rw [Matrix.mulVec_mulVec, right, Matrix.one_mulVec] }
  refine ⟨e, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨v, rfl⟩ i
    change π ^ s i ∣ (W.forward *ᵥ (M *ᵥ v)) i
    rw [Matrix.mulVec_mulVec, within, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    exact dvd_mul_right _ _
  · intro hz
    choose v hv using hz
    have img : W.forward *ᵥ z = Matrix.diagonal (fun i => π ^ s i) *ᵥ v := by
      ext i
      exact (hv i).trans (Matrix.mulVec_diagonal (fun j : k => π ^ s j) v i).symm
    refine ⟨W.generators *ᵥ v, e.injective ?_⟩
    change W.forward *ᵥ (M *ᵥ (W.generators *ᵥ v)) = W.forward *ᵥ z
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, onto, img]

end MatrixCertificate

variable [IsDomain R]

/-- Truncated natural subtraction handles precisions at or below a mode's exponent. -/
theorem scaled_mem_power (π : R) (nonzero : π ≠ 0) (n s : Nat) (z : R) :
    π ^ s * z ∈ (Ideal.span {π} : Ideal R) ^ n ↔ z ∈ (Ideal.span {π} : Ideal R) ^ (n-s) := by
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  by_cases hs : s ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [Nat.add_sub_cancel_left, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ nonzero)]
  · have hn : n ≤ s := by omega
    simp [Nat.sub_eq_zero_of_le hn, dvd_mul_of_dvd_left (pow_dvd_pow π hn) z]

/-- The image precision quotient is linearly isomorphic to one cyclic residue
module for each diagonal coordinate. -/
noncomputable def coordinateQuotient {L : Submodule R (k → R)} {π : R} {s : k → Nat}
    (C : Chart L π s) (nonzero : π ≠ 0) (n : Nat) :
    (L ⧸ cut L ((Ideal.span {π} : Ideal R) ^ n)) ≃ₗ[R]
      (∀ i, R ⧸ (Ideal.span {π} : Ideal R) ^ (n-s i)) := by
  classical
  let P : Ideal R := Ideal.span {π}
  let f := (cut L (P ^ n)).mkQ.comp C.lift
  have onto : Function.Surjective f := (Submodule.mkQ_surjective _).comp C.onto
  let residue : k → Submodule R R := fun i => P ^ (n-s i)
  have kernel : LinearMap.ker f = Submodule.pi Set.univ residue := by
    ext z
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_pi, Set.mem_univ, forall_true_left]
    change (∀ i, (C.lift z : k → R) i ∈ P ^ n) ↔ ∀ i, z i ∈ P ^ (n - s i)
    rw [chart_preserves_precision C.ambient]
    simp only [C.coordinates, P, scaled_mem_power π nonzero]
  exact (f.quotKerEquivOfSurjective onto).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ kernel ≪≫ₗ Submodule.quotientPi residue

variable [IsDiscreteValuationRing R]

/-- Every full-rank lattice supplies such a chart, by PID Smith normal form and
the decomposition of each nonzero coefficient into a uniformizer power times a unit. -/
theorem chart_exists (L : Submodule R (k → R)) (π : R) (irr : Irreducible π)
    (full : Module.finrank R L = Module.finrank R (k → R)) : ∃ s, Nonempty (Chart L π s) := by
  classical
  let b := Pi.basisFun R k
  let top := L.smithNormalFormTopBasis b full
  let bot := L.smithNormalFormBotBasis b full
  let a := L.smithNormalFormCoeffs b full
  choose s hs using fun i => IsDiscreteValuationRing.associated_pow_irreducible
    (L.smithNormalFormCoeffs_ne_zero b full i) irr
  have divs (z : k → R) : z ∈ L ↔ ∀ i, a i ∣ top.repr z i := by
    rw [bot.mem_submodule_iff']
    have coords (c : k → R) (i : k) :
        top.repr (∑ j, c j • (bot j : k → R)) i = a i * c i := by
      simp only [bot, Submodule.smithNormalFormBotBasis_def, ← MulAction.mul_smul,
        Basis.repr_sum_self, top, a, mul_comm]
    constructor
    · rintro ⟨c, rfl⟩ i
      exact ⟨c i, coords c i⟩
    · intro h
      choose c hc using h
      exact ⟨c, top.ext_elem fun i => (hc i).trans (coords c i).symm⟩
  refine ⟨s, ⟨⟨top.equivFun, fun z => ?_⟩⟩⟩
  rw [divs]
  exact ⟨fun hz i => (hs i).symm.dvd.trans (hz i), fun hz i => (hs i).dvd.trans (hz i)⟩

/-- Exact class count on the actual image, at every precision, from any checked
Smith chart. Finite residue cardinality makes this a finite set of that size. -/
theorem card_image {L : Submodule R (k → R)} {π : R} {s : k → Nat}
    (C : Chart L π s) (irr : Irreducible π) (n : Nat) [Finite (IsLocalRing.ResidueField R)] :
    Nat.card (L ⧸ cut L ((Ideal.span {π} : Ideal R) ^ n)) =
      Nat.card (IsLocalRing.ResidueField R) ^ ∑ i, (n-s i) := by
  classical
  let P : Ideal R := Ideal.span {π}
  have prime : P.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).2 irr.prime
  letI := prime
  have nonzero : P ≠ ⊥ := fun h => irr.ne_zero (Ideal.span_singleton_eq_bot.1 h)
  have residue : Nat.card (R ⧸ P) = Nat.card (IsLocalRing.ResidueField R) := by
    dsimp [P, IsLocalRing.ResidueField]
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 irr]
  rw [Nat.card_congr (coordinateQuotient C irr.ne_zero n).toEquiv, Nat.card_pi,
    ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← residue]
  exact cardQuot_pow_of_prime (P := P) nonzero

theorem finite_image {L : Submodule R (k → R)} {π : R} {s : k → Nat}
    (C : Chart L π s) (irr : Irreducible π) (n : Nat) [Finite (IsLocalRing.ResidueField R)] :
    Finite (L ⧸ cut L ((Ideal.span {π} : Ideal R) ^ n)) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_image C irr n]
  exact pow_ne_zero _ (Nat.ne_of_gt Nat.card_pos)

/-- A full-rank image has one tuple of exponents which counts all precisions simultaneously. -/
theorem full_rank_count (L : Submodule R (k → R)) (π : R) (irr : Irreducible π)
    (full : Module.finrank R L = Module.finrank R (k → R)) [Finite (IsLocalRing.ResidueField R)] :
    ∃ s : k → Nat, ∀ n : Nat,
      Finite (L ⧸ cut L ((Ideal.span {π} : Ideal R) ^ n)) ∧
      Nat.card (L ⧸ cut L ((Ideal.span {π} : Ideal R) ^ n)) =
        Nat.card (IsLocalRing.ResidueField R) ^ ∑ i, (n-s i) := by
  obtain ⟨s, ⟨C⟩⟩ := chart_exists L π irr full
  exact ⟨s, fun n => ⟨finite_image C irr n, card_image C irr n⟩⟩

/-- Independent detector basis columns give the actual row-coordinate image full
rank, even when the image is a proper integral sublattice. The restricted coordinate
functionals are independent because evaluation on each ambient coordinate recovers
the corresponding coordinate of every detector basis vector. -/
theorem coordinates_full_rank {d m ι : Type*} [Fintype d]
    (A : ι → Matrix d d R) (B : Matrix d m R) (b : Basis k R (DetectorLattice.lattice A B)) :
    Module.finrank R (LinearMap.range (coordinates A B b)) = Module.finrank R (k → R) := by
  classical
  let L := LinearMap.range (coordinates A B b)
  let funcs : k → Module.Dual R L := fun i => (LinearMap.proj i).comp L.subtype
  have independent : LinearIndependent R funcs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp b.linearIndependent c
    apply Subtype.ext
    funext j
    have hz := LinearMap.congr_fun hc ((coordinates A B b).rangeRestrict (Pi.single j 1))
    simpa [funcs, L, coordinates, DetectorLattice.interpret, single_dotProduct,
      Finset.sum_apply, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] using hz
  let basis := (L.basisOfPid (Pi.basisFun R k)).2
  letI : Module.Finite R (Module.Dual R L) := Module.Finite.of_basis basis.dualBasis
  apply le_antisymm (Submodule.finrank_le _)
  calc Module.finrank R (k → R) = Fintype.card k := Module.finrank_eq_card_basis (Pi.basisFun R k)
    _ ≤ Module.finrank R (Module.Dual R L) := independent.fintype_card_le_finrank
    _ = Module.finrank R L := (Module.finrank_eq_card_basis basis.dualBasis).trans
      (Module.finrank_eq_card_basis basis).symm

/-- Every actual observation system with the supplied basis has one Smith profile counting
the all-word behavioral classes at every precision simultaneously. -/
theorem carrier_count_exists {d m ι : Type*} [Fintype d]
    (A : ι → Matrix d d R) (B : Matrix d m R) (b : Basis k R (DetectorLattice.lattice A B))
    (π : R) (irr : Irreducible π) [Finite (IsLocalRing.ResidueField R)] :
    ∃ s : k → Nat, ∀ n : Nat, Finite (Carrier A B b ((Ideal.span {π} : Ideal R) ^ n)) ∧
      Nat.card (Carrier A B b ((Ideal.span {π} : Ideal R) ^ n)) =
        Nat.card (IsLocalRing.ResidueField R) ^ ∑ i, (n-s i) :=
  full_rank_count _ π irr (coordinates_full_rank A B b)


/-- The four equations are checked on the coordinate matrix of the supplied observation
system itself. Its quotient classes are the all-word classes of PrecisionQuotient. -/
theorem checked_carrier_count {d m ι : Type*} [Fintype d] [DecidableEq d] [DecidableEq k]
    (A : ι → Matrix d d R) (B : Matrix d m R) (b : Basis k R (DetectorLattice.lattice A B))
    (π : R) (irr : Irreducible π) (s : k → Nat) (W : MatrixWitness R k d)
    (checked : W.Checks (LinearMap.toMatrix' (coordinates A B b)) π s)
    (n : Nat) [Finite (IsLocalRing.ResidueField R)] :
    Finite (Carrier A B b ((Ideal.span {π} : Ideal R) ^ n)) ∧
    Nat.card (Carrier A B b ((Ideal.span {π} : Ideal R) ^ n)) =
      Nat.card (IsLocalRing.ResidueField R) ^ ∑ i, (n-s i) := by
  have C := checked_chart _ _ _ W checked
  rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix'] at C
  exact ⟨finite_image C irr n, card_image C irr n⟩

section Examples

/-- Coordinate map of the four-state CO.04 example for a uniformizer π. -/
def anisotropicMatrix (π : R) : Matrix (Fin 2) (Fin 4) R :=
  ![![1,0,0,0], ![0,π^2,0,0]]

private def anisotropicWitness : MatrixWitness R (Fin 2) (Fin 4) :=
  ⟨1, 1, ![![1,0,0,0],![0,1,0,0]], ![![1,0],![0,1],![0,0],![0,0]]⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem anisotropic_checks (π : R) :
    (anisotropicWitness (R := R)).Checks (anisotropicMatrix π) π ![0,2] := by
  simp only [MatrixWitness.Checks, anisotropicWitness, Matrix.one_mul, true_and]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [anisotropicMatrix, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_succ]

/-- In the worked four-coordinate system the second mode contributes exactly n−2 digits. -/
theorem anisotropic_count (π : R) (irr : Irreducible π) (n : Nat)
    [Finite (IsLocalRing.ResidueField R)] :
    Nat.card (LinearMap.range (anisotropicMatrix π).mulVecLin ⧸
      cut (LinearMap.range (anisotropicMatrix π).mulVecLin) ((Ideal.span {π} : Ideal R) ^ n)) =
      Nat.card (IsLocalRing.ResidueField R) ^ (n + (n-2)) := by
  have C := checked_chart _ _ _ _ (anisotropic_checks π)
  simpa [Fin.sum_univ_two] using card_image C irr n

/-- The retained map over the actual p-adic integers uses p residue classes per visible digit. -/
theorem padic_anisotropic_count (p n : Nat) [Fact p.Prime] :
    Nat.card (LinearMap.range (anisotropicMatrix (p : ℤ_[p])).mulVecLin ⧸
      cut (LinearMap.range (anisotropicMatrix (p : ℤ_[p])).mulVecLin)
        ((Ideal.span {(p : ℤ_[p])} : Ideal ℤ_[p]) ^ n)) = p ^ (n + (n-2)) := by
  let e := (PadicInt.residueField (p := p)).toEquiv
  letI : Finite (IsLocalRing.ResidueField ℤ_[p]) := Finite.of_equiv (ZMod p) e.symm
  have q : Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p :=
    (Nat.card_congr e).trans (Nat.card_zmod p)
  simpa only [q] using anisotropic_count (p : ℤ_[p]) (PadicInt.irreducible_p (p := p)) n

example :
    Nat.card (LinearMap.range (anisotropicMatrix (2 : ℤ_[2])).mulVecLin ⧸
      cut (LinearMap.range (anisotropicMatrix (2 : ℤ_[2])).mulVecLin)
        ((Ideal.span {(2 : ℤ_[2])} : Ideal ℤ_[2]) ^ 3)) = 16 := by
  simpa using padic_anisotropic_count 2 3

-- Incorrect exponents, a noninvertible coordinate change, and missing actual generators
-- each fail an exact, decidable equation on the rectangular example.
example : ¬ (anisotropicWitness (R := ℤ)).Checks (anisotropicMatrix 2) 2 ![0,1] := by decide
example : ¬ (anisotropicWitness (R := ℤ)).Checks (anisotropicMatrix 3) 2 ![0,2] := by decide
example : ¬ ({ anisotropicWitness (R := ℤ) with inverse := 0 }).Checks (anisotropicMatrix 2) 2 ![0,2] := by decide
example : ¬ ({ anisotropicWitness (R := ℤ) with coefficients := 0 }).Checks (anisotropicMatrix 2) 2 ![0,2] := by decide
example : ¬ ({ anisotropicWitness (R := ℤ) with generators := 0 }).Checks (anisotropicMatrix 2) 2 ![0,2] := by decide

example {L : Submodule R (Fin 0 → R)} {s : Fin 0 → Nat} {π : R} (C : Chart L π s)
    (irr : Irreducible π) (n : Nat) [Finite (IsLocalRing.ResidueField R)] :
    Nat.card (L ⧸ cut L ((Ideal.span {π} : Ideal R) ^ n)) = 1 := by
  simpa using card_image C irr n

example {L : Submodule R (k → R)} {s : k → Nat} {π : R} (C : Chart L π s)
    (irr : Irreducible π) [Finite (IsLocalRing.ResidueField R)] :
    Nat.card (L ⧸ cut L ((Ideal.span {π} : Ideal R) ^ 0)) = 1 := by
  simpa using card_image C irr 0

example {L : Submodule R (Fin 2 → R)} {s n : Nat} {π : R} (C : Chart L π (fun _ => s))
    (irr : Irreducible π) [Finite (IsLocalRing.ResidueField R)] :
    Nat.card (L ⧸ cut L ((Ideal.span {π} : Ideal R) ^ n)) =
      Nat.card (IsLocalRing.ResidueField R) ^ (2 * (n-s)) := by
  simpa [Fin.sum_univ_two, two_mul] using card_image C irr n

end Examples

end SpectralCertificates.PrecisionCardinality
