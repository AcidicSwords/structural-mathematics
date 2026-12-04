import Mathlib

/-!
Experimental promise-relative wave grammar.
This checks the unit-gauge observation law and the finite 8-class
phase/multiplier identities. The HNF acquisition and the generic
finite-ring zero-unit converse have separate executable certificates.
Not part of the immutable historical theorem ledger.
-/
namespace SpectralCertificates.PromiseDiscriminator

section UnitGauge
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def UnitRelated (R : Type*) [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] (x y : V) : Prop :=
  ∃ u : Rˣ, y = (u : R) • x

theorem unitRelated_map (T : V →ₗ[R] V) {x y : V}
    (h : UnitRelated R x y) : UnitRelated R (T x) (T y) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u, map_smul T (u : R) x⟩

theorem unit_preserves_zero (f : V →ₗ[R] R) (u : Rˣ) (x : V) :
    f ((u : R) • x) = 0 ↔ f x = 0 := by
  rw [map_smul]
  change (u : R) * f x = 0 ↔ f x = 0
  constructor
  · intro h
    have hi := congrArg (fun z : R => (↑(u⁻¹) : R) * z) h
    simpa [mul_assoc] using hi
  · intro h
    simp [h]

end UnitGauge

section SourceTable
abbrev Coeff := ZMod 16
abbrev Phase := Fin 8

def phaseA (y : Phase) : Phase :=
  ![(3 : Phase), 2, 1, 0, 7, 6, 5, 4] y
def phaseB (y : Phase) : Phase :=
  ![(1 : Phase), 0, 3, 2, 5, 4, 7, 6] y
def scaleA (y : Phase) : Coeff :=
  ![(3 : Coeff), 3, 11, 11, 7, 7, 15, 15] y
def scaleB (y : Phase) : Coeff :=
  ![(7 : Coeff), 15, 7, 15, 3, 11, 3, 11] y

theorem phase_commutes (y : Phase) :
    phaseA (phaseB y) = phaseB (phaseA y) := by
  fin_cases y <;> decide

theorem source_units (y : Phase) :
    IsUnit (scaleA y) ∧ IsUnit (scaleB y) := by
  fin_cases y <;> decide

theorem source_twisted (y : Phase) :
    scaleA y * scaleB (phaseA y) =
      (9 : Coeff) * scaleB y * scaleA (phaseB y) := by
  fin_cases y <;> decide

theorem source_complementary_squares (y : Phase) :
    (scaleA y * scaleA (phaseA y)) *
      (scaleB y * scaleB (phaseB y)) = (9 : Coeff) := by
  fin_cases y <;> decide

theorem source_fourth_A (y : Phase) :
    (scaleA y * scaleA (phaseA y)) ^ 2 = 1 := by
  fin_cases y <;> decide

theorem source_fourth_B (y : Phase) :
    (scaleB y * scaleB (phaseB y)) ^ 2 = 1 := by
  fin_cases y <;> decide

def actA (x : Coeff × Phase) : Coeff × Phase :=
  (x.1 * scaleA x.2, phaseA x.2)
def actB (x : Coeff × Phase) : Coeff × Phase :=
  (x.1 * scaleB x.2, phaseB x.2)

theorem noncommuting_witness :
    actB (actA ((1 : Coeff), (0 : Phase))) ≠
      actA (actB ((1 : Coeff), (0 : Phase))) := by
  decide

end SourceTable
end SpectralCertificates.PromiseDiscriminator
