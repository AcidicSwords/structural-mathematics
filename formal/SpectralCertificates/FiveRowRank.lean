import SpectralCertificates.FiveRowProbes
import SpectralCertificates.FrameTransfer

/-! Rank bounds for coefficient encodings by the quadratic and cubic five-coordinate seeds. -/
namespace SpectralCertificates.FiveRowRank
open Matrix Polynomial SpectralCertificates.FiveRowProbes SpectralCertificates.FrameTransfer
open scoped Polynomial
noncomputable section
variable {F : Type*} [Field F]

/-- Three polynomial rows of degree two. The five columns are the constant coordinates. -/
def quadratic : Matrix (Fin 3) (Fin 5) F[X] :=
  !![-1,X,-1,X^2-1,0; -1,X^2,-X^2,-X,0; -X,0,1,0,X^2]

/-- Two polynomial rows of degree three, dual to the quadratic rows. -/
def cubic : Matrix (Fin 2) (Fin 5) F[X] :=
  !![0,-X^3+X-1,-X^3,X^2-X,X; X^3,X^2+X,X^2,0,X^2-1]

private theorem left_inverse {s : ℕ} (V : Matrix (Fin 5) (Fin s) F)
    (hi : LinearIndependent F V.col) : ∃ L : Matrix (Fin s) (Fin 5) F, L*V=1 := by
  have hh : Function.Injective V.toLin' := Matrix.mulVec_injective_iff.mpr hi
  obtain ⟨g,hg⟩ := V.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hh)
  refine ⟨LinearMap.toMatrix' g,?_⟩
  simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id]
    using congrArg LinearMap.toMatrix' hg

private theorem two_minors (L : Matrix (Fin 2) (Fin 5) F) (V : Matrix (Fin 5) (Fin 2) F) :
    (L*V).det = dotProduct (pair (L 0) (L 1)) (pair (V.col 0) (V.col 1)) := by
  simp [Matrix.det_fin_two,Matrix.mul_apply,dotProduct,pair,Matrix.col,Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem three_minors (L : Matrix (Fin 3) (Fin 5) F) (V : Matrix (Fin 5) (Fin 3) F) :
    (L*V).det = dotProduct (triple (L 0) (L 1) (L 2)) (triple (V.col 0) (V.col 1) (V.col 2)) := by
  simp [Matrix.det_fin_three,Matrix.mul_apply,dotProduct,triple,det3,Matrix.col,Fin.sum_univ_succ]
  ring

private def cubicAction (V : Matrix (Fin 5) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F[X] :=
  cubic * V.map (C : F →+* F[X])

private def quadraticAction (V : Matrix (Fin 5) (Fin 3) F) : Matrix (Fin 3) (Fin 3) F[X] :=
  quadratic * V.map (C : F →+* F[X])

private theorem cubic_entries (V : Matrix (Fin 5) (Fin 2) F) (j : Fin 2) :
    cubicAction V 0 j = dualTop (V.col j) ∧
    cubicAction V 1 j = dualBottom (V.col j) := by
  constructor <;> simp [cubicAction,cubic,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,
    Matrix.col,dualTop,dualBottom] <;> ring

private theorem quadratic_entries (V : Matrix (Fin 5) (Fin 3) F) (j : Fin 3) :
    quadraticAction V 0 j = top (V.col j) ∧
    quadraticAction V 1 j = middle (V.col j) ∧
    quadraticAction V 2 j = bottom (V.col j) := by
  refine ⟨?_,?_,?_⟩ <;> simp [quadraticAction,quadratic,Matrix.mul_apply,Matrix.vecMul,dotProduct,
    Fin.sum_univ_succ,Matrix.col,top,middle,bottom] <;> ring

theorem cubic_preservesFrames : PreservesFrames (cubic (F:=F)) := by
  intro V hi hz
  change (cubicAction V).det = 0 at hz
  have d : dualTop (V.col 0)*dualBottom (V.col 1) -
      dualTop (V.col 1)*dualBottom (V.col 0) = 0 := by
    simpa only [Matrix.det_fin_two, (cubic_entries V _).1,(cubic_entries V _).2] using hz
  obtain ⟨L,hl⟩ := left_inverse V hi
  have eqn := two_minors L V
  simp [hl,seed_two _ _ d] at eqn

theorem quadratic_preservesFrames : PreservesFrames (quadratic (F:=F)) := by
  intro V hi hz
  change (quadraticAction V).det = 0 at hz
  have d : det3 (top (V.col 0)) (top (V.col 1)) (top (V.col 2))
      (middle (V.col 0)) (middle (V.col 1)) (middle (V.col 2))
      (bottom (V.col 0)) (bottom (V.col 1)) (bottom (V.col 2)) = 0 := by
    simp only [Matrix.det_fin_three,(quadratic_entries V _).1,(quadratic_entries V _).2.1,
      (quadratic_entries V _).2.2] at hz
    unfold det3
    linear_combination hz
  obtain ⟨L,hl⟩ := left_inverse V hi
  have eqn := three_minors L V
  simp [hl,seed_three _ _ _ d] at eqn

/-- Every nonzero polynomial input encoded by the quadratic seed has matrix rank at least three. -/
theorem quadratic_encoded_rank {b : ℕ} (N : Matrix (Fin b) (Fin 5) F) (U : Fin 3 → F[X])
    (weights : Fin b → F[X]) (hu : U ≠ 0)
    (encode : U ᵥ* quadratic = weights ᵥ* N.map (C : F →+* F[X])) : 2 < N.rank := by
  by_contra! hr
  exact hu (encoded_row_zero N quadratic U weights (by decide : 3+2≤5) hr quadratic_preservesFrames encode)

/-- Every nonzero polynomial input encoded by the cubic seed has matrix rank at least four. -/
theorem cubic_encoded_rank {b : ℕ} (N : Matrix (Fin b) (Fin 5) F) (U : Fin 2 → F[X])
    (weights : Fin b → F[X]) (hu : U ≠ 0)
    (encode : U ᵥ* cubic = weights ᵥ* N.map (C : F →+* F[X])) : 3 < N.rank := by
  by_contra! hr
  exact hu (encoded_row_zero N cubic U weights (by decide : 2+3≤5) hr cubic_preservesFrames encode)

end
end SpectralCertificates.FiveRowRank
