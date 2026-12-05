import Mathlib

/-! Constant kernel frames transfer polynomial determinant tests to coefficient ranks. -/
namespace SpectralCertificates.FrameTransfer

noncomputable section
open Matrix Polynomial
open scoped Polynomial

variable {F : Type*} [Field F] {a b s k : ℕ}

/-- A constant matrix of corank at least s admits an independent s-frame in its kernel. -/
theorem exists_kernel_frame (N : Matrix (Fin b) (Fin a) F)
    (ha : s + k ≤ a) (hr : N.rank ≤ k) :
    ∃ V : Matrix (Fin a) (Fin s) F, LinearIndependent F V.col ∧ N * V = 0 := by
  classical
  let K := LinearMap.ker N.mulVecLin
  have dim := N.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_fin_fun] at dim
  change Module.finrank F (LinearMap.range N.mulVecLin) ≤ k at hr
  have enough : s ≤ Module.finrank F K := by dsimp [K]; omega
  let e := Fin.castLEEmb enough
  let B := Module.finBasis F K
  let f : Fin s → K := fun j => B (e j)
  have hi : LinearIndependent F f := B.linearIndependent.comp e e.injective
  let V : Matrix (Fin a) (Fin s) F := fun i j => (f j).val i
  refine ⟨V, hi.map' K.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective), ?_⟩
  ext i j
  exact congrFun (show N.mulVec (f j).val = 0 from (f j).property) i

/-- A seed preserves an independent constant frame if its image has nonzero polynomial determinant. -/
def PreservesFrames (S : Matrix (Fin s) (Fin a) F[X]) : Prop :=
  ∀ V : Matrix (Fin a) (Fin s) F, LinearIndependent F V.col →
    (S * V.map (C : F →+* F[X])).det ≠ 0

/-- A row annihilating each image of a constant null frame vanishes at rank at most k. -/
theorem row_zero_of_frame_annihilation (N : Matrix (Fin b) (Fin a) F)
    (S : Matrix (Fin s) (Fin a) F[X]) (U : Fin s → F[X])
    (ha : s + k ≤ a) (hr : N.rank ≤ k) (hs : PreservesFrames S)
    (hann : ∀ V : Matrix (Fin a) (Fin s) F, LinearIndependent F V.col → N * V = 0 →
      U ᵥ* (S * V.map (C : F →+* F[X])) = 0) : U = 0 := by
  obtain ⟨V, hi, hv⟩ := exists_kernel_frame N ha hr
  exact Matrix.eq_zero_of_vecMul_eq_zero (hs V hi) (hann V hi hv)

/-- A full polynomial identity encodes every coefficient column with one shared weight row.
The powers of X give the ordinary coefficient encoding as a special case. -/
theorem encoded_row_zero (N : Matrix (Fin b) (Fin a) F)
    (S : Matrix (Fin s) (Fin a) F[X]) (U : Fin s → F[X]) (weights : Fin b → F[X])
    (ha : s + k ≤ a) (hr : N.rank ≤ k) (hs : PreservesFrames S)
    (encode : U ᵥ* S = weights ᵥ* N.map (C : F →+* F[X])) : U = 0 := by
  apply row_zero_of_frame_annihilation N S U ha hr hs
  intro V _ hv
  rw [← Matrix.vecMul_vecMul, encode, Matrix.vecMul_vecMul, ← Matrix.map_mul, hv]
  simp

/-- A nonzero encoded row certifies rank strictly above the tested threshold. -/
theorem rank_gt_of_encoded_row_ne_zero (N : Matrix (Fin b) (Fin a) F)
    (S : Matrix (Fin s) (Fin a) F[X]) (U : Fin s → F[X]) (weights : Fin b → F[X])
    (ha : s + k ≤ a) (hs : PreservesFrames S)
    (encode : U ᵥ* S = weights ᵥ* N.map (C : F →+* F[X])) (hu : U ≠ 0) :
    k < N.rank := by
  exact lt_of_not_ge fun hr => hu (encoded_row_zero N S U weights ha hr hs encode)

end
end SpectralCertificates.FrameTransfer
