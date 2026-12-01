import SpectralCertificates.BlockLattice
import SpectralCertificates.FiniteResidueProfile
import Mathlib.NumberTheory.Padics.RingHoms
import SpectralCertificates.ContextualInteraction
import Mathlib.Data.Matrix.Rank

/-! Exact observed orders of rational word products and the precision needed to recover
their normalized minima from reductions of the row lattice (RR.06). -/

namespace SpectralCertificates.ValuationProfile

open Matrix Submodule Set
open scoped Matrix Pointwise

variable {s d t : ℕ}

abbrev Live (A : Fin s → CriticalRate.Mat d) :=
  ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0

def reading (A : Fin s → CriticalRate.Mat d) (O : Matrix (Fin d) (Fin t) ℚ)
    (w : List (Fin s)) (i : Fin d) (j : Fin t) : ℚ := ((w.map A).prod * O) i j

private noncomputable def values (A : Fin s → CriticalRate.Mat d) (O : Matrix (Fin d) (Fin t) ℚ)
    (p k : ℕ) : Finset ℤ := by
  classical
  let tags := (List.finite_length_eq (Fin s) k).toFinset ×ˢ (Finset.univ : Finset (Fin d × Fin t))
  exact (tags.filter (fun z => reading A O z.1 z.2.1 z.2.2 ≠ 0)).image
    (fun z => padicValRat p (reading A O z.1 z.2.1 z.2.2))

private theorem mem_values (A : Fin s → CriticalRate.Mat d) (O : Matrix (Fin d) (Fin t) ℚ)
    (p k : ℕ) (v : ℤ) :
    v ∈ values A O p k ↔ ∃ w i j, w.length = k ∧ reading A O w i j ≠ 0 ∧
      padicValRat p (reading A O w i j) = v := by
  classical
  simp only [values, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Set.Finite.mem_toFinset, Finset.mem_univ, and_true, Prod.exists, Set.mem_setOf_eq]
  constructor
  · rintro ⟨w,i,j,⟨hw,hn⟩,he⟩
    exact ⟨w,i,j,hw,hn,he⟩
  · rintro ⟨w,i,j,hw,hn,he⟩
    exact ⟨w,i,j,⟨hw,hn⟩,he⟩

private theorem right_inverse (O : Matrix (Fin d) (Fin t) ℚ) (full : O.rank = d) :
    ∃ H : Matrix (Fin t) (Fin d) ℚ, O * H = 1 := by
  have surj : Function.Surjective O.mulVecLin := LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank] using full))
  choose h hh using fun j : Fin d => surj (Pi.single j 1)
  refine ⟨fun i j => h j i, ?_⟩
  ext i j
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
    Pi.single_apply, eq_comm] using congrFun (hh j) i

private theorem values_nonempty (A : Fin s → CriticalRate.Mat d) (O : Matrix (Fin d) (Fin t) ℚ)
    (live : Live A) (full : O.rank = d) (p k : ℕ) : (values A O p k).Nonempty := by
  classical
  obtain ⟨H,recover⟩ := right_inverse O full
  obtain ⟨w,i,l,hw,nz,_⟩ := (CriticalRate.beta_attained A p live k).2.1
  have exists_read : ∃ j, reading A O w i j ≠ 0 := by
    by_contra! zero
    apply nz
    change (w.map A).prod i l = 0
    calc
      _ = (((w.map A).prod * O) * H) i l := by rw [Matrix.mul_assoc,recover,Matrix.mul_one]
      _ = 0 := by
        change ∑ j, reading A O w i j * H j l = 0
        simp [zero]
  obtain ⟨j,hj⟩ := exists_read
  exact ⟨_,(mem_values ..).2 ⟨w,i,j,hw,hj,rfl⟩⟩

/-- Minimum valuation among nonzero observations of actual length-k products. -/
noncomputable def observedMin (A : Fin s → CriticalRate.Mat d) (O : Matrix (Fin d) (Fin t) ℚ)
    (p : ℕ) (live : Live A) (full : O.rank = d) (k : ℕ) : ℤ :=
  (values A O p k).min' (values_nonempty A O live full p k)

theorem observed_minimum (A : Fin s → CriticalRate.Mat d) (O : Matrix (Fin d) (Fin t) ℚ)
    (p : ℕ) (live : Live A) (full : O.rank = d) (k : ℕ) :
    (∃ w i j, w.length = k ∧ reading A O w i j ≠ 0 ∧
      padicValRat p (reading A O w i j) = observedMin A O p live full k) ∧
    ∀ w i j, w.length = k → reading A O w i j ≠ 0 →
      observedMin A O p live full k ≤ padicValRat p (reading A O w i j) := by
  refine ⟨(mem_values ..).1 (Finset.min'_mem ..),?_⟩
  exact fun w i j hw nz => Finset.min'_le _ _ ((mem_values ..).2 ⟨w,i,j,hw,nz,rfl⟩)

theorem identity_minimum (A : Fin s → CriticalRate.Mat d) (p : ℕ) (live : Live A) (k : ℕ) :
    observedMin A (1 : CriticalRate.Mat d) p live (by simp) k = CriticalRate.finiteBeta A p live k := by
  obtain ⟨⟨w,i,j,hw,nz,earns⟩,bound⟩ := observed_minimum A (1 : CriticalRate.Mat d) p live (by simp) k
  obtain ⟨_,⟨u,l,m,hu,nu,eu⟩,lower⟩ := CriticalRate.beta_attained A p live k
  have eq (v : List (Fin s)) (q r : Fin d) : reading A 1 v q r = CriticalRate.actual A v q r := by
    simp [reading,CriticalRate.actual]
  simp only [eq] at earns nz bound
  exact le_antisymm ((bound u l m hu nu).trans_eq eu) ((lower w i j hw nz).trans_eq earns)

open private finite_sum_order from SpectralCertificates.CriticalRate in
/-- A right inverse whose entries have valuation at least −e bounds the observation
loss at every word length. Thus different choices of right inverse can certify different precisions. -/
theorem reconstruction_bound (A : Fin s → CriticalRate.Mat d) (O : Matrix (Fin d) (Fin t) ℚ)
    (p : ℕ) [Fact p.Prime] (live : Live A) (full : O.rank = d)
    (H : Matrix (Fin t) (Fin d) ℚ) (recover : O * H = 1) (e : ℤ)
    (denom : ∀ l j, H l j ≠ 0 → -e ≤ padicValRat p (H l j)) (k : ℕ) :
    observedMin A O p live full k ≤ CriticalRate.finiteBeta A p live k + e := by
  obtain ⟨w,i,j,hw,nz,att⟩ := (CriticalRate.beta_attained A p live k).2.1
  have eq : ∑ l, reading A O w i l * H l j = CriticalRate.actual A w i j := by
    change (((w.map A).prod * O) * H) i j = _
    simp [Matrix.mul_assoc,recover,CriticalRate.actual]
  have bound := finite_sum_order p (fun l => reading A O w i l * H l j) Finset.univ
    ((observedMin A O p live full k - e : ℤ) : ℝ) (fun l _ hn => by
      have h1 := left_ne_zero_of_mul hn
      have h2 := right_ne_zero_of_mul hn
      rw [padicValRat.mul h1 h2]
      have h := add_le_add ((observed_minimum A O p live full k).2 w i l hw h1) (denom l j h2)
      exact_mod_cast (by simpa only [sub_eq_add_neg] using h :
        observedMin A O p live full k - e ≤ padicValRat p (reading A O w i l) + padicValRat p (H l j))) (eq ▸ nz)
  rw [eq,att] at bound
  exact sub_le_iff_le_add.mp (by exact_mod_cast bound)

private theorem exists_offset (A : Fin s → CriticalRate.Mat d) (O : Matrix (Fin d) (Fin t) ℚ)
    (p : ℕ) [Fact p.Prime] (live : Live A) (full : O.rank = d) :
    ∃ e : ℤ, ∀ k, observedMin A O p live full k ≤ CriticalRate.finiteBeta A p live k + e := by
  obtain ⟨H,recover⟩ := right_inverse O full
  obtain ⟨m,hm⟩ := (Set.finite_range (fun z : Fin t × Fin d => padicValRat p (H z.1 z.2))).bddBelow
  exact ⟨-m, reconstruction_bound A O p live full H recover (-m)
    (fun i j _ => by simpa using hm ⟨(i,j),rfl⟩)⟩

section SmithReconstruction

open scoped nonZeroDivisors

variable {d t : ℕ}

private theorem integral_column_rank (O : Matrix (Fin d) (Fin t) ℤ)
    (full : (O.map (Int.castRingHom ℚ)).rank = d) :
    Module.finrank ℤ (LinearMap.range O.mulVecLin) = Module.finrank ℤ (Fin d → ℤ) := by
  classical
  let N := LinearMap.range O.mulVecLin
  let Q := O.map (Int.castRingHom ℚ)
  have surj : Function.Surjective Q.mulVecLin := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank,Q] using full))
  have scaled (j : Fin d) : ∃ c : ℤ, c ≠ 0 ∧ Pi.single j c ∈ N := by
    obtain ⟨v,hv⟩ := surj (Pi.single j (1 : ℚ))
    obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
    choose u hu using hc
    have scale : (Int.castRingHom ℚ) ∘ u = (c.val : ℚ) • v := by
      funext i
      simpa [Function.comp_apply,Algebra.smul_def] using hu i
    refine ⟨c.val,mem_nonZeroDivisors_iff_ne_zero.mp c.property,u,?_⟩
    funext i
    apply Int.cast_injective (α := ℚ)
    change (Int.castRingHom ℚ) ((O *ᵥ u) i) = _
    rw [RingHom.map_mulVec,scale,Matrix.mulVec_smul]
    change ((c.val : ℚ) • Q.mulVecLin v) i = _
    rw [hv]
    by_cases h : i = j
    · subst i
      simp
    · simp [Pi.single_apply,h,Ne.symm h]
  choose c hc hcN using scaled
  let g (i : Fin d) : N := ⟨Pi.single i (c i), hcN i⟩
  have li : LinearIndependent ℤ g := LinearIndependent.of_comp N.subtype
    (Pi.linearIndependent_single_of_ne_zero hc)
  exact le_antisymm N.finrank_le (by simpa using li.fintype_card_le_finrank)

open private lcm_order from SpectralCertificates.ContextualInteraction in
/-- Full rational row rank produces a right inverse with a common integral denominator.
Its order at each prime equals the greatest order of the actual Smith coefficients. -/
theorem smith_reconstruction (O : Matrix (Fin d) (Fin t) ℤ)
    (full : (O.map (Int.castRingHom ℚ)).rank = d) :
    let N := LinearMap.range O.mulVecLin
    ∃ h : Module.finrank ℤ N = Module.finrank ℤ (Fin d → ℤ),
      let a := N.smithNormalFormCoeffs (Pi.basisFun ℤ (Fin d)) h
      ∃ H : Matrix (Fin t) (Fin d) ℚ, O.map (Int.castRingHom ℚ) * H = 1 ∧
        ∀ (p : ℕ), p.Prime → ∀ l j, H l j ≠ 0 →
          -(Finset.univ.sup (fun i => padicValNat p (a i).natAbs) : ℕ) ≤ padicValRat p (H l j) := by
  classical
  let N := LinearMap.range O.mulVecLin
  let std := Pi.basisFun ℤ (Fin d)
  let rank := integral_column_rank O full
  let basis := N.smithNormalFormTopBasis std rank
  let bot := N.smithNormalFormBotBasis std rank
  let a := N.smithNormalFormCoeffs std rank
  have nz (i) : a i ≠ 0 := N.smithNormalFormCoeffs_ne_zero std rank i
  have diagonal (i) : (bot i : Fin d → ℤ) = a i • basis i := N.smithNormalFormBotBasis_def std rank i
  let D := Finset.univ.lcm fun i => (a i).natAbs
  have D0 : D ≠ 0 := (lcm_order (fun i => (a i).natAbs) (fun i => Int.natAbs_ne_zero.mpr (nz i)) Finset.univ 2 (by decide)).1
  have DQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr D0
  have clears (x : Fin d → ℤ) : (D : ℤ) • x ∈ N := by
    rw [← basis.sum_repr x,Finset.smul_sum]
    refine N.sum_mem (fun i _ => ?_)
    rw [smul_comm]
    apply N.smul_mem
    have dvd : (a i).natAbs ∣ D := Finset.dvd_lcm (Finset.mem_univ i)
    obtain ⟨q,hq⟩ := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr dvd)
    rw [hq,mul_comm,MulAction.mul_smul]
    exact N.smul_mem q ((diagonal i) ▸ (bot i).property)
  have columns (j : Fin d) : ∃ y : Fin t → ℤ, O.mulVecLin y = (D : ℤ) • Pi.single j (1 : ℤ) :=
    clears (Pi.single j 1)
  choose Y hY using columns
  let C : Matrix (Fin t) (Fin d) ℤ := fun l j => Y j l
  have integral : O * C = (D : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
    ext i j
    have eq := congrFun (hY j) i
    simpa [C,Matrix.mul_apply,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
      Matrix.one_apply,Pi.single_apply,eq_comm] using eq
  have rat : O.map (Int.castRingHom ℚ) * C.map (Int.castRingHom ℚ) =
      (D : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ) := by
    rw [← Matrix.map_mul,integral]
    ext i j
    change (((D : ℤ) * (1 : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ℚ) =
      (D : ℚ) * (1 : Matrix (Fin d) (Fin d) ℚ) i j
    by_cases e : i = j <;> simp [Matrix.one_apply,e]
  let H := (D : ℚ)⁻¹ • C.map (Int.castRingHom ℚ)
  refine ⟨rank,H,?_,?_⟩
  · change O.map (Int.castRingHom ℚ) * ((D : ℚ)⁻¹ • C.map (Int.castRingHom ℚ)) = 1
    rw [Matrix.mul_smul,rat,smul_smul,inv_mul_cancel₀ DQ,one_smul]
  · intro p hp l j hH
    letI : Fact p.Prime := ⟨hp⟩
    change (D : ℚ)⁻¹ * (C l j : ℚ) ≠ 0 at hH
    change -((Finset.univ.sup (fun i => padicValNat p (a i).natAbs) : ℕ) : ℤ) ≤
      padicValRat p ((D : ℚ)⁻¹ * (C l j : ℚ))
    have hC := right_ne_zero_of_mul hH
    have hn : (0 : ℤ) ≤ padicValRat p (C l j : ℚ) := by
      rw [padicValRat.of_int]
      exact Int.natCast_nonneg _
    rw [mul_comm,← div_eq_mul_inv,padicValRat.div hC DQ,padicValRat.of_nat,
      (lcm_order (fun i => (a i).natAbs) (fun i => Int.natAbs_ne_zero.mpr (nz i)) Finset.univ p hp).2]
    omega

open private finite_sum_order from SpectralCertificates.CriticalRate in
/-- For an integral full-row-rank rectangular observation the loss is between zero
and the maximum p-order of the Smith coefficients of its actual column lattice. -/
theorem smith_observation_bounds (A : Fin s → CriticalRate.Mat d) (O : Matrix (Fin d) (Fin t) ℤ)
    (p : ℕ) [hp : Fact p.Prime] (live : Live A) (full : (O.map (Int.castRingHom ℚ)).rank = d) :
    let N := LinearMap.range O.mulVecLin
    ∃ h : Module.finrank ℤ N = Module.finrank ℤ (Fin d → ℤ),
      let a := N.smithNormalFormCoeffs (Pi.basisFun ℤ (Fin d)) h
      ∀ k, CriticalRate.finiteBeta A p live k ≤ observedMin A (O.map (Int.castRingHom ℚ)) p live full k ∧
        observedMin A (O.map (Int.castRingHom ℚ)) p live full k ≤ CriticalRate.finiteBeta A p live k +
          (Finset.univ.sup (fun i => padicValNat p (a i).natAbs) : ℕ) := by
  obtain ⟨h,H,recover,denom⟩ := smith_reconstruction O full
  refine ⟨h,fun k => ⟨?_,reconstruction_bound A _ p live full H recover _ (denom p hp.out) k⟩⟩
  obtain ⟨w,i,j,hw,nz,eq⟩ := (observed_minimum A _ p live full k).1
  rw [← eq]
  change CriticalRate.finiteBeta A p live k ≤ padicValRat p
    (∑ l, CriticalRate.actual A w i l * (O l j : ℚ))
  have bound := finite_sum_order p (fun l => CriticalRate.actual A w i l * (O l j : ℚ)) Finset.univ
    (CriticalRate.finiteBeta A p live k : ℝ) (fun l _ ne => by
      rw [padicValRat.mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),padicValRat.of_int]
      exact_mod_cast (show CriticalRate.finiteBeta A p live k ≤ _ from
        ((CriticalRate.beta_attained A p live k).2.2 w i l hw (left_ne_zero_of_mul ne)).trans
          (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)))) nz
  exact_mod_cast bound

end SmithReconstruction

section OptimalDenominators

open private finite_sum_order from SpectralCertificates.CriticalRate in
private theorem smith_product_order {d n t : ℕ} (p : ℕ) [Fact p.Prime]
    (U : Matrix (Fin d) (Fin n) ℚ) (V : Matrix (Fin n) (Fin t) ℚ) (u v : ℤ)
    (hu : ∀ i l, U i l ≠ 0 → u ≤ padicValRat p (U i l))
    (hv : ∀ l j, V l j ≠ 0 → v ≤ padicValRat p (V l j)) (i j) (nz : (U*V) i j ≠ 0) :
    u+v ≤ padicValRat p ((U*V) i j) := by
  let f (l : Fin n) := U i l * V l j
  have h (l) (nz : f l ≠ 0) : u+v ≤ padicValRat p (f l) := by
    have hU := left_ne_zero_of_mul nz
    have hV := right_ne_zero_of_mul nz
    rw [show padicValRat p (f l) = _ from padicValRat.mul (p := p) hU hV]
    exact add_le_add (hu i l hU) (hv l j hV)
  exact_mod_cast finite_sum_order p f Finset.univ ((u+v : ℤ) : ℝ)
    (fun l _ ne => by exact_mod_cast h l ne) nz

/-- Every rational right inverse with entry orders at least −B must use B at least
the maximum valuation of the observation lattice's Smith coefficients. -/
theorem smith_denominator_optimal {d t : ℕ} (O : Matrix (Fin d) (Fin t) ℤ)
    (rank : Module.finrank ℤ (LinearMap.range O.mulVecLin) = Module.finrank ℤ (Fin d → ℤ))
    (p : ℕ) [Fact p.Prime] (B : ℕ) (G : Matrix (Fin t) (Fin d) ℚ)
    (right : O.map (Int.castRingHom ℚ) * G = 1)
    (bound : ∀ l j, G l j ≠ 0 → -(B : ℤ) ≤ padicValRat p (G l j)) :
    Finset.univ.sup (fun i => padicValNat p
      (((LinearMap.range O.mulVecLin).smithNormalFormCoeffs (Pi.basisFun ℤ (Fin d)) rank i).natAbs)) ≤ B := by
  classical
  let N := LinearMap.range O.mulVecLin
  let std := Pi.basisFun ℤ (Fin d)
  let basis := N.smithNormalFormTopBasis std rank
  let bot := N.smithNormalFormBotBasis std rank
  let a := N.smithNormalFormCoeffs std rank
  let P := basis.toMatrix std
  let R := std.toMatrix basis
  let col (j : Fin t) : N := ⟨Oᵀ j,Pi.single j 1,Matrix.mulVec_single_one O j⟩
  let C := bot.toMatrix col
  have diagonal (i) : (bot i : Fin d → ℤ) = a i • basis i := N.smithNormalFormBotBasis_def std rank i
  have fact : P*O = Matrix.diagonal a * C := by
    calc
      P*O = P*std.toMatrix (fun j => Oᵀ j) := rfl
      _ = basis.toMatrix (fun j => Oᵀ j) := basis.toMatrix_mul_toMatrix std _
      _ = Matrix.diagonal a * C := by
        ext i j
        rw [Matrix.diagonal_mul]
        have coord : (basis.coord i).comp N.subtype = a i • bot.coord i := by
          apply bot.ext
          intro l
          simp only [LinearMap.comp_apply,Submodule.subtype_apply,diagonal,map_smul,LinearMap.smul_apply,
            Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
          split <;> simp_all
        exact LinearMap.congr_fun coord (col j)
  let cast := Int.castRingHom ℚ
  let W := C.map cast * G * R.map cast
  have dmap : (Matrix.diagonal a).map cast = Matrix.diagonal (fun i => (a i : ℚ)) := by
    ext i j
    by_cases eq : i = j <;> simp [Matrix.diagonal_apply,eq,cast]
  have one : Matrix.diagonal (fun i => (a i : ℚ)) * W = 1 := calc
    _ = ((Matrix.diagonal a * C).map cast) * G * R.map cast := by
      simp only [W,Matrix.map_mul,dmap,Matrix.mul_assoc]
    _ = ((P*O).map cast) * G * R.map cast := by rw [fact]
    _ = (P.map cast) * R.map cast := by rw [Matrix.map_mul,Matrix.mul_assoc _ _ G,right,mul_one]
    _ = 1 := by
      rw [← Matrix.map_mul, show P*R=1 from basis.toMatrix_mul_toMatrix_flip std]
      simp [cast]
  have intOrder {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (i j) (_ : M.map cast i j ≠ 0) :
      (0 : ℤ) ≤ padicValRat p (M.map cast i j) := by
    change 0 ≤ padicValRat p (M i j : ℚ)
    rw [padicValRat.of_int]
    exact Int.natCast_nonneg _
  have left (i j) (nz : (C.map cast * G) i j ≠ 0) : -(B : ℤ) ≤ padicValRat p ((C.map cast * G) i j) := by
    simpa using smith_product_order p _ _ 0 (-(B : ℤ)) (intOrder C) bound i j nz
  apply Finset.sup_le
  intro i _
  have eq := congrFun (congrFun one i) i
  rw [Matrix.diagonal_mul,Matrix.one_apply_eq] at eq
  have both : (a i : ℚ) * W i i ≠ 0 := eq ▸ one_ne_zero
  have nz := right_ne_zero_of_mul both
  have hW := smith_product_order p _ _ (-(B : ℤ)) 0 left (intOrder R) i i nz
  have vzero : padicValRat p (a i : ℚ) + padicValRat p (W i i) = 0 := by
    rw [← padicValRat.mul (left_ne_zero_of_mul both) nz,eq,padicValRat.one]
  rw [padicValRat.of_int] at vzero
  change (padicValNat p (a i).natAbs : ℤ) + padicValRat p (W i i) = 0 at vzero
  change -(B : ℤ)+0 ≤ padicValRat p (W i i) at hW
  change padicValNat p (a i).natAbs ≤ B
  omega

end OptimalDenominators

section Precision

variable (p : ℕ) [Fact p.Prime]

private theorem integral_scalar (x : ℤ_[p]) :
    (0 : WithTop ℤ) ≤ Padic.addValuation (x : ℚ_[p]) := by
  by_cases h : (x : ℚ_[p]) = 0
  · simp [h]
  rw [Padic.addValuation.apply h]
  exact_mod_cast ((Padic.norm_le_one_iff_val_nonneg _).1 x.property)

private def orderCut (u : ℤ) : Submodule ℤ_[p] ℚ_[p] where
  carrier := {x | (u : WithTop ℤ) ≤ Padic.addValuation x}
  zero_mem' := by simp
  add_mem' := fun hx hy => Padic.addValuation.map_le_add hx hy
  smul_mem' a x hx := by
    change (u : WithTop ℤ) ≤ Padic.addValuation ((a : ℚ_[p]) * x)
    rw [AddValuation.map_mul]
    simpa using add_le_add (integral_scalar p a) hx

noncomputable def observer (O : Matrix (Fin d) (Fin t) ℚ) :
    (Fin d → ℚ_[p]) →ₗ[ℤ_[p]] (Fin t → ℚ_[p]) :=
  ((O.map (Rat.castHom ℚ_[p])).vecMulLinear).restrictScalars ℤ_[p]

/-- All outputs of a row have valuation at least u. Zero readings satisfy every cut. -/
noncomputable def observationCut (O : Matrix (Fin d) (Fin t) ℚ) (u : ℤ) : Submodule ℤ_[p] (Fin d → ℚ_[p]) where
  carrier := {x | ∀ j, observer p O x j ∈ orderCut p u}
  zero_mem' := by intro j; simp
  add_mem' := fun hx hy j => by simpa using (orderCut p u).add_mem (hx j) (hy j)
  smul_mem' := fun r x hx j => by simpa using (orderCut p u).smul_mem r (hx j)

private theorem cut_antitone (O : Matrix (Fin d) (Fin t) ℚ) {u v : ℤ} (h : u ≤ v) :
    observationCut p O v ≤ observationCut p O u := by
  intro x hx j
  exact (WithTop.coe_le_coe.2 h).trans (hx j)

/-- A cut on the entire lattice can be tested on the rows of any integral basis. -/
theorem basis_floor_iff (O : Matrix (Fin d) (Fin t) ℚ) (L : Submodule ℤ_[p] (Fin d → ℚ_[p]))
    {r : ℕ} (B : Basis (Fin r) ℤ_[p] L) (c : ℤ) :
    L ≤ observationCut p O c ↔ ∀ i j, (c : WithTop ℤ) ≤ Padic.addValuation (observer p O (B i) j) := by
  constructor
  · exact fun h i => h (B i).property
  · intro h x hx
    let y : L := ⟨x,hx⟩
    have decomp := congrArg L.subtype (B.sum_repr y)
    change L.subtype y ∈ _
    rw [← decomp,map_sum]
    exact (observationCut p O c).sum_mem fun i _ => (observationCut p O c).smul_mem _ (h i)

private theorem floor_basis (O : Matrix (Fin d) (Fin t) ℚ) (L : Submodule ℤ_[p] (Fin d → ℚ_[p]))
    {r : ℕ} (B : Basis (Fin r) ℤ_[p] L) : ∃ ell : ℤ, L ≤ observationCut p O ell := by
  obtain ⟨ell,h⟩ := (Set.finite_range
    (fun ij : Fin r × Fin t => (observer p O (B ij.1) ij.2).valuation)).bddBelow
  refine ⟨ell,(basis_floor_iff p O L B ell).2 ?_⟩
  intro i j
  by_cases hz : observer p O (B i) j = 0
  · simp [hz]
  rw [Padic.addValuation.apply hz]
  exact WithTop.coe_le_coe.2 (h ⟨(i,j),rfl⟩)

private theorem scaled_cut (O : Matrix (Fin d) (Fin t) ℚ) (ell : ℤ) (N : ℕ)
    (x : Fin d → ℚ_[p]) (hx : x ∈ observationCut p O ell) :
    (p : ℤ_[p])^N • x ∈ observationCut p O (N+ell) := by
  intro j
  change ((N+ell : ℤ) : WithTop ℤ) ≤ Padic.addValuation (observer p O ((p : ℤ_[p])^N • x) j)
  rw [map_smul,Pi.smul_apply]
  change _ ≤ Padic.addValuation (((p : ℤ_[p])^N : ℤ_[p]) * (observer p O x j) : ℚ_[p])
  have pv : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [PadicInt.coe_pow,PadicInt.coe_natCast,AddValuation.map_mul,
    Padic.addValuation.apply (pow_ne_zero _ pv),Padic.valuation_pow,Padic.valuation_p,mul_one,
    WithTop.coe_add]
  exact add_le_add_left (hx j) _

/-- Exactness of truncated readings. Equal images under a reduction with kernel p^N L
have equal attained minima whenever both are at most N+ell. The cut criterion
expresses attainment without requiring a particular choice of row generators. -/
theorem truncated_minima {E : Type*} [AddCommGroup E] [Module ℤ_[p] E]
    (O : Matrix (Fin d) (Fin t) ℚ) (L : Submodule ℤ_[p] (Fin d → ℚ_[p]))
    (red : L →ₗ[ℤ_[p]] E) (N : ℕ)
    (kernel : LinearMap.ker red = (p : ℤ_[p])^N • (⊤ : Submodule ℤ_[p] L))
    (ell : ℤ) (floorL : L ≤ observationCut p O ell) (U V : Submodule ℤ_[p] L)
    (same : U.map red = V.map red) (u v : ℤ)
    (readsU : ∀ c, U ≤ (observationCut p O c).comap L.subtype ↔ c ≤ u)
    (readsV : ∀ c, V ≤ (observationCut p O c).comap L.subtype ↔ c ≤ v)
    (hu : u ≤ N+ell) (hv : v ≤ N+ell) : u = v := by
  have lifts := congrArg (Submodule.comap red) same
  simp only [Submodule.comap_map_eq] at lifts
  have cutoff (c : ℤ) (hc : c ≤ N+ell) :
      LinearMap.ker red ≤ (observationCut p O c).comap L.subtype := by
    rw [kernel]
    intro x hx
    obtain ⟨y,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).1 hx
    exact cut_antitone p O hc (scaled_cut p O ell N y (floorL y.property))
  have agree (c : ℤ) (hc : c ≤ N+ell) : c ≤ u ↔ c ≤ v := by
    rw [← readsU, ← readsV]
    simpa only [sup_le_iff, and_iff_left (cutoff c hc)] using
      (congrArg (fun W : Submodule ℤ_[p] L => W ≤ (observationCut p O c).comap L.subtype) lifts).to_iff
  exact le_antisymm ((agree u hu).1 le_rfl) ((agree v hv).2 le_rfl)

/-- A reading strictly below the error floor survives every change of representative. -/
theorem reading_survives (O : Matrix (Fin d) (Fin t) ℚ) (L : Submodule ℤ_[p] (Fin d → ℚ_[p]))
    (ell : ℤ) (floorL : L ≤ observationCut p O ell) (N : ℕ)
    (x : Fin d → ℚ_[p]) (y : L) (j : Fin t)
    (low : Padic.addValuation (observer p O x j) < ((N+ell : ℤ) : WithTop ℤ)) :
    Padic.addValuation (observer p O (x+(p : ℤ_[p])^N • (y : Fin d → ℚ_[p])) j) =
      Padic.addValuation (observer p O x j) := by
  rw [map_add,Pi.add_apply]
  exact Padic.addValuation.map_add_eq_of_lt_left (low.trans_le
    (scaled_cut p O ell N y (floorL y.property) j))

end Precision

section WordLayers

variable (A : Fin s → CriticalRate.Mat d) (O : Matrix (Fin d) (Fin t) ℚ) (p : ℕ) [hp : Fact p.Prime]

private theorem observe_normalized (a : ℤ) (n : ℕ) (w : List (Fin s)) (i : Fin d) (j : Fin t) :
    observer p O (BlockLattice.normalizedRow A p a n w i) j =
      (p : ℚ_[p])^(-a*(n:ℤ)) * (reading A O w i j : ℚ_[p]) := by
  change ∑ l, BlockLattice.normalizedRow A p a n w i l * ((O l j : ℚ) : ℚ_[p]) = _
  simp only [BlockLattice.normalizedRow_apply,reading,Matrix.mul_apply,Rat.cast_sum,
    Rat.cast_mul,Rat.cast_zpow,Rat.cast_natCast,Finset.mul_sum,CriticalRate.actual,mul_assoc]

private theorem reading_in_cut (a : ℤ) (n : ℕ) (w : List (Fin s)) (i : Fin d) (j : Fin t) (c : ℤ) :
    (c : WithTop ℤ) ≤ Padic.addValuation (observer p O (BlockLattice.normalizedRow A p a n w i) j) ↔
      (reading A O w i j ≠ 0 → c ≤ padicValRat p (reading A O w i j) - a*n) := by
  rw [observe_normalized]
  by_cases hz : reading A O w i j = 0
  · simp [hz]
  have nz : (reading A O w i j : ℚ_[p]) ≠ 0 := by exact_mod_cast hz
  have pn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp only [AddValuation.map_mul,Padic.addValuation.apply (zpow_ne_zero _ pn),
    Padic.addValuation.apply nz,Padic.valuation_zpow,Padic.valuation_p,mul_one,
    Padic.valuation_ratCast,← WithTop.coe_add,WithTop.coe_le_coe,hz,not_false_eq_true,true_implies]
  constructor
  · intro h _
    linarith
  · intro h
    linarith [h hz]

/-- The cut of the normalized length layer is exactly the valuation threshold of
the original observed products, shifted by a times the block number. -/
theorem normalized_layer_cut (live : Live A) (full : O.rank = d) (a : ℤ) (b n : ℕ)
    (j : Fin b) (c : ℤ) :
    BlockLattice.inside A p a b n j ≤ (observationCut p O c).comap (BlockLattice.lattice A p a b).subtype ↔
      c ≤ observedMin A O p live full (b*n+j.val) - a*n := by
  rw [← Submodule.map_le_iff_le_comap,BlockLattice.inside_map,BlockLattice.layer,Submodule.span_le]
  obtain ⟨⟨w,i,l,hw,hn,eq⟩,lower⟩ := observed_minimum A O p live full (b*n+j.val)
  constructor
  · intro h
    have mem := h (show BlockLattice.normalizedRow A p a n w i ∈ _ from ⟨w,i,hw,rfl⟩)
    simpa only [eq] using (reading_in_cut A O p a n w i l c).1 (mem l) hn
  · rintro hc _ ⟨v,q,hv,rfl⟩ z
    apply (reading_in_cut A O p a n v q z c).2
    exact fun nz => hc.trans (sub_le_sub_right (lower v q z hv nz) _)

open private beta_zero block_rate from SpectralCertificates.CriticalRate in
private theorem uniform_upper (live : Live A) (full : O.rank = d)
    (a : ℤ) (b : ℕ) (hb : 0 < b) (great : IsGreatest {q | CriticalRate.CommonRate A p q} ((a:ℝ)/b))
    (e : ℤ) (offset : ∀ k, observedMin A O p live full k ≤ CriticalRate.finiteBeta A p live k + e)
    (n j : ℕ) : observedMin A O p live full (b*n+j) - a*n ≤ ⌊((a:ℝ)/b)*j⌋ + e := by
  let μ : ℝ := (a:ℝ)/b
  have beta (k : ℕ) : (CriticalRate.finiteBeta A p live k : ℝ) ≤ μ*k := by
    cases k with
    | zero => simp [beta_zero]
    | succ k =>
      have pos : (0:ℝ) < (k+1 : ℕ) := by positivity
      exact (div_le_iff₀ pos).1 (great.2 (block_rate A p live (k+1) (by omega)))
  have denom : μ*(b:ℝ) = a := div_mul_cancel₀ _ (by exact_mod_cast hb.ne')
  have ub := beta (b*n+j)
  simp only [Nat.cast_add,Nat.cast_mul,mul_add,← mul_assoc,denom] at ub
  have fl : CriticalRate.finiteBeta A p live (b*n+j) - a*n ≤ ⌊μ*j⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  linarith [offset (b*n+j)]

end WordLayers

section Periodicity

open FiniteResidueProfile

/-- A uniform ceiling for the normalized observable minima, allowing either sign
of a. For a nonnegative slope the first term is exactly floor((a/b)(b−1)). -/
noncomputable def ceilingFor (a : ℤ) (b : ℕ) (e : ℤ) : ℤ :=
  ⌊max 0 ((a:ℝ)/b) * ((b-1 : ℕ) : ℝ)⌋ + e

private theorem normalized_ceiling (A : Fin s → CriticalRate.Mat d) (O : Matrix (Fin d) (Fin t) ℚ)
    (p : ℕ) [Fact p.Prime] (live : Live A) (full : O.rank = d)
    (a : ℤ) (b : ℕ) (hb : 0 < b) (great : IsGreatest {q | CriticalRate.CommonRate A p q} ((a:ℝ)/b))
    (e : ℤ) (offset : ∀ k, observedMin A O p live full k ≤ CriticalRate.finiteBeta A p live k + e)
    (n : ℕ) (j : Fin b) : observedMin A O p live full (b*n+j.val) - a*n ≤ ceilingFor a b e := by
  apply (uniform_upper A O p live full a b hb great e offset n j.val).trans
  apply add_le_add_right (Int.floor_mono _) _
  exact mul_le_mul (le_max_right ..) (by exact_mod_cast (show j.val ≤ b-1 by omega)) (by positivity)
    (le_max_left ..)

/-- The full reduced state is determined by the original word rows and this lattice basis. -/
noncomputable def reducedLayer (A : Fin s → CriticalRate.Mat d) (p : ℕ) [Fact p.Prime]
    (a : ℤ) (b : ℕ) (B : Basis (Fin d) ℤ_[p] (BlockLattice.lattice A p a b)) (N n : ℕ)
    (j : Fin b) := (BlockLattice.inside A p a b n j).map
      (reduce B ((Ideal.span {(p : ℤ_[p])})^N))

/-- Replaying a supplied equality of complete block states proves the affine law for
every later word length. The observation and its uniform upper bound refer to the actual source. -/
theorem period_from_repeat (A : Fin s → CriticalRate.Mat d) (O : Matrix (Fin d) (Fin t) ℚ)
    (p : ℕ) [Fact p.Prime] (live : Live A) (full : O.rank = d) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (great : IsGreatest {q | CriticalRate.CommonRate A p q} ((a:ℝ)/b))
    (B : Basis (Fin d) ℤ_[p] (BlockLattice.lattice A p a b)) (N n₀ T : ℕ)
    (same : ∀ j, reducedLayer A p a b B N (n₀+T) j = reducedLayer A p a b B N n₀ j)
    (ell e : ℤ) (floorL : BlockLattice.lattice A p a b ≤ observationCut p O ell)
    (offset : ∀ k, observedMin A O p live full k ≤ CriticalRate.finiteBeta A p live k + e)
    (precision : ceilingFor a b e ≤ N+ell) :
    ∀ k ≥ b*n₀, observedMin A O p live full (k+b*T) = observedMin A O p live full k + a*T := by
  have repeats := replay B (Ideal.span {(p : ℤ_[p])}^N) (BlockLattice.transition A p a b)
    (BlockLattice.inside A p a b) (BlockLattice.inside_advance A p a b) same
  intro k hk
  let n := k/b
  let j : Fin b := ⟨k%b,Nat.mod_lt k hb⟩
  have hn : n₀ ≤ n := (Nat.le_div_iff_mul_le hb).2 (by simpa [Nat.mul_comm] using hk)
  have parts : b*n+j.val = k := Nat.div_add_mod k b
  have nextParts : b*(n+T)+j.val = k+b*T := by rw [Nat.mul_add, ← parts]; omega
  have bound := normalized_ceiling A O p live full a b hb great e offset
  have eq := truncated_minima p O (BlockLattice.lattice A p a b) _ N (ker_reduce_power B _ N)
    ell floorL _ _ (repeats n hn j) _ _ (normalized_layer_cut A O p live full a b (n+T) j)
    (normalized_layer_cut A O p live full a b n j) ((bound (n+T) j).trans precision)
    ((bound n j).trans precision)
  rw [nextParts,parts,Nat.cast_add,mul_add] at eq
  linarith

private theorem residue_order (p : ℕ) [Fact p.Prime] :
    Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) = p := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact (Nat.card_congr (PadicInt.residueField (p:=p)).toEquiv).trans (by simp)

/-- At a fixed precision a single pair of complete states works for every observable
whose readings that precision distinguishes. The bound is finite and can be exponential. -/
theorem common_period_at_precision (A : Fin s → CriticalRate.Mat d) (p : ℕ) [hp : Fact p.Prime]
    (live : Live A) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (great : IsGreatest {q | CriticalRate.CommonRate A p q} ((a:ℝ)/b))
    (B : Basis (Fin d) ℤ_[p] (BlockLattice.lattice A p a b)) (N : ℕ) :
    ∃ n₀ T : ℕ, 0 < T ∧ n₀+T ≤ p^(N*d^2*b) ∧
      (∀ j, reducedLayer A p a b B N (n₀+T) j = reducedLayer A p a b B N n₀ j) ∧
      ∀ (t : ℕ) (O : Matrix (Fin d) (Fin t) ℚ) (full : O.rank = d) (ell e : ℤ),
        BlockLattice.lattice A p a b ≤ observationCut p O ell →
        (∀ k, observedMin A O p live full k ≤ CriticalRate.finiteBeta A p live k + e) →
        ceilingFor a b e ≤ N+ell → ∀ k ≥ b*n₀,
        observedMin A O p live full (k+b*T) = observedMin A O p live full k + a*T := by
  let P := Ideal.span {(p : ℤ_[p])}
  have nz : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  letI : P.IsPrime := (Ideal.span_singleton_prime nz).2 PadicInt.prime_p
  have nonzero : P ≠ ⊥ := fun h => nz (Ideal.span_singleton_eq_bot.1 h)
  letI : Finite (ℤ_[p] ⧸ P) := Nat.finite_of_card_ne_zero (by rw [show Nat.card (ℤ_[p] ⧸ P) = p from residue_order p]; exact hp.out.ne_zero)
  obtain ⟨n₀,T,pos,size,all⟩ := finite_replay B P nonzero N (BlockLattice.transition A p a b)
    (BlockLattice.inside A p a b) (BlockLattice.inside_advance A p a b)
  have same := all n₀ le_rfl
  refine ⟨n₀,T,pos,?_,same,?_⟩
  · simpa only [P,residue_order] using size
  · intro t O full ell e floorL offset prec
    exact period_from_repeat A O p live full a b hb great B N n₀ T same ell e floorL offset prec

/-- The whole raw and observed order sequences of a nonnilpotent rational family at p
are eventually affine-periodic with a common shift. The drift is the numerator of the
actual optimal rate times the block period. This also covers nonintegral letters and observations. -/
theorem affine_periodic (A : Fin s → CriticalRate.Mat d) (O : Matrix (Fin d) (Fin t) ℚ)
    (p : ℕ) [hp : Fact p.Prime] (live : Live A) (full : O.rank = d) :
    ∃ μ : ℚ, μ.den ≤ d ∧ IsGreatest {q | CriticalRate.CommonRate A p q} (μ : ℝ) ∧
      ∃ n₀ T : ℕ, 0 < T ∧ ∀ k ≥ μ.den*n₀,
        observedMin A O p live full (k+μ.den*T) = observedMin A O p live full k + μ.num*T ∧
        CriticalRate.finiteBeta A p live (k+μ.den*T) = CriticalRate.finiteBeta A p live k + μ.num*T := by
  obtain ⟨μ,degree,great,_⟩ := CriticalRate.exact_word_rate A p live
  have slope : (μ:ℝ) = (μ.num:ℝ)/μ.den := Rat.cast_def μ
  have great' : IsGreatest {q | CriticalRate.CommonRate A p q} ((μ.num:ℝ)/μ.den) := slope ▸ great
  let L := BlockLattice.lattice A p μ.num μ.den
  obtain ⟨fin,free,rank⟩ := BlockLattice.lattice_full A p μ.num μ.den μ.den_pos great'.1
  letI : Module.Finite ℤ_[p] L := fin
  letI : Module.Free ℤ_[p] L := free
  let B := Module.finBasisOfFinrankEq ℤ_[p] L rank
  let I : CriticalRate.Mat d := 1
  have idFull : I.rank = d := by simp [I]
  obtain ⟨ellO,hO⟩ := floor_basis p O L B
  obtain ⟨ellI,hI⟩ := floor_basis p I L B
  obtain ⟨e,offset⟩ := exists_offset A O p live full
  let top := max (ceilingFor μ.num μ.den e - ellO) (ceilingFor μ.num μ.den 0 - ellI)
  let N := top.toNat+1
  have large : top < (N:ℤ) := by dsimp [N]; omega
  have precO : ceilingFor μ.num μ.den e ≤ N+ellO := by
    have := le_max_left (ceilingFor μ.num μ.den e - ellO) (ceilingFor μ.num μ.den 0 - ellI)
    dsimp only [top] at large
    omega
  have precI : ceilingFor μ.num μ.den 0 ≤ N+ellI := by
    have := le_max_right (ceilingFor μ.num μ.den e - ellO) (ceilingFor μ.num μ.den 0 - ellI)
    dsimp only [top] at large
    omega
  obtain ⟨n₀,T,pos,_,_,every⟩ := common_period_at_precision A p live μ.num μ.den μ.den_pos great' B N
  have obs := every t O full ellO e hO offset precO
  have raw := every d I idFull ellI 0 hI (fun k => by simp [I,identity_minimum]) precI
  refine ⟨μ,degree,great,n₀,T,pos,fun k hk => ⟨obs k hk,?_⟩⟩
  simpa only [I,identity_minimum] using raw k hk

end Periodicity

section JordanProfile

open CriticalRate

/-- The one-letter integral Jordan family viewed in the rational source model. -/
def jordanFamily (p : ℕ) : Fin 1 → Mat 2 := fun _ => !![(p : ℚ),1;0,p]

private theorem jordan_word (p : ℕ) (w : List (Fin 1)) :
    (w.map (jordanFamily p)).prod = (jordanFamily p 0)^w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,ih,pow_succ']
    rfl

/-- The actual product at positive length, factored without a negative exponent. -/
theorem jordan_power (p k : ℕ) :
    (jordanFamily p 0)^(k+1) = (p : ℚ)^k • (!![(p : ℚ),((k+1 : ℕ) : ℚ);0,p] : Mat 2) := by
  induction k with
  | zero => simp [jordanFamily]
  | succ k ih =>
    rw [pow_succ (jordanFamily p 0) (k+1),ih,Matrix.smul_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [jordanFamily,Matrix.mul_apply,Fin.sum_univ_two,pow_succ] <;> ring

private theorem jordan_live (p : ℕ) [hp : Fact p.Prime] :
    ¬ ∀ w : List (Fin 1), w.length = 2 → (w.map (jordanFamily p)).prod = 0 := by
  intro h
  have eq := congrFun (congrFun (h [0,0] rfl) 0) 0
  rw [jordan_word] at eq
  change (jordanFamily p 0 ^ (1+1)) 0 0 = 0 at eq
  rw [jordan_power] at eq
  have pos : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
  change (p : ℚ)^1 * p = 0 at eq
  exact (mul_ne_zero (pow_ne_zero _ pos.ne') pos.ne') eq

private theorem jordan_beta (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    finiteBeta (jordanFamily p) p (jordan_live p) k =
      (k : ℤ) - (if p ∣ k then 0 else 1) := by
  cases k with
  | zero =>
    obtain ⟨w,i,j,hw,nz,eq⟩ := (beta_attained _ p (jordan_live p) 0).2.1
    obtain rfl := List.length_eq_zero_iff.mp hw
    by_cases ij : i = j
    · subst j
      simpa [actual] using eq.symm
    · simp [actual,Matrix.one_apply,ij] at nz
  | succ k =>
    let B : Mat 2 := !![(p : ℚ),((k+1 : ℕ) : ℚ);0,p]
    let v : ℤ := if p ∣ k+1 then 1 else 0
    have pNZ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have powerNZ : (p : ℚ)^k ≠ 0 := pow_ne_zero _ pNZ
    have ordP : padicValRat p (p : ℚ) = 1 := padicValRat.self hp.out.one_lt
    have ordPow : padicValRat p ((p : ℚ)^k) = k := by
      simpa [ordP] using padicValRat.pow (p := p) pNZ (k := k)
    have diag : B 0 0 = (p : ℚ) := rfl
    have above : B 0 1 = ((k+1 : ℕ) : ℚ) := rfl
    have offNZ : ((k+1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have off0 (h : ¬p ∣ k+1) : padicValRat p ((k+1 : ℕ) : ℚ) = 0 := by
      rw [← padicValRat_of_nat, padicValNat.eq_zero_of_not_dvd h, Nat.cast_zero]
    have boundP : v ≤ padicValRat p (p : ℚ) := by
      rw [ordP]
      dsimp [v]
      split <;> omega
    have boundOff : v ≤ padicValRat p ((k+1 : ℕ) : ℚ) := by
      by_cases h : p ∣ k+1
      · rw [← padicValRat_of_nat]
        simpa [v,h] using (show (1:ℤ) ≤ (padicValNat p (k+1) : ℤ) by
          exact_mod_cast one_le_padicValNat_of_dvd (by omega : 0 < k+1) h)
      · simp only [v,if_neg h,off0 h,le_refl]
    have entryBound (i j : Fin 2) (nz : B i j ≠ 0) : v ≤ padicValRat p (B i j) := by
      fin_cases i <;> fin_cases j
      · exact boundP
      · exact boundOff
      · exact (nz rfl).elim
      · exact boundP
    obtain ⟨w,i,j,hw,nz,eq⟩ := (beta_attained _ p (jordan_live p) (k+1)).2.1
    have entry (i j : Fin 2) : actual (jordanFamily p) w i j = (p : ℚ)^k * B i j := by
      rw [actual,jordan_word,hw,jordan_power]
      rfl
    have hits (i j : Fin 2) (hB : B i j ≠ 0) :
        finiteBeta (jordanFamily p) p (jordan_live p) (k+1) ≤ (k : ℤ) + padicValRat p (B i j) := by
      have ub := (beta_attained _ p (jordan_live p) (k+1)).2.2 w i j hw
        (entry i j ▸ mul_ne_zero powerNZ hB)
      rwa [entry,padicValRat.mul powerNZ hB,ordPow] at ub
    have result : finiteBeta (jordanFamily p) p (jordan_live p) (k+1) = (k : ℤ) + v := by
      apply le_antisymm
      · by_cases h : p ∣ k+1
        · simpa [diag,ordP,v,h] using hits 0 0 (diag ▸ pNZ)
        · simpa only [above,off0 h,v,if_neg h] using hits 0 1 (above ▸ offNZ)
      · rw [entry] at nz eq
        have hB := right_ne_zero_of_mul nz
        rw [padicValRat.mul powerNZ hB,ordPow] at eq
        linarith [entryBound i j hB]
    rw [result]
    simp only [Nat.cast_succ,v]
    split <;> omega

/-- Every exact-length minimum for the prime Jordan family, its sharp common rate,
and all its eventual affine periods. The formula includes the empty word. -/
theorem jordan_prime_profile (p : ℕ) [hp : Fact p.Prime] :
    ∃ live : ¬ ∀ w : List (Fin 1), w.length = 2 → (w.map (jordanFamily p)).prod = 0,
      (∀ k : ℕ, finiteBeta (jordanFamily p) p live k = (k : ℤ) - (if p ∣ k then 0 else 1)) ∧
      (∀ k : ℕ, wordOrder (jordanFamily p) p k = ((k : ℤ) - (if p ∣ k then 0 else 1) : ℤ)) ∧
      IsGreatest {a | CommonRate (jordanFamily p) p a} 1 ∧
      ∀ t : ℕ, (∃ N : ℕ, ∀ k ≥ N, finiteBeta (jordanFamily p) p live (k+t) =
        finiteBeta (jordanFamily p) p live k + (t : ℤ)) ↔ p ∣ t := by
  let A := jordanFamily p
  let live := jordan_live p
  have profile := jordan_beta p
  obtain ⟨μ,_,great,lub,_,_⟩ := exact_word_rate A p live
  have maximum : (μ : ℝ) = 1 := by
    apply le_antisymm
    · apply lub.2
      rintro _ ⟨k,hk,rfl⟩
      have lower : 0 < k := hk
      have b : finiteBeta A p live k ≤ (k : ℤ) := by
        rw [profile]
        split <;> omega
      rw [div_le_iff₀ (by exact_mod_cast lower : 0 < (k:ℝ)),one_mul]
      exact_mod_cast b
    · have b := lub.1 (show (finiteBeta A p live p : ℝ)/p ∈
          (fun k : ℕ => (finiteBeta A p live k : ℝ)/k) '' Set.Ici 1 from
          ⟨p,hp.out.one_lt.le,rfl⟩)
      rw [profile,if_pos (dvd_refl p),sub_zero,Int.cast_natCast,div_self (by exact_mod_cast hp.out.ne_zero)] at b
      exact b
  refine ⟨live,profile,fun k => (beta_attained A p live k).1.trans (by rw [profile]),maximum ▸ great,?_⟩
  intro t
  constructor
  · rintro ⟨N,hN⟩
    have hkp : p ∣ p*N := dvd_mul_right p N
    have eq := hN (p*N) (Nat.le_mul_of_pos_left N hp.out.pos)
    rw [profile,profile,if_pos hkp] at eq
    by_contra no
    have bad : ¬p ∣ p*N+t := fun d => no ((Nat.dvd_add_right hkp).mp d)
    rw [if_neg bad] at eq
    omega
  · intro h
    refine ⟨0,fun k _ => ?_⟩
    simp only [profile,Nat.dvd_add_left h,Nat.cast_add]
    split <;> omega

/-- Both parity classes, the period from length zero, and the large index in RR.06
are read from the minimum over all actual entries. -/
theorem binary_jordan_replay :
    (∀ q : ℕ, wordOrder (jordanFamily 2) 2 (2*q) = (2*(q : ℤ) : ℤ) ∧
      wordOrder (jordanFamily 2) 2 (2*q+1) = (2*(q : ℤ) : ℤ)) ∧
    (∀ k : ℕ, wordOrder (jordanFamily 2) 2 (k+2) = wordOrder (jordanFamily 2) 2 k + 2) ∧
    wordOrder (jordanFamily 2) 2 (10^100+1) = ((10 : ℤ)^100) := by
  obtain ⟨_,_,profile,_,_⟩ := jordan_prime_profile 2
  refine ⟨fun q => ?_,fun k => ?_,?_⟩
  · rw [profile,profile,if_pos (dvd_mul_right 2 q),if_neg (by omega : ¬2 ∣ 2*q+1)]
    constructor <;> apply congrArg (fun z : ℤ => (z : WithTop ℤ)) <;> omega
  · rw [profile,profile]
    change _ = _ + ((2 : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_add]
    apply congrArg (fun z : ℤ => (z : WithTop ℤ))
    simp only [Nat.dvd_add_left (dvd_refl 2),Nat.cast_add]
    split <;> omega
  · rw [profile]
    apply congrArg (fun z : ℤ => (z : WithTop ℤ))
    norm_num

/-- Arbitrarily late in the actual ternary Jordan profile, identical normalized readings
have different immediate successors. No deterministic scalar-only recurrence can model this tail. -/
theorem scalar_reading_collision :
    ∃ live : ¬ ∀ w : List (Fin 1), w.length = 2 → (w.map (jordanFamily 3)).prod = 0,
      let e (k : ℕ) := finiteBeta (jordanFamily 3) 3 live k - (k : ℤ)
      (∀ q : ℕ, e (3*q+1) = -1 ∧ e (3*q+2) = -1 ∧ e (3*q+3) = 0) ∧
      ¬ ∃ (N : ℕ) (next : ℤ → ℤ), ∀ k ≥ N, next (e k) = e (k+1) := by
  obtain ⟨live,profile,_,_,_⟩ := jordan_prime_profile 3
  refine ⟨live,?_⟩
  let e (k : ℕ) := finiteBeta (jordanFamily 3) 3 live k - (k : ℤ)
  have readings (q : ℕ) : e (3*q+1) = -1 ∧ e (3*q+2) = -1 ∧ e (3*q+3) = 0 := by
    simp only [e,profile,if_neg (by omega : ¬3 ∣ 3*q+1),if_neg (by omega : ¬3 ∣ 3*q+2),
      if_pos (by omega : 3 ∣ 3*q+3)]
    omega
  refine ⟨readings,?_⟩
  rintro ⟨N,next,hn⟩
  obtain ⟨first,second,third⟩ := readings N
  have fromFirst := hn (3*N+1) (by omega)
  have fromSecond := hn (3*N+2) (by omega)
  change next (e (3*N+1)) = e (3*N+2) at fromFirst
  change next (e (3*N+2)) = e (3*N+3) at fromSecond
  rw [first,second] at fromFirst
  rw [second,third] at fromSecond
  omega

/-- At precision zero even a complete repeat can predict the wrong next raw minimum.
Here the true period is two and the observed matrix is the identity. -/
theorem insufficient_precision :
    ∃ (live : Live (jordanFamily 2)) (B : Basis (Fin 2) ℤ_[2] (BlockLattice.lattice (jordanFamily 2) 2 1 1)),
      (∀ j, reducedLayer (jordanFamily 2) 2 1 1 B 0 1 j = reducedLayer (jordanFamily 2) 2 1 1 B 0 0 j) ∧
      finiteBeta (jordanFamily 2) 2 live 1 ≠ finiteBeta (jordanFamily 2) 2 live 0 + 1 := by
  obtain ⟨live,profile,_,great,_⟩ := jordan_prime_profile 2
  let A := jordanFamily 2
  obtain ⟨fin,free,rank⟩ := BlockLattice.lattice_full A 2 1 1 (by decide) (by simpa using great.1)
  letI := fin
  letI := free
  let B := Module.finBasisOfFinrankEq ℤ_[2] (BlockLattice.lattice A 2 1 1) rank
  refine ⟨live,B,?_,?_⟩
  · intro j
    unfold reducedLayer
    rw [FiniteResidueProfile.reduced_eq_iff]
    simp
  · rw [profile,profile]
    decide

end JordanProfile

end SpectralCertificates.ValuationProfile

noncomputable section
namespace SpectralCertificates.ValuationProfile

open Matrix Submodule Set ContextualInteraction
open scoped Matrix Pointwise

variable {α J : Type*} {r n t : ℕ}

private def wordRow {I : Type*} (A : I → Mat r) (k : ℕ)
    (tag : {w : List I // w.length=k} × Fin r) : Fin r → ℤ := (tag.1.val.map A).prod tag.2

open private basisWords source_word_power row_image seedMap from SpectralCertificates.ContextualInteraction in
private theorem basis_rows_span {I : Type*} (T : α → Mat r) (left right : J → List α)
    (c : Fin r → ℤ) (A : I → Mat r) (gen : span ℤ (Set.range A) = contextualIdeal T left right)
    (reach : rowLayer T left right c 0 = ⊤) (k : ℕ) :
    span ℤ (Set.range (wordRow A k)) = rowLayer T left right c k := by
  let W (k : ℕ) := span ℤ (Set.range (wordRow A k))
  have linear (k : ℕ) (w : List I) (hw : w.length = k) (x : Fin r → ℤ) : x ᵥ* (w.map A).prod ∈ W k := by
    have eq : x ᵥ* (w.map A).prod = ∑ i, x i • wordRow A k (⟨w,hw⟩,i) := by
      funext j
      simp [Matrix.vecMul, dotProduct, wordRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [eq]
    exact (W k).sum_mem (fun i _ => (W k).smul_mem (x i) (Submodule.subset_span ⟨_,rfl⟩))
  cases k with
  | zero =>
    rw [reach]
    apply top_unique
    intro x _
    simpa using linear 0 [] rfl x
  | succ k =>
    have core : operatorLayer T left right (k+1) = span ℤ (basisWords A (k+1)) := by
      rw [(contextual_powers T left right k).1,← gen,Submodule.span_pow,source_word_power]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨⟨w,hw⟩,i⟩,rfl⟩
      have z : (w.map A).prod ∈ operatorLayer T left right (k+1) :=
        core.symm ▸ Submodule.subset_span ⟨w,hw,rfl⟩
      have e : Pi.single i (1:ℤ) ∈ rowLayer T left right c 0 := reach ▸ Submodule.mem_top
      simpa [wordRow] using row_transport T left right c e z
    · rw [← row_image]
      rintro _ ⟨M,hM,rfl⟩
      rw [core] at hM
      change seedMap c M ∈ W (k+1)
      induction hM using Submodule.span_induction with
      | mem Z hz =>
        obtain ⟨w,hw,rfl⟩ := hz
        exact linear _ _ hw c
      | zero => simp
      | add Z Y _ _ hz hy => simpa only [map_add] using (W (k+1)).add_mem hz hy
      | smul z Z _ hz => simpa only [map_smul] using (W (k+1)).smul_mem z hz

/-- Any integral generators of the contextual ideal and of the actual suffix module
give exactly the mixed divisibility tests of the original marked-word observations.
This applies at every order, including order zero, and to every integer modulus. -/
theorem contextual_observation_divisibility {I : Type*} (T : α → Mat r) (left right : J → List α)
    (c b : Fin r → ℤ) (A : I → Mat r) (O : Matrix (Fin r) (Fin t) ℤ)
    (gen : span ℤ (Set.range A) = contextualIdeal T left right)
    (reach : rowLayer T left right c 0 = ⊤) (suffix : span ℤ (Set.range O.col) = suffixSpan T b)
    (k : ℕ) (m : ℤ) :
    m ∣ (mixedGCD T left right c b k : ℤ) ↔
      ∀ w : List I, w.length = k → ∀ i j, m ∣ ((w.map A).prod * O) i j := by
  have pair := generator_pairing_ideal T left right c b k (wordRow A k) O.col
    (basis_rows_span T left right c A gen reach k) suffix
  have gate : m ∣ (mixedGCD T left right c b k : ℤ) ↔ mixedIdeal T left right c b k ≤ Ideal.span {m} := by
    rw [mixed_principal,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
  rw [gate,pair,Ideal.span_le]
  constructor
  · intro h w hw i j
    exact Ideal.mem_span_singleton.mp (h ⟨((⟨w,hw⟩,i),j),rfl⟩)
  · rintro h _ ⟨⟨⟨⟨w,hw⟩,i⟩,j⟩,rfl⟩
    exact Ideal.mem_span_singleton.mpr (h w hw i j)

private theorem suffix_matrix (T : α → Mat r) (b : Fin r → ℤ) (full : Module.finrank ℤ (suffixSpan T b) = r) :
    ∃ O : Mat r, span ℤ (Set.range O.col) = suffixSpan T b ∧ (O.map (Int.castRingHom ℚ)).rank = r := by
  let S := suffixSpan T b
  let D := Module.finBasisOfFinrankEq ℤ S full
  let O : Mat r := fun i j => (D j).val i
  have gen : span ℤ (Set.range O.col) = S := by
    have h := congrArg (Submodule.map S.subtype) D.span_eq
    simpa only [Submodule.map_span,← Set.range_comp',Submodule.map_top,Submodule.range_subtype] using h
  let emb : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℚ) :=
    LinearMap.pi (fun i => (Algebra.linearMap ℤ ℚ).comp (LinearMap.proj i))
  have inj : Function.Injective (emb.comp S.subtype) := by
    intro x y h
    apply Subtype.ext
    funext i
    have eq : ((x.val i:ℤ):ℚ) = (y.val i:ℤ) := congrFun h i
    exact_mod_cast eq
  let M := O.map (Int.castRingHom ℚ)
  have li : LinearIndependent ℤ M.col := D.linearIndependent.map' (emb.comp S.subtype) (LinearMap.ker_eq_bot.mpr inj)
  have rat : LinearIndependent ℚ M.transpose.row := (LinearIndependent.iff_fractionRing ℤ ℚ).mp li
  exact ⟨O,gen,by simpa only [Matrix.rank_transpose,Fintype.card_fin] using rat.rank_matrix⟩


open private prime_power_test rational_product from SpectralCertificates.ContextualInteraction in
/-- At each order the minimum over the concrete integer-generator products followed by
the suffix observer is the p-order of the original marked gcd. One genuine marked word
of exactly that order attains the same valuation. -/
theorem observed_mixed_valuation (T : α → Mat r) (left right : J → List α)
    (c b : Fin r → ℤ) (A : Fin n → Mat r) (O : Matrix (Fin r) (Fin t) ℤ)
    (gen : span ℤ (Set.range A) = contextualIdeal T left right)
    (reach : rowLayer T left right c 0 = ⊤) (suffix : span ℤ (Set.range O.col) = suffixSpan T b)
    (live : Live (rationalLetters A)) (full : (O.map (Int.castRingHom ℚ)).rank = r)
    (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    let v := observedMin (rationalLetters A) (O.map (Int.castRingHom ℚ)) p live full k
    mixedGCD T left right c b k ≠ 0 ∧ v = (padicValNat p (mixedGCD T left right c b k) : ℤ) ∧
      ∃ w : List (α ⊕ J), Returns.marks w=k ∧ observation T left right c b w≠0 ∧
        (padicValNat p (observation T left right c b w).natAbs : ℤ) = v := by
  let G := mixedGCD T left right c b k
  let γ := padicValNat p G
  let V := observedMin (rationalLetters A) (O.map (Int.castRingHom ℚ)) p live full k
  let val (w : List (Fin n)) (i : Fin r) (j : Fin t) := ((w.map A).prod * O) i j
  have ent (w : List (Fin n)) (i : Fin r) (j : Fin t) :
      reading (rationalLetters A) (O.map (Int.castRingHom ℚ)) w i j = (val w i j : ℚ) := by
    rw [reading,rational_product,←Matrix.map_mul]
    rfl
  have orders (w : List (Fin n)) (i : Fin r) (j : Fin t) :
      padicValRat p (reading (rationalLetters A) (O.map (Int.castRingHom ℚ)) w i j) =
        (padicValNat p (val w i j).natAbs : ℤ) := by
    rw [ent,padicValRat.of_int]
    rfl
  obtain ⟨⟨w,i,j,hw,hn,low⟩,bound⟩ :=
    observed_minimum (rationalLetters A) (O.map (Int.castRingHom ℚ)) p live full k
  have hit : val w i j ≠ 0 := by simpa only [ent,ne_eq,Int.cast_eq_zero] using hn
  let divs := contextual_observation_divisibility T left right c b A O gen reach suffix k
  have non : G ≠ 0 := by
    intro zero
    exact hit (zero_dvd_iff.mp ((divs 0).1 (by exact_mod_cast (zero_dvd_iff.mpr zero)) w hw i j))
  have cut (e : ℕ) : (p:ℤ)^e ∣ (G:ℤ) ↔ e ≤ γ := by
    simpa only [Int.natAbs_natCast] using prime_power_test hp.out e G (Nat.cast_ne_zero.mpr non)
  have eq : V = (γ : ℤ) := by
    apply le_antisymm
    · by_contra! bad
      have large : (γ+1 : ℕ) ≤ V := by exact_mod_cast Int.add_one_le_iff.mpr bad
      have div : (p:ℤ)^(γ+1) ∣ (G:ℤ) := by
        apply (divs _).2
        intro v hv l m
        by_cases zero : val v l m = 0
        · change (p:ℤ)^(γ+1) ∣ val v l m
          rw [zero]
          exact dvd_zero _
        · apply (prime_power_test hp.out _ _ zero).2
          have h := bound v l m hv (by rw [ent]; exact_mod_cast zero)
          rw [orders] at h
          exact_mod_cast large.trans h
      have ctr := (cut _).1 div
      omega
    · have vp := (prime_power_test hp.out _ _ hit).1 ((divs _).1 ((cut γ).2 le_rfl) w hw i j)
      change (γ : ℤ) ≤ observedMin _ _ _ _ _ _
      rw [←low,orders]
      exact_mod_cast vp
  obtain ⟨u,hu,hn,vu⟩ := (attained_mixed_valuation T left right c b k p hp.out non).1
  exact ⟨non,eq,u,hu,hn,by exact_mod_cast (Int.ofNat_inj.mpr vu).trans eq.symm⟩

/-- For actual marked differences in an intrinsic, nonnilpotent integral realization,
the original mixed-gcd valuations and row-content valuations are eventually affine
periodic with one block period and gain. The statement quantifies only over source
data. Its proof chooses integral generators of the contextual ideal and suffix lattice. -/
theorem contextual_affine_periodic (T : α → Mat r) (left right : J → List α) (c b : Fin r → ℤ)
    (reach : rowLayer T left right c 0 = ⊤) (full : Module.finrank ℤ (suffixSpan T b) = r)
    (nonzero : rowContent T left right c r ≠ 0) (p : ℕ) [hp : Fact p.Prime] :
    ∃ μ : ℚ, 0 ≤ μ ∧ μ.den ≤ r ∧
      Filter.Tendsto (fun k : ℕ => (padicValNat p (mixedGCD T left right c b k) : ℝ)/k)
        Filter.atTop (nhds (μ : ℝ)) ∧
      (∀ k : ℕ, mixedGCD T left right c b k ≠ 0) ∧ ∃ n₀ P : ℕ, 0 < P ∧ ∀ k ≥ μ.den*n₀,
        (padicValNat p (mixedGCD T left right c b (k+μ.den*P)) : ℤ) =
          (padicValNat p (mixedGCD T left right c b k) : ℤ) + μ.num*P ∧
        (padicValNat p (rowContent T left right c (k+μ.den*P)) : ℤ) =
          (padicValNat p (rowContent T left right c k) : ℤ) + μ.num*P := by
  obtain ⟨n,A,μ,gen,_,live,rows,den,great,_,limit⟩ :=
    contextual_rate T left right c b reach full nonzero p
  obtain ⟨O,suffix,rk⟩ := suffix_matrix T b full
  have obs := observed_mixed_valuation T left right c b A O gen reach suffix live rk p
  obtain ⟨ν, _, best, n₀, P, pos, step⟩ :=
    affine_periodic (rationalLetters A) (O.map (Int.castRingHom ℚ)) p live rk
  have same : ν=μ := Rat.cast_injective (best.unique great)
  subst ν
  have nonneg : 0 ≤ (μ:ℝ) := ge_of_tendsto (x:=Filter.atTop (α:=ℕ)) limit
    (Filter.Eventually.of_forall (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  refine ⟨μ,by exact_mod_cast nonneg,den,limit,fun k => (obs k).1,n₀,P,pos,?_⟩
  intro k hk
  obtain ⟨observed,raw⟩ := step k hk
  rw [(obs _).2.1,(obs _).2.1] at observed
  rw [(rows _).2,(rows _).2] at raw
  exact ⟨observed,raw⟩

end SpectralCertificates.ValuationProfile
