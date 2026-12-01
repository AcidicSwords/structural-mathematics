import SpectralCertificates.PositiveRate
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Data.Real.Irrational

noncomputable section

namespace SpectralCertificates.PositiveRate

open OccurrenceFlow
open scoped Matrix BigOperators NNRat NNReal

section FiniteScale

variable {d n : ℕ}

/-- Actual source flows whose projected exponent leaves the prescribed total slack. -/
def rateFace (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ) : Set (Flow n) :=
  {f | f ∈ feasible c (Pi.single root 1) ∧ flowPoint c f ≤ α ∧ δ ≤ ∑ i, (α i-flowPoint c f i)}

private def leastLog [NeZero d] (u : Vector d) : ℝ := Finset.univ.inf' Finset.univ_nonempty u

private def boxInput (u : Vector d) : Vector d := fun i => (2:ℝ)^(-u i)

/-- The negative logarithm of the normalized ratio at the source input 2⁻ᵘ. -/
noncomputable def dualLog [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ) (u : Vector d) : ℝ :=
  Real.logb 2 (value (polynomials c root) (boxInput u)) + α ⬝ᵥ u - δ * leastLog u

private theorem flowPoint_cont (c : Circuit d n) : Continuous (flowPoint c) := by
  unfold flowPoint
  apply continuous_finset_sum
  intro i _
  exact (continuous_fst.comp (continuous_apply i)).smul continuous_const

private theorem point_mix (c : Circuit d n) (u v : ℝ≥0) (f g : Flow n) :
    flowPoint c (u • f + v • g) = (u:ℝ) • flowPoint c f + (v:ℝ) • flowPoint c g := by
  funext j
  change flowPoint c (u • f + v • g) j = (u:ℝ)*flowPoint c f j + (v:ℝ)*flowPoint c g j
  have scaled (t : ℝ≥0) (x : Vector d) : (t • x) j = (t:ℝ)*x j := rfl
  have masses (i : Fin n) : ((u • f+v • g) i).1 = u*(f i).1 + v*(g i).1 := rfl
  simp only [flowPoint,Finset.sum_apply,scaled,masses,NNReal.coe_add,NNReal.coe_mul,
    Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]

private theorem dualLog_support [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ) (u : Vector d) :
    IsGreatest ((fun f => logMass c f + (α-flowPoint c f) ⬝ᵥ u - δ*leastLog u) '' feasible c (Pi.single root 1))
      (dualLog c root α δ u) := by
  have ev := entropy_variational c root (boxInput u) (fun _ => Real.rpow_pos_of_pos (by norm_num) _)
  have neg : (fun i => Real.logb 2 (boxInput u i)) = -u := by
    funext i
    exact Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)
  rw [neg] at ev
  have reweight (f : Flow n) : logMass c f + (α-flowPoint c f) ⬝ᵥ u - δ*leastLog u =
      (logMass c f + flowPoint c f ⬝ᵥ (-u)) + α ⬝ᵥ u - δ*leastLog u := by
    rw [sub_dotProduct,dotProduct_neg]
    ring
  obtain ⟨⟨f,hf,hit⟩,ub⟩ := ev
  refine ⟨⟨f,hf,?_⟩,?_⟩
  · dsimp only at hit ⊢
    rw [reweight,hit]; rfl
  · rintro _ ⟨g,hg,rfl⟩
    dsimp only
    rw [reweight,dualLog]
    exact sub_le_sub_right (add_le_add_right (ub ⟨g,hg,rfl⟩) _) _

private theorem face_lower [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) {δ : ℝ}
    {f : Flow n} (hf : f ∈ rateFace c root α δ) (u : Vector d) (hu : 0 ≤ u) :
    logMass c f ≤ dualLog c root α δ u := by
  have base := (dualLog_support c root α δ u).2 ⟨f,hf.1,rfl⟩
  dsimp only at base
  have hmin : 0 ≤ leastLog u := Finset.le_inf' _ _ (fun i _ => hu i)
  have floorBound := mul_le_mul_of_nonneg_right hf.2.2 hmin
  have weighted : (∑ i, (α i-flowPoint c f i))*leastLog u ≤ (α-flowPoint c f) ⬝ᵥ u := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Finset.inf'_le _ (Finset.mem_univ i)) (sub_nonneg.mpr (hf.2.1 i))
  linarith

private theorem face_compact (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ) :
    IsCompact (rateFace c root α δ) := by
  change IsCompact (feasible c (Pi.single root 1) ∩ ({f | flowPoint c f ≤ α} ∩ {f | δ ≤ ∑ i, (α i-flowPoint c f i)}))
  apply (flow_compact c (Pi.single root 1)).inter_right
  apply (isClosed_le (flowPoint_cont c) continuous_const).inter
  apply isClosed_le continuous_const
  apply continuous_finset_sum
  intro i _
  exact continuous_const.sub ((continuous_apply i).comp (flowPoint_cont c))

private abbrev Score (d : ℕ) := Fin (d+2) → ℝ

private def scores (c : Circuit d n) (α : Vector d) (δ : ℝ) (f : Flow n) : Score d :=
  Fin.cons (logMass c f) (Fin.cons ((∑ i, (α i-flowPoint c f i))-δ) (α-flowPoint c f))

private def belowScores (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ) : Set (Score d) :=
  {y | ∃ f ∈ feasible c (Pi.single root 1), y ≤ scores c α δ f}

private theorem scores_cont (c : Circuit d n) (α : Vector d) (δ : ℝ) : Continuous (scores c α δ) := by
  apply continuous_pi
  intro i
  refine Fin.cases (continuous_logMass c) (fun j => ?_) i
  refine Fin.cases ?_ (fun k => continuous_const.sub ((continuous_apply k).comp (flowPoint_cont c))) j
  apply Continuous.sub _ continuous_const
  apply continuous_finset_sum
  exact fun k _ => continuous_const.sub ((continuous_apply k).comp (flowPoint_cont c))

private theorem below_closed (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ) :
    IsClosed (belowScores c root α δ) := by
  let F := feasible c (Pi.single root 1)
  letI : CompactSpace F := isCompact_iff_compactSpace.mp (flow_compact c (Pi.single root 1))
  let P := {z : Score d × F | z.1 ≤ scores c α δ z.2.val}
  have eq : belowScores c root α δ = Prod.fst '' P := by
    ext y
    exact ⟨fun ⟨f,hf,h⟩ => ⟨(y,⟨f,hf⟩),h,rfl⟩,fun ⟨⟨_,f⟩,h,rfl⟩ => ⟨f.val,f.property,h⟩⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_le continuous_fst
    ((scores_cont c α δ).comp (continuous_subtype_val.comp continuous_snd)))

private theorem below_convex (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ) :
    Convex ℝ (belowScores c root α δ) := by
  rintro x ⟨f,hf,hx⟩ y ⟨g,hg,hy⟩ a b ha hb hab
  let u : ℝ≥0 := ⟨a,ha⟩
  let v : ℝ≥0 := ⟨b,hb⟩
  let h := u • f+v • g
  have huv : u+v=1 := NNReal.eq hab
  refine ⟨h,flow_convex c _ hf hg u.coe_nonneg v.coe_nonneg huv,fun i => ?_⟩
  have xy (k : Fin (d+2)) := add_le_add (mul_le_mul_of_nonneg_left (hx k) ha) (mul_le_mul_of_nonneg_left (hy k) hb)
  have coord (k : Fin d) : a*(α k-flowPoint c f k)+b*(α k-flowPoint c g k) = α k-flowPoint c h k := by
    have eq := congrFun (point_mix c u v f g) k
    change flowPoint c h k = a * flowPoint c f k + b * flowPoint c g k at eq
    have unit := congrArg (· * α k) hab
    dsimp at unit
    rw [add_mul,one_mul] at unit
    linarith
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (xy 0).trans (logMass_concave c f g u v)
  refine Fin.cases ?_ (fun k => (xy k.succ.succ).trans_eq (coord k)) j
  apply (xy (0 : Fin (d+1)).succ).trans_eq
  change a*((∑ k, (α k-flowPoint c f k))-δ)+b*((∑ k, (α k-flowPoint c g k))-δ) =
    (∑ k, (α k-flowPoint c h k))-δ
  have sum : (∑ k, (a*(α k-flowPoint c f k)+b*(α k-flowPoint c g k))) = ∑ k, (α k-flowPoint c h k) :=
    Finset.sum_congr rfl (fun k _ => coord k)
  have unit := congrArg (· * δ) hab
  dsimp at unit
  rw [add_mul,one_mul] at unit
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at sum
  linarith

private def target (k : ℝ) : Score d := Pi.single 0 k

private theorem target_iff (c : Circuit d n) (root : Fin n) (α : Vector d) (δ k : ℝ) :
    target k ∈ belowScores c root α δ ↔ ∃ f ∈ rateFace c root α δ, k ≤ logMass c f := by
  constructor
  · rintro ⟨f,hf,dom⟩
    have mass := dom 0
    have total := dom (0:Fin (d+1)).succ
    have slack (i : Fin d) := dom i.succ.succ
    simp [target,scores] at mass total slack
    refine ⟨f,⟨hf,fun i => ?_,?_⟩,mass⟩
    · linarith [slack i]
    · simpa only [Finset.sum_sub_distrib] using total
  · rintro ⟨f,hf,hk⟩
    refine ⟨f,hf.1,fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i⟩
    · simpa [target,scores] using hk
    · simpa [target,scores] using sub_nonneg.mpr hf.2.2
    · simpa [target,scores] using sub_nonneg.mpr (hf.2.1 l)

private def weight {m : ℕ} (L : (Fin m → ℝ) →L[ℝ] ℝ) (i : Fin m) := L (Pi.single i 1)

private theorem apply_coordinates {m : ℕ} (L : (Fin m → ℝ) →L[ℝ] ℝ) (z : Fin m → ℝ) :
    L z = ∑ i, z i * weight L i := by
  classical
  have decompose : ∑ i, z i • (Pi.single i 1 : Fin m → ℝ) = z := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  calc L z = L (∑ i, z i • (Pi.single i 1 : Fin m → ℝ)) := congrArg L decompose.symm
    _ = _ := by simp [weight]

private theorem apply_target (L : Score d →L[ℝ] ℝ) (k : ℝ) : L (target k) = k * weight L 0 := by
  rw [apply_coordinates]
  classical
  simp [target,Pi.single_apply,ite_mul]

private theorem apply_scores (L : Score d →L[ℝ] ℝ) (c : Circuit d n) (α : Vector d) (δ : ℝ) (f : Flow n) :
    L (scores c α δ f) = (logMass c f)*weight L 0 +
      ((∑ i, (α i-flowPoint c f i))-δ)*weight L (0:Fin (d+1)).succ +
      ∑ i : Fin d, (α i-flowPoint c f i)*weight L i.succ.succ := by
  rw [apply_coordinates,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [scores,add_assoc]

private theorem separating_weights (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ)
    (L : Score d →L[ℝ] ℝ) (b : ℝ) (sep : ∀ y ∈ belowScores c root α δ, L y < b) :
    ∀ i, 0 ≤ weight L i := by
  obtain ⟨f,hf⟩ := flow_nonempty c (Pi.single root 1)
  let y := scores c α δ f
  intro i
  by_contra! bad
  have pos := neg_pos.mpr bad
  obtain ⟨m,hi⟩ := exists_nat_gt ((b-L y)/(-weight L i))
  have big := (div_lt_iff₀ pos).1 hi
  have below : y - (m:ℝ) • (Pi.single i 1 : Score d) ∈ belowScores c root α δ := by
    refine ⟨f,hf,fun j => ?_⟩
    change y j - (m:ℝ) * (Pi.single i (1:ℝ) : Score d) j ≤ y j
    by_cases same : j=i
    · subst j; simp
    · simp [Pi.single_apply,same]
  have h := sep _ below
  rw [map_sub,map_smul] at h
  change L y - (m:ℝ)*weight L i < b at h
  linarith

private theorem strict_upper_log [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d)
    (δ : ℝ) (hδ : 0 ≤ δ) {best k : ℝ} (hbest : target best ∈ belowScores c root α δ)
    (above : target k ∉ belowScores c root α δ) :
    ∃ u : Vector d, 0 ≤ u ∧ dualLog c root α δ u < k := by
  obtain ⟨L,b,sep,hit⟩ := geometric_hahn_banach_closed_point (below_convex c root α δ)
    (below_closed c root α δ) above
  have nonnegative := separating_weights c root α δ L b sep
  have hk := sep _ hbest
  rw [apply_target] at hk hit
  let a := weight L 0
  let v := weight L (0:Fin (d+1)).succ
  have apos : 0 < a := by
    apply lt_of_le_of_ne (nonnegative 0)
    intro zero
    rw [← zero,mul_zero] at hk hit
    linarith
  let u : Vector d := fun i => (weight L i.succ.succ+v)/a
  have hi (i : Fin d) : v/a ≤ u i := div_le_div_of_nonneg_right
    (le_add_of_nonneg_left (nonnegative i.succ.succ)) apos.le
  have hu : 0 ≤ u := fun i => (div_nonneg (nonnegative _) apos.le).trans (hi i)
  have lower : v/a ≤ leastLog u := Finset.le_inf' _ _ (fun i _ => hi i)
  obtain ⟨⟨f,hf,eq⟩,_⟩ := dualLog_support c root α δ u
  have hfsep := sep (scores c α δ f) ⟨f,hf,le_rfl⟩
  rw [apply_scores] at hfsep
  let z : Vector d := α - flowPoint c f
  have dot : (z ⬝ᵥ u)*a = (∑ i, z i * weight L i.succ.succ) + (∑ i, z i)*v := by
    simp only [dotProduct,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [u]
    field_simp [apos.ne']
    ring
  have penalty : δ*v ≤ δ*(leastLog u*a) := mul_le_mul_of_nonneg_left ((div_le_iff₀ apos).1 lower) hδ
  change logMass c f * a + ((∑ i, z i)-δ)*v + ∑ i, z i*weight L i.succ.succ < b at hfsep
  change b < k*a at hit
  change logMass c f + z ⬝ᵥ u - δ*leastLog u = _ at eq
  refine ⟨u,hu,?_⟩
  rw [← eq,← mul_lt_mul_right apos]
  linarith

/-- Over the complete nonnegative logarithmic input orthant, the exact infimum is the
maximum true log mass on the prescribed feasible face. A maximizing flow always exists. -/
theorem exact_log_infimum [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ)
    (hδ : 0 ≤ δ) (non : (rateFace c root α δ).Nonempty) :
    ∃ f ∈ rateFace c root α δ, IsGreatest (logMass c '' rateFace c root α δ) (logMass c f) ∧
      IsGLB (dualLog c root α δ '' {u : Vector d | 0 ≤ u}) (logMass c f) := by
  obtain ⟨f,hf,maximal⟩ := (face_compact c root α δ).exists_isMaxOn non (continuous_logMass c).continuousOn
  refine ⟨f,hf,⟨⟨f,hf,rfl⟩,fun _ ⟨g,hg,eq⟩ => eq ▸ maximal hg⟩,
    ⟨fun _ ⟨u,hu,eq⟩ => eq ▸ face_lower c root α hf u hu,?_⟩⟩
  intro k lower
  by_contra! high
  have disj : target k ∉ belowScores c root α δ := by
    rintro h
    obtain ⟨g,hg,hk⟩ := (target_iff c root α δ k).1 h
    exact (not_lt_of_ge (hk.trans (maximal hg))) high
  obtain ⟨u,hu,low⟩ := strict_upper_log c root α δ hδ ((target_iff c root α δ _).2 ⟨f,hf,le_rfl⟩) disj
  exact (not_lt_of_ge (lower ⟨u,hu,rfl⟩)) low

/-- The original source ratio on positive coordinates, divided by the prescribed radius power. -/
def finiteRatio [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ) (x : Vector d) : ℝ :=
  monomial α x / value (polynomials c root) x / (radius x)^δ

private def unitBox (d : ℕ) : Set (Vector d) := {x | ∀ i, 0 < x i ∧ x i ≤ 1}

private theorem polynomial_positive (c : Circuit d n) (root : Fin n) (x : Vector d) (hx : ∀ i, 0 < x i) :
    0 < value (polynomials c root) x := by
  obtain ⟨f,hf⟩ := flow_nonempty c (Pi.single root 1)
  have hv : flowPoint c f ∈ projected c (Pi.single root 1) := by
    rw [← explicit_projection]; exact ⟨f,hf,rfl⟩
  exact (mul_pos (minimumCoefficient_pos c root) (Real.exp_pos _)).trans_le (projected_lower c root hv x hx)

private theorem box_pos [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ)
    (x : Vector d) (hx : x ∈ unitBox d) : 0 < finiteRatio c root α δ x := by
  have rad : 0 < radius x := (hx 0).1.trans_le (Finset.le_sup' x (Finset.mem_univ 0))
  exact div_pos (div_pos (Real.exp_pos _) (polynomial_positive c root x (fun i => (hx i).1)))
    (Real.rpow_pos_of_pos rad δ)

private theorem boxInput_box (u : Vector d) (hu : 0 ≤ u) : boxInput u ∈ unitBox d :=
  fun i => ⟨Real.rpow_pos_of_pos (by norm_num) _,Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num) (neg_nonpos.mpr (hu i))⟩

private theorem boxInput_covers (x : Vector d) (hx : x ∈ unitBox d) : ∃ u, 0 ≤ u ∧ boxInput u = x := by
  let u i := -Real.logb 2 (x i)
  refine ⟨u,fun i => neg_nonneg.mpr (Real.logb_nonpos (by norm_num) (hx i).1.le (hx i).2),?_⟩
  funext i
  simp only [boxInput,u,neg_neg]
  exact Real.rpow_logb (by norm_num) (by norm_num) (hx i).1

private theorem radius_boxInput [NeZero d] (u : Vector d) : radius (boxInput u) = (2:ℝ)^(-leastLog u) := by
  refine le_antisymm (Finset.sup'_le _ _ (fun i _ => ?_)) ?_
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (Finset.inf'_le _ (Finset.mem_univ i)))
  · obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty u
    change (2:ℝ)^(-Finset.univ.inf' Finset.univ_nonempty u) ≤ _
    rw [eq]
    exact Finset.le_sup' (boxInput u) hi

private theorem monomial_boxInput (α u : Vector d) : monomial α (boxInput u) = (2:ℝ)^(-(α ⬝ᵥ u)) := by
  rw [monomial,Real.rpow_def_of_pos (by norm_num)]
  congr 1
  simp only [boxInput,Real.log_rpow (by norm_num : (0:ℝ)<2),dotProduct,neg_mul,mul_neg,
    Finset.sum_neg_distrib,mul_neg,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem ratio_dual [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ) (u : Vector d) :
    finiteRatio c root α δ (boxInput u) = (2:ℝ)^(-dualLog c root α δ u) := by
  have hQ := polynomial_positive c root (boxInput u) (fun _ => Real.rpow_pos_of_pos (by norm_num) _)
  rw [finiteRatio,monomial_boxInput,radius_boxInput,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  conv_lhs =>
    rw [← Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1) hQ]
  rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2),← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  congr 1
  unfold dualLog
  ring

/-- The full positive-box supremum, and hence the least multiplicative constant, is
2 raised to minus the attained maximum true entropy reward of the actual feasible flows. -/
theorem optimal_finite_constant [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ)
    (hδ : 0 ≤ δ) (non : (rateFace c root α δ).Nonempty) :
    ∃ f ∈ rateFace c root α δ, IsGreatest (logMass c '' rateFace c root α δ) (logMass c f) ∧
      IsLUB (finiteRatio c root α δ '' {x : Vector d | ∀ i, 0 < x i ∧ x i ≤ 1}) ((2:ℝ)^(-logMass c f)) := by
  obtain ⟨f,hf,maximal,infimum⟩ := exact_log_infimum c root α δ hδ non
  refine ⟨f,hf,maximal,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,hu,rfl⟩ := boxInput_covers x hx
    rw [ratio_dual]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (face_lower c root α hf u hu))
  · intro C upper
    have x0 : boxInput (0:Vector d) ∈ unitBox d := boxInput_box _ le_rfl
    have Cpos := (box_pos c root α δ _ x0).trans_le (upper ⟨_,x0,rfl⟩)
    have low : -Real.logb 2 C ≤ logMass c f := by
      apply infimum.2
      rintro _ ⟨u,hu,rfl⟩
      have bound := upper ⟨_,boxInput_box u hu,rfl⟩
      rw [ratio_dual] at bound
      have h := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) Cpos).2 bound
      linarith
    rw [← Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1) Cpos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- A feasible flow and an actual logarithmic input certify a two-sided interval for
the least multiplicative constant. The endpoint bounds may be any real numbers. -/
theorem primal_dual_interval [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ)
    (hδ : 0 ≤ δ) {f : Flow n} (hf : f ∈ rateFace c root α δ) (u : Vector d) (hu : 0 ≤ u)
    {L U : ℝ} (lower : L ≤ logMass c f) (upper : dualLog c root α δ u ≤ U) :
    ∃ C : ℝ, IsLUB (finiteRatio c root α δ '' {x : Vector d | ∀ i, 0 < x i ∧ x i ≤ 1}) C ∧
      (2:ℝ)^(-U) ≤ C ∧ C ≤ (2:ℝ)^(-L) := by
  obtain ⟨g,hg,best,sharp⟩ := optimal_finite_constant c root α δ hδ ⟨f,hf⟩
  exact ⟨_,sharp,Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ((face_lower c root α hg u hu).trans upper)),
    Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (lower.trans (best.2 ⟨f,hf,rfl⟩)))⟩

/-- An empty prescribed-rate face makes the actual ratio unbounded above on the positive
unit box. The source's IG.02 primal/dual direction witnesses yield the contradiction. -/
theorem empty_face_unbounded [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ)
    (hδ : 0 ≤ δ) (empty : ¬(rateFace c root α δ).Nonempty) (B : ℝ) :
    ∃ x : Vector d, (∀ i, 0 < x i ∧ x i ≤ 1) ∧ B < finiteRatio c root α δ x := by
  by_contra! bound
  have rate : HasRate c root α δ := by
    refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x hx => ?_⟩
    have rad : 0 < radius x := (hx 0).1.trans_le (Finset.le_sup' x (Finset.mem_univ 0))
    exact (div_le_iff₀ (Real.rpow_pos_of_pos rad δ)).1 ((bound x hx).trans (le_max_right _ _))
  by_cases primal : ∃ v ∈ projected c (Pi.single root 1), v ≤ α
  · obtain ⟨v,hv,w,hα,hw,eq⟩ := optimal_certificate c root α primal
    have upper := rate_le_direction c root α w hw hδ rate
    rw [← eq] at upper
    rw [← explicit_projection] at hv
    obtain ⟨f,hf,rfl⟩ := hv
    exact empty ⟨f,hf,hα,upper⟩
  · obtain ⟨w,hw,viol⟩ := dual_direction_of_bound c root α (-1) (fun v hv good => (primal ⟨v,hv,good⟩).elim)
    linarith [rate_le_direction c root α w hw hδ rate]

/-- With rational target and prescribed rate, the full feasible face in real
gate/slot coordinates is exactly a finite system of rational affine inequalities.
The coordinates include their nonnegativity conditions. -/
theorem rational_rate_polytope (c : Circuit d n) (root : Fin n) (α : Fin d → ℚ) (δ : ℚ) :
    ∃ H : Finset (((Fin n × Fin 3) → ℚ) × ℚ), ∀ x : (Fin n × Fin 3) → ℝ,
      x ∈ flowEntries '' rateFace c root (fun i => (α i : ℝ)) (δ : ℝ) ↔
        (∀ j, 0 ≤ x j) ∧ ∀ r ∈ H, evaluateRow x r.1 ≤ (r.2 : ℝ) := by
  classical
  obtain ⟨A,B,L,system⟩ := rational_flow_system c root
  let E := Fin n ⊕ (Fin n × Bool)
  let I := (Bool × E) ⊕ (Fin d ⊕ Unit)
  let row : I → Fin n × Fin 3 → ℚ := Sum.elim
    (fun t => if t.1 then A t.2 else -(A t.2)) (Sum.elim L (fun _ => ∑ i, L i))
  let rhs : I → ℚ := Sum.elim (fun t => if t.1 then B t.2 else -(B t.2))
    (Sum.elim α (fun _ => (∑ i, α i) - δ))
  let H := Finset.univ.image (fun i : I => (row i,rhs i))
  have rows (x : Fin n × Fin 3 → ℝ) : (∀ r ∈ H, evaluateRow x r.1 ≤ (r.2:ℝ)) ↔
      ∀ i : I, evaluateRow x (row i) ≤ (rhs i:ℝ) := by simp [H]
  have describe (f : Flow n) : (∀ i : I, evaluateRow (flowEntries f) (row i) ≤ (rhs i:ℝ)) ↔
      f ∈ rateFace c root (fun i => (α i:ℝ)) (δ:ℝ) := by
    constructor
    · intro h
      refine ⟨(system f).1.mpr ?_,?_,?_⟩
      · intro i
        exact le_antisymm (by simpa [row,rhs] using h (.inl (true,i)))
          (by simpa [row,rhs] using h (.inl (false,i)))
      · intro i
        simpa [row,rhs,(system f).2] using h (.inr (.inl i))
      · have cut := h (.inr (.inr ()))
        simp only [row,rhs,Sum.elim_inr,map_sum,Rat.cast_sub,Rat.cast_sum,(system f).2] at cut
        simp only [Finset.sum_sub_distrib]
        linarith
    · rintro ⟨hf,hα,hd⟩ (⟨t,i⟩|i|u)
      · have hi := (system f).1.mp hf i
        cases t <;> simp [row,rhs,hi]
      · simpa [row,rhs,(system f).2] using hα i
      · simp only [row,rhs,Sum.elim_inr,map_sum,Rat.cast_sub,Rat.cast_sum,(system f).2]
        simp only [Finset.sum_sub_distrib] at hd
        linarith
  refine ⟨H,fun x => ?_⟩
  rw [rows]
  constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨?_,(describe f).mpr hf⟩
    rintro ⟨i,k⟩
    fin_cases k <;> simp [flowEntries]
  · rintro ⟨pos,eqs⟩
    let f : Flow n := fun i => (⟨x (i,0),pos _⟩,⟨x (i,1),pos _⟩,⟨x (i,2),pos _⟩)
    have rep : flowEntries f = x := by
      funext j
      rcases j with ⟨i,k⟩
      fin_cases k <;> simp [f,flowEntries]
    exact ⟨f,(describe f).mp (by rw [rep]; exact eqs),rep⟩


/-- Even for a real prescribed rate, any nonempty feasible face at integral
numerator data contains an actual rational gate-and-slot flow. Maximal slack
has a rational witness independently of the prescribed cut. -/
theorem rational_feasible_at_real_rate [NeZero d] (c : Circuit d n) (root : Fin n)
    (α : Exponent d) (δ : ℝ) :
    (rateFace c root (point α) δ).Nonempty ↔
      ∃ q : Fin n → Fin 3 → ℚ≥0, castFlow q ∈ rateFace c root (point α) δ := by
  constructor
  · rintro ⟨f,hf,hα,hd⟩
    have projected_f : flowPoint c f ∈ projected c (Pi.single root 1) := by
      rw [← explicit_projection]
      exact ⟨f,hf,rfl⟩
    obtain ⟨q,v,w,hq,hv,bnd,_,_,best⟩ :=
      rational_flow_optimum c root α ⟨_,projected_f,hα⟩
    have slack := feasible_hasRate c root (point α) (flowPoint c f) projected_f hα
    have nonneg : 0 ≤ ∑ i, (point α i-flowPoint c f i) := Finset.sum_nonneg
      (fun i _ => sub_nonneg.mpr (hα i))
    refine ⟨q,hq,?_,?_⟩
    · rw [hv]
      intro i
      change (v i : ℝ) ≤ (α i : ℝ)
      exact_mod_cast bnd i
    · rw [hv]
      exact hd.trans (best.2 ⟨nonneg,slack⟩)
  · rintro ⟨q,h⟩
    exact ⟨castFlow q,h⟩


end FiniteScale

section IrrationalFace

/-- The positive circuit with leaves 1 and x and one binary sum gate. -/
def onePlusInput : Circuit 1 3 :=
  .append (.append (.append .empty (.leaf 1 one_ne_zero 0)) (.leaf 1 one_ne_zero (Finsupp.single 0 1))) (.sum 0 1)

private theorem onePlus_projection (v : Vector 1) :
    v ∈ projected onePlusInput (Pi.single 2 1) ↔ 0 ≤ v 0 ∧ v 0 ≤ 1 := by
  change (∃ a b : ℝ≥0, a+b = _ ∧ v ∈ _) ↔ _
  have slots (a b : ℝ≥0) : v ∈ projected
      (.append (.append .empty (.leaf 1 one_ne_zero 0)) (.leaf 1 one_ne_zero (Finsupp.single (0:Fin 1) 1)))
      ((fun i : Fin 2 => (Pi.single 2 (1:ℝ≥0) : Fin 3 → ℝ≥0) i.castSucc) + Pi.single 0 a + Pi.single 1 b) ↔
      v 0 = b := by
    simp [projected,Fin.last,Pi.single_apply,Set.singleton_add_singleton,point,Finsupp.single_apply,
      NNReal.smul_def,smul_eq_mul,funext_iff]
    exact ⟨fun h => by simpa using h 0,fun h i => by fin_cases i; simpa using h⟩
  constructor
  · rintro ⟨a,b,hab,hv⟩
    have hb := (slots a b).1 hv
    have sum : a+b=1 := by simpa [Fin.last,Pi.single_apply] using hab
    have realSum := congrArg NNReal.toReal sum
    rw [hb]
    exact ⟨b.coe_nonneg,by simp at realSum; linarith [a.coe_nonneg]⟩
  · rintro ⟨hv,upper⟩
    let a : ℝ≥0 := ⟨1-v 0,sub_nonneg.mpr upper⟩
    let b : ℝ≥0 := ⟨v 0,hv⟩
    refine ⟨a,b,?_,(slots a b).2 rfl⟩
    have eq : a+b=1 := NNReal.eq (by change 1-v 0+v 0=1; ring)
    simpa [Fin.last,Pi.single_apply] using eq

/-- For the source polynomial 1+x and integral target exponent one, the projection of
the prescribed-rate flow face is exactly [0,1−δ], which is empty when δ>1. -/
theorem one_plus_face (δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ x : Vector 1, value (polynomials onePlusInput 2) x = 1+x 0) ∧
      ((fun f => flowPoint onePlusInput f 0) '' rateFace onePlusInput 2 (fun _ => 1) δ) = Set.Icc 0 (1-δ) := by
  constructor
  · intro x
    have cast : (2:Fin 3) = Fin.last 2 := by decide
    have last : (1:Fin 2) = Fin.last 1 := by decide
    have prev : (0:Fin 2) = (0:Fin 1).castSucc := by decide
    have first : (0:Fin 1) = Fin.last 0 := by decide
    simp only [onePlusInput,value,polynomials,Gate.eval,cast,last,prev,first,Fin.lastCases_last,Fin.lastCases_castSucc]
    simp [MvPolynomial.eval₂_monomial]
  · ext z
    constructor
    · rintro ⟨f,hf,rfl⟩
      have proj : flowPoint onePlusInput f ∈ projected onePlusInput (Pi.single 2 1) :=
        (explicit_projection _ _) ▸ (show _ ∈ flowPoint _ '' _ from ⟨f,hf.1,rfl⟩)
      refine ⟨((onePlus_projection _).1 proj).1,?_⟩
      have sum := hf.2.2
      simp only [Fin.sum_univ_one] at sum
      linarith
    · rintro ⟨hz,hi⟩
      let v : Vector 1 := fun _ => z
      have proj := (onePlus_projection v).2 ⟨hz,by dsimp [v]; linarith⟩
      rw [← explicit_projection] at proj
      obtain ⟨f,hf,eq⟩ := proj
      refine ⟨f,⟨hf,?_,?_⟩,congrFun eq 0⟩
      · intro i; rw [eq]; dsimp [v]; linarith
      · rw [eq,Fin.sum_univ_one]; dsimp [v]; linarith

private theorem irrational_interval (t : ℝ) (ht : 0 ≤ t) (irr : Irrational t) :
    ¬∃ H : Finset (ℚ × ℚ), ∀ x : ℝ, x ∈ Set.Icc 0 t ↔ ∀ h ∈ H, (h.1:ℝ)*x ≤ (h.2:ℝ) := by
  classical
  rintro ⟨H,rep⟩
  have atEnd := (rep t).1 ⟨ht,le_rfl⟩
  let caps := (H.filter fun h => 0 < h.1).image (fun h => h.2/h.1)
  have beyond : ∃ x : ℝ, t < x ∧ ∀ q ∈ caps, x ≤ (q:ℝ) := by
    by_cases non : caps.Nonempty
    · let q := caps.min' non
      have mem : q ∈ caps := Finset.min'_mem _ _
      obtain ⟨h,hh,eq⟩ := Finset.mem_image.mp mem
      obtain ⟨hH,hp⟩ := Finset.mem_filter.mp hh
      have bound : t ≤ (q:ℝ) := by
        rw [← eq,Rat.cast_div]
        exact (le_div_iff₀ (by exact_mod_cast hp : 0<(h.1:ℝ))).2 (by simpa [mul_comm] using atEnd h hH)
      exact ⟨q,lt_of_le_of_ne bound (irr.ne_rat q),fun z hz => by exact_mod_cast Finset.min'_le caps z hz⟩
    · exact ⟨t+1,by linarith,fun q hq => (non ⟨q,hq⟩).elim⟩
  obtain ⟨x,tx,capped⟩ := beyond
  have inside := (rep x).2 (fun h hH => by
    by_cases hp : 0 < h.1
    · have limit := capped _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hH,hp⟩))
      rw [Rat.cast_div] at limit
      simpa [mul_comm] using (le_div_iff₀ (by exact_mod_cast hp : 0<(h.1:ℝ))).1 limit
    · have hn : (h.1:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hp
      exact (mul_le_mul_of_nonpos_left tx.le hn).trans (atEnd h hH))
  exact (not_lt_of_ge inside.2) tx

/-- For the source 1+x with integral target exponent 1, the prescribed irrational rate
√2/2 yields a face whose projected upper endpoint is irrational. No finite family of
one-dimensional rational linear inequalities represents this projection. -/
theorem irrational_rate_face :
    let δ := Real.sqrt 2 / 2
    let P := (fun f => flowPoint onePlusInput f 0) '' rateFace onePlusInput 2 (fun _ => 1) δ
    0 < δ ∧ δ < 1 ∧ Irrational δ ∧ P = Set.Icc 0 (1-δ) ∧ Irrational (1-δ) ∧
      ¬∃ H : Finset (ℚ × ℚ), ∀ x : ℝ, x ∈ P ↔ ∀ h ∈ H, (h.1:ℝ)*x ≤ (h.2:ℝ) := by
  dsimp only
  have pos : 0 < Real.sqrt 2 / 2 := by positivity
  have small : Real.sqrt 2 / 2 < 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have irrational : Irrational (Real.sqrt 2 / 2) := by
    simpa using irrational_sqrt_two.div_ratCast (q := 2) (by norm_num)
  have endIrr : Irrational (1-Real.sqrt 2/2) := by simpa using irrational.ratCast_sub 1
  have eq := (one_plus_face _ pos.le).2
  exact ⟨pos,small,irrational,eq,endIrr,eq ▸ irrational_interval _ (by linarith) endIrr⟩

open Filter Topology

/-- For Q=1+x and numerator x at rate one, the least constant is one.
Every positive input has a strictly smaller normalized ratio. -/
theorem sharp_constant_unattained :
    let ratios := finiteRatio onePlusInput 2 (fun _ => 1) 1 ''
      {x : Vector 1 | ∀ i, 0 < x i ∧ x i ≤ 1}
    IsLUB ratios 1 ∧ ∀ z ∈ ratios, z < 1 := by
  dsimp only
  have formula (x : Vector 1) (pos : 0 < x 0) :
      finiteRatio onePlusInput 2 (fun _ => 1) 1 x = 1/(1+x 0) := by
    have hr : radius x = x 0 := by
      refine le_antisymm (Finset.sup'_le _ _ (fun i _ => ?_)) (Finset.le_sup' x (Finset.mem_univ 0))
      rw [Subsingleton.elim i 0]
    have hnum : monomial (fun _ : Fin 1 => 1) x = x 0 := by
      simp [monomial,dotProduct,Fin.sum_univ_one,Real.exp_log pos]
    rw [finiteRatio,hnum,(one_plus_face 0 le_rfl).1 x,hr,Real.rpow_one]
    field_simp [pos.ne',show 1+x 0 ≠ 0 by linarith]
    ring
  have strict : ∀ z ∈ finiteRatio onePlusInput 2 (fun _ => 1) 1 ''
      {x : Vector 1 | ∀ i, 0 < x i ∧ x i ≤ 1}, z < 1 := by
    rintro z ⟨x,hx,rfl⟩
    have p := (hx 0).1
    rw [formula x p]
    apply (div_lt_one (by linarith)).mpr
    linarith
  refine ⟨⟨fun z hz => (strict z hz).le,?_⟩,strict⟩
  intro u upper
  let l := nhdsWithin (0:ℝ) (Set.Ioi 0)
  have ht : Filter.Tendsto (fun t : ℝ => t) l (nhds 0) := nhdsWithin_le_nhds
  have one : Filter.Tendsto (fun _ : ℝ => (1:ℝ)) l (nhds 1) := tendsto_const_nhds
  have lim : Filter.Tendsto (fun t : ℝ => 1/(1+t)) l (nhds 1) := by
    have q := one.div (one.add ht) (by norm_num : (1:ℝ)+0 ≠ 0)
    change Filter.Tendsto (fun t : ℝ => 1/(1+t)) l (nhds (1/(1+(0:ℝ)))) at q
    simpa only [add_zero,div_one] using q
  apply le_of_tendsto lim
  have small : ∀ᶠ t : ℝ in l, t < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have pos : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
  filter_upwards [small,pos] with t ht hp
  exact upper ⟨(fun _ => t),fun _ => ⟨hp,ht.le⟩,formula _ hp⟩


end IrrationalFace

section CircuitComparison

variable {d n m : ℕ} [NeZero d]

/-- The prescribed bound on the original quotient of two separately supplied positive circuits. -/
def CircuitBound (P : Circuit d n) (rp : Fin n) (Q : Circuit d m) (rq : Fin m) (δ U : ℝ) : Prop :=
  ∀ x : Vector d, (∀ i, 0 < x i ∧ x i ≤ 1) →
    value (polynomials P rp) x / value (polynomials Q rq) x ≤ (2:ℝ)^U * (radius x)^δ

private theorem bound_at_log_input (P : Circuit d n) (rp : Fin n) (Q : Circuit d m)
    (rq : Fin m) (δ U : ℝ) (u : Vector d) :
    (value (polynomials P rp) (boxInput u) / value (polynomials Q rq) (boxInput u) ≤
      (2:ℝ)^U * (radius (boxInput u))^δ) ↔
      Real.logb 2 (value (polynomials P rp) (boxInput u)) ≤
        U + Real.logb 2 (value (polynomials Q rq) (boxInput u)) - δ * leastLog u := by
  have hx : ∀ i, 0 < boxInput u i := fun _ => Real.rpow_pos_of_pos (by norm_num) _
  have hp := polynomial_positive P rp _ hx
  have hq := polynomial_positive Q rq _ hx
  rw [div_le_iff₀ hq, radius_boxInput, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hp]
  rw [show U + Real.logb 2 (value (polynomials Q rq) (boxInput u)) - δ * leastLog u =
    (U + (-leastLog u)*δ) + Real.logb 2 (value (polynomials Q rq) (boxInput u)) by ring,
    Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_logb (by norm_num) (by norm_num) hq]

private theorem threshold_iff_flow (Q : Circuit d m) (rq : Fin m) (α : Vector d)
    (δ L : ℝ) (hδ : 0 ≤ δ) :
    (∀ u : Vector d, 0 ≤ u → L ≤ dualLog Q rq α δ u) ↔
      ∃ g ∈ rateFace Q rq α δ, L ≤ logMass Q g := by
  constructor
  · intro lower
    have non : (rateFace Q rq α δ).Nonempty := by
      by_contra empty
      obtain ⟨x, hx, high⟩ := empty_face_unbounded Q rq α δ hδ empty ((2:ℝ)^(-L))
      obtain ⟨u, hu, rfl⟩ := boxInput_covers x hx
      rw [ratio_dual] at high
      exact (not_lt_of_ge (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (lower u hu)))) high
    obtain ⟨g, hg, _, infimum⟩ := exact_log_infimum Q rq α δ hδ non
    refine ⟨g, hg, infimum.2 ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact lower u hu
  · rintro ⟨g, hg, hL⟩ u hu
    exact hL.trans (face_lower Q rq α hg u hu)

/-- Comparing the actual circuits on the whole positive unit box is equivalent to matching
each numerator flow by a feasible denominator flow with the stated exponent slack and
entropy. The witness may depend on the numerator flow. -/
theorem circuit_bound_iff_coupling (P : Circuit d n) (rp : Fin n) (Q : Circuit d m)
    (rq : Fin m) (δ U : ℝ) (hδ : 0 ≤ δ) :
    CircuitBound P rp Q rq δ U ↔
      ∀ f ∈ feasible P (Pi.single rp 1), ∃ g ∈ rateFace Q rq (flowPoint P f) δ,
        logMass P f - U ≤ logMass Q g := by
  have envelope (u : Vector d) :
      IsGreatest ((fun f => logMass P f - flowPoint P f ⬝ᵥ u) '' feasible P (Pi.single rp 1))
        (Real.logb 2 (value (polynomials P rp) (boxInput u))) := by
    have ev := entropy_variational P rp (boxInput u) (fun _ => Real.rpow_pos_of_pos (by norm_num) _)
    have neg : (fun i => Real.logb 2 (boxInput u i)) = -u :=
      funext fun _ => Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)
    simpa only [neg, dotProduct_neg, ← sub_eq_add_neg, value] using ev
  constructor
  · intro bound f hf
    apply (threshold_iff_flow Q rq _ δ _ hδ).1
    intro u hu
    have actual := (bound_at_log_input P rp Q rq δ U u).1 (bound _ (boxInput_box u hu))
    have term := (envelope u).2 ⟨f,hf,rfl⟩
    dsimp only at term
    unfold dualLog
    linarith
  · intro matchFlow x hx
    obtain ⟨u,hu,rfl⟩ := boxInput_covers x hx
    obtain ⟨f,hf,attains⟩ := (envelope u).1
    have lower := (threshold_iff_flow Q rq _ δ _ hδ).2 (matchFlow f hf) u hu
    dsimp only at attains
    unfold dualLog at lower
    apply (bound_at_log_input P rp Q rq δ U u).2
    linarith

/-- A comparison with some finite logarithmic constant exists exactly when the exponent
constraints can be matched. Compactness of the two original flow spaces supplies one
common entropy bound for every match. -/
theorem geometric_coupling_iff (P : Circuit d n) (rp : Fin n) (Q : Circuit d m)
    (rq : Fin m) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∃ U : ℝ, CircuitBound P rp Q rq δ U) ↔
      ∀ f ∈ feasible P (Pi.single rp 1), (rateFace Q rq (flowPoint P f) δ).Nonempty := by
  constructor
  · rintro ⟨U, hU⟩ f hf
    obtain ⟨g, hg, _⟩ := (circuit_bound_iff_coupling P rp Q rq δ U hδ).1 hU f hf
    exact ⟨g,hg⟩
  · intro geometry
    obtain ⟨a, _, high⟩ := (flow_compact P (Pi.single rp 1)).exists_isMaxOn
      (flow_nonempty P _) (continuous_logMass P).continuousOn
    obtain ⟨b, _, low⟩ := (flow_compact Q (Pi.single rq 1)).exists_isMinOn
      (flow_nonempty Q _) (continuous_logMass Q).continuousOn
    refine ⟨logMass P a - logMass Q b, (circuit_bound_iff_coupling P rp Q rq δ _ hδ).2 ?_⟩
    intro f hf
    obtain ⟨g,hg⟩ := geometry f hf
    have upper : logMass P f ≤ logMass P a := high hf
    have lower : logMass Q b ≤ logMass Q g := low hg.1
    exact ⟨g,hg,by linarith⟩

/-- Each cost uses an actual maximizing denominator flow on the matching face of its
numerator flow. No extremum over numerator flows is assumed in the definition. -/
def matchingCosts (P : Circuit d n) (rp : Fin n) (Q : Circuit d m) (rq : Fin m) (δ : ℝ) : Set ℝ :=
  {z | ∃ f ∈ feasible P (Pi.single rp 1), ∃ g ∈ rateFace Q rq (flowPoint P f) δ,
    IsGreatest (logMass Q '' rateFace Q rq (flowPoint P f) δ) (logMass Q g) ∧
    z = logMass P f - logMass Q g}

/-- The supremum of the per-flow costs is exactly the least logarithmic comparison
constant. Every denominator maximum is attained; the formula only uses a supremum on
the numerator side. -/
theorem least_coupling_constant (P : Circuit d n) (rp : Fin n) (Q : Circuit d m)
    (rq : Fin m) (δ : ℝ) (hδ : 0 ≤ δ)
    (geometry : ∀ f ∈ feasible P (Pi.single rp 1), (rateFace Q rq (flowPoint P f) δ).Nonempty) :
    IsLUB (matchingCosts P rp Q rq δ) (sSup (matchingCosts P rp Q rq δ)) ∧
      IsLeast {U | CircuitBound P rp Q rq δ U} (sSup (matchingCosts P rp Q rq δ)) := by
  have bounds (U : ℝ) : CircuitBound P rp Q rq δ U ↔ U ∈ upperBounds (matchingCosts P rp Q rq δ) := by
    rw [circuit_bound_iff_coupling P rp Q rq δ U hδ]
    constructor
    · rintro matchFlow _ ⟨f,hf,g,hg,maximal,rfl⟩
      obtain ⟨g',hg',cost⟩ := matchFlow f hf
      have le := maximal.2 ⟨g',hg',rfl⟩
      linarith
    · intro upper f hf
      obtain ⟨g,hg,maximum,_⟩ := exact_log_infimum Q rq _ δ hδ (geometry f hf)
      have le := upper (show logMass P f - logMass Q g ∈ matchingCosts P rp Q rq δ from
        ⟨f,hf,g,hg,maximum,rfl⟩)
      exact ⟨g,hg,by linarith⟩
  obtain ⟨f,hf⟩ := flow_nonempty P (Pi.single rp 1)
  obtain ⟨g,hg,maximum,_⟩ := exact_log_infimum Q rq _ δ hδ (geometry f hf)
  have non : (matchingCosts P rp Q rq δ).Nonempty := ⟨_,f,hf,g,hg,maximum,rfl⟩
  obtain ⟨U,hU⟩ := (geometric_coupling_iff P rp Q rq δ hδ).2 geometry
  have sharp := isLUB_csSup non ⟨U,(bounds U).1 hU⟩
  exact ⟨sharp,(bounds _).2 sharp.1,fun V hV => sharp.2 ((bounds V).1 hV)⟩

/-- The least multiplicative constant for the original circuit quotient is two
raised to the supremum of the flow-matching costs. -/
theorem least_multiplicative_coupling_constant {d n m : ℕ} [NeZero d]
    (P : Circuit d n) (p : Fin n) (Q : Circuit d m) (q : Fin m) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (geometry : ∀ f ∈ feasible P (Pi.single p 1), (rateFace Q q (flowPoint P f) δ).Nonempty) :
    IsLeast {C : ℝ | ∀ x : Vector d, (∀ i, 0 < x i ∧ x i ≤ 1) →
      value (polynomials P p) x / value (polynomials Q q) x ≤ C * (radius x)^δ}
      ((2 : ℝ)^(sSup (matchingCosts P p Q q δ))) := by
  have best := (least_coupling_constant P p Q q δ hδ geometry).2
  refine ⟨best.1, ?_⟩
  intro C admissible
  have atOne := admissible (1 : Vector d) (by simp)
  have radiusOne : radius (1 : Vector d) = 1 := by simp [radius]
  rw [radiusOne, Real.one_rpow, mul_one] at atOne
  have positive : 0 < C :=
    (div_pos (polynomial_positive P p _ (by simp)) (polynomial_positive Q q _ (by simp))).trans_le atOne
  have logBound : CircuitBound P p Q q δ (Real.logb 2 C) := by
    intro x hx
    rw [Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num) positive]
    exact admissible x hx
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two (best.2 logBound)).trans_eq
    (Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num) positive)

end CircuitComparison

/-! ## Finite support and geometric flow matching -/

open Set

section SupportMatching

private theorem matchable_convex {d n : ℕ} (Q : Circuit d n) (root : Fin n) (δ : ℝ) :
    Convex ℝ {α : Vector d | (rateFace Q root α δ).Nonempty} := by
  have image : Convex ℝ (flowPoint Q '' feasible Q (Pi.single root 1)) := by
    rw [feasible_newton]
    exact convex_convexHull _ _
  rintro α ⟨f,hf,fa,sa⟩ β ⟨g,hg,gb,sb⟩ u v hu hv uv
  obtain ⟨z,hz,mix⟩ := image
    (show flowPoint Q f ∈ flowPoint Q '' feasible Q (Pi.single root 1) from ⟨f,hf,rfl⟩)
    (show flowPoint Q g ∈ flowPoint Q '' feasible Q (Pi.single root 1) from ⟨g,hg,rfl⟩) hu hv uv
  refine ⟨z,hz,?_,?_⟩
  · rw [mix]
    intro i
    exact add_le_add (mul_le_mul_of_nonneg_left (fa i) hu) (mul_le_mul_of_nonneg_left (gb i) hv)
  · have iden (i : Fin d) : (u • α + v • β) i - flowPoint Q z i =
        u * (α i - flowPoint Q f i) + v * (β i - flowPoint Q g i) := by
      rw [mix]
      change u*α i + v*β i - (u*flowPoint Q f i + v*flowPoint Q g i) = _
      ring
    simp only [iden,Finset.sum_add_distrib,← Finset.mul_sum]
    calc δ = u*δ + v*δ := by rw [← add_mul,uv,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left sa hu) (mul_le_mul_of_nonneg_left sb hv)

/-- At any real rate, every numerator flow has a denominator flow with the required
coordinate domination and total slack exactly when each actual numerator support exponent
has such a denominator flow. -/
theorem support_flow_matching {d n m : ℕ} (P : Circuit d n) (p : Fin n)
    (Q : Circuit d m) (q : Fin m) (δ : ℝ) :
    (∀ f ∈ feasible P (Pi.single p 1), (rateFace Q q (flowPoint P f) δ).Nonempty) ↔
    ∀ α ∈ (polynomials P p).support, (rateFace Q q (point α) δ).Nonempty := by
  let S := {x : Vector d | (rateFace Q q x δ).Nonempty}
  have gate : (∀ f ∈ feasible P (Pi.single p 1), (rateFace Q q (flowPoint P f) δ).Nonempty) ↔
      flowPoint P '' feasible P (Pi.single p 1) ⊆ S := by
    exact ⟨fun h _ ⟨f,hf,e⟩ => e ▸ h f hf,fun h f hf => h ⟨f,hf,rfl⟩⟩
  rw [gate,feasible_newton]
  constructor
  · intro h α hα
    exact h (subset_convexHull ℝ _ ⟨α,hα,rfl⟩)
  · intro h
    apply convexHull_min _ (matchable_convex Q q δ)
    exact fun _ ⟨α,hα,e⟩ => e ▸ h α hα

/-- The finite support-indexed certificates can be chosen with nonnegative rational
gate and ordered-slot masses, even for irrational δ. No entropy lower bound is imposed. -/
theorem rational_support_matching {d n m : ℕ} (P : Circuit d n) (p : Fin n)
    (Q : Circuit d m) (q : Fin m) (δ : ℝ) :
    (∀ f ∈ feasible P (Pi.single p 1), (rateFace Q q (flowPoint P f) δ).Nonempty) ↔
    ∃ witness : {α : Exponent d // α ∈ (polynomials P p).support} → Fin m → Fin 3 → ℚ≥0,
      ∀ α, castFlow (witness α) ∈ rateFace Q q (point α.val) δ := by
  classical
  rw [support_flow_matching]
  constructor
  · intro h
    have each (α : {α : Exponent d // α ∈ (polynomials P p).support}) :
        ∃ g : Fin m → Fin 3 → ℚ≥0, castFlow g ∈ rateFace Q q (point α.val) δ := by
      by_cases hd : d = 0
      · subst d
        obtain ⟨f,hf,fa,slack⟩ := h α.val α.property
        let origin : Fin 0 → ℚ := 0
        have eq : flowPoint Q f = (fun i => (origin i : ℝ)) := Subsingleton.elim _ _
        have zero : (fun i => (origin i : ℝ)) ∈ projected Q (Pi.single q 1) := by
          rw [← explicit_projection]
          exact ⟨f,hf,eq⟩
        obtain ⟨g,hg,eg⟩ := rational_flow_fiber Q q origin zero
        refine ⟨g,hg,?_,?_⟩
        · rw [eg,← eq]; exact fa
        · rw [eg,← eq]; exact slack
      · haveI : NeZero d := ⟨hd⟩
        exact (rational_feasible_at_real_rate Q q α.val δ).1 (h α.val α.property)
    choose g hg using each
    exact ⟨g,hg⟩
  · rintro ⟨g,hg⟩ α hα
    exact ⟨_,hg ⟨α,hα⟩⟩

end SupportMatching

/-- A feasible prescribed real rate can be raised to one rational rate common to
every numerator flow. The minimum is taken over the actual finite support, using
the total slack of a rational denominator match for each support exponent. -/
theorem rational_uniform_matching_rate {d n m : ℕ} (P : Circuit d n) (p : Fin n)
    (Q : Circuit d m) (q : Fin m) (δ : ℝ)
    (geometry : ∀ f ∈ feasible P (Pi.single p 1), (rateFace Q q (flowPoint P f) δ).Nonempty) :
    ∃ t : ℚ, δ ≤ (t : ℝ) ∧
      ∀ f ∈ feasible P (Pi.single p 1), (rateFace Q q (flowPoint P f) (t : ℝ)).Nonempty := by
  classical
  let I := {α : Exponent d // α ∈ (polynomials P p).support}
  obtain ⟨_, ⟨a,ha,rfl⟩, _⟩ := (directional_order P 0 p).1
  letI : Nonempty I := ⟨⟨a, ha⟩⟩
  obtain ⟨g, hg⟩ := (rational_support_matching P p Q q δ).1 geometry
  obtain ⟨_, _, L, system⟩ := rational_flow_system Q q
  let slack (α : I) : ℚ := ∑ i, ((α.val i : ℚ) -
    ∑ j : Fin m × Fin 3, L i j * (g α j.1 j.2 : ℚ))
  have entries (α : I) (j : Fin m × Fin 3) :
      flowEntries (castFlow (g α)) j = ((g α j.1 j.2 : ℚ) : ℝ) := by
    rcases j with ⟨j, k⟩
    fin_cases k <;> simp [flowEntries, castFlow, NNRat.cast_def]
  have actual (α : I) : (slack α : ℝ) =
      ∑ i, (point α.val i - flowPoint Q (castFlow (g α)) i) := by
    simp only [slack, Rat.cast_sum, Rat.cast_sub, Rat.cast_natCast, Rat.cast_mul, point]
    apply Finset.sum_congr rfl
    intro i _
    rw [← (system (castFlow (g α))).2 i]
    change _ - _ = _ - ∑ j, (L i j : ℝ) * flowEntries (castFlow (g α)) j
    simp only [entries]
  let t := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty) slack
  obtain ⟨β, _, minimum⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset I)) Finset.univ_nonempty slack
  refine ⟨t, ?_, (support_flow_matching P p Q q (t : ℝ)).2 ?_⟩
  · change δ ≤ ((Finset.univ.inf' _ slack : ℚ) : ℝ)
    rw [minimum, actual]
    exact (hg β).2.2
  · intro a ha
    let α : I := ⟨a,ha⟩
    have bound : (t:ℝ) ≤ (slack α:ℝ) := by
      exact_mod_cast (Finset.inf'_le slack (Finset.mem_univ α))
    exact ⟨castFlow (g α), (hg α).1, (hg α).2.1, bound.trans_eq (actual α)⟩



section MatchingGraph

open RationalPolyhedron

private noncomputable def pack {J : Type} [Fintype J] {A : Type} (v : J → A) :
    Fin (Fintype.card J) → A := v ∘ (Fintype.equivFin J).symm

/-- The gate mass and the two ordered slot masses at every gate, in finite coordinates. -/
def flowVector {n : ℕ} (f : Flow n) : Fin (Fintype.card (Fin n × Fin 3)) → ℝ := pack (flowEntries f)

private theorem pack_evaluation {J : Type} [Fintype J] (a : J → ℚ) (x : J → ℝ) :
    linearEval (pack a) (pack x) = evaluateRow x a :=
  (Fintype.equivFin J).symm.sum_comp (fun j => (a j : ℝ) * x j)

open private evaluate_unit from SpectralCertificates.PositiveRate in
/-- One rational system describes the joint geometry, with numerator gate and slot
entries as source variables and denominator gate and slot entries as witness variables. -/
theorem matching_flow_polyhedron {d n m : ℕ} (P : Circuit d n) (p : Fin n)
    (Q : Circuit d m) (q : Fin m) (δ : ℚ) :
    ∃ S : Finset (RationalInequality (Fintype.card (Fin n × Fin 3)) (Fintype.card (Fin m × Fin 3))),
      ∀ (f : Flow n) (y : Fin (Fintype.card (Fin m × Fin 3)) → ℝ),
        (∀ r ∈ S, affineValue r (flowVector f) y ≤ 0) ↔
          y ∈ flowVector '' rateFace Q q (flowPoint P f) (δ : ℝ) := by
  classical
  obtain ⟨_,_,LP,sp⟩ := rational_flow_system P p
  obtain ⟨A,B,LQ,sq⟩ := rational_flow_system Q q
  let J := Fin n × Fin 3
  let K := Fin m × Fin 3
  let E := Fin m ⊕ (Fin m × Bool)
  let I := (K ⊕ (Bool × E)) ⊕ (Fin d ⊕ Unit)
  let make (off : ℚ) (a : J → ℚ) (z : K → ℚ) :
      RationalInequality (Fintype.card J) (Fintype.card K) := ⟨off, pack a, pack z⟩
  let row : I → RationalInequality (Fintype.card J) (Fintype.card K) := Sum.elim
    (Sum.elim (fun k => make 0 0 (-(Pi.single k 1)))
      (fun t => if t.1 then make (-(B t.2)) 0 (A t.2) else make (B t.2) 0 (-(A t.2))))
    (Sum.elim (fun i => make 0 (-(LP i)) (LQ i)) (fun _ => make δ (-(∑ i, LP i)) (∑ i, LQ i)))
  have ev (f : Flow n) (y : K → ℝ) (off a z) :
      affineValue (make off a z) (flowVector f) (pack y) =
        (off : ℝ) + evaluateRow (flowEntries f) a + evaluateRow y z := by
    change (off : ℝ) + linearEval (pack a) (pack (flowEntries f)) + linearEval (pack z) (pack y) = _
    rw [pack_evaluation,pack_evaluation]
  have describe (f : Flow n) (y : K → ℝ) :
      (∀ i : I, affineValue (row i) (flowVector f) (pack y) ≤ 0) ↔
      (∀ k, 0 ≤ y k) ∧ (∀ e, evaluateRow y (A e) = (B e : ℝ)) ∧
        (∀ i, evaluateRow y (LQ i) ≤ flowPoint P f i) ∧
        (δ : ℝ) ≤ ∑ i, (flowPoint P f i - evaluateRow y (LQ i)) := by
    constructor
    · intro all
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k
        simpa [row,ev,evaluate_unit] using all (.inl (.inl k))
      · intro e
        have hi := all (.inl (.inr (true,e)))
        have lo := all (.inl (.inr (false,e)))
        simp [row,ev] at hi lo
        linarith
      · intro i
        have hi := all (.inr (.inl i))
        simp [row,ev,(sp f).2] at hi
        linarith
      · have hi := all (.inr (.inr ()))
        simp [row,ev,(sp f).2] at hi
        rw [Finset.sum_sub_distrib]
        linarith
    · rintro ⟨pos,eqs,dom,slack⟩ ((k|⟨t,e⟩)|i|_)
      · simpa [row,ev,evaluate_unit] using pos k
      · cases t <;> simp [row,ev,eqs]
      · simp only [row,Sum.elim_inr,Sum.elim_inl,ev,Rat.cast_zero,map_neg,zero_add,(sp f).2]
        linarith [dom i]
      · simp only [row,Sum.elim_inr,ev,map_neg,map_sum,(sp f).2]
        rw [Finset.sum_sub_distrib] at slack
        linarith
  refine ⟨Finset.univ.image row, fun f y => ?_⟩
  let raw : K → ℝ := fun k => y (Fintype.equivFin K k)
  have unpack : pack raw = y := by funext j; simp [pack,raw]
  rw [← unpack]
  simp only [Finset.forall_mem_image,Finset.mem_univ,true_implies]
  rw [describe]
  constructor
  · rintro ⟨pos,eqs,dom,slack⟩
    let g : Flow m := fun i => (⟨raw (i,0),pos _⟩,⟨raw (i,1),pos _⟩,⟨raw (i,2),pos _⟩)
    have entries : flowEntries g = raw := by
      funext j
      obtain ⟨i,k⟩ := j
      fin_cases k <;> simp [flowEntries,g]
    have proj (i : Fin d) : evaluateRow raw (LQ i) = flowPoint Q g i := entries ▸ (sq g).2 i
    refine ⟨g, ⟨(sq g).1.mpr (entries ▸ eqs), fun i => (proj i).symm.le.trans (dom i), ?_⟩,
      congrArg pack entries⟩
    exact slack.trans_eq (Finset.sum_congr rfl (fun i _ => congrArg (flowPoint P f i - ·) (proj i)))
  · rintro ⟨g,⟨hg,dom,slack⟩,same⟩
    have entries : flowEntries g = raw := by
      funext j
      simpa [flowVector,pack,K] using congrFun same (Fintype.equivFin K j)
    rw [← entries]
    refine ⟨?_,(sq g).1.mp hg,?_,?_⟩
    · rintro ⟨i,k⟩
      fin_cases k <;> simp [flowEntries]
    · intro i
      rw [(sq g).2 i]
      exact dom i
    · exact slack.trans_eq (Finset.sum_congr rfl (fun i _ => congrArg (flowPoint P f i - ·) ((sq g).2 i).symm))

end MatchingGraph


section ContinuousMatching

open RationalPolyhedron

private def unpackFlow {n : ℕ} (y : Fin (Fintype.card (Fin n × Fin 3)) → ℝ) : Flow n :=
  let e := Fintype.equivFin (Fin n × Fin 3)
  fun i => ((y (e (i,0))).toNNReal,(y (e (i,1))).toNNReal,(y (e (i,2))).toNNReal)

private theorem unpack_flowVector {n : ℕ} (f : Flow n) : unpackFlow (flowVector f) = f := by
  funext i
  apply Prod.ext
  · simp [unpackFlow,flowVector,pack,flowEntries]
  · apply Prod.ext <;> simp [unpackFlow,flowVector,pack,flowEntries]

private theorem continuous_unpack {n : ℕ} : Continuous (@unpackFlow n) := by
  apply continuous_pi
  intro i
  exact (continuous_real_toNNReal.comp (continuous_apply _)).prodMk
    ((continuous_real_toNNReal.comp (continuous_apply _)).prodMk (continuous_real_toNNReal.comp (continuous_apply _)))

private theorem continuous_flow_vector {n : ℕ} : Continuous (@flowVector n) := by
  apply continuous_pi
  intro j
  change Continuous (fun f : Flow n => flowEntries f ((Fintype.equivFin (Fin n × Fin 3)).symm j))
  obtain ⟨i,k⟩ := (Fintype.equivFin (Fin n × Fin 3)).symm j
  fin_cases k <;> simp [flowEntries] <;> fun_prop

/-- Whenever the geometric constraints can be matched at a real prescribed rate, one
continuous rational piecewise-affine choice works on the entire numerator flow space.
The selector acts on the actual gate and ordered-slot coordinates. It returns rational
coordinates on rational input. Entropy is governed separately by the comparison theorem. -/
theorem piecewise_flow_matching {d n m : ℕ} (P : Circuit d n) (p : Fin n)
    (Q : Circuit d m) (q : Fin m) (δ : ℝ)
    (geometry : ∀ f ∈ feasible P (Pi.single p 1), (rateFace Q q (flowPoint P f) δ).Nonempty) :
    ∃ select : (Fin (Fintype.card (Fin n × Fin 3)) → ℝ) → Fin (Fintype.card (Fin m × Fin 3)) → ℝ,
      (∀ j, RationalPiecewiseAffine (fun x => select x j)) ∧
      (∀ x : Fin (Fintype.card (Fin n × Fin 3)) → ℚ, ∃ z : Fin (Fintype.card (Fin m × Fin 3)) → ℚ,
        select (fun i => (x i : ℝ)) = fun j => (z j : ℝ)) ∧
      ∃ matchFlow : Flow n → Flow m, Continuous matchFlow ∧
        ∀ f ∈ feasible P (Pi.single p 1), matchFlow f ∈ rateFace Q q (flowPoint P f) δ ∧
          flowVector (matchFlow f) = select (flowVector f) := by
  obtain ⟨t,hδ,raised⟩ := rational_uniform_matching_rate P p Q q δ geometry
  obtain ⟨S,system⟩ := matching_flow_polyhedron P p Q q t
  obtain ⟨select,pieces,rational,correct⟩ := rational_piecewise_selection S
  have cont : Continuous select := continuous_pi (fun j => piecewise_continuous (pieces j))
  refine ⟨select,pieces,rational,fun f => unpackFlow (select (flowVector f)),
    continuous_unpack.comp (cont.comp continuous_flow_vector),?_⟩
  intro f hf
  obtain ⟨g,hg⟩ := raised f hf
  have valid := (correct (flowVector f)).1 ⟨flowVector g,(system f _).2 ⟨g,hg,rfl⟩⟩
  obtain ⟨z,hz,coordinates⟩ := (system f _).1 valid
  dsimp only
  rw [← coordinates, unpack_flowVector]
  exact ⟨⟨hz.1,hz.2.1,hδ.trans hz.2.2⟩,rfl⟩

end ContinuousMatching


/-! ## Failure of the two alternative flow quantifiers -/


private def onePlusSplit (a b : ℝ≥0) : Flow 3 :=
  ![(a,0,0),(b,0,0),(1,a,b)]

private theorem onePlus_gates : gateAt onePlusInput =
    ![Gate.leaf 1 one_ne_zero 0,Gate.leaf 1 one_ne_zero (Finsupp.single 0 1),Gate.sum 0 1] := by
  funext i
  induction i using Fin.lastCases with
  | last => simp only [onePlusInput,gateAt,Fin.lastCases_last]; rfl
  | cast i =>
    induction i using Fin.lastCases with
    | last => simp only [onePlusInput,gateAt,Fin.lastCases_castSucc,Fin.lastCases_last]; rfl
    | cast i =>
      induction i using Fin.lastCases with
      | last => simp only [onePlusInput,gateAt,Fin.lastCases_castSucc,Fin.lastCases_last]; rfl
      | cast i => exact i.elim0


private theorem onePlus_flow_chart (m : Fin 3 → ℝ≥0) (f : Flow 3) :
    f ∈ feasible onePlusInput m ↔
      ((f 0).1 = m 0 + (f 2).2.1 ∧ (f 0).2.1 = 0 ∧ (f 0).2.2 = 0) ∧
      ((f 1).1 = m 1 + (f 2).2.2 ∧ (f 1).2.1 = 0 ∧ (f 1).2.2 = 0) ∧
      ((f 2).1 = m 2 ∧ (f 2).2.1 + (f 2).2.2 = (f 2).1) := by
  let law (i : Fin 3) := (f i).1 = m i + incoming onePlusInput f i ∧
    slotLaw (gateAt onePlusInput i) (f i)
  have all : (∀ i, law i) ↔ law 0 ∧ law 1 ∧ law 2 := by
    refine ⟨fun h => ⟨h 0,h 1,h 2⟩,?_⟩
    rintro ⟨h0,h1,h2⟩ i
    fin_cases i <;> assumption
  have leafSend (c : ℚ≥0) (hc : c ≠ 0) (a : Exponent 1) (z : GateMass) :
      sends (.leaf c hc a : Gate 1 3) z = 0 := rfl
  have sumSend (i j : Fin 3) (z : GateMass) :
      sends (.sum i j : Gate 1 3) z = Pi.single i z.2.1 + Pi.single j z.2.2 := rfl
  have leafLaw (c : ℚ≥0) (hc : c ≠ 0) (a : Exponent 1) (z : GateMass) :
      slotLaw (.leaf c hc a : Gate 1 3) z ↔ z.2.1 = 0 ∧ z.2.2 = 0 := Iff.rfl
  have sumLaw (i j : Fin 3) (z : GateMass) :
      slotLaw (.sum i j : Gate 1 3) z ↔ z.2.1 + z.2.2 = z.1 := Iff.rfl
  change (∀ i, law i) ↔ _
  rw [all]
  norm_num (config := {decide := true}) [law,incoming,onePlus_gates,Fin.sum_univ_three,
    leafSend,sumSend,leafLaw,sumLaw,Pi.single_apply,Fin.isValue,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

private theorem split_feasible (a b : ℝ≥0) (hab : a+b=1) :
    onePlusSplit a b ∈ feasible onePlusInput (Pi.single 2 1) := by
  rw [onePlus_flow_chart]
  norm_num (config := {decide := true}) [onePlusSplit,Pi.single_apply,Fin.isValue,hab,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

private theorem concrete_projection (f : Flow 3) :
    flowPoint onePlusInput f 0 = ((f 1).1 : ℝ) := by
  simp only [flowPoint,Finset.sum_apply,Fin.sum_univ_three,onePlus_gates]
  change ((f 0).1 • point (0 : Exponent 1)) 0 +
    ((f 1).1 • point (Finsupp.single (0 : Fin 1) 1)) 0 + ((f 2).1 • (0 : Vector 1)) 0 = _
  simp [point,NNReal.smul_def]

private theorem concrete_entropy (f : Flow 3) :
    logMass onePlusInput f = splitEntropy (f 2).2.1 (f 2).2.2 / Real.log 2 := by
  rw [logMass,Fin.sum_univ_three,onePlus_gates]
  change (((f 0).1 : ℝ)*Real.log ((1 : ℚ≥0) : ℝ)+((f 1).1 : ℝ)*Real.log ((1 : ℚ≥0) : ℝ)+
    splitEntropy (f 2).2.1 (f 2).2.2) / _ = _
  simp

private theorem right_slot (f : Flow 3) (hf : f ∈ feasible onePlusInput (Pi.single 2 1)) :
    (f 1).1 = (f 2).2.2 := by
  simpa [Pi.single_apply] using ((onePlus_flow_chart _ _).1 hf).2.1.1

/-- Even for P=Q=1+x and U=δ=0, no single actual denominator flow works for all numerator
flows. The diagonal pairing works, and the protected ratio is identically one. -/
theorem identical_circuit_needs_dependent_flow :
    (∀ x : Vector 1, (∀ i, 0 < x i ∧ x i ≤ 1) →
      value (polynomials onePlusInput 2) x / value (polynomials onePlusInput 2) x = 1) ∧
    (∀ f ∈ feasible onePlusInput (Pi.single 2 1), ∃ g ∈ rateFace onePlusInput 2
      (flowPoint onePlusInput f) 0, logMass onePlusInput f ≤ logMass onePlusInput g) ∧
    ¬∃ g, ∀ f ∈ feasible onePlusInput (Pi.single 2 1),
      g ∈ rateFace onePlusInput 2 (flowPoint onePlusInput f) 0 ∧
        logMass onePlusInput f ≤ logMass onePlusInput g := by
  refine ⟨fun x hx => div_self (by rw [(one_plus_face 0 le_rfl).1]; linarith [(hx 0).1]),?_,?_⟩
  · exact fun f hf => ⟨f,⟨hf,le_rfl,by simp⟩,le_rfl⟩
  · rintro ⟨g,hg⟩
    have atZero := hg (onePlusSplit 1 0) (split_feasible 1 0 (by norm_num))
    have atHalf := hg (onePlusSplit (1/2) (1/2)) (split_feasible _ _ (NNReal.eq (by
      push_cast; norm_num)))
    have pin := atZero.1.2.1 0
    rw [concrete_projection,concrete_projection,right_slot g atZero.1.1] at pin
    change ((g 2).2.2 : ℝ) ≤ 0 at pin
    have empty : ((g 2).2.2 : ℝ) = 0 := le_antisymm pin (g 2).2.2.coe_nonneg
    have zeroEntropy : logMass onePlusInput g = 0 := by simp [concrete_entropy,empty,splitEntropy]
    have oneEntropy : logMass onePlusInput (onePlusSplit (1/2) (1/2)) = 1 := by
      rw [concrete_entropy]
      change splitEntropy ((1/2 : ℝ≥0) : ℝ) ((1/2 : ℝ≥0) : ℝ) / _ = 1
      norm_num [splitEntropy]
      rw [Real.log_div (by norm_num) (by norm_num)]
      simp only [Real.log_one,zero_sub]
      field_simp [(Real.log_pos (by norm_num : (1 : ℝ)<2)).ne']
    linarith [atHalf.2]

private def inputOnly : Flow 3 := ![(0,0,0),(1,0,0),(0,0,0)]

private theorem input_leaf_value (x : Vector 1) : value (polynomials onePlusInput 1) x = x 0 := by
  have middle : (1 : Fin 2) = Fin.last 1 := by decide
  have earlier : (1 : Fin 3) = (1 : Fin 2).castSucc := by decide
  simp only [value,onePlusInput,polynomials,earlier,middle,Fin.lastCases_castSucc,Fin.lastCases_last]
  change (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 1) (1 : ℚ≥0)).eval₂ (NNRat.castHom ℝ) x = x 0
  simp [MvPolynomial.eval₂_monomial]

/-- The x branch supplies a matching pair for P=1+x and Q=x at U=δ=0, while P/Q is
unbounded on the positive unit box. The denominator is the earlier x leaf of the same DAG. -/
theorem one_matching_pair_does_not_bound :
    (∃ f ∈ feasible onePlusInput (Pi.single 2 1),
      ∃ g ∈ rateFace onePlusInput 1 (flowPoint onePlusInput f) 0,
        logMass onePlusInput f ≤ logMass onePlusInput g) ∧
    ∀ C : ℝ, ∃ x : Vector 1, (∀ i, 0 < x i ∧ x i ≤ 1) ∧
      C < value (polynomials onePlusInput 2) x / value (polynomials onePlusInput 1) x := by
  constructor
  · have feasibleLeaf : inputOnly ∈ feasible onePlusInput (Pi.single 1 1) := by
      rw [onePlus_flow_chart]
      norm_num (config := {decide := true}) [inputOnly,Pi.single_apply,Fin.isValue,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    have proj : flowPoint onePlusInput inputOnly = flowPoint onePlusInput (onePlusSplit 0 1) := by
      funext i
      rw [Subsingleton.elim i 0,concrete_projection,concrete_projection]
      rfl
    refine ⟨onePlusSplit 0 1,split_feasible 0 1 (by norm_num),inputOnly,⟨feasibleLeaf,proj.le,by simp [proj]⟩,?_⟩
    simp [concrete_entropy,onePlusSplit,inputOnly,splitEntropy]
  · intro C
    let t := 1 / (|C| + 1)
    have hd : 0 < |C|+1 := by positivity
    have pos : 0 < t := one_div_pos.mpr hd
    have small : t ≤ 1 := (div_le_one hd).mpr (by linarith [abs_nonneg C])
    refine ⟨fun _ => t,fun _ => ⟨pos,small⟩,?_⟩
    rw [(one_plus_face 0 le_rfl).1,input_leaf_value]
    have eq : (1+t)/t = |C|+2 := by dsimp [t]; field_simp [hd.ne']; ring
    rw [eq]
    linarith [le_abs_self C]



/-- Both endpoint flows of 1+x pass the zero-bit entropy test against the constant
circuit 1. The original positive-box quotient has least constant two. Thus checking
the two support terms, which suffices for geometry, loses an entropy condition. -/
theorem endpoint_entropy_does_not_interpolate :
    (∀ choice : Bool,
      let f := if choice then onePlusSplit 1 0 else onePlusSplit 0 1
      f ∈ feasible onePlusInput (Pi.single 2 1) ∧
        ∃ g ∈ rateFace onePlusInput 0 (flowPoint onePlusInput f) 0,
          logMass onePlusInput f ≤ logMass onePlusInput g) ∧
      IsLeast {C : ℝ | ∀ x : Vector 1, (∀ i, 0 < x i ∧ x i ≤ 1) →
        value (polynomials onePlusInput 2) x / value (polynomials onePlusInput 0) x ≤ C} 2 := by
  let constantOnly : Flow 3 := ![(1,0,0),(0,0,0),(0,0,0)]
  have hc : constantOnly ∈ feasible onePlusInput (Pi.single 0 1) := by
    rw [onePlus_flow_chart]
    norm_num (config := {decide := true}) [constantOnly,Pi.single_apply,Fin.isValue,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have compare (f : Flow 3) (i : Fin 1) : flowPoint onePlusInput constantOnly i ≤ flowPoint onePlusInput f i := by
    rw [Subsingleton.elim i 0,concrete_projection,concrete_projection]
    exact (f 1).1.coe_nonneg
  have constantValue (x : Vector 1) : value (polynomials onePlusInput 0) x = 1 := by
    have outer : (0 : Fin 3) = (0 : Fin 2).castSucc := by decide
    have middle : (0 : Fin 2) = (0 : Fin 1).castSucc := by decide
    have first : (0 : Fin 1) = Fin.last 0 := by decide
    simp only [value,onePlusInput,polynomials,outer,middle,first,Fin.lastCases_last,Fin.lastCases_castSucc]
    change (MvPolynomial.monomial (0 : Exponent 1) (1 : ℚ≥0)).eval₂ (NNRat.castHom ℝ) x = 1
    simp [MvPolynomial.eval₂_monomial]
  constructor
  · intro choice
    let f := if choice then onePlusSplit 1 0 else onePlusSplit 0 1
    have allowed : f ∈ feasible onePlusInput (Pi.single 2 1) := by
      cases choice <;> apply split_feasible <;> norm_num
    refine ⟨allowed,constantOnly,⟨hc,compare f,Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (compare f i))⟩,?_⟩
    cases choice <;> simp [concrete_entropy,onePlusSplit,constantOnly,splitEntropy]
  · constructor
    · intro x hx
      rw [constantValue,div_one,(one_plus_face 0 le_rfl).1]
      linarith [(hx 0).2]
    · intro C hC
      have atOne := hC (1 : Vector 1) (by simp)
      rw [constantValue,div_one,(one_plus_face 0 le_rfl).1] at atOne
      norm_num at atOne
      exact atOne

end SpectralCertificates.PositiveRate
