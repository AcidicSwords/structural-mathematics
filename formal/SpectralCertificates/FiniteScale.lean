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

end SpectralCertificates.PositiveRate
