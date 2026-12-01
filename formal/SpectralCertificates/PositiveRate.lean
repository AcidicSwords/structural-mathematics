import SpectralCertificates.OccurrenceFlow
import SpectralCertificates.RationalPolyhedron

/-! The IG.02 rate estimates for the actual positive polynomial on the coordinate box. -/

noncomputable section

namespace SpectralCertificates.PositiveRate

open OccurrenceFlow
open scoped Matrix BigOperators NNRat

variable {d n : ℕ}

/-- Real evaluation includes every coefficient of the expanded source. -/
def value (p : Poly d) (x : Vector d) : ℝ := p.eval₂ (NNRat.castHom ℝ) x

/-- The real monomial on positive coordinates, extended to arbitrary real exponents. -/
def monomial (a x : Vector d) : ℝ := Real.exp (a ⬝ᵥ fun i => Real.log (x i))

theorem natural_monomial (b : Exponent d) (x : Vector d) (hx : ∀ i, 0 < x i) :
    monomial (point b) x = ∏ i, x i ^ b i := by
  rw [monomial, dotProduct, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [point, mul_comm, ← Real.rpow_def_of_pos (hx i), Real.rpow_natCast]

private theorem expansion (p : Poly d) (x : Vector d) (hx : ∀ i, 0 < x i) :
    value p x = ∑ b ∈ p.support, ((p.coeff b : ℚ≥0) : ℝ) * monomial (point b) x := by
  simp only [value, MvPolynomial.eval₂_eq', NNRat.coe_castHom, natural_monomial _ _ hx]

private theorem support_nonempty (c : Circuit d n) (root : Fin n) :
    (polynomials c root).support.Nonempty := by
  obtain ⟨_, ⟨b,hb,rfl⟩, _⟩ := (directional_order c 0 root).1
  exact ⟨b,hb⟩

/-- The least actual nonzero coefficient, including multiplicities from all expansion paths. -/
def minimumCoefficient (c : Circuit d n) (root : Fin n) : ℝ :=
  (polynomials c root).support.inf' (support_nonempty c root)
    (fun b => (((polynomials c root).coeff b : ℚ≥0) : ℝ))

theorem minimumCoefficient_pos (c : Circuit d n) (root : Fin n) :
    0 < minimumCoefficient c root := by
  unfold minimumCoefficient
  apply (Finset.lt_inf'_iff _).mpr
  intro b hb
  exact_mod_cast (pos_iff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hb))

private theorem coefficient_le {p : Poly d} {x : Vector d} (hx : ∀ i, 0 < x i)
    {b : Exponent d} (hb : b ∈ p.support) :
    ((p.coeff b : ℚ≥0) : ℝ) * monomial (point b) x ≤ value p x := by
  rw [expansion p x hx]
  apply Finset.single_le_sum _ hb
  intro i _
  exact mul_nonneg (by positivity) (Real.exp_pos _).le

/-- Every projected point gives a lower monomial bound on the entire positive orthant. -/
theorem projected_lower (c : Circuit d n) (root : Fin n) {v : Vector d}
    (hv : v ∈ projected c (Pi.single root 1)) (x : Vector d) (hx : ∀ i, 0 < x i) :
    minimumCoefficient c root * monomial v x ≤ value (polynomials c root) x := by
  let w : Vector d := fun i => -Real.log (x i)
  obtain ⟨_, ⟨b,hb,rfl⟩, he⟩ := (directional_order c w root).1
  have lower := (flow_duality c root w).1.2 ⟨v,hv,rfl⟩
  rw [← he] at lower
  have negdot (a : Vector d) : a ⬝ᵥ w = -(a ⬝ᵥ fun i => Real.log (x i)) := by
    simp [w, dotProduct, Finset.sum_neg_distrib]
  change point b ⬝ᵥ w ≤ v ⬝ᵥ w at lower
  rw [negdot, negdot, neg_le_neg_iff] at lower
  have hc := Finset.inf'_le (fun b => (((polynomials c root).coeff b : ℚ≥0) : ℝ)) hb
  exact (mul_le_mul hc (Real.exp_le_exp.mpr lower) (Real.exp_pos _).le (by positivity)).trans
    (coefficient_le hx hb)

private theorem value_pos (c : Circuit d n) (root : Fin n) (x : Vector d) (hx : ∀ i, 0 < x i) :
    0 < value (polynomials c root) x := by
  obtain ⟨b,hb⟩ := support_nonempty c root
  have hp : (0 : ℝ) < (polynomials c root).coeff b := by
    exact_mod_cast (pos_iff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hb))
  exact (mul_pos hp (Real.exp_pos _)).trans_le (coefficient_le hx hb)

/-- The largest coordinate is the source radius when there is at least one variable. -/
def radius [NeZero d] (x : Vector d) : ℝ := Finset.univ.sup' Finset.univ_nonempty x

private theorem coord_le_radius [NeZero d] (x : Vector d) (i : Fin d) : x i ≤ radius x :=
  Finset.le_sup' x (Finset.mem_univ i)

private theorem radius_pos [NeZero d] {x : Vector d} (hx : ∀ i, 0 < x i) : 0 < radius x :=
  (hx 0).trans_le (coord_le_radius x 0)

/-- On the entire box, a feasible projected exponent supplies its exact slack sum as a rate,
with the reciprocal of the least nonzero coefficient as a valid uniform constant. -/
theorem feasible_rate [NeZero d] (c : Circuit d n) (root : Fin n) (α v : Vector d)
    (hv : v ∈ projected c (Pi.single root 1)) (hα : v ≤ α)
    (x : Vector d) (hx : ∀ i, 0 < x i) :
    monomial α x / value (polynomials c root) x ≤
      (minimumCoefficient c root)⁻¹ * (radius x) ^ (∑ i, (α i-v i)) := by
  let l : Vector d := fun i => Real.log (x i)
  have hSum : ∑ i, (α i-v i)*l i ≤ (∑ i, (α i-v i)) * Real.log (radius x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (hx i) (coord_le_radius x i)) (sub_nonneg.mpr (hα i))
  have hlog : α ⬝ᵥ l ≤ v ⬝ᵥ l + Real.log (radius x)*(∑ i, (α i-v i)) := by
    simp only [sub_mul, Finset.sum_sub_distrib, dotProduct] at hSum ⊢
    linarith [mul_comm (Real.log (radius x)) (∑ i, (α i-v i))]
  have hm : monomial α x ≤ monomial v x * radius x ^ (∑ i, (α i-v i)) := by
    rw [monomial, monomial, Real.rpow_def_of_pos (radius_pos hx), ← Real.exp_add]
    exact Real.exp_le_exp.mpr hlog
  have hlo := projected_lower c root hv x hx
  have hc := minimumCoefficient_pos c root
  have hQ := value_pos c root x hx
  have hr := Real.rpow_pos_of_pos (radius_pos hx) (∑ i, (α i-v i))
  apply (div_le_iff₀ hQ).mpr
  calc
    monomial α x ≤ monomial v x * radius x ^ (∑ i, (α i-v i)) := hm
    _ ≤ (value (polynomials c root) x / minimumCoefficient c root) *
        radius x ^ (∑ i, (α i-v i)) :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ hc).mpr (by simpa [mul_comm] using hlo)) hr.le
    _ = _ := by ring

open Filter Topology

/-- An exponential parameter gives the usual monomial ray, with base exp(−t). -/
def ray (w : Vector d) (t : ℝ) : Vector d := fun i => Real.exp (-t * w i)

private theorem monomial_ray (a w : Vector d) (t : ℝ) :
    monomial a (ray w t) = Real.exp (-t * (a ⬝ᵥ w)) := by
  simp only [monomial, ray, Real.log_exp, dotProduct, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The sum of the nonzero coefficients on the exposed support face. -/
def leadingCoefficient (c : Circuit d n) (root : Fin n) (w : Vector d) : ℝ :=
  ∑ b ∈ (polynomials c root).support, if point b ⬝ᵥ w = order c w root
    then (((polynomials c root).coeff b : ℚ≥0) : ℝ) else 0

theorem leadingCoefficient_pos (c : Circuit d n) (root : Fin n) (w : Vector d) :
    0 < leadingCoefficient c root w := by
  obtain ⟨_, ⟨b,hb,rfl⟩, he⟩ := (directional_order c w root).1
  change point b ⬝ᵥ w = order c w root at he
  apply Finset.sum_pos'
  · intro i _
    split <;> positivity
  · refine ⟨b,hb,?_⟩
    rw [if_pos he]
    exact_mod_cast (pos_iff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hb))

private theorem normalized_value (c : Circuit d n) (root : Fin n) (w : Vector d) :
    Tendsto (fun t : ℝ => Real.exp (t * order c w root) * value (polynomials c root) (ray w t))
      atTop (𝓝 (leadingCoefficient c root w)) := by
  have calcVal (t : ℝ) :
      Real.exp (t * order c w root) * value (polynomials c root) (ray w t) =
        ∑ b ∈ (polynomials c root).support, (((polynomials c root).coeff b : ℚ≥0) : ℝ) *
          Real.exp (-((point b ⬝ᵥ w - order c w root)*t)) := by
    rw [expansion (polynomials c root) (ray w t) (fun i => Real.exp_pos _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [monomial_ray, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  simp_rw [calcVal]
  apply tendsto_finset_sum
  intro b hb
  by_cases he : point b ⬝ᵥ w = order c w root
  · simp [he]
  · have hge := (directional_order c w root).2 ⟨point b,⟨b,hb,rfl⟩,rfl⟩
    have hpos : 0 < point b ⬝ᵥ w - order c w root := sub_pos.mpr (lt_of_le_of_ne hge (Ne.symm he))
    have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hpos)
    simpa [he, Function.comp_def] using hlim.const_mul (((polynomials c root).coeff b : ℚ≥0) : ℝ)

/-- On every direction the quotient has the precise leading constant from its actual exposed face. -/
theorem ray_limit (c : Circuit d n) (root : Fin n) (α w : Vector d) :
    Tendsto (fun t : ℝ => Real.exp (t * (α ⬝ᵥ w - order c w root)) *
      (monomial α (ray w t) / value (polynomials c root) (ray w t)))
      atTop (𝓝 (leadingCoefficient c root w)⁻¹) := by
  apply ((normalized_value c root w).inv₀ (leadingCoefficient_pos c root w).ne').congr
  intro t
  rw [monomial_ray, mul_div_assoc', ← Real.exp_add, mul_inv_rev, div_eq_mul_inv, ← Real.exp_neg]
  ring_nf

/-- A box rate uses the actual maximal coordinate and one positive uniform constant. -/
def HasRate [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) (δ : ℝ) : Prop :=
  ∃ C > 0, ∀ x : Vector d, (∀ i, 0 < x i ∧ x i ≤ 1) →
    monomial α x / value (polynomials c root) x ≤ C * (radius x)^δ

theorem feasible_hasRate [NeZero d] (c : Circuit d n) (root : Fin n) (α v : Vector d)
    (hv : v ∈ projected c (Pi.single root 1)) (hα : v ≤ α) :
    HasRate c root α (∑ i, (α i-v i)) :=
  ⟨_, inv_pos.mpr (minimumCoefficient_pos c root), fun x hx =>
    feasible_rate c root α v hv hα x (fun i => (hx i).1)⟩

private theorem ray_box {w : Vector d} (hw : ∀ i, 1 ≤ w i) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i, 0 < ray w t i ∧ ray w t i ≤ 1 := by
  intro i
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ht) (zero_le_one.trans (hw i)))⟩

private theorem ray_radius [NeZero d] {w : Vector d} (hw : ∀ i, 1 ≤ w i) {t : ℝ} (ht : 0 ≤ t) :
    radius (ray w t) ≤ Real.exp (-t) := by
  apply (Finset.sup'_le_iff _ _).mpr
  intro i _
  apply Real.exp_le_exp.mpr
  simpa using (mul_le_mul_of_nonpos_left (hw i) (neg_nonpos.mpr ht))

/-- Every nonnegative uniform rate is bounded by every feasible dual gap. -/
theorem rate_le_direction [NeZero d] (c : Circuit d n) (root : Fin n)
    (α w : Vector d) (hw : ∀ i, 1 ≤ w i) {δ : ℝ} (hδ : 0 ≤ δ) (h : HasRate c root α δ) :
    δ ≤ α ⬝ᵥ w - order c w root := by
  by_contra! hbad
  obtain ⟨C,hC,hCbound⟩ := h
  let gap := α ⬝ᵥ w - order c w root
  have lim0 : Tendsto (fun t : ℝ => C * Real.exp (-((δ-gap)*t))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr hbad))).const_mul C
  have bound : ∀ᶠ t : ℝ in atTop, Real.exp (t*gap) *
      (monomial α (ray w t) / value (polynomials c root) (ray w t)) ≤
        C * Real.exp (-((δ-gap)*t)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hpow := Real.rpow_le_rpow (radius_pos (fun i => Real.exp_pos _)).le (ray_radius hw ht) hδ
    have hs := (hCbound _ (ray_box hw ht)).trans (mul_le_mul_of_nonneg_left hpow hC.le)
    have heq : Real.exp (t*gap) * (C * Real.exp (-t)^δ) = C * Real.exp (-((δ-gap)*t)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq heq
  have hle := le_of_tendsto_of_tendsto (ray_limit c root α w) lim0 bound
  exact (not_le_of_gt (inv_pos.mpr (leadingCoefficient_pos c root w))) hle

/-- Equality of a feasible flow slack and a direction identifies the *largest* uniform rate. -/
theorem sharp_at_certificate [NeZero d] (c : Circuit d n) (root : Fin n) (α v w : Vector d)
    (hv : v ∈ projected c (Pi.single root 1)) (hα : v ≤ α) (hw : ∀ i, 1 ≤ w i)
    (equal : ∑ i, (α i-v i) = α ⬝ᵥ w - order c w root) :
    IsGreatest {δ : ℝ | 0 ≤ δ ∧ HasRate c root α δ} (∑ i, (α i-v i)) :=
  ⟨⟨Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hα i)), feasible_hasRate c root α v hv hα⟩,
    fun _ h => (rate_le_direction c root α w hw h.1 h.2).trans_eq equal.symm⟩

/-- A zero-gap ray has a finite, strictly positive quotient limit. -/
theorem zero_gap_limit (c : Circuit d n) (root : Fin n) (α w : Vector d)
    (h : α ⬝ᵥ w = order c w root) :
    Tendsto (fun t : ℝ => monomial α (ray w t) / value (polynomials c root) (ray w t))
      atTop (𝓝 (leadingCoefficient c root w)⁻¹) ∧ 0 < (leadingCoefficient c root w)⁻¹ :=
  ⟨by simpa [h] using ray_limit c root α w, inv_pos.mpr (leadingCoefficient_pos c root w)⟩

/-- An outside direction gives divergence to +∞, along a ray with every coordinate tending to zero. -/
theorem outside_ray (c : Circuit d n) (root : Fin n) (α w : Vector d) (hw : ∀ i, 0 < w i)
    (h : α ⬝ᵥ w < order c w root) :
    (∀ i, Tendsto (fun t : ℝ => ray w t i) atTop (𝓝 0)) ∧
      Tendsto (fun t : ℝ => monomial α (ray w t) / value (polynomials c root) (ray w t))
        atTop atTop := by
  constructor
  · intro i
    simpa [ray, mul_comm, Function.comp_def] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (hw i))
  · have hInf := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr h))
    have hprod := Filter.Tendsto.pos_mul_atTop (inv_pos.mpr (leadingCoefficient_pos c root w))
      (ray_limit c root α w) hInf
    apply hprod.congr
    intro t
    change (_ * _) * Real.exp ((order c w root - α ⬝ᵥ w)*t) = _
    rw [mul_comm _ (Real.exp _), ← mul_assoc, ← Real.exp_add]
    have hz : (order c w root - α ⬝ᵥ w)*t + t*(α ⬝ᵥ w - order c w root) = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]

/-- Uniform convergence of the quotient to zero in the punctured positive box. -/
def UniformVanishes [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ x : Vector d, (∀ i, 0 < x i ∧ x i ≤ 1) → radius x < η →
    monomial α x / value (polynomials c root) x < ε

/-- A positive rate has a uniform power-law modulus on the box. -/
theorem positive_rate_vanishes [NeZero d] (c : Circuit d n) (root : Fin n)
    (α : Vector d) {δ : ℝ} (hδ : 0 < δ) (h : HasRate c root α δ) :
    UniformVanishes c root α := by
  obtain ⟨C,hC,hbound⟩ := h
  intro ε hε
  let η := (ε/C) ^ (1/δ : ℝ)
  have hp := div_pos hε hC
  have heta : 0 < η := Real.rpow_pos_of_pos hp _
  refine ⟨η,heta,fun x hx hr => (hbound x hx).trans_lt ?_⟩
  have hlt := Real.rpow_lt_rpow (radius_pos (fun i => (hx i).1)).le hr hδ
  have heq : η ^ δ = ε/C := by
    rw [show η = (ε/C)^(1/δ : ℝ) from rfl, ← Real.rpow_mul hp.le, one_div_mul_cancel hδ.ne',
      Real.rpow_one]
  rw [heq] at hlt
  exact (lt_div_iff₀' hC).mp hlt

/-- A zero-gap direction prevents uniform vanishing even when its optimal uniform rate is zero. -/
theorem zero_gap_not_vanishing [NeZero d] (c : Circuit d n) (root : Fin n)
    (α w : Vector d) (hw : ∀ i, 1 ≤ w i) (he : α ⬝ᵥ w = order c w root) :
    ¬UniformVanishes c root α := by
  intro hu
  obtain ⟨lim,pos⟩ := zero_gap_limit c root α w he
  let L := (leadingCoefficient c root w)⁻¹
  have hL : 0 < L/2 := by dsimp [L]; linarith
  have hL' : L/2 < L := by dsimp [L]; linarith
  obtain ⟨η,hη,small⟩ := hu (L/2) hL
  have low := lim.eventually (lt_mem_nhds hL')
  have rad := Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hη)
  obtain ⟨t,ht,hq,hr⟩ := ((eventually_ge_atTop (0 : ℝ)).and (low.and rad)).exists
  exact (lt_asymm hq (small _ (ray_box hw ht) ((ray_radius hw ht).trans_lt hr)))

theorem vanishes_iff_positive [NeZero d] (c : Circuit d n) (root : Fin n) (α v w : Vector d)
    (hv : v ∈ projected c (Pi.single root 1)) (hα : v ≤ α) (hw : ∀ i, 1 ≤ w i)
    (equal : ∑ i, (α i-v i) = α ⬝ᵥ w - order c w root) :
    UniformVanishes c root α ↔ 0 < ∑ i, (α i-v i) := by
  constructor
  · intro hvan
    rcases eq_or_lt_of_le (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sub_nonneg.mpr (hα i)))
      with hz | hp
    · exact ((zero_gap_not_vanishing c root α w hw (by linarith)) hvan).elim
    · exact hp
  · intro hp
    exact positive_rate_vanishes c root α hp (feasible_hasRate c root α v hv hα)

private theorem finite_cut {I : Type*} [Fintype I] (f : I → ℝ) (L U : I → Prop)
    (h : ∀ i, L i → ∀ j, U j → f i ≤ f j) :
    ∃ t, (∀ i, L i → f i ≤ t) ∧ (∀ i, U i → t ≤ f i) := by
  classical
  let lower := (Finset.univ.filter L).image f
  let upper := (Finset.univ.filter U).image f
  have inL (i) (hi : L i) : f i ∈ lower := Finset.mem_image.mpr ⟨i,by simp [hi],rfl⟩
  have inU (i) (hi : U i) : f i ∈ upper := Finset.mem_image.mpr ⟨i,by simp [hi],rfl⟩
  by_cases hlow : lower.Nonempty
  · refine ⟨lower.max' hlow, fun i hi => Finset.le_max' _ _ (inL i hi), ?_⟩
    intro j hj
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.max'_mem lower hlow)
    rw [← he]
    exact h i (Finset.mem_filter.mp hi).2 j hj
  · by_cases hupp : upper.Nonempty
    · refine ⟨upper.min' hupp, fun i hi => ?_, fun j hj => Finset.min'_le _ _ (inU j hj)⟩
      exact (hlow ⟨f i, inL i hi⟩).elim
    · refine ⟨0, fun i hi => ?_, fun j hj => ?_⟩
      · exact (hlow ⟨f i, inL i hi⟩).elim
      · exact (hupp ⟨f j, inU j hj⟩).elim

/-- Fourier–Motzkin elimination, carrying every derived inequality in the cone generated
by the original rows. The zero-row condition is the finite Farkas alternative. -/
private theorem finite_feasibility (d : ℕ) {I : Type} [Fintype I] (A : I → Vector d) (b : I → ℝ)
    (K : Vector d → ℝ → Prop)
    (addK : ∀ {a c r s}, K a r → K c s → K (a+c) (r+s))
    (scaleK : ∀ {a r} u, 0 ≤ u → K a r → K (u • a) (u*r))
    (zeroK : ∀ r, K 0 r → r ≤ 0) (rows : ∀ i, K (A i) (b i)) :
    ∃ x : Vector d, ∀ i, b i ≤ A i ⬝ᵥ x := by
  classical
  induction d generalizing I with
  | zero =>
    refine ⟨0, fun i => ?_⟩
    have h := rows i
    rw [Subsingleton.elim (A i) 0] at h
    simpa using zeroK _ h
  | succ d ih =>
    let k (i : I) := A i 0
    let a (i : I) : Vector d := fun j => A i j.succ
    let J := {i : I // k i = 0} ⊕ ({i : I // 0 < k i} × {j : I // k j < 0})
    let A' : J → Vector d := Sum.elim (fun i => a i) (fun ij =>
      (-k ij.2) • a ij.1 + k ij.1 • a ij.2)
    let b' : J → ℝ := Sum.elim (fun i => b i) (fun ij =>
      (-k ij.2)*b ij.1 + k ij.1*b ij.2)
    let lift (t : Vector d) : Vector (d+1) := Fin.cons 0 t
    let K' (t : Vector d) (r : ℝ) := K (lift t) r
    have liftZero : lift 0 = 0 := by
      funext i
      cases i using Fin.cases <;> rfl
    have add' : ∀ {p q r s}, K' p r → K' q s → K' (p+q) (r+s) := by
      intro p q r s hp hq
      change K (lift (p+q)) (r+s)
      have eq : lift (p+q) = lift p + lift q := by
        funext i; cases i using Fin.cases <;> simp [lift]
      rw [eq]
      exact addK hp hq
    have sc' : ∀ {p r} u, 0 ≤ u → K' p r → K' (u • p) (u*r) := by
      intro p r u hu hp
      change K (lift (u • p)) (u*r)
      have eq : lift (u • p) = u • lift p := by
        funext i; cases i using Fin.cases <;> simp [lift]
      rw [eq]
      exact scaleK u hu hp
    have z' : ∀ r, K' 0 r → r ≤ 0 := by
      intro r hr
      apply zeroK r
      simpa only [K',liftZero] using hr
    have rows' (j : J) : K' (A' j) (b' j) := by
      rcases j with i | ⟨i,j⟩
      · change K (Fin.cons 0 (a i)) (b i)
        convert rows (i : I) using 1
        ext m
        cases m using Fin.cases with
        | zero => exact i.2.symm
        | succ m => rfl
      · have hc := addK (scaleK _ (neg_nonneg.mpr j.2.le) (rows (i : I)))
          (scaleK _ i.2.le (rows (j : I)))
        change K (Fin.cons 0 ((-k j) • a i + k i • a j)) _
        convert hc using 1
        ext m
        cases m using Fin.cases with
        | zero => change 0 = (-k j)*k i + k i*k j; ring
        | succ m => rfl
    obtain ⟨x,hx⟩ := ih A' b' K' add' sc' z' rows'
    let q (i : I) := (b i - a i ⬝ᵥ x) / k i
    have cross (i : I) (hi : 0 < k i) (j : I) (hj : k j < 0) : q i ≤ q j := by
      have hh := hx (Sum.inr (⟨i,hi⟩,⟨j,hj⟩))
      change (-k j)*b i + k i*b j ≤ ((-k j) • a i + k i • a j) ⬝ᵥ x at hh
      rw [add_dotProduct,smul_dotProduct,smul_dotProduct] at hh
      simp only [smul_eq_mul] at hh
      dsimp [q]
      apply (le_div_iff_of_neg hj).mpr
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hi).mpr
      linarith
    obtain ⟨t,ht,ht'⟩ := finite_cut q (fun i => 0 < k i) (fun i => k i < 0) cross
    refine ⟨Fin.cons t x,fun i => ?_⟩
    have dot : A i ⬝ᵥ Fin.cons t x = k i*t + a i ⬝ᵥ x := by
      rw [dotProduct,Fin.sum_univ_succ]
      rfl
    rw [dot]
    rcases lt_trichotomy (k i) 0 with hneg|hz|hpos
    · have h := (le_div_iff_of_neg hneg).mp (ht' i hneg)
      linarith [mul_comm t (k i)]
    · have h := hx (.inl ⟨i, hz⟩)
      simpa [hz, A', b'] using h
    · have h := (div_le_iff₀ hpos).mp (ht i hpos)
      linarith [mul_comm t (k i)]

/-- Every upper bound on all feasible slacks admits a dual direction below that bound.
A positive contradiction of its zero row would be a strictly better convex mixture. -/
theorem dual_direction_of_bound (c : Circuit d n) (root : Fin n) (α : Vector d) (Δ : ℝ)
    (hmax : ∀ y ∈ projected c (Pi.single root 1), y ≤ α →
      ∑ i, (α i - y i) ≤ Δ) :
    ∃ w : Vector d, (∀ i, 1 ≤ w i) ∧ α ⬝ᵥ w - order c w root ≤ Δ := by
  classical
  let B := ↥(polynomials c root).support
  let exponent (b : B) := point b.val
  let mass (μ : B → ℝ) := ∑ b, μ b
  let weighted (μ : B → ℝ) : Vector d := ∑ b, μ b • (exponent b - α)
  let K (a : Vector d) (r : ℝ) := ∃ (l : Vector d) (μ : B → ℝ),
    (∀ i, 0 ≤ l i) ∧ (∀ b, 0 ≤ μ b) ∧ a = l + weighted μ ∧ r = ∑ i, l i - Δ * mass μ
  have closedAdd : ∀ {a a' r r'}, K a r → K a' r' → K (a+a') (r+r') := by
    rintro a a' r r' ⟨l,m,hl,hm,rfl,rfl⟩ ⟨l',m',hl',hm',rfl,rfl⟩
    refine ⟨l+l',m+m',fun i => add_nonneg (hl i) (hl' i),
      fun b => add_nonneg (hm b) (hm' b),?_,?_⟩
    · simp only [weighted, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      abel
    · simp only [mass, Pi.add_apply, Finset.sum_add_distrib]
      ring
  have closedScale : ∀ {a r} t, 0 ≤ t → K a r → K (t • a) (t*r) := by
    rintro a r t ht ⟨l,m,hl,hm,rfl,rfl⟩
    refine ⟨t • l,t • m,fun i => mul_nonneg ht (hl i),fun b => mul_nonneg ht (hm b),?_,?_⟩
    · simp only [weighted,smul_add,Finset.smul_sum,smul_smul,Pi.smul_apply,smul_eq_mul]
    · simp only [mass,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      ring
  have zeroRow : ∀ r, K 0 r → r ≤ 0 := by
    rintro r ⟨l,m,hl,hm,ha,rfl⟩
    have hm0 : 0 ≤ mass m := Finset.sum_nonneg (fun j _ => hm j)
    rcases eq_or_lt_of_le hm0 with hzero | hpos
    · have mz : m = 0 := by
        funext b
        exact le_antisymm ((Finset.single_le_sum (fun j _ => hm j) (Finset.mem_univ b)).trans_eq
          hzero.symm) (hm b)
      subst m
      simp [weighted] at ha
      rw [← ha]
      simp [mass]
    · let y : Vector d := ∑ b, (m b / mass m) • exponent b
      have fy : y ∈ projected c (Pi.single root 1) := by
        rw [root_newton]
        apply (convex_convexHull ℝ _).sum_mem
        · exact fun i _ => div_nonneg (hm i) hpos.le
        · rw [← Finset.sum_div]
          exact div_self hpos.ne'
        · intro b _
          exact subset_convexHull ℝ _ ⟨b.val,b.property,rfl⟩
      have eqsum : mass m • y = ∑ b, m b • exponent b := by
        rw [show y = ∑ b, (m b / mass m) • exponent b from rfl, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [smul_smul, mul_div_cancel₀ _ hpos.ne']
      have eqWeighted : weighted m = mass m • y - mass m • α := by
        rw [eqsum]
        simp only [weighted,mass,smul_sub,Finset.sum_sub_distrib, Finset.sum_smul]
      rw [eqWeighted] at ha
      have coeff (i) : l i = mass m * (α i-y i) := by
        have h := congrFun ha i
        change 0 = l i + (mass m * y i - mass m * α i) at h
        linarith
      have fy' : y ≤ α := by
        intro i
        have h := hl i
        rw [coeff] at h
        exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hpos).mp h)
      simp_rw [coeff]
      rw [← Finset.mul_sum, mul_comm Δ]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (hmax y fy fy') hpos.le)
  let I := Fin d ⊕ B
  let A : I → Vector d := Sum.elim (fun i => Pi.single i 1) (fun b => exponent b - α)
  let b : I → ℝ := Sum.elim (fun _ => 1) (fun _ => -Δ)
  have rows (i : I) : K (A i) (b i) := by
    rcases i with i | i
    · refine ⟨Pi.single i 1,0,fun j => ?_,fun _ => le_rfl,?_,?_⟩
      · simp [Pi.single_apply]; split <;> norm_num
      · simp [A,weighted]
      · simp [b,mass,Pi.single_apply]
    · refine ⟨0,Pi.single i 1,fun _ => le_rfl,fun j => ?_,?_,?_⟩
      · simp [Pi.single_apply]; split <;> norm_num
      · simp only [A,Sum.elim_inr,weighted,Pi.single_apply,ite_smul,one_smul,zero_smul,zero_add]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [hji,Ne.symm hji]
        · simp
      · simp [b,mass,Pi.single_apply]
  obtain ⟨w,hw⟩ := finite_feasibility d A b K closedAdd closedScale zeroRow rows
  have hw1 (i) : 1 ≤ w i := by
    simpa [A,b,dotProduct,Pi.single_apply,ite_mul] using hw (Sum.inl i)
  obtain ⟨_,⟨β,hβ,rfl⟩,hβw⟩ := (directional_order c w root).1
  have hupper := hw (Sum.inr (⟨β,hβ⟩ : B))
  change -Δ ≤ (point β - α) ⬝ᵥ w at hupper
  rw [sub_dotProduct] at hupper
  change point β ⬝ᵥ w = order c w root at hβw
  exact ⟨w,hw1,by linarith⟩

/-- Feasibility alone gives an attained primal maximum and a matching attained dual minimum. -/
theorem optimal_certificate [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d)
    (feasible : ∃ v ∈ projected c (Pi.single root 1), v ≤ α) :
    ∃ v ∈ projected c (Pi.single root 1), ∃ w : Vector d,
      v ≤ α ∧ (∀ i, 1 ≤ w i) ∧ ∑ i, (α i-v i) = α ⬝ᵥ w - order c w root := by
  let P := projected c (Pi.single root 1)
  have compact : IsCompact P := by
    rw [show P = convexHull ℝ (supportPoints (polynomials c root)) from root_newton c root]
    exact (newton c root).isCompact
  have nonempty : (P ∩ Set.Iic α).Nonempty := by
    obtain ⟨v,hv,fv⟩ := feasible
    exact ⟨v,hv,fv⟩
  obtain ⟨v,hv,hmax⟩ := (compact.inter_right isClosed_Iic).exists_isMaxOn nonempty
    (f := fun y : Vector d => ∑ i, (α i - y i)) (by fun_prop)
  obtain ⟨w,hw,he⟩ := dual_direction_of_bound c root α (∑ i, (α i-v i))
    (fun y hy fy => hmax ⟨hy,fy⟩)
  have hlower := rate_le_direction c root α w hw (Finset.sum_nonneg
    (fun i _ => sub_nonneg.mpr (hv.2 i))) (feasible_hasRate c root α v hv.1 hv.2)
  exact ⟨v,hv.1,w,hv.2,hw,le_antisymm hlower he⟩

/-- Infeasibility produces a strictly outside direction and a positive approach with divergent quotient. -/
theorem infeasible_diverges (c : Circuit d n) (root : Fin n) (α : Vector d)
    (infeasible : ¬∃ v ∈ projected c (Pi.single root 1), v ≤ α) :
    ∃ w : Vector d, (∀ i, 1 ≤ w i) ∧ α ⬝ᵥ w - order c w root ≤ -1 ∧
      (∀ i, Filter.Tendsto (fun t : ℝ => ray w t i) Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun t : ℝ => monomial α (ray w t) / value (polynomials c root) (ray w t))
        Filter.atTop Filter.atTop := by
  obtain ⟨w,hw,he⟩ := dual_direction_of_bound c root α (-1) (fun v hv fv =>
    (infeasible ⟨v,hv,fv⟩).elim)
  exact ⟨w,hw,he,outside_ray c root α w (fun i => zero_lt_one.trans_le (hw i)) (by linarith)⟩

open RationalPolyhedron
open scoped NNReal

private theorem rationalize_rows {I J : Type} [Fintype I] [Fintype J]
    (a : I → J → ℚ) (b : I → ℚ) (x : J → ℝ)
    (hx : ∀ i, (b i : ℝ) ≤ ∑ j, (a i j : ℝ) * x j) :
    ∃ z : J → ℚ, ∀ i, (b i : ℝ) ≤ ∑ j, (a i j : ℝ) * (z j : ℝ) := by
  classical
  let e := Fintype.equivFin J
  let f (i : I) : RationalInequality 0 (Fintype.card J) :=
    ⟨b i,0,fun k => -a i (e.symm k)⟩
  let S := Finset.univ.image f
  obtain ⟨z,hz⟩ := (rational_witness S (fun j : Fin 0 => Fin.elim0 j)).mp (by
    refine ⟨fun k => x (e.symm k),?_⟩
    rintro _ h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    change (b i : ℝ) + (∑ j : Fin 0, _) + ∑ k, ((-a i (e.symm k) : ℚ) : ℝ)*x (e.symm k) ≤ 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Rat.cast_neg, neg_mul,
      Finset.sum_neg_distrib]
    rw [e.symm.sum_comp (fun j => (a i j : ℝ)*x j)]
    linarith [hx i])
  refine ⟨fun j => z (e j),fun i => ?_⟩
  have h := hz (f i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  change b i + (∑ j : Fin 0, _) + ∑ k, (-a i (e.symm k))*z k ≤ 0 at h
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,neg_mul,Finset.sum_neg_distrib] at h
  have low : b i ≤ ∑ k, a i (e.symm k) * z k := by linarith
  have cast : (b i : ℝ) ≤ ∑ k, (a i (e.symm k) : ℝ) * (z k : ℝ) := by exact_mod_cast low
  rw [← e.sum_comp (fun k => (a i (e.symm k) : ℝ) * (z k : ℝ))] at cast
  simpa using cast

private theorem support_mixture (c : Circuit d n) (root : Fin n) (v : Vector d)
    (hv : v ∈ projected c (Pi.single root 1)) :
    ∃ m : ↥(polynomials c root).support → ℝ, (∀ b, 0 ≤ m b) ∧ ∑ b, m b = 1 ∧
      ∑ b, m b • point b.val = v := by
  classical
  let B := ↥(polynomials c root).support
  have hr : supportPoints (polynomials c root) = Set.range (fun b : B => point b.val) := by
    ext z
    exact ⟨fun ⟨b,hb,e⟩ => ⟨⟨b,hb⟩,e⟩,fun ⟨b,e⟩ => ⟨b.val,b.property,e⟩⟩
  rw [root_newton,hr,convexHull_range_eq_exists_affineCombination] at hv
  obtain ⟨t,w,hw,hs,hv⟩ := hv
  refine ⟨fun b => if b ∈ t then w b else 0,fun b => ?_,?_,?_⟩
  · change 0 ≤ if b ∈ t then w b else 0
    split <;> simp_all
  · simpa only [Finset.sum_ite_mem,Finset.univ_inter] using hs
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hv
    simpa only [ite_smul,zero_smul,Finset.sum_ite_mem,Finset.univ_inter] using hv

private inductive RateRow (B : Type) (d : ℕ)
  | lower | upper | positive (b : B) | coordinate (i : Fin d) | direction (i : Fin d) | optimal (b : B)
  deriving Fintype

/-- Rational support masses, their rational projected exponent, and a rational optimal direction.
The support probabilities certify the point's membership in the original DAG projection. -/
theorem rational_optimal_certificate [NeZero d] (c : Circuit d n) (root : Fin n) (α : Exponent d)
    (feasible : ∃ v ∈ projected c (Pi.single root 1), v ≤ point α) :
    ∃ (m : ↥(polynomials c root).support → ℚ) (v w : Fin d → ℚ),
      (∀ b, 0 ≤ m b) ∧ (∑ b, m b) = 1 ∧
      (∀ i, v i = ∑ b, m b * (b.val i : ℚ)) ∧
      (fun i => (v i : ℝ)) ∈ projected c (Pi.single root 1) ∧
      (∀ i, v i ≤ (α i : ℚ)) ∧ (∀ i, 1 ≤ w i) ∧
      (∑ i, ((α i : ℝ) - (v i : ℝ))) = point α ⬝ᵥ (fun i => (w i : ℝ)) -
        order c (fun i => (w i : ℝ)) root := by
  classical
  let B := ↥(polynomials c root).support
  let J := B ⊕ Fin d
  let I := RateRow B d
  let left (l : B → ℚ) (r : Fin d → ℚ) : J → ℚ := Sum.elim l r
  let A : I → J → ℚ
    | .lower => left 1 0
    | .upper => left (-1) 0
    | .positive b => left (Pi.single b 1) 0
    | .coordinate i => left (fun b => -(b.val i : ℚ)) 0
    | .direction i => left 0 (Pi.single i 1)
    | .optimal b => left (fun j => -(∑ i, (j.val i : ℚ))) (fun i => (b.val i : ℚ) - (α i : ℚ))
  let bound : I → ℚ
    | .lower => 1
    | .upper => -1
    | .positive _ => 0
    | .coordinate i => -(α i : ℚ)
    | .direction _ => 1
    | .optimal _ => -(∑ i, (α i : ℚ))
  let moment (x : J → ℝ) (i : Fin d) := ∑ b : B, (b.val i : ℝ) * x (.inl b)
  let dir (x : J → ℝ) (i : Fin d) := x (.inr i)
  let Form (x : J → ℝ) (j : I) := match j with
    | .lower => 1 ≤ ∑ b : B, x (.inl b)
    | .upper => (∑ b : B, x (.inl b)) ≤ 1
    | .positive b => 0 ≤ x (.inl b)
    | .coordinate i => moment x i ≤ (α i : ℝ)
    | .direction i => 1 ≤ dir x i
    | .optimal b => point α ⬝ᵥ (dir x) - point b.val ⬝ᵥ (dir x) ≤ ∑ i, ((α i : ℝ) - moment x i)
  have meaning (x : J → ℝ) (j : I) : (bound j : ℝ) ≤ ∑ k, (A j k : ℝ)*x k ↔ Form x j := by
    have spl (l : B → ℚ) (r : Fin d → ℚ) :
        (∑ k : J, (left l r k : ℝ)*x k) =
          (∑ b : B, (l b : ℝ)*x (.inl b)) + ∑ i : Fin d, (r i : ℝ)*x (.inr i) := by
      rw [Fintype.sum_sum_type]
      rfl
    cases j with
    | lower => simp [A,bound,Form,spl]
    | upper => simp [A,bound,Form,spl,Finset.sum_neg_distrib]
    | positive b =>
      simp [A,bound,Form,spl,Pi.single_apply,apply_ite (fun q : ℚ => (q : ℝ)),ite_mul]
      rw [Finset.sum_eq_single b] <;> simp_all
    | coordinate i => simp [A,bound,Form,spl,moment,Finset.sum_neg_distrib]
    | direction i => simp [A,bound,Form,spl,dir,Pi.single_apply,apply_ite (fun q : ℚ => (q : ℝ)),ite_mul]
    | optimal b =>
      simp only [A,bound,Form,spl,Rat.cast_neg,Rat.cast_sum,Rat.cast_natCast,Rat.cast_sub,
        neg_mul,Finset.sum_neg_distrib,Finset.sum_sub_distrib,sub_mul,dir,dotProduct,point]
      have exchange : ∑ j : B, (∑ i, (j.val i : ℝ))*x (.inl j) = ∑ i, moment x i := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
      constructor <;> intro h <;> linarith
  obtain ⟨v,hv,w,fv,hw,he⟩ := optimal_certificate c root (point α) feasible
  obtain ⟨m,hm,hms,hmv⟩ := support_mixture c root v hv
  let z0 : J → ℝ := Sum.elim m w
  have mv (i : Fin d) : moment z0 i = v i := by
    have hi := congrFun hmv i
    simpa [moment,z0,Finset.sum_apply,point,mul_comm] using hi
  have hreal (i : I) : Form z0 i := by
    cases i with
    | lower => exact hms.ge
    | upper => exact hms.le
    | positive b => exact hm b
    | coordinate i => simpa [Form,mv,point] using fv i
    | direction i => exact hw i
    | optimal b =>
      have hle := (directional_order c w root).2 ⟨point b.val,⟨b.val,b.property,rfl⟩,rfl⟩
      change point α ⬝ᵥ w - point b.val ⬝ᵥ w ≤ ∑ i, (↑(α i) - moment z0 i)
      simp_rw [mv]
      exact (sub_le_sub_left hle _).trans_eq he.symm
  obtain ⟨z,hz⟩ := rationalize_rows A bound z0 (fun i => (meaning z0 i).mpr (hreal i))
  let x (j : J) : ℝ := z j
  have hf (j : I) := (meaning x j).mp (hz j)
  let m' (b : B) := z (.inl b)
  let v' (i : Fin d) : ℚ := ∑ b : B, m' b * (b.val i : ℚ)
  let w' (i : Fin d) := z (.inr i)
  have mass : ∑ b, (m' b : ℝ) = 1 := le_antisymm (hf .upper) (hf .lower)
  have mpos (b : B) : 0 ≤ (m' b : ℝ) := hf (.positive b)
  have mv' (i : Fin d) : moment x i = (v' i : ℝ) := by simp [moment,v',m',x,mul_comm]
  have proj : (fun i => (v' i : ℝ)) ∈ projected c (Pi.single root 1) := by
    have combo : ∑ b, (m' b : ℝ) • point b.val = fun i => (v' i : ℝ) := by
      funext i
      simp [v',point,Finset.sum_apply]
    rw [← combo,root_newton]
    exact (convex_convexHull ℝ _).sum_mem (fun b _ => mpos b) mass
      (fun b _ => subset_convexHull ℝ _ ⟨b.val,b.property,rfl⟩)
  have coord (i : Fin d) : (v' i : ℝ) ≤ (α i : ℝ) := by
    rw [← mv']; exact hf (.coordinate i)
  have dw (i : Fin d) : 1 ≤ (w' i : ℝ) := hf (.direction i)
  refine ⟨m',v',w',fun b => by exact_mod_cast mpos b,by exact_mod_cast mass,fun _ => rfl,
    proj,fun i => by exact_mod_cast coord i,fun i => by exact_mod_cast dw i,?_⟩
  have lower := rate_le_direction c root (point α) (fun i => (w' i : ℝ)) dw
    (Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (coord i)))
    (feasible_hasRate c root (point α) _ proj coord)
  apply le_antisymm lower
  obtain ⟨_,⟨b,hb,rfl⟩,hord⟩ := (directional_order c (dir x) root).1
  change point b ⬝ᵥ (dir x) = order c (dir x) root at hord
  change point α ⬝ᵥ (dir x) - order c (dir x) root ≤ _
  rw [← hord]
  have row := hf (.optimal ⟨b,hb⟩)
  change _ ≤ ∑ i, ((α i : ℝ) - moment x i) at row
  simpa only [mv'] using row

/-- In the infeasible integral case, a rational monomial direction already witnesses a gap ≤−1. -/
theorem rational_outside_direction (c : Circuit d n) (root : Fin n) (α : Exponent d)
    (infeasible : ¬∃ v ∈ projected c (Pi.single root 1), v ≤ point α) :
    ∃ w : Fin d → ℚ, (∀ i, 1 ≤ w i) ∧ point α ⬝ᵥ (fun i => (w i : ℝ)) -
      order c (fun i => (w i : ℝ)) root ≤ -1 := by
  classical
  let B := ↥(polynomials c root).support
  let A : Fin d ⊕ B → Fin d → ℚ := Sum.elim (fun i => Pi.single i 1)
    (fun b i => (b.val i : ℚ) - (α i : ℚ))
  have coord (i : Fin d) (x : Fin d → ℝ) :
      (∑ j, (A (.inl i) j : ℝ)*x j) = x i := by
    simp [A,Pi.single_apply,apply_ite (fun q : ℚ => (q : ℝ)),ite_mul]
  have term (b : B) (x : Fin d → ℝ) :
      (∑ j, (A (.inr b) j : ℝ)*x j) = point b.val ⬝ᵥ x - point α ⬝ᵥ x := by
    simp [A,point,dotProduct,sub_mul,Finset.sum_sub_distrib]
  obtain ⟨w,hw,hgap⟩ := dual_direction_of_bound c root (point α) (-1) (fun v hv fv =>
    (infeasible ⟨v,hv,fv⟩).elim)
  obtain ⟨z,hz⟩ := rationalize_rows A (fun _ => 1) w (by
    intro j
    rcases j with i | b
    · simpa [coord] using hw i
    · rw [term]
      have h := (directional_order c w root).2 ⟨point b.val,⟨b.val,b.property,rfl⟩,rfl⟩
      change order c w root ≤ point b.val ⬝ᵥ w at h
      norm_num
      linarith)
  refine ⟨z,fun i => ?_,?_⟩
  · have h := hz (.inl i)
    rw [coord] at h
    exact_mod_cast h
  · obtain ⟨_,⟨b,hb,rfl⟩,hord⟩ := (directional_order c (fun i => (z i : ℝ)) root).1
    have h := hz (.inr (⟨b,hb⟩ : B))
    rw [term] at h
    change point b ⬝ᵥ (fun i => (z i : ℝ)) = _ at hord
    rw [← hord]
    norm_num at h
    linarith

/-- Evaluation of a rational linear row on real coordinates. -/
def evaluateRow {J : Type} [Fintype J] (x : J → ℝ) : (J → ℚ) →ₗ[ℚ] ℝ where
  toFun a := ∑ j, (a j : ℝ)*x j
  map_add' a b := by simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' q a := by simp [Pi.smul_apply, smul_eq_mul, Rat.smul_def, Finset.mul_sum,mul_assoc]

private theorem evaluate_unit {J : Type} [Fintype J] [DecidableEq J] (x : J → ℝ) (k : J) :
    evaluateRow x (Pi.single k 1) = x k := by
  change (∑ j, (((Pi.single k 1 : J → ℚ) j : ℚ) : ℝ) * x j) = _
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_apply,hj,Ne.symm hj]
  · simp

private theorem rationalize_equations {I J : Type} [Fintype I] [Fintype J]
    (a : I → J → ℚ) (b : I → ℚ) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (he : ∀ i, evaluateRow x (a i) = (b i : ℝ)) :
    ∃ q : J → ℚ≥0, ∀ i, evaluateRow (fun j => ((q j : ℚ) : ℝ)) (a i) = (b i : ℝ) := by
  classical
  let T := J ⊕ (Bool × I)
  let A : T → J → ℚ := Sum.elim (fun j => Pi.single j 1)
    (fun p => if p.1 then a p.2 else -(a p.2))
  let B : T → ℚ := Sum.elim (fun _ => 0) (fun p => if p.1 then b p.2 else -(b p.2))
  have hh : ∀ t : T, (B t : ℝ) ≤ evaluateRow x (A t) := by
    rintro (j|⟨t,i⟩)
    · simpa [A,B,evaluate_unit] using hx j
    · cases t <;> simp [A,B,he]
  obtain ⟨z,hz⟩ := rationalize_rows A B x hh
  let y (j : J) : ℝ := z j
  have zh (t : T) : (B t : ℝ) ≤ evaluateRow y (A t) := hz t
  have pos (j : J) : 0 ≤ z j := by
    have h := zh (.inl j)
    simp only [A,B,Sum.elim_inl,Rat.cast_zero,evaluate_unit,y] at h
    exact_mod_cast h
  refine ⟨fun j => ⟨z j,pos j⟩,fun i => le_antisymm ?_ ?_⟩
  · have h := zh (.inr (false,i))
    simpa [A,B,y] using h
  · have h := zh (.inr (true,i))
    simpa [A,B,y] using h

/-- Read a rational node mass and the two ordered slot masses in the original flow type. -/
def castFlow {n : ℕ} (q : Fin n → Fin 3 → ℚ≥0) : Flow n := fun i =>
  ((q i 0 : ℝ≥0),(q i 1 : ℝ≥0),(q i 2 : ℝ≥0))

/-- All padded gate-mass and ordered-slot coordinates in a fixed order. -/
def flowEntries (f : Flow n) (j : Fin n × Fin 3) : ℝ :=
  ![((f j.1).1 : ℝ),((f j.1).2.1 : ℝ),((f j.1).2.2 : ℝ)] j.2

/-- One finite rational linear system describes the actual slot equations and
the leaf projection. The same rows serve at every target and prescribed rate. -/
theorem rational_flow_system (c : Circuit d n) (root : Fin n) :
    ∃ (A : (Fin n ⊕ (Fin n × Bool)) → Fin n × Fin 3 → ℚ)
      (B : (Fin n ⊕ (Fin n × Bool)) → ℚ) (L : Fin d → Fin n × Fin 3 → ℚ),
      ∀ f : Flow n,
        (f ∈ feasible c (Pi.single root 1) ↔ ∀ i, evaluateRow (flowEntries f) (A i) = (B i : ℝ)) ∧
        (∀ k, evaluateRow (flowEntries f) (L k) = flowPoint c f k) := by
  classical
  let J := Fin n × Fin 3
  let unit (i : Fin n) (k : Fin 3) : J → ℚ := Pi.single (i,k) 1
  let sent (i j : Fin n) : J → ℚ := match gateAt c j with
    | .leaf _ _ _ => 0
    | .sum a b | .product a b => (if i = a then unit j 1 else 0) + (if i = b then unit j 2 else 0)
  let law (i : Fin n) (t : Bool) : J → ℚ := match gateAt c i with
    | .leaf _ _ _ => if t then unit i 1 else unit i 2
    | .sum _ _ => unit i 1 + unit i 2 - unit i 0
    | .product _ _ => (if t then unit i 1 else unit i 2) - unit i 0
  let leaf (i : Fin n) (k : Fin d) : J → ℚ := match gateAt c i with
    | .leaf _ _ b => (b k : ℚ) • unit i 0
    | .sum _ _ | .product _ _ => 0
  let I := Fin n ⊕ (Fin n × Bool)
  let A : I → J → ℚ := Sum.elim (fun i => unit i 0 - ∑ j, sent i j) (fun p => law p.1 p.2)
  let B : I → ℚ := Sum.elim (fun i => if i = root then 1 else 0) (fun _ => 0)
  let L (k : Fin d) := ∑ i, leaf i k
  refine ⟨A,B,L,fun f => ?_⟩
  have eunit (i k) : evaluateRow (flowEntries f) (unit i k) = flowEntries f (i,k) := evaluate_unit _ _
  have esent (i j) : evaluateRow (flowEntries f) (sent i j) = (sends (gateAt c j) (f j) i : ℝ) := by
    cases eg : gateAt c j with
    | leaf a ha β => simp [sent,eg,sends]
    | sum a b | product a b =>
      simp only [sent,eg,sends,Pi.add_apply,Pi.single_apply,map_add,NNReal.coe_add]
      split_ifs <;> simp [eunit,flowEntries]
  have emass (i) : evaluateRow (flowEntries f) (A (.inl i)) = (B (.inl i) : ℝ) ↔
      (f i).1 = (Pi.single root 1 : Fin n → ℝ≥0) i + incoming c f i := by
    simp only [A,B,Sum.elim_inl,map_sub,map_sum,eunit,esent]
    change ((f i).1 : ℝ) - ∑ j, (sends (gateAt c j) (f j) i : ℝ) = _ ↔ _
    rw [← NNReal.coe_sum, sub_eq_iff_eq_add]
    by_cases hiz : i = root <;> simp [hiz,Pi.single_apply,incoming] <;> norm_cast
  have elaw (i) : (∀ t, evaluateRow (flowEntries f) (A (.inr (i,t))) = (B (.inr (i,t)) : ℝ)) ↔
      slotLaw (gateAt c i) (f i) := by
    rw [Bool.forall_bool]
    cases eg : gateAt c i with
    | leaf a ha β =>
      simp [A,B,law,eg,slotLaw,eunit,flowEntries,and_comm]
    | sum a b =>
      simp [A,B,law,eg,slotLaw,eunit,flowEntries,sub_eq_zero,← NNReal.coe_add]
    | product a b =>
      simp [A,B,law,eg,slotLaw,eunit,flowEntries,sub_eq_zero,and_comm]
  have epoint (k) : evaluateRow (flowEntries f) (L k) = flowPoint c f k := by
    simp only [L,map_sum,flowPoint,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    cases eg : gateAt c j with
    | leaf a ha β =>
      simp only [leaf,eg,map_smul,eunit]
      change (β k : ℚ) • ((f j).1 : ℝ) = ((f j).1 : ℝ)*(β k : ℝ)
      simp [Rat.smul_def,mul_comm]
    | sum a b | product a b =>
      simp only [leaf,eg,map_zero]
      change 0 = (f j).1 • (0 : ℝ)
      simp
  refine ⟨⟨?_,?_⟩,epoint⟩
  · rintro hf (i|⟨i,t⟩)
    · exact (emass i).mpr (hf i).1
    · exact (elaw i).mpr (hf i).2 t
  · exact fun eqs i => ⟨(emass i).mp (eqs _),(elaw i).mp (fun t => eqs _)⟩

/-- Every rational point of the unit-root projection has a feasible occurrence flow with
rational mass at *every* node and ordered slot, including both occurrences of a repeated child. -/
theorem rational_flow_fiber (c : Circuit d n) (root : Fin n) (v : Fin d → ℚ)
    (h : (fun i => (v i : ℝ)) ∈ projected c (Pi.single root 1)) :
    ∃ q : Fin n → Fin 3 → ℚ≥0, castFlow q ∈ feasible c (Pi.single root 1) ∧
      flowPoint c (castFlow q) = fun i => (v i : ℝ) := by
  classical
  obtain ⟨A₀,B₀,L,system⟩ := rational_flow_system c root
  let J := Fin n × Fin 3
  let I := (Fin n ⊕ (Fin n × Bool)) ⊕ Fin d
  let A : I → J → ℚ := Sum.elim A₀ L
  let B : I → ℚ := Sum.elim B₀ v
  have image (f : Flow n) :
      (∀ i, evaluateRow (flowEntries f) (A i) = (B i : ℝ)) ↔
        f ∈ feasible c (Pi.single root 1) ∧ flowPoint c f = fun i => (v i : ℝ) := by
    constructor
    · intro all
      exact ⟨(system f).1.mpr (fun i => all (.inl i)),
        funext (fun k => ((system f).2 k).symm.trans (all (.inr k)))⟩
    · rintro ⟨hf,hv⟩ (i|k)
      · exact (system f).1.mp hf i
      · exact ((system f).2 k).trans (congrFun hv k)
  rw [← explicit_projection c (Pi.single root 1)] at h
  obtain ⟨f,hf,hv⟩ := h
  have nonneg (j : J) : 0 ≤ flowEntries f j := by
    rcases j with ⟨i,t⟩
    fin_cases t <;> simp [flowEntries]
  obtain ⟨z,hz⟩ := rationalize_equations A B (flowEntries f) nonneg ((image f).mpr ⟨hf,hv⟩)
  let q : Fin n → Fin 3 → ℚ≥0 := fun i k => z (i,k)
  refine ⟨q,(image (castFlow q)).mp ?_⟩
  have castq (r : ℚ≥0) : ((r : ℝ≥0) : ℝ) = (r : ℝ) := by simp [NNRat.cast_def]
  have rep : flowEntries (castFlow q) = fun j => ((z j : ℚ) : ℝ) := by
    funext j
    rcases j with ⟨i,k⟩
    fin_cases k <;> simp [flowEntries,castFlow,q,castq]
  simpa only [rep] using hz

/-- Original integral IG.02 admits a rational optimum at every gate and slot, with a matching
rational directional witness and the uniform bound for their common exponent. -/
theorem rational_flow_optimum [NeZero d] (c : Circuit d n) (root : Fin n) (α : Exponent d)
    (hf : ∃ v ∈ projected c (Pi.single root 1), v ≤ point α) :
    ∃ (q : Fin n → Fin 3 → ℚ≥0) (v w : Fin d → ℚ),
      castFlow q ∈ feasible c (Pi.single root 1) ∧ flowPoint c (castFlow q) = (fun i => (v i : ℝ)) ∧
      (∀ i, v i ≤ (α i : ℚ)) ∧ (∀ i, 1 ≤ w i) ∧
      (∑ i, ((α i : ℝ) - (v i : ℝ))) = point α ⬝ᵥ (fun i => (w i : ℝ)) -
        order c (fun i => (w i : ℝ)) root ∧
      IsGreatest {δ : ℝ | 0 ≤ δ ∧ HasRate c root (point α) δ} (∑ i, ((α i : ℝ) - (v i : ℝ))) := by
  obtain ⟨_,v,w,_,_,_,hv,fv,hw,he⟩ := rational_optimal_certificate c root α hf
  obtain ⟨q,hq,hv'⟩ := rational_flow_fiber c root v hv
  have coord (i) : (v i : ℝ) ≤ (α i : ℝ) := by exact_mod_cast fv i
  have dir (i) : 1 ≤ (w i : ℝ) := by exact_mod_cast hw i
  exact ⟨q,v,w,hq,hv',fv,hw,he,sharp_at_certificate c root (point α) _ _ hv coord dir he⟩

private theorem positive_ray_enters_box [NeZero d] {w : Vector d} (hw : ∀ i, 0 < w i)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℝ in atTop, radius (ray w t) < η ∧ (∀ i, 0 < ray w t i ∧ ray w t i ≤ 1) := by
  have hlim (i) : Tendsto (fun t : ℝ => ray w t i) atTop (𝓝 0) := by
    simpa [ray,mul_comm,Function.comp_def] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (hw i))
  have eps : 0 < min η 1 := lt_min hη zero_lt_one
  have all : ∀ᶠ t : ℝ in atTop, ∀ i, ray w t i < min η 1 :=
    Filter.eventually_all.mpr (fun i => (hlim i).eventually (gt_mem_nhds eps))
  filter_upwards [all] with t ht
  refine ⟨(Finset.sup'_lt_iff _).mpr (fun i _ => (ht i).trans_le (min_le_left _ _)),fun i => ?_⟩
  exact ⟨Real.exp_pos _,(ht i).le.trans (min_le_right _ _)⟩

private theorem feasible_of_directions (c : Circuit d n) (root : Fin n) (α : Vector d)
    (h : ∀ w : Vector d, (∀ i, 0 < w i) → order c w root ≤ α ⬝ᵥ w) :
    ∃ v ∈ projected c (Pi.single root 1), v ≤ α := by
  by_contra empty
  obtain ⟨w,hw,hgap⟩ := dual_direction_of_bound c root α (-1) (fun v hv fv =>
    (empty ⟨v,hv,fv⟩).elim)
  linarith [h w (fun i => zero_lt_one.trans_le (hw i))]

/-- The actual quotient is bounded on the entire positive unit box exactly when the
denominator order does not exceed the numerator order in every strictly positive direction. -/
theorem bounded_iff_all_positive [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) :
    HasRate c root α 0 ↔ ∀ w : Vector d, (∀ i, 0 < w i) → order c w root ≤ α ⬝ᵥ w := by
  constructor
  · rintro ⟨C,_,bound⟩ w hw
    by_contra! bad
    have large := (outside_ray c root α w hw bad).2.eventually_gt_atTop C
    obtain ⟨t,ht,hlarge⟩ := ((positive_ray_enters_box hw zero_lt_one).and large).exists
    have upper := bound (ray w t) ht.2
    simp only [Real.rpow_zero,mul_one] at upper
    exact (not_lt_of_ge upper) hlarge
  · intro h
    obtain ⟨v,hv,fv⟩ := feasible_of_directions c root α h
    obtain ⟨C,hC,bound⟩ := feasible_hasRate c root α v hv fv
    refine ⟨C,hC,fun x hx => ?_⟩
    have hpos : 0 < radius x := (hx 0).1.trans_le (Finset.le_sup' x (Finset.mem_univ 0))
    have hsmall : radius x ≤ 1 := (Finset.sup'_le_iff _ _).mpr (fun i _ => (hx i).2)
    have hpow := Real.rpow_le_one hpos.le hsmall (Finset.sum_nonneg
      (fun i (_ : i ∈ Finset.univ) => sub_nonneg.mpr (fv i)))
    simpa using (bound x hx).trans (mul_le_mul_of_nonneg_left hpow hC.le)

/-- Strict gap on *every* positive direction is equivalent to uniform vanishing. The
converse uses the attained finite-program optimum, including the zero-gap boundary. -/
theorem vanishes_iff_all_positive [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d) :
    UniformVanishes c root α ↔ ∀ w : Vector d, (∀ i, 0 < w i) → order c w root < α ⬝ᵥ w := by
  constructor
  · intro van w hw
    by_contra! bad
    have large : ∃ ε > 0, ∀ᶠ t : ℝ in atTop,
        ε < monomial α (ray w t) / value (polynomials c root) (ray w t) := by
      rcases eq_or_lt_of_le bad with he | hneg
      · obtain ⟨lim,hp⟩ := zero_gap_limit c root α w he
        exact ⟨_,half_pos hp,lim.eventually (lt_mem_nhds (half_lt_self hp))⟩
      · exact ⟨1,zero_lt_one,(outside_ray c root α w hw hneg).2.eventually_gt_atTop 1⟩
    obtain ⟨ε,hε,big⟩ := large
    obtain ⟨η,hη,small⟩ := van ε hε
    obtain ⟨t,ht,hbig⟩ := ((positive_ray_enters_box hw hη).and big).exists
    exact lt_asymm hbig (small (ray w t) ht.2 ht.1)
  · intro h
    have feasible := feasible_of_directions c root α (fun w hw => (h w hw).le)
    obtain ⟨v,hv,w,fv,hw,he⟩ := optimal_certificate c root α feasible
    apply (vanishes_iff_positive c root α v w hv fv hw he).mpr
    rw [he]
    exact sub_pos.mpr (h w (fun i => zero_lt_one.trans_le (hw i)))

/-! ## Positive polynomial numerators -/

/-- Uniform rate for the whole numerator on the same positive box as the monomial query. -/
def PolynomialHasRate [NeZero d] (c : Circuit d n) (root : Fin n) (P : Poly d) (δ : ℝ) : Prop :=
  ∃ C > 0, ∀ x : Vector d, (∀ i, 0 < x i ∧ x i ≤ 1) →
    value P x / value (polynomials c root) x ≤ C * (radius x)^δ

private theorem term_bound (P : Poly d) (b : Exponent d) (hb : b ∈ P.support)
    (x : Vector d) (hx : ∀ i, 0 < x i) :
    ((P.coeff b : ℚ≥0) : ℝ)*monomial (point b) x ≤ value P x := by
  rw [expansion P x hx]
  exact Finset.single_le_sum (f:=fun e => ((P.coeff e : ℚ≥0) : ℝ)*monomial (point e) x)
    (fun e _ => mul_nonneg (by exact_mod_cast zero_le (P.coeff e)) (Real.exp_pos _).le) hb

private theorem positive_coefficient (P : Poly d) {b : Exponent d} (hb : b ∈ P.support) :
    0 < ((P.coeff b : ℚ≥0) : ℝ) := by
  exact_mod_cast pos_iff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hb)

/-- At every real exponent the full polynomial quotient has a uniform bound exactly
when each of its actually present numerator monomials has one. The zero numerator
satisfies every exponent by the same formula. -/
theorem numerator_rate_iff [NeZero d] (c : Circuit d n) (root : Fin n) (P : Poly d) (δ : ℝ) :
    PolynomialHasRate c root P δ ↔ ∀ b ∈ P.support, HasRate c root (point b) δ := by
  classical
  constructor
  · rintro ⟨C,hC,h⟩ b hb
    have cb := positive_coefficient P hb
    refine ⟨C/((P.coeff b : ℚ≥0) : ℝ),div_pos hC cb,?_⟩
    intro x hx
    have term := term_bound P b hb x (fun i => (hx i).1)
    have hQ := value_pos c root x (fun i => (hx i).1)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ cb).mpr
    calc
      monomial (point b) x / value (polynomials c root) x * ((P.coeff b : ℚ≥0) : ℝ) =
        (((P.coeff b : ℚ≥0) : ℝ)*monomial (point b) x)/value (polynomials c root) x := by ring
      _ ≤ value P x / value (polynomials c root) x := div_le_div_of_nonneg_right term hQ.le
      _ ≤ C*(radius x)^δ := h x hx
  · intro h
    have ext (b : Exponent d) : ∃ K : ℝ, 0 < K ∧
        ∀ x : Vector d, b ∈ P.support → (∀ i, 0 < x i ∧ x i ≤ 1) →
          monomial (point b) x / value (polynomials c root) x ≤ K*(radius x)^δ := by
      by_cases hb : b ∈ P.support
      · obtain ⟨K,pk,g⟩ := h b hb
        exact ⟨K,pk,fun x _ => g x⟩
      · exact ⟨1,one_pos,fun _ mem _ => (hb mem).elim⟩
    choose K pk bound using ext
    let total := ∑ b ∈ P.support, ((P.coeff b : ℚ≥0) : ℝ)*K b
    have lower : 0 ≤ total := Finset.sum_nonneg (fun b hb => mul_nonneg
      (positive_coefficient P hb).le (pk b).le)
    refine ⟨total+1,by linarith,?_⟩
    intro x hx
    have hr := Real.rpow_pos_of_pos (radius_pos (fun i => (hx i).1)) δ
    calc
      value P x / value (polynomials c root) x =
          ∑ b ∈ P.support, ((P.coeff b : ℚ≥0) : ℝ)*(monomial (point b) x / value (polynomials c root) x) := by
            rw [expansion P x (fun i => (hx i).1),Finset.sum_div]
            simp only [mul_div_assoc]
      _ ≤ ∑ b ∈ P.support, ((P.coeff b : ℚ≥0) : ℝ)*(K b*(radius x)^δ) :=
        Finset.sum_le_sum (fun b hb => mul_le_mul_of_nonneg_left (bound b x hb hx)
          (positive_coefficient P hb).le)
      _ = total*(radius x)^δ := by simp only [total,Finset.sum_mul,mul_assoc]
      _ ≤ (total+1)*(radius x)^δ := mul_le_mul_of_nonneg_right (by linarith) hr.le

private theorem weaker_rate [NeZero d] (c : Circuit d n) (root : Fin n) (α : Vector d)
    {δ s : ℝ} (le : δ ≤ s) (good : HasRate c root α s) : HasRate c root α δ := by
  obtain ⟨C,hC,bound⟩ := good
  refine ⟨C,hC,fun x hx => (bound x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (radius_pos (fun i => (hx i).1))
    (Finset.sup'_le _ _ (fun i _ => (hx i).2)) le) hC.le

/-- With a nonzero positive numerator and feasible support, one actual monomial
attains the smallest optimal exponent; that number is exactly the best exponent
of the entire quotient. The certificates are constructed from the original circuit. -/
theorem numerator_optimum [NeZero d] (c : Circuit d n) (root : Fin n) (P : Poly d)
    (hn : P ≠ 0) (admitted : ∀ b ∈ P.support, ∃ v ∈ projected c (Pi.single root 1), v ≤ point b) :
    ∃ b ∈ P.support, ∃ Δ : ℝ,
      IsGreatest {δ | 0 ≤ δ ∧ HasRate c root (point b) δ} Δ ∧
      IsGreatest {δ | 0 ≤ δ ∧ PolynomialHasRate c root P δ} Δ := by
  classical
  have opts (b : Exponent d) : ∃ r : ℝ, b ∈ P.support →
      IsGreatest {δ | 0 ≤ δ ∧ HasRate c root (point b) δ} r := by
    by_cases hb : b ∈ P.support
    · obtain ⟨v,hv,w,hbnd,hw,matchVal⟩ := optimal_certificate c root (point b) (admitted b hb)
      exact ⟨_,fun _ => sharp_at_certificate c root (point b) v w hv hbnd hw matchVal⟩
    · exact ⟨0,fun mem => (hb mem).elim⟩
  choose r hr using opts
  have live := MvPolynomial.support_nonempty.mpr hn
  obtain ⟨b,hb,least⟩ := P.support.exists_mem_eq_inf' live r
  refine ⟨b,hb,r b,hr b hb,⟨⟨(hr b hb).1.1,(numerator_rate_iff c root P _).2 ?_⟩,?_⟩⟩
  · intro i hi
    apply weaker_rate c root (point i) _ (hr i hi).1.2
    rw [← least]
    exact Finset.inf'_le _ hi
  · intro δ hδ
    exact (hr b hb).2 ⟨hδ.1,(numerator_rate_iff c root P δ).1 hδ.2 b hb⟩

/-- Infeasibility of just one present monomial makes the whole positive quotient
diverge on an actual path on which every coordinate tends to zero. -/
theorem numerator_outside (c : Circuit d n) (root : Fin n) (P : Poly d)
    (b : Exponent d) (hb : b ∈ P.support)
    (outside : ¬∃ v ∈ projected c (Pi.single root 1), v ≤ point b) :
    ∃ w : Vector d, (∀ i, 1 ≤ w i) ∧ (∀ i, Tendsto (fun t : ℝ => ray w t i) atTop (nhds 0)) ∧
      Tendsto (fun t : ℝ => value P (ray w t) / value (polynomials c root) (ray w t)) atTop atTop := by
  obtain ⟨w,hw,_,path,escapes⟩ := infeasible_diverges c root (point b) outside
  refine ⟨w,hw,path,tendsto_atTop_mono (f:=fun t : ℝ => ((P.coeff b : ℚ≥0) : ℝ)*
    (monomial (point b) (ray w t) / value (polynomials c root) (ray w t))) ?_
    ((tendsto_const_mul_atTop_of_pos (positive_coefficient P hb)).mpr escapes)⟩
  intro t
  dsimp only
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (term_bound P b hb _ (fun _ => Real.exp_pos _))
    (value_pos c root _ (fun _ => Real.exp_pos _)).le

/-- Uniform vanishing for the quotient with the source numerator polynomial. -/
def PolynomialVanishes [NeZero d] (c : Circuit d n) (root : Fin n) (P : Poly d) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ x : Vector d, (∀ i, 0 < x i ∧ x i ≤ 1) → radius x < η →
    value P x / value (polynomials c root) x < ε

/-- Positivity lets a full polynomial vanish uniformly exactly when each
of its support terms does. Finite support supplies one common neighborhood. -/
theorem numerator_vanishes_iff [NeZero d] (c : Circuit d n) (root : Fin n) (P : Poly d) :
    PolynomialVanishes c root P ↔ ∀ b ∈ P.support, UniformVanishes c root (point b) := by
  classical
  let coeff (b : Exponent d) : ℝ := ((P.coeff b : ℚ≥0) : ℝ)
  constructor
  · intro small b hb ε hp
    have cb : 0 < coeff b := positive_coefficient P hb
    obtain ⟨η,hη,use⟩ := small (ε*coeff b) (mul_pos hp cb)
    refine ⟨η,hη,?_⟩
    intro x hx hr
    have ht := div_le_div_of_nonneg_right (term_bound P b hb x (fun i => (hx i).1))
      (value_pos c root x (fun i => (hx i).1)).le
    apply (mul_lt_mul_right cb).mp
    calc
      monomial (point b) x / value (polynomials c root) x * coeff b =
        ((coeff b)*monomial (point b) x) / value (polynomials c root) x := by ring
      _ ≤ value P x / value (polynomials c root) x := ht
      _ < ε*coeff b := use x hx hr
  · intro small ε hp
    by_cases zero : P = 0
    · refine ⟨1,one_pos,?_⟩
      intro x _ _
      simpa [value,zero] using hp
    have live := MvPolynomial.support_nonempty.mpr zero
    let total := ∑ b ∈ P.support, coeff b
    have ht : 0 ≤ total := Finset.sum_nonneg (fun b hb => (positive_coefficient P hb).le)
    let e := ε/(1+total)
    have ep : 0 < e := div_pos hp (by linarith)
    have neighborhoods (b : Exponent d) : ∃ r > 0, ∀ x : Vector d, b ∈ P.support →
        (∀ i, 0 < x i ∧ x i ≤ 1) → radius x < r → monomial (point b) x / value (polynomials c root) x < e := by
      by_cases hb : b ∈ P.support
      · obtain ⟨r,hr,h⟩ := small b hb e ep
        exact ⟨r,hr,fun x _ => h x⟩
      · exact ⟨1,one_pos,fun _ mem _ _ => (hb mem).elim⟩
    choose r rp h using neighborhoods
    refine ⟨P.support.inf' live r,(Finset.lt_inf'_iff _).mpr (fun i _ => rp i),?_⟩
    intro x hx hr
    calc
      value P x / value (polynomials c root) x =
          ∑ b ∈ P.support, coeff b*(monomial (point b) x / value (polynomials c root) x) := by
            rw [expansion P x (fun i => (hx i).1),Finset.sum_div]
            simp only [coeff,mul_div_assoc]
      _ ≤ ∑ b ∈ P.support, coeff b*e := Finset.sum_le_sum (fun b hb =>
        mul_le_mul_of_nonneg_left (h b x hb hx (hr.trans_le (Finset.inf'_le _ hb))).le
          (positive_coefficient P hb).le)
      _ = total*e := by rw [show total = ∑ b ∈ P.support, coeff b from rfl,Finset.sum_mul]
      _ < ε := by
        have hmul : e*(1+total)=ε := div_mul_cancel₀ _ (by linarith)
        nlinarith

/-- The least weight of a monomial of the actual numerator in a prescribed direction. -/
noncomputable def numeratorOrder (P : Poly d) (hn : P ≠ 0) (w : Vector d) : ℝ :=
  P.support.inf' (MvPolynomial.support_nonempty.mpr hn) (fun b => point b ⬝ᵥ w)


/-- For positive polynomial numerators, boundedness and uniform vanishing are
characterized by comparing the two least directional orders in every strictly
positive direction. Compactness and attained dual directions supply the strict case. -/
theorem numerator_positive_directions [NeZero d] (c : Circuit d n) (root : Fin n)
    (P : Poly d) (hn : P ≠ 0) :
    (PolynomialHasRate c root P 0 ↔ ∀ w : Vector d, (∀ i, 0 < w i) →
      order c w root ≤ numeratorOrder P hn w) ∧
    (PolynomialVanishes c root P ↔ ∀ w : Vector d, (∀ i, 0 < w i) →
      order c w root < numeratorOrder P hn w) := by
  constructor
  · rw [numerator_rate_iff]
    simp only [bounded_iff_all_positive,numeratorOrder,Finset.le_inf'_iff]
    exact ⟨fun h w hw b hb => h b hb w hw, fun h b hb w hw => h w hw b hb⟩
  · rw [numerator_vanishes_iff]
    simp only [vanishes_iff_all_positive,numeratorOrder,Finset.lt_inf'_iff]
    exact ⟨fun h w hw b hb => h b hb w hw, fun h b hb w hw => h w hw b hb⟩


end SpectralCertificates.PositiveRate
