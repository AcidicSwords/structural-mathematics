import SpectralCertificates.SpectralEndpoint

/-! The finite spectral half-spaces and critical excess of the original rational source at every real query (SC.02). -/

namespace SpectralCertificates.SpectralEnvelope

open CriticalRate

variable {s d : ℕ}

/-- All short spectral half-spaces. The index k counts down from the leading
coefficient of the original word's characteristic polynomial. -/
def ShortTests (A : Fin s → Mat d) (p : ℕ) (q : Fin s → ℝ) : Prop :=
  ∀ w : List (Fin s), 0 < w.length → w.length ≤ d^2 → ∀ k : ℕ, 0 < k → k ≤ d →
    (w.map A).prod.charpoly.coeff (d-k) ≠ 0 →
    charge q w ≤ (padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℝ) / k

private theorem charge_mono {q r : Fin s → ℝ} (h : q ≤ r) (w : List (Fin s)) :
    charge q w ≤ charge r w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact add_le_add (h a) ih

private theorem continuous_charge (w : List (Fin s)) :
    Continuous (fun q : Fin s → ℝ => charge q w) := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih => exact (continuous_apply a).add ih

private theorem rational_below {C D : Set (Fin s → ℝ)}
    (down : ∀ x y, x ≤ y → y ∈ C → x ∈ C) (closed : IsClosed D)
    (transfer : ∀ r : Fin s → ℚ, (fun i => (r i : ℝ)) ∈ C → (fun i => (r i : ℝ)) ∈ D) :
    C ⊆ D := by
  intro q hq
  apply (closure_subset_iff_isClosed.mpr closed)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  choose r lo hi using fun i : Fin s => exists_rat_btwn (show q i - ε < q i by linarith)
  refine ⟨fun i => (r i : ℝ), transfer r (down _ q (fun i => (hi i).le) hq), ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [lo i, hi i]

/-- Equality of the *actual* rational-source tests on rational query vectors
determines all real queries, including irrational boundary points. -/
theorem real_halfspaces (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (bridge : ∀ r : Fin s → ℚ, VectorAdmitted A p (fun i => (r i : ℝ)) ↔
      ShortTests A p (fun i => (r i : ℝ))) (q : Fin s → ℝ) :
    VectorAdmitted A p q ↔ ShortTests A p q := by
  let C := {x | VectorAdmitted A p x}
  let D := {x | ShortTests A p x}
  have dclosed : IsClosed D := by
    unfold D ShortTests
    simp only [Set.setOf_forall]
    repeat' apply isClosed_iInter; intro _
    exact isClosed_le (continuous_charge _) continuous_const
  have ddown (x y : Fin s → ℝ) (hxy : x ≤ y) (hy : y ∈ D) : x ∈ D :=
    fun w hw lim k hk kd nz => (charge_mono hxy w).trans (hy w hw lim k hk kd nz)
  exact ⟨fun h => rational_below (C := C) (D := D) (convex_downward_rates A p).2 dclosed
      (fun r => (bridge r).1) h,
    fun h => rational_below (C := D) (D := C) ddown (source_vector_region A p).2
      (fun r => (bridge r).2) h⟩

private def shortWords (s H : ℕ) : Finset (List (Fin s)) :=
  (Finset.Icc 1 H).biUnion fun n => (Finset.univ : Finset (Fin n → Fin s)).image List.ofFn

private theorem mem_shortWords (w : List (Fin s)) (H : ℕ) :
    w ∈ shortWords s H ↔ 0 < w.length ∧ w.length ≤ H := by
  constructor
  · intro h
    obtain ⟨n, hn, hu⟩ := Finset.mem_biUnion.mp h
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu
    simpa using Finset.mem_Icc.mp hn
  · intro h
    exact Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_Icc.mpr h,
      Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩⟩

abbrev WordIndex (s : ℕ) := List (Fin s) × ℕ

noncomputable def coefficient (A : Fin s → Mat d) (z : WordIndex s) : ℚ :=
  (z.1.map A).prod.charpoly.coeff (d-z.2)

/-- The finite set contains exactly the source word/coefficient pairs
contributing a half-space. Zero coefficients impose no inequality. -/
noncomputable def indices (A : Fin s → Mat d) : Finset (WordIndex s) :=
  ((shortWords s (d^2)).product (Finset.Icc 1 d)).filter (fun z => coefficient A z ≠ 0)

theorem mem_indices (A : Fin s → Mat d) (z : WordIndex s) :
    z ∈ indices A ↔ (0 < z.1.length ∧ z.1.length ≤ d^2) ∧
      (0 < z.2 ∧ z.2 ≤ d) ∧ coefficient A z ≠ 0 := by
  have prod : z ∈ (shortWords s (d^2)).product (Finset.Icc 1 d) ↔
      z.1 ∈ shortWords s (d^2) ∧ z.2 ∈ Finset.Icc 1 d := Finset.mem_product
  simp only [indices, Finset.mem_filter, prod, mem_shortWords, Finset.mem_Icc]
  tauto

private theorem test_indices (A : Fin s → Mat d) (p : ℕ) (q : Fin s → ℝ) :
    ShortTests A p q ↔ ∀ z ∈ indices A,
      charge q z.1 ≤ (padicValRat p (coefficient A z) : ℝ) / z.2 := by
  constructor
  · intro h z hz
    obtain ⟨⟨lo,hi⟩,⟨ks,kd⟩,nz⟩ := (mem_indices A z).1 hz
    exact h z.1 lo hi z.2 ks kd nz
  · intro h w lo hi k ks kd nz
    exact h (w,k) ((mem_indices A (w,k)).2 ⟨⟨lo,hi⟩,⟨ks,kd⟩,nz⟩)

/-- The normalized excess of an actual word and characteristic coefficient. -/
noncomputable def piece (A : Fin s → Mat d) (p : ℕ) (z : WordIndex s) (q : Fin s → ℝ) : ℝ :=
  (charge q z.1 - (padicValRat p (coefficient A z) : ℝ) / z.2) / z.1.length

/-- The real-valued excess is defined when at least one source test is present. -/
noncomputable def excess (A : Fin s → Mat d) (p : ℕ) (live : (indices A).Nonempty)
    (q : Fin s → ℝ) : ℝ := (indices A).sup' live (fun z => piece A p z q)

/-- One actual word and index always attains the entire finite maximum. -/
theorem attained (A : Fin s → Mat d) (p : ℕ) (live : (indices A).Nonempty) (q : Fin s → ℝ) :
    ∃ z ∈ indices A, excess A p live q = piece A p z q :=
  Finset.exists_mem_eq_sup' live _

private theorem charge_shift (q : Fin s → ℝ) (t : ℝ) (w : List (Fin s)) :
    charge (fun i => q i - t) w = charge q w - t * w.length := by
  induction w with
  | nil => simp [charge]
  | cons i w ih =>
    change q i - t + charge _ w = q i + charge q w - t * (w.length+1 : ℕ)
    rw [ih]
    push_cast
    ring

/-- The raw finite inequalities, tested after any common real shift, give the
entire closed ray whose endpoint is this same attained maximum. -/
theorem shift_tests (A : Fin s → Mat d) (p : ℕ) (live : (indices A).Nonempty)
    (q : Fin s → ℝ) (t : ℝ) :
    ShortTests A p (fun a => q a-t) ↔ excess A p live q ≤ t := by
  rw [test_indices, excess, Finset.sup'_le_iff]
  apply forall_congr' fun z => forall_congr' fun hz => ?_
  have hlen : 0 < (z.1.length : ℝ) := by exact_mod_cast ((mem_indices A z).1 hz).1.1
  rw [piece, div_le_iff₀ hlen, charge_shift]
  constructor <;> intro h <;> linarith

/-- The least common shift for the full source word inequalities, for real q. -/
theorem source_excess (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (bridge : ∀ r : Fin s → ℚ, VectorAdmitted A p (fun i => (r i : ℝ)) ↔
      ShortTests A p (fun i => (r i : ℝ))) (live : (indices A).Nonempty) (q : Fin s → ℝ) :
    (∀ t : ℝ, VectorAdmitted A p (fun i => q i-t) ↔ excess A p live q ≤ t) ∧
      IsLeast {t : ℝ | VectorAdmitted A p (fun i => q i-t)} (excess A p live q) := by
  have ray (t : ℝ) := (real_halfspaces A p bridge (fun i => q i-t)).trans
    (shift_tests A p live q t)
  exact ⟨ray,(ray _).2 le_rfl,fun t ht => (ray t).1 ht⟩

/-- Missing finite pieces characterize the jointly nilpotent branch; every
rate and every real shift are then admissible. This includes dimension zero. -/
theorem empty_iff_jointly_nilpotent (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (bridge : ∀ r : Fin s → ℚ, VectorAdmitted A p (fun i => (r i : ℝ)) ↔
      ShortTests A p (fun i => (r i : ℝ))) :
    indices A = ∅ ↔ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0 := by
  rw [← all_rates_iff_nilpotent A p]
  constructor
  · intro h q
    apply (real_halfspaces A p bridge q).2
    simp [test_indices, h]
  · intro all
    by_contra h
    have live := Finset.nonempty_iff_ne_empty.mpr h
    let q : Fin s → ℝ := 0
    have lower := ((source_excess A p bridge live q).1 (excess A p live q - 1)).1 (all _)
    linarith

/-- Frequencies of letters in this actual word. -/
noncomputable def slope (z : WordIndex s) (a : Fin s) : ℝ := (z.1.count a : ℝ) / z.1.length

private theorem charge_sum (q : Fin s → ℝ) (w : List (Fin s)) :
    charge q w = ∑ i, (w.count i : ℝ) * q i := by
  have inSupport : ∑ i ∈ w.toFinset, (w.count i : ℝ) * q i =
      ∑ i, (w.count i : ℝ) * q i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [List.count_eq_zero.mpr (by simpa using hi)]
  refine Eq.trans ?_ inSupport
  simpa [charge, nsmul_eq_mul] using Finset.sum_list_map_count w q

/-- Every contributing form has the word-frequency slope in the probability
simplex, with its constant term determined by that word's actual coefficient. -/
theorem simplex_piece (A : Fin s → Mat d) (p : ℕ) {z : WordIndex s} (hz : z ∈ indices A) :
    (∀ i, 0 ≤ slope z i) ∧ ∑ i, slope z i = 1 ∧
      ∀ q : Fin s → ℝ, piece A p z q = (∑ i, slope z i * q i) -
        ((padicValRat p (coefficient A z) : ℝ) / z.2) / z.1.length := by
  have pos : 0 < (z.1.length : ℝ) := by exact_mod_cast ((mem_indices A z).1 hz).1.1
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) pos.le, ?_, ?_⟩
  · have ones := charge_sum (fun _ => (1 : ℝ)) z.1
    have mass : (z.1.length : ℝ) = ∑ i : Fin s, (z.1.count i : ℝ) := by
      simpa [charge, List.map_const', mul_one] using ones
    simp only [slope, ← Finset.sum_div, ← mass, div_self pos.ne']
  · intro q
    simp only [piece, slope, charge_sum, sub_div]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem charge_mix (x y : Fin s → ℝ) (a b : ℝ) (w : List (Fin s)) :
    charge (a • x + b • y) w = a * charge x w + b * charge y w := by
  induction w with
  | nil => simp [charge]
  | cons i w ih =>
    change a*x i+b*y i+charge _ w = a*(x i+charge x w)+b*(y i+charge y w)
    rw [ih]
    ring

private theorem piece_mix (A : Fin s → Mat d) (p : ℕ) (z : WordIndex s)
    (x y : Fin s → ℝ) {a b : ℝ} (hab : a+b=1) :
    piece A p z (a • x + b • y) = a * piece A p z x + b * piece A p z y := by
  simp only [piece, charge_mix]
  let c : ℝ := (padicValRat p (coefficient A z) : ℝ) / z.2
  have mass : a*c+b*c=c := by rw [← add_mul, hab, one_mul]
  linear_combination mass / (z.1.length : ℝ)

/-- The region where the chosen source word and coefficient dominate every
other contributing pair. Distinct words may tie along shared faces. -/
def activeCell (A : Fin s → Mat d) (p : ℕ) (z : WordIndex s) : Set (Fin s → ℝ) :=
  {q | ∀ u ∈ indices A, piece A p u q ≤ piece A p z q}

/-- The explicit closed convex cells cover every real query. On each cell the
critical excess equals the affine form of its own original word and index. -/
theorem active_cell_cover (A : Fin s → Mat d) (p : ℕ) (live : (indices A).Nonempty) :
    (⋃ z : {z // z ∈ indices A}, activeCell A p z.val) = Set.univ ∧
    ∀ z ∈ indices A, IsClosed (activeCell A p z) ∧ Convex ℝ (activeCell A p z) ∧
      Set.EqOn (excess A p live) (piece A p z) (activeCell A p z) := by
  constructor
  · apply Set.eq_univ_of_forall
    intro q
    obtain ⟨z,hz,eq⟩ := attained A p live q
    exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩,fun u hu =>
      (Finset.le_sup' (fun v => piece A p v q) hu).trans_eq eq⟩
  · intro z hz
    have cont (u : WordIndex s) : Continuous (piece A p u) :=
      ((continuous_charge u.1).sub continuous_const).div_const _
    refine ⟨?_, ?_, ?_⟩
    · unfold activeCell
      simp only [Set.setOf_forall]
      repeat' apply isClosed_iInter; intro _
      exact isClosed_le (cont _) (cont _)
    · intro x hx y hy a b ha hb hab u hu
      rw [piece_mix A p u x y hab, piece_mix A p z x y hab]
      exact add_le_add (mul_le_mul_of_nonneg_left (hx u hu) ha)
        (mul_le_mul_of_nonneg_left (hy u hu) hb)
    · intro q hq
      exact le_antisymm (Finset.sup'_le _ _ hq) (Finset.le_sup' (fun u => piece A p u q) hz)

/-- The finite maximum of the actual affine spectral tests is convex. -/
theorem convex_excess (A : Fin s → Mat d) (p : ℕ) (live : (indices A).Nonempty) :
    ConvexOn ℝ Set.univ (excess A p live) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  apply Finset.sup'_le
  intro z hz
  rw [piece_mix A p z x y hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun u => piece A p u x) hz) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun u => piece A p u y) hz) hb)

private theorem piece_shift (A : Fin s → Mat d) (p : ℕ) {z : WordIndex s}
    (hz : z ∈ indices A) (q : Fin s → ℝ) (t : ℝ) :
    piece A p z (fun a => q a-t) = piece A p z q - t := by
  have pos : 0 < (z.1.length : ℝ) := by exact_mod_cast ((mem_indices A z).1 hz).1.1
  simp only [piece, charge_shift]
  field_simp [pos.ne']
  ring

theorem excess_shift (A : Fin s → Mat d) (p : ℕ) (live : (indices A).Nonempty)
    (q : Fin s → ℝ) (t : ℝ) :
    excess A p live (fun a => q a-t) = excess A p live q - t := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    rw [piece_shift A p hz]
    exact sub_le_sub_right (Finset.le_sup' (fun u => piece A p u q) hz) t
  · obtain ⟨z,hz,eq⟩ := attained A p live q
    rw [eq, ← piece_shift A p hz]
    exact Finset.le_sup' (fun u => piece A p u (fun a => q a-t)) hz

/-- The distance on each finite real query vector is the sup distance.
The Lipschitz constant is one for every nonempty envelope. -/
theorem lipschitz_excess (A : Fin s → Mat d) (p : ℕ) (live : (indices A).Nonempty) :
    LipschitzWith 1 (excess A p live) := by
  have mono : Monotone (excess A p live) := by
    intro x y h
    apply Finset.sup'_le
    intro z hz
    apply le_trans _ (Finset.le_sup' (fun u => piece A p u y) hz)
    exact div_le_div_of_nonneg_right (sub_le_sub_right (charge_mono h z.1) _) (Nat.cast_nonneg _)
  have bound (x y : Fin s → ℝ) : excess A p live x - excess A p live y ≤ dist x y := by
    have dom : x ≤ fun i => y i - (-dist x y) := by
      intro i
      change x i ≤ y i - -dist x y
      have h := dist_le_pi_dist x y i
      rw [Real.dist_eq] at h
      linarith [(abs_le.mp h).2]
    have val := mono dom
    rw [excess_shift] at val
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, abs_le] using
    And.intro (by have h := bound y x; rw [dist_comm y x] at h; linarith :
      -dist x y ≤ excess A p live x - excess A p live y) (bound x y)

end SpectralCertificates.SpectralEnvelope

namespace SpectralCertificates.SpectralEnvelope

open CriticalRate RamifiedValuation Matrix SpectralEndpoint
open scoped Matrix
variable {s d : ℕ}

open private rational_cost from SpectralCertificates.SpectralEndpoint in
theorem critical_spectral_attainment (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime] (hD : 0 < D)
    (n : Fin s → ℤ) (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) :
    ∃ f : ℚ, f.den ≤ D*d ∧ IsLeast {t | Admitted A p D n t} f ∧
      (∀ (w : List (Fin s)) (k : ℕ), k ≤ d → (w.map A).prod.charpoly.coeff (d-k) ≠ 0 →
        0 ≤ (padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℚ) + k*shift D n f w) ∧
      ∃ (w : List (Fin s)) (k : ℕ), 0 < w.length ∧ w.length ≤ d^2 ∧ 0 < k ∧ k ≤ d ∧
        (w.map A).prod.charpoly.coeff (d-k) ≠ 0 ∧
        (padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℚ) + k*shift D n f w = 0 := by
  obtain ⟨f,den,least,Q,B,chart,active⟩ := EndpointChart.source_endpoint_chart A p D hD n live
  let K := RateField p D f
  let v := valuation p K
  let O := Switching.integers v
  let emb := Rat.castHom K
  let scale := fun a => (rateUnit p D hD f (n a) : K)
  let original := fun a => (A a).map emb
  have costs (a : Fin s) : v (scale a) = ((f - (n a:ℚ)/D : ℚ) : WithTop ℚ) :=
    rateUnit_value p D hD f (n a)
  have slack (w : List (Fin s)) (k : ℕ) (hd : k ≤ d) (nz : (w.map A).prod.charpoly.coeff (d-k) ≠ 0) :
      0 ≤ (padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℚ) + k*shift D n f w ∧
      (IsUnit ((w.map B).prod.charpoly.coeff (d-k)) ↔
        (padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℚ) + k*shift D n f w = 0) := by
    simpa only [rational_cost] using coefficient_slack v emb p (valuation_rational p K) A B scale
      (fun a => f-(n a:ℚ)/D) costs Q chart w k hd nz
  refine ⟨f,den,least,fun w k hd nz => (slack w k hd nz).1,?_⟩
  obtain ⟨w,k,u,hw,bound,hk,hd,hu,actual⟩ :=
    (SpectralReduction.chart_unit_witness (algebraMap O K) original B scale Q chart).1 active
  have words : (w.map original).prod = ((w.map A).prod).map emb := by
    change _ = emb.mapMatrix ((w.map A).prod)
    rw [map_list_prod,List.map_map]
    rfl
  rw [words, Matrix.charpoly_map, Polynomial.coeff_map] at actual
  have nz : (w.map A).prod.charpoly.coeff (d-k) ≠ 0 := by
    intro zero
    apply (u.isUnit.map (algebraMap O K)).ne_zero
    simp [zero] at actual
  exact ⟨w,k,hw,bound,hk,hd,nz,(slack w k hd nz).2.mp (hu ▸ u.isUnit)⟩

open private common_denominator rational_charge from SpectralCertificates.CriticalRate in
theorem rational_halfspaces (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (r : Fin s → ℚ) :
    VectorAdmitted A p (fun a => (r a : ℝ)) ↔ SpectralEnvelope.ShortTests A p (fun a => (r a : ℝ)) := by
  classical
  by_cases nil : ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0
  · refine iff_of_true ((all_rates_iff_nilpotent A p).2 nil _) ?_
    intro w pos bound k hk hd nz
    apply False.elim
    exact ((SpectralWords.short_spectral_word A).2 ⟨w,pos,bound,d-k,by omega,nz⟩)
      ((eventual_zero_iff_length_d A).2 nil)
  obtain ⟨D,n,hD,rep⟩ := common_denominator r
  obtain ⟨f,_,least,lower,w0,k0,wp,bound,kp,kd,wz,attains⟩ :=
    critical_spectral_attainment A p D hD n nil
  obtain ⟨_,g,_,_,leastG,_,realRay,_⟩ := source_critical A p D hD n nil
  have same := least.unique leastG
  subst g
  have vector : (fun i => (r i : ℝ)) = (fun i => (n i:ℝ)/D - 0) := by
    funext i
    simp [rep i]
  have atZero : VectorAdmitted A p (fun i => (r i : ℝ)) ↔ f ≤ 0 := by
    rw [vector,shifted_vector_iff,realRay]
    exact_mod_cast Iff.rfl
  rw [atZero]
  constructor
  · intro hf w _ _ k hk hd nz
    have l := lower w k hd nz
    unfold shift at l
    have hl : (f:ℚ)*w.length ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hf (by positivity)
    have kk : (0:ℚ) < k := by exact_mod_cast hk
    have answer : ((total n w : ℚ)/D) ≤ (padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℚ)/k := by
      apply (le_div_iff₀ kk).2
      nlinarith [mul_nonpos_of_nonneg_of_nonpos kk.le hl]
    rw [rational_charge D n r rep]
    exact_mod_cast answer
  · intro tests
    have atWord := tests w0 wp bound k0 kp kd wz
    rw [rational_charge D n r rep] at atWord
    have arith : ((total n w0 : ℚ)/D) ≤ (padicValRat p ((w0.map A).prod.charpoly.coeff (d-k0)) : ℚ)/k0 := by
      exact_mod_cast atWord
    have kk : (0:ℚ) < k0 := by exact_mod_cast kp
    have ww : (0:ℚ) < w0.length := by exact_mod_cast wp
    have left := (le_div_iff₀ kk).1 arith
    unfold shift at attains
    by_contra! pos
    nlinarith [mul_pos kk (mul_pos pos ww)]

/-- All real queries are decided by the short characteristic coefficients of the original
family. All indices below dimension d occur, including in small characteristic residues. -/
theorem spectral_halfspaces (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (q : Fin s → ℝ) :
    VectorAdmitted A p q ↔ SpectralEnvelope.ShortTests A p q :=
  SpectralEnvelope.real_halfspaces A p (rational_halfspaces A p) q

/-- The actual least critical excess is the attained maximum of the finite short-word
affine forms, for every real vector of letter weights. -/
theorem finite_spectral_excess (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (live : (SpectralEnvelope.indices A).Nonempty) (q : Fin s → ℝ) :
    (∀ t : ℝ, VectorAdmitted A p (fun i => q i-t) ↔ SpectralEnvelope.excess A p live q ≤ t) ∧
      IsLeast {t : ℝ | VectorAdmitted A p (fun i => q i-t)} (SpectralEnvelope.excess A p live q) :=
  SpectralEnvelope.source_excess A p (rational_halfspaces A p) live q

theorem empty_spectral_system (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] :
    SpectralEnvelope.indices A = ∅ ↔ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0 :=
  SpectralEnvelope.empty_iff_jointly_nilpotent A p (rational_halfspaces A p)

end SpectralCertificates.SpectralEnvelope
