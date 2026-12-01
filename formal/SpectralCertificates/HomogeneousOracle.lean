import SpectralCertificates.Robust

/-! Exact homogeneous continuation of a finite family of rational affine forms. -/

namespace SpectralCertificates.HomogeneousOracle

variable {s : ℕ}

structure Piece (s : ℕ) where
  slope : Fin s → ℚ
  intercept : ℚ
  deriving DecidableEq

def direction (a : Fin s → ℚ) (x : Fin s → ℚ) : ℚ := ∑ i, a i * x i

def score (p : Piece s) (x : Fin s → ℚ) (t : ℚ) : ℚ := direction p.slope x - p.intercept * t

def value (F : Finset (Piece s)) (hf : F.Nonempty) (x : Fin s → ℚ) (t : ℚ) : ℚ :=
  F.sup' hf (fun p => score p x t)

def Active (F : Finset (Piece s)) (p : Piece s) (x : Fin s → ℚ) (t : ℚ) : Prop :=
  p ∈ F ∧ ∀ z ∈ F, score z x t ≤ score p x t

def Essential (F : Finset (Piece s)) (p : Piece s) : Prop :=
  ∃ q : Fin s → ℚ, ∀ z ∈ F, z ≠ p → score z q 1 < score p q 1

/-- The finite-query contract supplies the actual active, globally essential piece. -/
structure Oracle (F : Finset (Piece s)) where
  select : (Fin s → ℚ) → Piece s
  active : ∀ q, Active F (select q) q 1
  essential : ∀ q, Essential F (select q)

def denominator (x : Fin s → ℚ) : ℕ := Finset.univ.lcm (fun i => (x i).den)

def common (H : ℕ) : ℕ := (Finset.Icc 1 H).lcm id

structure Bounds (F : Finset (Piece s)) (H : ℕ) (B : ℚ) : Prop where
  nonnegative : 0 ≤ B
  simplex : ∀ p ∈ F, (∀ i, 0 ≤ p.slope i) ∧ ∑ i, p.slope i = 1
  denominators : ∀ p ∈ F, denominator p.slope ≤ H
  intercepts : ∀ p ∈ F, |p.intercept| ≤ B

private theorem denominator_pos (x : Fin s → ℚ) : 0 < denominator x := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨i, _, hi⟩ := Finset.lcm_eq_zero_iff.mp h
  exact (x i).den_nz hi

private theorem common_pos (H : ℕ) : 0 < common H := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨n, hn, hz⟩ := Finset.lcm_eq_zero_iff.mp h
  have hpos := (Finset.mem_Icc.mp hn).1
  exact (Nat.ne_of_gt hpos) hz

private theorem clear_coordinate (v : ℚ) {d : ℕ} (h : v.den ∣ d) :
    ∃ z : ℤ, (d : ℚ) * v = z := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨v.num * (k : ℤ), ?_⟩
  have hv : (v.den : ℚ) * v = v.num := by
    calc
      (v.den : ℚ) * v = (v.den : ℚ) * ((v.num : ℚ) / v.den) := by rw [Rat.num_div_den]
      _ = _ := by field_simp
  push_cast
  calc
    (v.den : ℚ) * k * v = (v.den * v) * k := by ring
    _ = _ := by rw [hv]

def grid (H : ℕ) (x : Fin s → ℚ) : ℚ := (common H : ℚ) * denominator x

private theorem grid_pos (H : ℕ) (x : Fin s → ℚ) : 0 < grid H x :=
  mul_pos (by exact_mod_cast common_pos H) (by exact_mod_cast denominator_pos x)

/-- Clearing the common slope and query denominators makes every directional
value an integer on the same explicit lattice. -/
theorem direction_grid (H : ℕ) (a x : Fin s → ℚ) (h : denominator a ≤ H) :
    ∃ z : ℤ, grid H x * direction a x = z := by
  have dd : denominator a ∣ common H :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨denominator_pos a, h⟩)
  have ha (i : Fin s) : (a i).den ∣ common H :=
    (Finset.dvd_lcm (f := fun j => (a j).den) (Finset.mem_univ i)).trans dd
  have hx (i : Fin s) : (x i).den ∣ denominator x :=
    Finset.dvd_lcm (f := fun j => (x j).den) (Finset.mem_univ i)
  choose A hA using fun i => clear_coordinate (a i) (ha i)
  choose X hX using fun i => clear_coordinate (x i) (hx i)
  refine ⟨∑ i, A i * X i, ?_⟩
  simp only [grid, direction, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hA i, ← hX i]
  ring

theorem directional_gap (H : ℕ) (a c x : Fin s → ℚ) (ha : denominator a ≤ H)
    (hc : denominator c ≤ H) (hlt : direction a x < direction c x) :
    1 / grid H x ≤ direction c x - direction a x := by
  obtain ⟨u, hu⟩ := direction_grid H a x ha
  obtain ⟨v, hv⟩ := direction_grid H c x hc
  have positive := grid_pos H x
  have step := mul_lt_mul_of_pos_left hlt positive
  rw [hu, hv] at step
  have ints : u < v := by exact_mod_cast step
  have unit : (u : ℚ) + 1 ≤ (v : ℚ) := by exact_mod_cast (show u + 1 ≤ v by omega)
  apply (div_le_iff₀ positive).mpr
  nlinarith only [hu, hv, unit]

def epsilon (H : ℕ) (B : ℚ) (x : Fin s → ℚ) : ℚ := 1 / (4 * grid H x * (B + 1))

theorem perturbation_margin (H : ℕ) {B : ℚ} (hB : 0 ≤ B) (x : Fin s → ℚ) :
    0 < epsilon H B x ∧ 2 * B * epsilon H B x < 1 / grid H x := by
  have pos := grid_pos H x
  unfold epsilon
  constructor
  · positivity
  · rw [mul_one_div, div_lt_div_iff₀ (by positivity) pos]
    nlinarith [mul_nonneg hB pos.le]

theorem piece_perspective (p : Piece s) (x : Fin s → ℚ) {t : ℚ} (ht : t ≠ 0) :
    score p x t = t * score p (fun i => x i / t) 1 := by
  have hd : t * direction p.slope (fun i => x i / t) = direction p.slope x := by
    simp only [direction, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  simp only [score, mul_one, mul_sub, hd, mul_comm t p.intercept]

theorem positive_active (F : Finset (Piece s)) (p : Piece s) (x : Fin s → ℚ) {t : ℚ}
    (ht : 0 < t) : Active F p x t ↔ Active F p (fun i => x i / t) 1 := by
  simp only [Active, piece_perspective _ x ht.ne', mul_le_mul_left ht]

private theorem active_value {F : Finset (Piece s)} (hf : F.Nonempty) {p : Piece s}
    {x : Fin s → ℚ} {t : ℚ} (hp : Active F p x t) : value F hf x t = score p x t :=
  le_antisymm (Finset.sup'_le hf _ hp.2) (Finset.le_sup' (fun z => score z x t) hp.1)

theorem positive_value (F : Finset (Piece s)) (hf : F.Nonempty) (x : Fin s → ℚ) {t : ℚ}
    (ht : 0 < t) : value F hf x t = t * value F hf (fun i => x i / t) 1 := by
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup' hf (fun z => score z (fun i => x i / t) 1)
  have low : Active F p (fun i => x i / t) 1 := ⟨hp, fun z hz =>
    heq ▸ Finset.le_sup' (fun z => score z (fun i => x i / t) 1) hz⟩
  rw [active_value hf ((positive_active _ _ _ ht).2 low), active_value hf low, piece_perspective _ _ ht.ne']

/-- A finite query at the prescribed rational scale can only choose a
directional maximizer. Ties in the directional value are allowed. -/
theorem at_infinity {F : Finset (Piece s)} {H : ℕ} {B : ℚ} (bounds : Bounds F H B)
    (x : Fin s → ℚ) (p : Piece s) (chosen : Active F p (fun i => x i / epsilon H B x) 1) :
    Active F p x 0 := by
  let e := epsilon H B x
  obtain ⟨he, margin⟩ := perturbation_margin H bounds.nonnegative x
  have finite := (positive_active F p x he).2 chosen
  refine ⟨chosen.1, ?_⟩
  intro z hz
  simp only [score, mul_zero, sub_zero]
  by_contra! bad
  have gap := directional_gap H p.slope z.slope x (bounds.denominators p chosen.1)
    (bounds.denominators z hz) bad
  have upper := (abs_le.mp (bounds.intercepts z hz)).2
  have lower := (abs_le.mp (bounds.intercepts p chosen.1)).1
  have larger := gap_survives (u := direction z.slope x) (y := direction p.slope x)
    (z := score z x e) (e := B * e) (g := 1 / grid H x) gap (by dsimp [e]; linarith)
    (by unfold score; linarith [mul_le_mul_of_nonneg_right upper he.le])
  have bound : score p x e ≤ direction p.slope x + B * e := by
    unfold score
    nlinarith only [mul_le_mul_of_nonneg_right lower he.le]
  exact (not_lt_of_ge ((finite.2 z hz).trans bound)) larger

def query (H : ℕ) (B : ℚ) (x : Fin s → ℚ) (t : ℚ) : Fin s → ℚ :=
  if t = 0 then fun i => x i / epsilon H B x else fun i => x i / t

theorem homogeneous_oracle {F : Finset (Piece s)} (hf : F.Nonempty) {H : ℕ} {B : ℚ}
    (bounds : Bounds F H B) (oracle : Oracle F) (x : Fin s → ℚ) {t : ℚ} (ht : 0 ≤ t) :
    let p := oracle.select (query H B x t)
    Active F p x t ∧ Essential F p ∧ value F hf x t = score p x t := by
  have selected := oracle.active (query H B x t)
  have active : Active F (oracle.select (query H B x t)) x t := by
    rcases ht.eq_or_lt with h | h
    · subst t
      apply at_infinity bounds x _
      simpa only [query, if_pos rfl] using selected
    · apply (positive_active _ _ _ h).2
      simpa only [query, if_neg h.ne'] using selected
  exact ⟨active, oracle.essential _, active_value hf active⟩

def Box (x : Fin s → ℚ) (t : ℚ) : Prop := (∀ i, |x i| ≤ 1) ∧ 0 ≤ t ∧ t ≤ 1

private def radii (q : Fin s → ℚ) := insert (1 : ℚ) (Finset.univ.image fun i => |q i|)

def compactScale (q : Fin s → ℚ) : ℚ := 1 / (radii q).max' (Finset.insert_nonempty _ _)

/-- Every finite query occurs at a positive point of the stated compact box,
with the source's scale inverse to the maximum of one and the sup norm. -/
theorem compact_coordinates (q : Fin s → ℚ) :
    0 < compactScale q ∧ Box (fun i => compactScale q * q i) (compactScale q) ∧
      (fun i => compactScale q * q i / compactScale q) = q := by
  let M := (radii q).max' (Finset.insert_nonempty _ _)
  have one : 1 ≤ M := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have pos : 0 < M := by linarith
  have scale : 0 < compactScale q := one_div_pos.mpr pos
  refine ⟨scale, ⟨?_, scale.le, (div_le_one pos).2 one⟩, ?_⟩
  · intro i
    have hi : |q i| ≤ M := Finset.le_max' (radii q) _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun j => |q j|) (Finset.mem_univ i)))
    rw [abs_mul, abs_of_pos scale]
    calc
      compactScale q * |q i| ≤ compactScale q * M := mul_le_mul_of_nonneg_left hi scale.le
      _ = 1 := one_div_mul_cancel pos.ne'
  · funext i
    field_simp

theorem compact_determines_global (F G : Finset (Piece s)) (hf : F.Nonempty) (hg : G.Nonempty)
    (same : ∀ x t, Box x t → value F hf x t = value G hg x t) (q : Fin s → ℚ) :
    value F hf q 1 = value G hg q 1 := by
  obtain ⟨pos, box, scale⟩ := compact_coordinates q
  have result := same _ _ box
  rw [positive_value F hf _ pos, positive_value G hg _ pos, scale] at result
  exact mul_left_cancel₀ pos.ne' result

/-- Continuous real function defined by the same finite family of affine pieces. -/
def realValue (F : Finset (Piece s)) (hf : F.Nonempty) (z : (Fin s → ℝ) × ℝ) : ℝ :=
  F.sup' hf fun p => (∑ i, (p.slope i : ℝ) * z.1 i) - (p.intercept : ℝ) * z.2

theorem continuous_real_value (F : Finset (Piece s)) (hf : F.Nonempty) :
    Continuous (realValue F hf) := by
  apply Continuous.finset_sup'_apply hf
  intro p _
  fun_prop

private def embed (z : (Fin s → ℚ) × ℚ) : (Fin s → ℝ) × ℝ :=
  (fun i => (z.1 i : ℝ), (z.2 : ℝ))

private theorem cast_value (F : Finset (Piece s)) (hf : F.Nonempty) (z : (Fin s → ℚ) × ℚ) :
    (value F hf z.1 z.2 : ℝ) = realValue F hf (embed z) := by
  unfold value
  rw [Finset.comp_sup'_eq_sup'_comp hf (fun v : ℚ => (v : ℝ)) (fun x y => Rat.cast_max x y)]
  apply Finset.sup'_congr hf rfl
  intro p _
  simp [score, direction, embed, Function.comp_def]

private def clip {K : Type*} [LinearOrder K] [Zero K] [One K] [Neg K]
    (z : (Fin s → K) × K) : (Fin s → K) × K :=
  (fun i => max (-1) (min 1 (z.1 i)), max 0 (min 1 z.2))

private theorem clip_box (z : (Fin s → ℚ) × ℚ) : Box (clip z).1 (clip z).2 := by
  refine ⟨fun i => abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Equality on rational points of the compact box determines the real
homogeneous function everywhere on that box, including all boundary faces. -/
theorem real_box_determined (F G : Finset (Piece s)) (hf : F.Nonempty) (hg : G.Nonempty)
    (same : ∀ x t, Box x t → value F hf x t = value G hg x t)
    (x : Fin s → ℝ) (t : ℝ) (hx : ∀ i, |x i| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    realValue F hf (x,t) = realValue G hg (x,t) := by
  have dense : DenseRange (@embed s) := (DenseRange.piMap (fun _ : Fin s =>
    (Rat.denseRange_cast : DenseRange (fun q : ℚ => (q : ℝ))))).prodMap Rat.denseRange_cast
  have continuous_clip : Continuous (@clip s ℝ _ _ _ _) := by unfold clip; fun_prop
  have equal : realValue F hf ∘ clip = realValue G hg ∘ clip := by
    apply dense.equalizer ((continuous_real_value F hf).comp continuous_clip)
      ((continuous_real_value G hg).comp continuous_clip)
    funext z
    have agrees := congrArg (fun v : ℚ => (v : ℝ)) (same _ _ (clip_box z))
    change (value F hf (clip z).1 (clip z).2 : ℝ) = (value G hg (clip z).1 (clip z).2 : ℝ) at agrees
    rw [cast_value F hf (clip z), cast_value G hg (clip z)] at agrees
    simpa [Function.comp_def, clip, embed, Rat.cast_max, Rat.cast_min] using agrees
  have fixed : clip (x,t) = (x,t) := by
    ext i
    · have xi := abs_le.mp (hx i)
      simp [clip, min_eq_right xi.2, max_eq_right xi.1]
    · simp [clip, min_eq_right ht', max_eq_right ht]
  simpa only [Function.comp_apply, fixed] using congrFun equal (x,t)

private theorem real_perspective (F : Finset (Piece s)) (hf : F.Nonempty) (x : Fin s → ℝ)
    {t : ℝ} (ht : 0 < t) :
    realValue F hf (x,t) = t * realValue F hf (fun i => x i / t, 1) := by
  let v (p : Piece s) := (∑ i, (p.slope i : ℝ) * (x i / t)) - (p.intercept : ℝ) * 1
  calc
    _ = F.sup' hf (fun p => t * v p) := by
      apply Finset.sup'_congr hf rfl
      intro p _
      have scaled : t * (∑ i, (p.slope i : ℝ) * (x i/t)) = ∑ i, (p.slope i : ℝ) * x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        field_simp
      simp only [v, mul_one, mul_sub, scaled, mul_comm t (p.intercept : ℝ)]
    _ = _ := (Finset.comp_sup'_eq_sup'_comp hf (f := v) (fun u : ℝ => t*u)
      (fun a b => (show Monotone (fun z : ℝ => t*z) from fun _ _ h =>
        mul_le_mul_of_nonneg_left h ht.le).map_sup a b)).symm

/-- Conversely, equality of the original affine maxima at every rational
query determines the real perspective at every nonnegative scale. -/
theorem global_determines_homogeneous (F G : Finset (Piece s)) (hf : F.Nonempty) (hg : G.Nonempty)
    (same : ∀ q, value F hf q 1 = value G hg q 1) (x : Fin s → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    realValue F hf (x,t) = realValue G hg (x,t) := by
  let f := fun q : Fin s → ℝ => realValue F hf (q,1)
  let g := fun q : Fin s → ℝ => realValue G hg (q,1)
  have dense : DenseRange (fun v : Fin s → ℚ => fun i => (v i : ℝ)) :=
    DenseRange.piMap (fun _ : Fin s => Rat.denseRange_cast)
  have eq : f = g := by
    apply dense.equalizer ((continuous_real_value F hf).comp (continuous_id.prodMk continuous_const))
      ((continuous_real_value G hg).comp (continuous_id.prodMk continuous_const))
    funext q
    have sample : (value F hf q 1 : ℝ) = (value G hg q 1 : ℝ) := congrArg (fun v : ℚ => (v : ℝ)) (same q)
    rw [cast_value F hf (q,1), cast_value G hg (q,1)] at sample
    simpa [f, g, embed, Function.comp_def] using sample
  have positive : Set.Ioi (0 : ℝ) ⊆ {u | realValue F hf (x,u) = realValue G hg (x,u)} := by
    intro u hu
    change realValue F hf (x,u) = realValue G hg (x,u)
    rw [real_perspective F hf x hu, real_perspective G hg x hu]
    exact congrArg (fun z => u*z) (congrFun eq _)
  have closed : IsClosed {u : ℝ | realValue F hf (x,u) = realValue G hg (x,u)} :=
    isClosed_eq ((continuous_real_value F hf).comp (continuous_const.prodMk continuous_id))
      ((continuous_real_value G hg).comp (continuous_const.prodMk continuous_id))
  exact closure_minimal positive closed (by simpa [closure_Ioi] using ht)

def realAffine (p : Piece s) (x : Fin s → ℝ) : ℝ := (∑ i, (p.slope i : ℝ) * x i) - p.intercept

private theorem strict_cast (p z : Piece s) (q : Fin s → ℚ) :
    realAffine z (fun i => (q i : ℝ)) < realAffine p (fun i => (q i : ℝ)) ↔
      score z q 1 < score p q 1 := by
  unfold realAffine score direction
  simp only [mul_one]
  norm_cast

/-- Strict separation from finitely many competitors is an open condition.
A real unique-maximum witness always yields a rational one. -/
theorem essential_iff_real (F : Finset (Piece s)) (p : Piece s) :
    Essential F p ↔ ∃ x : Fin s → ℝ, ∀ z ∈ F, z ≠ p → realAffine z x < realAffine p x := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨fun i => (q i : ℝ), fun z hz ne => (strict_cast p z q).2 (hq z hz ne)⟩
  · rintro ⟨x, hx⟩
    let U (z : Piece s) := {v : Fin s → ℝ | realAffine z v < realAffine p v}
    have openU : IsOpen (⋂ z ∈ F.erase p, U z) :=
      isOpen_biInter_finset fun z _ => isOpen_lt
        (show Continuous (realAffine z) by unfold realAffine; fun_prop)
        (show Continuous (realAffine p) by unfold realAffine; fun_prop)
    have good : x ∈ ⋂ z ∈ F.erase p, U z := by
      simp only [Set.mem_iInter]
      intro z hz
      exact hx z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1
    have dense : DenseRange (fun v : Fin s → ℚ => fun i => (v i : ℝ)) :=
      DenseRange.piMap (fun _ : Fin s => Rat.denseRange_cast)
    obtain ⟨q, hq⟩ := dense.exists_mem_open openU ⟨x, good⟩
    simp only [Set.mem_iInter] at hq
    exact ⟨q, fun z hz ne => (strict_cast p z q).1 (hq z (Finset.mem_erase.mpr ⟨ne,hz⟩))⟩

/-- A unit scale can select the wrong direction even for two normalized
simplex slopes with intercepts in the unit interval. -/
theorem large_scale_counterexample :
    let p : Piece 2 := ⟨![1,0], 1⟩
    let z : Piece 2 := ⟨![0,1], 0⟩
    let x : Fin 2 → ℚ := ![1/8,0]
    Active {p,z} z x 1 ∧ ¬ Active {p,z} z x 0 := by
  norm_num [Active, score, direction, Fin.sum_univ_two, Finset.forall_mem_insert]

/-- A finite-query oracle returning an arbitrary maximizer can select the
midpoint of two simplex slopes at a tie. This form has no unique-max witness. -/
theorem active_nonessential :
    let l : Piece 2 := ⟨![1,0], 0⟩
    let r : Piece 2 := ⟨![0,1], 0⟩
    let m : Piece 2 := ⟨![1/2,1/2], 0⟩
    Active {l,r,m} m (fun _ => 0) 1 ∧ ¬ Essential {l,r,m} m := by
  dsimp only
  constructor
  · simp [Active, score, direction]
  · rintro ⟨q, h⟩
    have left := h ⟨![1,0], 0⟩ (Finset.mem_insert_self _ _) (by
      intro he
      have a := congrArg (fun v : Piece 2 => v.slope 0) he
      norm_num at a)
    have right := h ⟨![0,1], 0⟩ (by simp) (by
      intro he
      have a := congrArg (fun v : Piece 2 => v.slope 0) he
      norm_num at a)
    norm_num [score, direction, Fin.sum_univ_two] at left right
    linarith

/-- An attaining word carries its original multiplicities and its rate per
letter. The underlying matrix rate is an explicit argument. -/
def wordPiece (rate : List (Fin s) → ℚ) (w : List (Fin s)) : Piece s :=
  ⟨fun i => (w.count i : ℚ) / w.length, rate w / w.length⟩

private theorem sum_counts (w : List (Fin s)) : ∑ i : Fin s, w.count i = w.length := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp [List.count_cons, Finset.sum_add_distrib, ih]

/-- The denominator and simplex conditions follow from the letters of the
submitted words. The intercept bound applies to the rate before division by length. -/
theorem word_family_bounds (W : Finset (List (Fin s))) (rate : List (Fin s) → ℚ)
    {H : ℕ} {B : ℚ} (hB : 0 ≤ B) (hw : ∀ w ∈ W,
      0 < w.length ∧ w.length ≤ H ∧ |rate w| ≤ B * w.length) :
    Bounds (W.image (wordPiece rate)) H B := by
  refine ⟨hB, ?_, ?_, ?_⟩
  · rintro _ hp
    obtain ⟨w, hw', rfl⟩ := Finset.mem_image.mp hp
    have pos : (0 : ℚ) < w.length := by exact_mod_cast (hw w hw').1
    refine ⟨fun i => div_nonneg (by positivity) pos.le, ?_⟩
    change (∑ i : Fin s, (w.count i : ℚ) / w.length) = 1
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_counts, div_self pos.ne']
  · rintro _ hp
    obtain ⟨w, hw', rfl⟩ := Finset.mem_image.mp hp
    apply le_trans _ (hw w hw').2.1
    apply Nat.le_of_dvd (hw w hw').1
    apply Finset.lcm_dvd
    intro i _
    change (((w.count i : ℚ) / w.length).den) ∣ w.length
    have hd := Rat.den_dvd (w.count i : ℤ) (w.length : ℤ)
    simpa [Rat.divInt_eq_div, Int.natCast_dvd_natCast] using hd
  · rintro _ hp
    obtain ⟨w, hw', rfl⟩ := Finset.mem_image.mp hp
    have pos : (0 : ℚ) < w.length := by exact_mod_cast (hw w hw').1
    change |rate w / w.length| ≤ B
    rw [abs_div, abs_of_pos pos]
    exact (div_le_iff₀ pos).2 (hw w hw').2.2

/-- The same selected word supplies the boundary value and essential form.
The two finite-query properties must be proved for the actual source oracle. -/
theorem word_oracle (W : Finset (List (Fin s))) (hw0 : W.Nonempty) (rate : List (Fin s) → ℚ)
    {H : ℕ} {B : ℚ} (hB : 0 ≤ B)
    (bounds : ∀ w ∈ W, 0 < w.length ∧ w.length ≤ H ∧ |rate w| ≤ B * w.length)
    (chooseWord : (Fin s → ℚ) → List (Fin s))
    (checked : ∀ q, chooseWord q ∈ W ∧
      Active (W.image (wordPiece rate)) (wordPiece rate (chooseWord q)) q 1 ∧
      Essential (W.image (wordPiece rate)) (wordPiece rate (chooseWord q)))
    (x : Fin s → ℚ) {t : ℚ} (ht : 0 ≤ t) :
    let w := chooseWord (query H B x t)
    w ∈ W ∧ Active (W.image (wordPiece rate)) (wordPiece rate w) x t ∧
      Essential (W.image (wordPiece rate)) (wordPiece rate w) ∧
      value (W.image (wordPiece rate)) (hw0.image (wordPiece rate)) x t =
        direction (fun i => (w.count i : ℚ) / w.length) x -
        (rate w / w.length) * t := by
  let oracle : Oracle (W.image (wordPiece rate)) :=
    ⟨fun q => wordPiece rate (chooseWord q), fun q => (checked q).2.1, fun q => (checked q).2.2⟩
  exact ⟨(checked _).1, homogeneous_oracle (hw0.image _) (word_family_bounds W rate hB bounds) oracle x ht⟩

end SpectralCertificates.HomogeneousOracle
