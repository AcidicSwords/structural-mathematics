import Mathlib

/-! Finite supported interfaces. The types of indices are the actual allowed
states at each boundary. Restricting an ambient system to them requires a
separate support proof. Matrices act on terminal columns from the left. -/

open scoped BigOperators
open Matrix

namespace SpectralCertificates.ConditionalBoundary

variable {R I J K A B C D : Type*}

section Transport

variable [Semiring R]

/-- The deterministic encoding regarded as a semiring matrix. -/
def pin (S : Type*) [Semiring S] [DecidableEq B] (t : J → B) : Matrix J B S :=
  fun j b => if t j = b then 1 else 0

theorem pin_apply_left [Fintype B] [DecidableEq B] (t : J → B) (L : Matrix B C R)
    (j : J) (c : C) : (pin R t * L) j c = L (t j) c := by
  classical
  simp [Matrix.mul_apply, pin, ite_mul]

theorem class_sum [Fintype J] [DecidableEq B] (M : Matrix I J R) (t : J → B)
    (i : I) (b : B) : (M * pin R t) i b = ∑ j, if t j = b then M i j else 0 := by
  simp only [Matrix.mul_apply, pin, mul_ite, mul_one, mul_zero]

/-- The middle boundary is integrated once. No commutativity of scalar
multiplication or positivity is needed. -/
theorem glue [Fintype J] [Fintype K] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (s : I → A) (t : J → B) (u : K → C)
    (M : Matrix I J R) (N : Matrix J K R) (L : Matrix A B R) (V : Matrix B C R)
    (hM : M * pin R t = pin R s * L) (hN : N * pin R u = pin R t * V) :
    (M * N) * pin R u = pin R s * (L * V) := by
  calc
    (M * N) * pin R u = M * (N * pin R u) := Matrix.mul_assoc _ _ _
    _ = M * (pin R t * V) := by rw [hN]
    _ = (M * pin R t) * V := (Matrix.mul_assoc _ _ _).symm
    _ = (pin R s * L) * V := by rw [hM]
    _ = pin R s * (L * V) := Matrix.mul_assoc _ _ _

/-- Pinning all output classes is a complete test on all source states.
The unique retained matrix uses only attained source names. -/
theorem unique_response_iff [Fintype J] [Fintype A] [DecidableEq A] [DecidableEq B]
    (s : I → A) (t : J → B) (M : Matrix I J R) (hs : Function.Surjective s) :
    (∃! L : Matrix A B R, M * pin R t = pin R s * L) ↔
      ∀ i j, s i = s j → ∀ b, (M * pin R t) i b = (M * pin R t) j b := by
  classical
  constructor
  · rintro ⟨L, hL, _⟩ i j hij b
    simp only [hL, pin_apply_left, hij]
  · intro rows
    let rep (a : A) := (hs a).choose
    have hrep (a : A) : s (rep a) = a := (hs a).choose_spec
    let L : Matrix A B R := fun a b => (M * pin R t) (rep a) b
    refine ⟨L, ?_, ?_⟩
    · ext i b
      rw [pin_apply_left]
      exact rows i (rep (s i)) (hrep (s i)).symm b
    · intro V hV
      ext a b
      change V a b = (M * pin R t) (rep a) b
      rw [hV, pin_apply_left, hrep]

/-- Any encoding that admits a retained matrix maps onto the attained
row responses. This form also applies to infinite input types. -/
theorem response_factor (row : I → D) (s : I → A) (hs : Function.Surjective s)
    (stable : ∀ i j, s i = s j → row i = row j) :
    ∃! f : A → Set.range row, (∀ i, (f (s i)).val = row i) ∧ Function.Surjective f := by
  classical
  let rep (a : A) := (hs a).choose
  have hrep (a : A) : s (rep a) = a := (hs a).choose_spec
  refine ⟨fun a => ⟨row (rep a), rep a, rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact stable _ _ (hrep (s i))
  · rintro ⟨v, i, hi⟩
    exact ⟨s i, Subtype.ext ((stable _ _ (hrep (s i))).trans hi)⟩
  · rintro f ⟨hf, _⟩
    funext a
    apply Subtype.ext
    simpa only [hrep] using hf (rep a)

end Transport

section Budgets

variable [Fintype I] [Fintype J]

/-- Every component of a fixed nonnegative zero budget vanishes. -/
theorem zero_budget (e : I → ℝ) (he : ∀ i, 0 ≤ e i) :
    ∑ i, e i = 0 ↔ ∀ i, e i = 0 := by
  simpa using Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun i _ => he i)

omit [Fintype J] in
/-- Orthogonality of the affine lift leaves a complete residual Gram matrix. -/
theorem gram_budget (a H : Matrix I J ℝ) (G : Matrix J J ℝ)
    (orth : a.transpose * H = 0) (total : (a + H).transpose * (a + H) = G) :
    H.transpose * H = G - a.transpose * a := by
  have other : H.transpose * a = 0 := by
    simpa using congrArg Matrix.transpose orth
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    orth, other, add_zero, zero_add] at total
  rw [← total]
  abel

/-- If a Gram contrast has zero energy, every individual row agrees with
the affine lift on that contrast. -/
theorem zero_signature (a H : Matrix I J ℝ) (v : J → ℝ)
    (zero : dotProduct v ((H.transpose * H).mulVec v) = 0) :
    (a + H).mulVec v = a.mulVec v := by
  have sq : ∑ i, (H.mulVec v i) ^ 2 = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at zero
    simpa only [pow_two, dotProduct] using zero
  have vanish := (zero_budget (fun i => (H.mulVec v i)^2) (fun _ => sq_nonneg _)).mp sq
  have hv : H.mulVec v = 0 := by
    funext i
    have hi := vanish i
    exact pow_eq_zero hi
  rw [Matrix.add_mulVec, hv, add_zero]

/-- Nonnegative probability rows whose total squared norm equals the
number of rows have only Boolean entries. -/
theorem categorical_terminal (X : Matrix I J ℝ) (pos : ∀ i j, 0 ≤ X i j)
    (rows : ∀ i, ∑ j, X i j = 1)
    (energy : ∑ i, ∑ j, (X i j)^2 = Fintype.card I) :
    ∀ i j, X i j = 0 ∨ X i j = 1 := by
  classical
  have upper (i : I) (j : J) : X i j ≤ 1 := by
    rw [← rows i]
    exact Finset.single_le_sum (fun k _ => pos i k) (Finset.mem_univ j)
  have nn (i : I) (j : J) : 0 ≤ X i j - (X i j)^2 := by
    nlinarith [mul_nonneg (pos i j) (sub_nonneg.mpr (upper i j))]
  have total : ∑ i, ∑ j, (X i j - (X i j)^2) = 0 := by
    simp_rw [Finset.sum_sub_distrib, rows]
    rw [energy]
    simp
  have first := (zero_budget _ (fun i => Finset.sum_nonneg (fun j _ => nn i j))).mp total
  intro i j
  have last := (zero_budget _ (nn i)).mp (first i) j
  have hprod : X i j * (1 - X i j) = 0 := by nlinarith only [last]
  rcases mul_eq_zero.mp hprod with hz | ho
  · exact Or.inl hz
  · exact Or.inr (by linarith)

end Budgets

section Categorical

variable [Fintype I] [Fintype J] [DecidableEq J]

/-- First moments and the full categorical Gram recover the row sums.
The compatibility equation for row sums need not be supplied. -/
theorem categorical_gram_iff (X : Matrix I J ℝ) (c : J → ℝ)
    (count : ∀ j, ∑ i, X i j = c j) (total : ∑ j, c j = Fintype.card I) :
    (∃ lab : I → J, X = pin ℝ lab) ↔
      (∀ i j, 0 ≤ X i j) ∧ X.transpose * X = Matrix.diagonal c := by
  classical
  constructor
  · rintro ⟨lab, rfl⟩
    constructor
    · intro i j
      simp only [pin]
      split <;> norm_num
    · ext j k
      by_cases h : j = k
      · subst k
        rw [Matrix.diagonal_apply_eq, Matrix.mul_apply, ← count j]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hij : lab i = j <;> simp [pin, hij]
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, pin, Matrix.diagonal_apply_ne _ h]
        apply Finset.sum_eq_zero
        intro i _
        by_cases a : lab i = j
        · simp [a, h]
        · simp [a]
  · rintro ⟨pos, gram⟩
    let ones : J → ℝ := fun _ => 1
    let y := X.mulVec ones
    have sy : ∑ i, y i = (Fintype.card I : ℝ) := by
      simp only [y, Matrix.mulVec, dotProduct, ones, mul_one]
      rw [Finset.sum_comm]
      simpa only [count] using total
    have ey : ∑ i, (y i)^2 = (Fintype.card I : ℝ) := by
      calc
        ∑ i, (y i)^2 = dotProduct ones ((X.transpose * X).mulVec ones) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simp only [y, pow_two, dotProduct]
        _ = _ := by simpa [gram, ones, dotProduct, Matrix.mulVec_diagonal] using total
    have variance : ∑ i, (y i - 1)^2 = 0 := by
      have expand (u : ℝ) : (u - 1)^2 = u^2 - 2*u + 1 := by ring
      simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ey, sy]
      simp
      ring
    have each := (zero_budget _ (fun i => sq_nonneg (y i - 1))).mp variance
    have rows (i : I) : ∑ j, X i j = 1 := by
      have hi : y i - 1 = 0 := pow_eq_zero (each i)
      simpa only [y, ones, Matrix.mulVec, dotProduct, mul_one] using sub_eq_zero.mp hi
    have squares : ∑ i, ∑ j, (X i j)^2 = Fintype.card I := by
      rw [Finset.sum_comm, ← total]
      apply Finset.sum_congr rfl
      intro j _
      have entry := congrArg (fun Z : Matrix J J ℝ => Z j j) gram
      simpa [Matrix.mul_apply, pow_two] using entry
    have binary := categorical_terminal X pos rows squares
    have exists_one (i : I) : ∃ j, X i j = 1 := by
      by_contra no
      have zero (j : J) := (binary i j).resolve_right (fun hj => no ⟨j, hj⟩)
      simpa [zero] using rows i
    choose lab present using exists_one
    refine ⟨lab, ?_⟩
    ext i j
    by_cases eq : lab i = j
    · simpa [pin, ← eq] using present i
    · have rest := Finset.sum_erase_add (s := Finset.univ) (f := X i) (Finset.mem_univ (lab i))
      rw [present, rows] at rest
      have zsum : ∑ k ∈ Finset.univ.erase (lab i), X i k = 0 := by linarith
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => pos i k)).mp zsum
      simpa [pin, eq] using hz j (Finset.mem_erase.mpr ⟨Ne.symm eq, Finset.mem_univ _⟩)

/-- A normal affine lift certified by a row-space factor gives an exact
frame characterization, even with redundant equations. -/
theorem affine_frame_iff [Fintype K] (F : Matrix K I ℝ) (T : Matrix K J ℝ)
    (W : Matrix K J ℝ) (a X : Matrix I J ℝ) (c : J → ℝ) (k : K)
    (normal : a = F.transpose * W) (lift : F * a = T)
    (ones : ∀ i, F k i = 1) (counts : ∀ j, T k j = c j)
    (total : ∑ j, c j = Fintype.card I) :
    (F * X = T ∧ ∃ lab : I → J, X = pin ℝ lab) ↔
      F * (X - a) = 0 ∧ (∀ i j, 0 ≤ X i j) ∧
      (X - a).transpose * (X - a) = Matrix.diagonal c - a.transpose * a := by
  have hidden : F * (X - a) = 0 ↔ F * X = T := by rw [Matrix.mul_sub, lift, sub_eq_zero]
  have count (hx : F * X = T) (j : J) : ∑ i, X i j = c j := by
    have h := congrArg (fun Z : Matrix K J ℝ => Z k j) hx
    simpa [Matrix.mul_apply, ones, counts] using h
  have energy (hK : F * (X - a) = 0) :
      (X - a).transpose * (X - a) = X.transpose * X - a.transpose * a := by
    have cross : a.transpose * (X - a) = 0 := by
      conv_lhs => lhs; rw [normal]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hK, Matrix.mul_zero]
    apply gram_budget a (X-a) _ cross
    have split : a + (X - a) = X := by abel
    rw [split]
  constructor
  · rintro ⟨hx, lab⟩
    obtain ⟨nonneg, gram⟩ := (categorical_gram_iff X c (count hx) total).mp lab
    exact ⟨hidden.mpr hx, nonneg, (energy (hidden.mpr hx)).trans (by rw [gram])⟩
  · rintro ⟨hK, nonneg, budget⟩
    have gram := sub_left_inj.mp ((energy hK).symm.trans budget)
    exact ⟨hidden.mp hK, (categorical_gram_iff X c (count (hidden.mp hK)) total).mpr ⟨nonneg, gram⟩⟩

end Categorical

section Robust

variable [Fintype I] [Fintype B]

/-- A mixed list of source/event tests lower-bounds the worst loss of every
common output distribution. The inequalities on G are the two finite
checks needed for a matching upper and lower certificate. -/
theorem mixed_bound (G : I → B → ℝ) (w : I → ℝ) (q : B → ℝ)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (hq : ∀ b, 0 ≤ q b) (sq : ∑ b, q b = 1)
    (lo hi : ℝ) (cols : ∀ b, lo ≤ ∑ i, w i * G i b)
    (rows : ∀ i, ∑ b, q b * G i b ≤ hi) : lo ≤ hi := by
  calc
    lo = ∑ b, q b * lo := by rw [← Finset.sum_mul, sq, one_mul]
    _ ≤ ∑ b, q b * ∑ i, w i * G i b :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (cols b) (hq b)
    _ = ∑ i, w i * ∑ b, q b * G i b := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
    _ ≤ ∑ i, w i * hi :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (rows i) (hw i)
    _ = hi := by rw [← Finset.sum_mul, sw, one_mul]

/-- Attainable centers meeting every oriented detector floor for one source. -/
def centerCell {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E)
    (test : D → E →ₗ[ℝ] ℝ) (floor : D → ℝ) : Set E :=
  {z | z ∈ P ∧ ∀ f, floor f ≤ test f z}

theorem centerCell_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}
    (hP : Convex ℝ P) (test : D → E →ₗ[ℝ] ℝ) (floor : D → ℝ) :
    Convex ℝ (centerCell P test floor) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hP hx.1 hy.1 ha hb hab, fun f => ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  calc
    floor f = a * floor f + b * floor f := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx.2 f) ha)
      (mul_le_mul_of_nonneg_left (hy.2 f) hb)

omit [Fintype I] in
/-- An infeasible shared center has a source obstruction of size at most
one plus the dimension of the supplied observation coordinates. -/
theorem small_obstruction {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex ℝ P) (test : D → E →ₗ[ℝ] ℝ) (floor : I → D → ℝ)
    (U : Finset I) (bad : ¬ (⋂ i ∈ U, centerCell P test (floor i)).Nonempty) :
    ∃ V ⊆ U, V.card ≤ Module.finrank ℝ E + 1 ∧
      ¬ (⋂ i ∈ V, centerCell P test (floor i)).Nonempty := by
  classical
  by_contra! good
  apply bad
  exact Convex.helly_theorem' (𝕜 := ℝ) (fun i _ => centerCell_convex hP test (floor i)) good

/-- Distinct deterministic outputs force a simplex lower bound on any
single shared row. The uniform row attains it. -/
theorem simplex_lower (q : B → ℝ) (mass : ∑ b, q b = 1) (err : ℝ)
    (pinned : ∀ b, 1 - q b ≤ err) :
    (Fintype.card B : ℝ) * (1 - err) ≤ 1 := by
  calc
    (Fintype.card B : ℝ) * (1 - err) = ∑ _ : B, (1 - err) := by simp [mul_sub]
    _ ≤ ∑ b, q b := Finset.sum_le_sum fun b _ => by linarith [pinned b]
    _ = 1 := mass

end Robust

/-- If an outside continuation may pin a specific center, all its yes/no
readings recover the entire feasible set. -/
theorem pin_centers_iff {E : Type*} (S T : Set E) :
    (∀ z : E, (S ∩ {z}).Nonempty ↔ (T ∩ {z}).Nonempty) ↔ S = T := by
  simp only [Set.inter_singleton_nonempty]
  exact Set.ext_iff.symm

/-- The point (j, j²-1) violates precisely the j-th integer-indexed
tangent halfspace. These integer evaluations also hold in the real plane. -/
theorem facet_pin (j k : ℤ) : 2 * k * j - k^2 ≤ j^2 - 1 ↔ k ≠ j := by
  constructor
  · rintro h rfl
    nlinarith
  · intro h
    have pos : 0 < (k - j)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    have one : 1 ≤ (k - j)^2 := by omega
    nlinarith

/-- One subfamily controls every ordered tolerance at once. Each source
constraint may have its own monotone family of convex feasible centers.
The sets may be open or empty. -/
theorem uniform_core {E G : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [LinearOrder G] (U : Finset I) (cell : I → G → Set E)
    (conv : ∀ i g, Convex ℝ (cell i g)) (grow : ∀ i, Monotone (cell i)) :
    ∃ V ⊆ U, V.card ≤ Module.finrank ℝ E + 1 ∧ ∀ g : G,
      (⋂ i ∈ U, cell i g).Nonempty ↔ (⋂ i ∈ V, cell i g).Nonempty := by
  classical
  let spectrum (V : Finset I) : UpperSet G :=
    ⟨{g | (⋂ i ∈ V, cell i g).Nonempty}, by
      intro a b hab
      rintro ⟨z, hz⟩
      exact ⟨z, Set.mem_iInter₂.mpr fun i hi =>
        grow i hab (Set.mem_iInter₂.mp hz i hi)⟩⟩
  let candidates := U.powerset.filter fun V => V.card ≤ Module.finrank ℝ E + 1
  have member (V : Finset I) : V ∈ candidates ↔ V ⊆ U ∧ V.card ≤ Module.finrank ℝ E + 1 := by
    simp [candidates]
  have nonempty : candidates.Nonempty := ⟨∅, (member _).mpr (by simp)⟩
  obtain ⟨V, hV, tight⟩ := Finset.exists_max_image candidates spectrum nonempty
  obtain ⟨hVU, dim⟩ := (member V).mp hV
  refine ⟨V, hVU, dim, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Set.mem_iInter₂.mpr fun i hi => Set.mem_iInter₂.mp hz i (hVU hi)⟩
  · intro accepted
    apply Convex.helly_theorem' (𝕜 := ℝ) (fun i _ => conv i g)
    intro T hT bound
    have nested : spectrum T ≤ spectrum V := tight T ((member T).mpr ⟨hT, bound⟩)
    exact nested accepted

/-- One fixed set of named affine inequalities prices all real tolerances
on a nonempty convex attainable-center set, including empty test menus. -/
theorem detector_core {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex ℝ P) (actual : P.Nonempty) (U : Finset I)
    (test : I → E →ₗ[ℝ] ℝ) (target : I → ℝ) :
    ∃ V ⊆ U, V.card ≤ Module.finrank ℝ E + 1 ∧ ∀ e : ℝ,
      (∃ z ∈ P, ∀ i ∈ U, target i - test i z ≤ e) ↔
      (∃ z ∈ P, ∀ i ∈ V, target i - test i z ≤ e) := by
  let sets (i : I) (e : ℝ) := centerCell P (fun _ : Unit => test i) (fun _ => target i - e)
  have increasing (i : I) : Monotone (sets i) := by
    intro a b hab z hz
    exact ⟨hz.1, fun _ => (sub_le_sub_left hab _).trans (hz.2 ())⟩
  obtain ⟨V, sub, size, same⟩ := uniform_core U sets
    (fun i e => centerCell_convex hP (fun _ : Unit => test i) (fun _ => target i - e)) increasing
  have meaning (S : Finset I) (e : ℝ) :
      (⋂ i ∈ S, sets i e).Nonempty ↔ ∃ z ∈ P, ∀ i ∈ S, target i - test i z ≤ e := by
    constructor
    · rintro ⟨z, hz⟩
      rcases S.eq_empty_or_nonempty with h | ⟨j, hj⟩
      · obtain ⟨y, hy⟩ := actual
        exact ⟨y, hy, by simp [h]⟩
      · have mem := Set.mem_iInter₂.mp hz
        refine ⟨z, (mem j hj).1, fun i hi => ?_⟩
        have h : target i - e ≤ test i z := (mem i hi).2 ()
        linarith
    · rintro ⟨z, hz, all⟩
      refine ⟨z, Set.mem_iInter₂.mpr (fun i hi => ⟨hz, fun _ => ?_⟩)⟩
      change target i - e ≤ test i z
      linarith [all i hi]
  exact ⟨V, sub, size, fun e => (meaning U e).symm.trans ((same e).trans (meaning V e))⟩

/-- A fixed subfamily for finitely many ordered detector contracts. This
also applies to a grade poset presented by a finite cover by chains. -/
theorem simultaneous_core {H : Type*} [Fintype H] {E G : H → Type*}
    [∀ h, AddCommGroup (E h)] [∀ h, Module ℝ (E h)] [∀ h, FiniteDimensional ℝ (E h)]
    [∀ h, LinearOrder (G h)] (U : Finset I) (cell : (h : H) → I → G h → Set (E h))
    (conv : ∀ h i g, Convex ℝ (cell h i g)) (grow : ∀ h i, Monotone (cell h i)) :
    ∃ V ⊆ U, V.card ≤ ∑ h, (Module.finrank ℝ (E h) + 1) ∧ ∀ h (g : G h),
      (⋂ i ∈ U, cell h i g).Nonempty ↔ (⋂ i ∈ V, cell h i g).Nonempty := by
  classical
  choose part inside bound same using fun h => uniform_core U (cell h) (conv h) (grow h)
  let V := Finset.univ.biUnion part
  have hVU : V ⊆ U := by
    intro i hi
    obtain ⟨h, _, mem⟩ := Finset.mem_biUnion.mp hi
    exact inside h mem
  have hUV (h : H) : part h ⊆ V := fun _ hi =>
    Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ _, hi⟩
  refine ⟨V, hVU, ?_, fun h g => ⟨?_, ?_⟩⟩
  · calc
      V.card ≤ ∑ h, (part h).card := Finset.card_biUnion_le
      _ ≤ ∑ h, (Module.finrank ℝ (E h) + 1) := Finset.sum_le_sum fun h _ => bound h
  · rintro ⟨z, hz⟩
    exact ⟨z, Set.mem_iInter₂.mpr fun i hi => Set.mem_iInter₂.mp hz i (hVU hi)⟩
  · rintro ⟨z, hz⟩
    exact (same h g).mpr ⟨z, Set.mem_iInter₂.mpr fun i hi =>
      Set.mem_iInter₂.mp hz i (hUV h hi)⟩

/-- Finite game alternative. If no distribution on the actual output
columns meets the tolerance in every test row, a probability mixture of
actual test rows beats the tolerance on every pure output column. -/
theorem game_alternative [Fintype I] [Fintype B] [Nonempty B] (G : I → B → ℝ) (e : ℝ) :
    (¬ ∃ q ∈ stdSimplex ℝ B, ∀ i, ∑ b, q b * G i b ≤ e) ↔
      ∃ w ∈ stdSimplex ℝ I, ∀ b, e < ∑ i, w i * G i b := by
  classical
  constructor
  · intro refused
    let M : (B → ℝ) →ₗ[ℝ] (I → ℝ) :=
      { toFun := fun q i => ∑ b, q b * G i b
        map_add' := by intro x y; funext i; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intro c x; funext i; simp [Finset.mul_sum, mul_assoc] }
    let cap : I → ℝ := fun _ => e
    have sep : Disjoint (Set.Iic cap) (M '' stdSimplex ℝ B) := by
      apply Set.disjoint_left.mpr
      rintro z hz ⟨q, hq, rfl⟩
      exact refused ⟨q, hq, hz⟩
    obtain ⟨f, l, u, below, gap, above⟩ := geometric_hahn_banach_closed_compact
      (convex_Iic cap) isClosed_Iic ((convex_stdSimplex ℝ B).linear_image M)
      ((isCompact_stdSimplex B).image M.continuous_on_pi) sep
    let unit (i : I) : I → ℝ := Pi.single i 1
    let a (i : I) := f (unit i)
    have repr (x : I → ℝ) : f x = ∑ i, x i * a i := by
      have hx : x = ∑ i, x i • unit i := by
        funext j
        simp [unit, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
      calc
        f x = f (∑ i, x i • unit i) := congrArg f hx
        _ = _ := by simp [a]
    have caplt : f cap < l := below cap (fun _ => le_rfl)
    have pos (i : I) : 0 ≤ a i := by
      by_contra! neg
      let c := (l - f cap) / (-a i)
      have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr caplt.le) (neg_pos.mpr neg).le
      have hm : cap - c • unit i ∈ Set.Iic cap := by
        intro j
        change cap j - c * unit i j ≤ cap j
        have hu : 0 ≤ unit i j := by simp [unit, Pi.single_apply]; split <;> norm_num
        linarith [mul_nonneg hc hu]
      have hlt := below _ hm
      rw [map_sub, map_smul, smul_eq_mul] at hlt
      change f cap - c * a i < l at hlt
      have hn : c * (-a i) = l - f cap := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr neg))
      linarith
    have strict (b : B) : e * ∑ i, a i < ∑ i, a i * G i b := by
      have hp : (fun i => G i b) ∈ M '' stdSimplex ℝ B := by
        refine ⟨Pi.single b 1, single_mem_stdSimplex ℝ b, ?_⟩
        funext i
        simp [M, Pi.single_apply, ite_mul]
      calc
        e * ∑ i, a i = f cap := by rw [repr, Finset.mul_sum]
        _ < f (fun i => G i b) := caplt.trans (gap.trans (above _ hp))
        _ = _ := by rw [repr]; apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
    have mass : 0 < ∑ i, a i := by
      have nonneg := Finset.sum_nonneg (s := Finset.univ) (fun i _ => pos i)
      refine lt_of_le_of_ne nonneg (fun h => ?_)
      have vanish := (zero_budget a pos).mp h.symm
      simpa [vanish] using strict (Classical.arbitrary B)
    refine ⟨fun i => a i / ∑ j, a j, ⟨fun i => div_nonneg (pos i) mass.le, ?_⟩, ?_⟩
    · rw [← Finset.sum_div, div_self mass.ne']
    · intro b
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      exact (lt_div_iff₀ mass).mpr (strict b)
  · rintro ⟨w, hw, hall⟩ ⟨q, hq, upper⟩
    obtain ⟨b, _, least⟩ := Finset.exists_min_image (Finset.univ : Finset B)
      (fun j => ∑ i, w i * G i j) Finset.univ_nonempty
    exact (not_lt_of_ge (mixed_bound G w q hw.1 hw.2 hq.1 hq.2 _ e
      (fun j => least j (Finset.mem_univ _)) upper)) (hall b)

/-- Stochastic averaging transports a downstream uniform error. An additional local
error is measured on the actual pulled-back terminal. -/
theorem propagate [Fintype I] (p x y : I → ℝ) (e d z : ℝ)
    (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (tail : ∀ i, |x i - y i| ≤ e) (step : |∑ i, p i * y i - z| ≤ d) :
    |∑ i, p i * x i - z| ≤ e + d := by
  have bound : |∑ i, p i * x i - ∑ i, p i * y i| ≤ e := by
    calc
      |∑ i, p i * x i - ∑ i, p i * y i| = |∑ i, p i * (x i - y i)| := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ i, |p i * (x i - y i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, p i * e := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (pos i)]
        exact mul_le_mul_of_nonneg_left (tail i) (pos i)
      _ = e := by rw [← Finset.sum_mul, mass, one_mul]
  exact (abs_sub_le (∑ i, p i * x i) (∑ i, p i * y i) z).trans (add_le_add bound step)

/-- A congruence of observed integer responses and a strict size certificate
recover ordinary equality. -/
theorem integer_identity (x y m : ℤ) (multiple : m ∣ x - y)
    (size : (x - y).natAbs < m.natAbs) : x = y :=
  sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs multiple size)

end SpectralCertificates.ConditionalBoundary
