import SpectralCertificates.RationalPolyhedron
import SpectralCertificates.BoundedOrbitLattice
import SpectralCertificates.RamifiedValuation

/-! Exact-length row spaces and rational, source-tagged critical shift inequalities. -/

namespace SpectralCertificates.CriticalRate

open Matrix
open scoped Matrix

section Nilpotence

variable {K α : Type*} [Field K] {d : ℕ} (A : α → Matrix (Fin d) (Fin d) K)

private def advance (V : Submodule K (Fin d → K)) : Submodule K (Fin d → K) :=
  ⨆ a, V.map (A a).vecMulLinear

/-- The row space after exactly n letters, allowing arbitrary initial rows. -/
def exactLayer : ℕ → Submodule K (Fin d → K)
  | 0 => ⊤
  | n+1 => advance A (exactLayer n)

private theorem layer_le (n : ℕ) (U : Submodule K (Fin d → K)) :
    exactLayer A n ≤ U ↔ ∀ (w : List α), w.length = n → ∀ x : Fin d → K,
      x ᵥ* (w.reverse.map A).prod ∈ U := by
  induction n generalizing U with
  | zero =>
    constructor
    · intro h w hw x
      have ww := List.length_eq_zero_iff.mp hw
      subst w
      simpa using h (x := x) Submodule.mem_top
    · intro h x _
      simpa using h [] rfl x
  | succ n ih =>
    simp only [exactLayer, advance, iSup_le_iff, Submodule.map_le_iff_le_comap, ih]
    constructor
    · intro h w hw x
      cases w with
      | nil => simp at hw
      | cons a w =>
        have eq : w.length = n := by simpa using hw
        simpa [Submodule.mem_comap, List.reverse_cons, Matrix.vecMul_vecMul] using h a w eq x
    · intro h a w hw x
      simpa [Submodule.mem_comap, List.reverse_cons, Matrix.vecMul_vecMul] using
        h (a::w) (by simp [hw]) x

private theorem layer_zero (n : ℕ) :
    exactLayer A n = ⊥ ↔ ∀ w : List α, w.length = n → (w.map A).prod = 0 := by
  rw [← le_bot_iff, layer_le]
  constructor
  · intro h w hw
    apply Matrix.ext_of_single_vecMul
    intro i
    simpa using h w.reverse (by simpa using hw) (Pi.single i 1)
  · intro h w hw x
    rw [h w.reverse (by simpa using hw)]
    simp

private theorem descending (n : ℕ) : exactLayer A (n+1) ≤ exactLayer A n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    exact iSup_mono (fun a => Submodule.map_mono (f := (A a).vecMulLinear) ih)

private theorem stationary {n : ℕ} (h : exactLayer A n = exactLayer A (n+1)) (m : ℕ) :
    exactLayer A (n+m) = exactLayer A n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change advance A (exactLayer A (n+m)) = exactLayer A n
    rw [ih]
    exact h.symm

/-- For arbitrary matrices over any field, even with no letters or zero
ambient dimension, eventual joint nilpotence is detected at exactly d. -/
theorem eventual_zero_iff_length_d :
    (∃ N : ℕ, ∀ w : List α, N ≤ w.length → (w.map A).prod = 0) ↔
      (∀ w : List α, w.length = d → (w.map A).prod = 0) := by
  have anti : Antitone (exactLayer A) := antitone_nat_of_succ_le (descending A)
  constructor
  · rintro ⟨N, hn⟩
    have zeroN := (layer_zero A N).2 fun w hw => hn w hw.ge
    apply (layer_zero A d).1
    by_contra nonzero
    have drop (i : ℕ) (hi : i < d) : Module.finrank K (exactLayer A (i+1)) <
        Module.finrank K (exactLayer A i) := by
      apply Submodule.finrank_lt_finrank_of_lt
      refine lt_of_le_of_ne (descending A i) ?_
      intro flat
      have long : exactLayer A (i+N) = exactLayer A i := stationary A flat.symm N
      have van : exactLayer A (i+N) = ⊥ := by
        apply bot_unique
        exact (anti (by omega : N ≤ i+N)).trans_eq zeroN
      exact nonzero (bot_unique ((anti hi.le).trans_eq (long.symm.trans van)))
    have count (i : ℕ) (hi : i ≤ d) : Module.finrank K (exactLayer A i) + i ≤ d := by
      induction i with
      | zero => simp [exactLayer]
      | succ i ih =>
        have lower := drop i (by omega)
        have upper := ih (by omega)
        omega
    have hd := count d le_rfl
    apply nonzero
    exact Submodule.finrank_eq_zero.mp (by omega)
  · intro h
    refine ⟨d, fun w hw => (layer_zero A w.length).1 ?_ w rfl⟩
    exact bot_unique ((anti hw).trans_eq ((layer_zero A d).2 h))

end Nilpotence

section RationalCharts

variable {d s : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℚ
abbrev ShortTag (s d : ℕ) := (Σ n : Fin d, Fin n.val → Fin s) × Fin d
abbrev LongTag (s d : ℕ) := (Fin d → Fin s) × Fin d
abbrev Chart (s d : ℕ) := Fin d → ShortTag s d

def shortWord (j : ShortTag s d) : List (Fin s) := List.ofFn j.1.2
def longWord (j : LongTag s d) : List (Fin s) := List.ofFn j.1

def actual (A : Fin s → Mat d) (w : List (Fin s)) (i : Fin d) : Fin d → ℚ :=
  (w.map A).prod i

def rows (A : Fin s → Mat d) (b : Chart s d) : Mat d := fun i => actual A (shortWord (b i)) (b i).2

def Valid (A : Fin s → Mat d) (b : Chart s d) : Prop := IsUnit (rows A b).det

noncomputable def coordinate (A : Fin s → Mat d) (b : Chart s d) (u : LongTag s d) (j : Fin d) : ℚ :=
  (actual A (longWord u) u.2 ᵥ* (rows A b)⁻¹) j

theorem expansion (A : Fin s → Mat d) (b : Chart s d) (hb : Valid A b) (u : LongTag s d) :
    coordinate A b u ᵥ* rows A b = actual A (longWord u) u.2 := by
  change (_ ᵥ* (rows A b)⁻¹) ᵥ* rows A b = _
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hb, Matrix.vecMul_one]

def total (n : Fin s → ℤ) (w : List (Fin s)) := (w.map n).sum

def shift (D : ℕ) (n : Fin s → ℤ) (t : ℚ) (w : List (Fin s)) : ℚ :=
  t * w.length - (total n w : ℚ) / D

def cut (p D : ℕ) (n : Fin s → ℤ) (u : LongTag s d) (j : ShortTag s d) (c : ℚ) : ℚ :=
  Rat.divInt (total n (longWord u) - total n (shortWord j) - (D : ℤ) * padicValRat p c)
    ((D * (d-j.1.1.val) : ℕ) : ℤ)

private theorem total_counts (n : Fin s → ℤ) (w : List (Fin s)) :
    (total n w : ℚ) = ∑ i, (w.count i : ℚ) * (n i : ℚ) := by
  induction w with
  | nil => simp [total]
  | cons j w ih =>
    have count (i : Fin s) : ((j::w).count i : ℚ) =
        (w.count i : ℚ) + (if i=j then 1 else 0) := by
      by_cases h : i=j
      · subst i
        simp [List.count_cons]
      · simp [List.count_cons,h,Ne.symm h]
    change ((n j + total n w : ℤ) : ℚ) = _
    simp [count, ih, add_mul, Finset.sum_add_distrib, ite_mul, add_comm]

/-- The threshold is the signed difference of the actual words' letter
counts, minus the p-adic coefficient order, divided by the positive depth gap. -/
theorem cut_formula (p D : ℕ) (hD : 0 < D) (n : Fin s → ℤ) (u : LongTag s d)
    (j : ShortTag s d) (c : ℚ) :
    cut p D n u j c =
      ((∑ i, (((longWord u).count i : ℚ) - ((shortWord j).count i : ℚ)) * ((n i : ℚ)/D)) -
        (padicValRat p c : ℚ)) / ((d-j.1.1.val : ℕ) : ℚ) := by
  have divided : (∑ i, (((longWord u).count i : ℚ) - ((shortWord j).count i : ℚ)) * ((n i : ℚ)/D)) =
      ((total n (longWord u) : ℚ) - (total n (shortWord j) : ℚ)) / D := by
    simp only [total_counts, ← mul_div_assoc, sub_mul, Finset.sum_div, Finset.sum_sub_distrib, sub_div]
  rw [divided, cut, Rat.divInt_eq_div]
  push_cast
  have gap : ((d-j.1.1.val : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have denom : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  field_simp

private theorem cut_test (p D : ℕ) (hD : 0 < D) (n : Fin s → ℤ) (u : LongTag s d)
    (j : ShortTag s d) (c t : ℚ) :
    0 ≤ (padicValRat p c : ℚ) + shift D n t (longWord u) - shift D n t (shortWord j) ↔
      cut p D n u j c ≤ t := by
  have pos : (0 : ℚ) < D := by exact_mod_cast hD
  have gap : (0 : ℚ) < d-j.1.1.val := sub_pos.mpr (by exact_mod_cast j.1.1.isLt)
  rw [cut, Rat.divInt_eq_div]
  push_cast [Nat.cast_sub j.1.1.isLt.le]
  rw [div_le_iff₀ (mul_pos pos gap)]
  simp only [shift, longWord, shortWord, List.length_ofFn]
  field_simp [pos.ne']
  have cancel (z : ℚ) : 0 ≤ z / D ↔ 0 ≤ z := by
    simpa using (div_le_div_iff_of_pos_right pos : (0 : ℚ) / D ≤ z / D ↔ 0 ≤ z)
  rw [cancel]
  constructor <;> intro h <;> nlinarith

theorem cut_denominator (p D : ℕ) (hD : 0 < D) (n : Fin s → ℤ) (u : LongTag s d)
    (j : ShortTag s d) (c : ℚ) :
    (cut p D n u j c).den ∣ D * (d-j.1.1.val) ∧ (cut p D n u j c).den ≤ D*d := by
  have hd : (cut p D n u j c).den ∣ D * (d-j.1.1.val) := by
    unfold cut
    simpa only [Int.natCast_dvd_natCast] using Rat.den_dvd
      (total n (longWord u) - total n (shortWord j) - (D : ℤ) * padicValRat p c)
      ((D * (d-j.1.1.val) : ℕ) : ℤ)
  exact ⟨hd,(Nat.le_of_dvd (Nat.mul_pos hD (by omega)) hd).trans (Nat.mul_le_mul_left D (Nat.sub_le _ _))⟩

noncomputable def cuts (A : Fin s → Mat d) (p D : ℕ) (n : Fin s → ℤ) (b : Chart s d) : Finset ℚ := by
  classical
  exact (Finset.univ.filter (fun ij : LongTag s d × Fin d => coordinate A b ij.1 ij.2 ≠ 0)).image
    (fun ij => cut p D n ij.1 (b ij.2) (coordinate A b ij.1 ij.2))

def ChartAdmits (A : Fin s → Mat d) (p D : ℕ) (n : Fin s → ℤ) (b : Chart s d) (t : ℚ) : Prop :=
  Valid A b ∧ ∀ u j, coordinate A b u j ≠ 0 → 0 ≤ (padicValRat p (coordinate A b u j) : ℚ) +
    shift D n t (longWord u) - shift D n t (shortWord (b j))

private theorem chart_iff (A : Fin s → Mat d) (p D : ℕ) (hD : 0 < D) (n : Fin s → ℤ)
    (b : Chart s d) (t : ℚ) : ChartAdmits A p D n b t ↔ Valid A b ∧ ∀ z ∈ cuts A p D n b, z ≤ t := by
  classical
  simp only [ChartAdmits, cuts, Finset.forall_mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.forall, cut_test p D hD]

private theorem existing_chart (A : Fin s → Mat d) (hd : 0 < d) : ∃ b : Chart s d, Valid A b := by
  let b : Chart s d := fun i => (⟨⟨0,hd⟩,fun k => Fin.elim0 k⟩,i)
  refine ⟨b, ?_⟩
  have ident : rows A b = 1 := by
    ext i j
    simp [rows, b, actual, shortWord]
  simp [Valid, ident]

private theorem cuts_present (A : Fin s → Mat d) (p D : ℕ) (n : Fin s → ℤ) (b : Chart s d)
    (hb : Valid A b) (nonzero : ∃ u : LongTag s d, actual A (longWord u) u.2 ≠ 0) :
    (cuts A p D n b).Nonempty := by
  classical
  obtain ⟨u, hu⟩ := nonzero
  have existsCoef : ∃ j, coordinate A b u j ≠ 0 := by
    by_contra! h
    have z : coordinate A b u = 0 := funext h
    apply hu
    rw [← expansion A b hb u, z, Matrix.zero_vecMul]
  obtain ⟨j,hj⟩ := existsCoef
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (u,j),hj⟩)⟩

/-- Each endpoint belongs to actual rational basis coordinates, and its largest
nonzero-coordinate constraint gives the entire closed ray for that basis. -/
theorem critical_endpoints (A : Fin s → Mat d) (p D : ℕ) (hD : 0 < D) (n : Fin s → ℤ)
    (nonzero : ∃ u : LongTag s d, actual A (longWord u) u.2 ≠ 0) :
    ∃ (E : Finset ℚ) (f : ℚ), f ∈ E ∧ f.den ≤ D*d ∧
      (∀ e ∈ E, ∃ (b : Chart s d) (u : LongTag s d) (j : Fin d), Valid A b ∧ coordinate A b u j ≠ 0 ∧
        e = cut p D n u (b j) (coordinate A b u j) ∧ (∀ t, ChartAdmits A p D n b t ↔ e ≤ t)) ∧
      (∀ t, (∃ b, ChartAdmits A p D n b t) ↔ ∃ e ∈ E, e ≤ t) ∧
      (∀ t, (∃ b, ChartAdmits A p D n b t) ↔ f ≤ t) := by
  classical
  have hd : 0 < d := by obtain ⟨u,_⟩ := nonzero; exact Nat.zero_lt_of_lt u.2.isLt
  let C := {b : Chart s d // Valid A b}
  letI : Nonempty C := by obtain ⟨b,hb⟩ := existing_chart A hd; exact ⟨⟨b,hb⟩⟩
  let last (b : C) := (cuts A p D n b.val).max' (cuts_present A p D n b.val b.property nonzero)
  let E := Finset.univ.image last
  have ne : E.Nonempty := Finset.univ_nonempty.image last
  let f := E.min' ne
  have hits : f ∈ E := Finset.min'_mem _ _
  have source (e : ℚ) (he : e ∈ E) : ∃ (b : Chart s d) (u : LongTag s d) (j : Fin d), Valid A b ∧ coordinate A b u j ≠ 0 ∧
      e = cut p D n u (b j) (coordinate A b u j) ∧ (∀ t, ChartAdmits A p D n b t ↔ e ≤ t) := by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
    have mem : last b ∈ cuts A p D n b.val := Finset.max'_mem _ _
    obtain ⟨⟨u,j⟩, hmem, heq⟩ := Finset.mem_image.mp mem
    have hnz := (Finset.mem_filter.mp hmem).2
    refine ⟨b.val,u,j,b.property,hnz,heq.symm,fun t => ?_⟩
    rw [chart_iff A p D hD n]
    exact ⟨fun h => h.2 _ mem, fun h => ⟨b.property, fun z hz => (Finset.le_max' _ _ hz).trans h⟩⟩
  have union (t : ℚ) : (∃ b, ChartAdmits A p D n b t) ↔ ∃ e ∈ E, e ≤ t := by
    constructor
    · rintro ⟨b, hb⟩
      let b' : C := ⟨b, hb.1⟩
      exact ⟨last b', Finset.mem_image_of_mem _ (Finset.mem_univ b'),
        ((chart_iff A p D hD n b t).1 hb).2 _ (Finset.max'_mem _ _)⟩
    · rintro ⟨e,he,h⟩
      obtain ⟨b,_,_,_,_,_,hr⟩ := source e he
      exact ⟨b,(hr t).2 h⟩
  obtain ⟨b,u,j,_,_,atF,_⟩ := source f hits
  refine ⟨E,f,hits, ?_,source,union,fun t => ?_⟩
  · rw [atF]
    exact (cut_denominator _ D hD _ _ _ _).2
  · rw [union]
    exact ⟨fun ⟨e,he,h⟩ => (Finset.min'_le _ _ he).trans h, fun h => ⟨f,hits,h⟩⟩

end RationalCharts

section ScaledRows

variable {K : Type*} [Field K] {s d : ℕ}
variable (v : AddValuation K (WithTop ℚ)) (ι : ℚ →+* K)
local notation "O" => Switching.integers v

private theorem weighted_membership (P : Mat d) (hp : IsUnit P.det) (x : Fin d → ℚ)
    (weight : Fin d → Kˣ) (z : Kˣ) :
    (fun k => (z : K) * ι (x k)) ∈
      Submodule.span O (Set.range (fun j k => (weight j : K) * ι (P j k))) ↔
      ∀ j, ((z : K) / (weight j : K) * ι ((x ᵥ* P⁻¹) j)) ∈ O := by
  let gen := fun j k => (weight j : K) * ι (P j k)
  let y := fun k => (z : K) * ι (x k)
  let coeff := fun j => (z : K) / (weight j : K) * ι ((x ᵥ* P⁻¹) j)
  have fromSum (h : Fin d → K) : ∑ j, h j • gen j =
      (fun j => h j * (weight j : K)) ᵥ* P.map ι := by
    ext k
    simp only [gen, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Matrix.map_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have sol : ∑ j, coeff j • gen j = y := by
    rw [fromSum]
    funext k
    have orig : ∑ j, ((x ᵥ* P⁻¹) j) * P j k = x k := by
      have eq : (x ᵥ* P⁻¹) ᵥ* P = x := by rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hp, Matrix.vecMul_one]
      exact congrFun eq k
    change (∑ j, (coeff j * (weight j : K)) * ι (P j k)) = (z : K) * ι (x k)
    rw [← orig, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [coeff]
    rw [map_mul]
    field_simp
    ring
  have unique (h : Fin d → K) (hs : ∑ j, h j • gen j = y) : h = coeff := by
    have eq := hs.trans sol.symm
    rw [fromSum, fromSum] at eq
    have out := congrArg (fun v : Fin d → K => v ᵥ* P⁻¹.map ι) eq
    simp only [Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hp,
      Matrix.map_one _ (map_zero ι) (map_one ι), Matrix.vecMul_one] at out
    funext j
    exact mul_right_cancel₀ (weight j).ne_zero (congrFun out j)
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨h,hh⟩
    have eq := unique (fun j => (h j : K)) hh
    intro j
    change coeff j ∈ O
    rw [← eq]
    exact (h j).property
  · intro h
    exact ⟨fun j => ⟨coeff j,h j⟩, sol⟩

/-- The valued field and its valuation-preserving rational embedding realize
the shift by genuine nonzero scalars. Membership is tested on the actual
length-d source rows and the selected earlier rational basis. -/
theorem scaled_row_iff (p D : ℕ) [Fact p.Prime] (hD : 0 < D) (n : Fin s → ℤ) (t : ℚ)
    (hi : ∀ z, v (ι z) = Switching.rationalOrder p z)
    (σ : List (Fin s) → Kˣ) (hσ : ∀ w, v (σ w : K) = (shift D n t w : WithTop ℚ))
    (A : Fin s → Mat d) (b : Chart s d) (hb : Valid A b) (u : LongTag s d) :
    (fun k => (σ (longWord u) : K) * ι (actual A (longWord u) u.2 k)) ∈
        Submodule.span O (Set.range (fun j k => (σ (shortWord (b j)) : K) * ι (rows A b j k))) ↔
      ∀ j, coordinate A b u j ≠ 0 → cut p D n u (b j) (coordinate A b u j) ≤ t := by
  rw [weighted_membership v ι _ hb]
  apply forall_congr'
  intro j
  change ( _ / _ * ι (coordinate A b u j)) ∈ O ↔ _
  by_cases hz : coordinate A b u j = 0
  · simp [hz]
  · rw [Switching.mem_integers, v.map_mul, div_eq_mul_inv, v.map_mul, v.map_inv,
      hσ, hσ, hi, show Switching.rationalOrder p (coordinate A b u j) =
        ((padicValRat p (coordinate A b u j) : ℚ) : WithTop ℚ) by simp [Switching.rationalOrder, hz]]
    simp only [hz, ne_eq, not_false_eq_true, true_implies]
    rw [← cut_test p D hD]
    norm_cast
    constructor <;> intro h <;> linarith

end ScaledRows

section Boundedness

variable {K : Type*} [Field K] {s d : ℕ}
variable (v : AddValuation K (WithTop ℚ)) (ι : ℚ →+* K)
local notation "O" => Switching.integers v

private def letterMatrix (ι : ℚ →+* K) (γ : Fin s → Kˣ) (A : Fin s → Mat d) (a : Fin s) :
    Matrix (Fin d) (Fin d) K := (γ a : K) • (A a).map ι

private def scalar (γ : Fin s → Kˣ) (w : List (Fin s)) : Kˣ := (w.map γ).prod

private theorem scaled_action (γ : Fin s → Kˣ) (A : Fin s → Mat d) (w : List (Fin s)) :
    (w.map (letterMatrix ι γ A)).prod = (scalar γ w : K) • (w.map A).prod.map ι := by
  induction w with
  | nil => simp [scalar, Matrix.map_one]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, ih, letterMatrix, scalar, Units.val_mul,
      Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm]

private theorem scalar_value (γ : Fin s → Kˣ) (D : ℕ) (n : Fin s → ℤ) (t : ℚ)
    (hγ : ∀ a, v (γ a : K) = ((t - (n a : ℚ)/D : ℚ) : WithTop ℚ)) (w : List (Fin s)) :
    v (scalar γ w : K) = (shift D n t w : WithTop ℚ) := by
  induction w with
  | nil => simp [scalar, shift, total]
  | cons a w ih =>
    rw [show (scalar γ (a::w) : K) = (γ a : K) * scalar γ w by rfl, v.map_mul, hγ, ih,
      ← WithTop.coe_add]
    congr 1
    simp [shift, total, add_div]
    ring

private theorem row_action (γ : Fin s → Kˣ) (A : Fin s → Mat d) (i : Fin d) (w : List (Fin s)) :
    BoundedOrbitLattice.row (letterMatrix ι γ A) ((1 : Matrix (Fin d) (Fin d) K) i) w =
      fun k => (scalar γ w : K) * ι (actual A w i k) := by
  funext k
  change ((1 : Matrix (Fin d) (Fin d) K) * (w.map (letterMatrix ι γ A)).prod) i k = _
  rw [Matrix.one_mul, scaled_action]
  rfl

private def indexShort (j : Fin d) (w : List (Fin s)) (hw : w.length < d) : ShortTag s d :=
  (⟨⟨w.length, hw⟩,w.get⟩,j)

private def indexLong (j : Fin d) (w : List (Fin s)) (hw : w.length = d) : LongTag s d :=
  (fun i => w.get (i.cast hw.symm),j)

private theorem long_roundtrip (j : Fin d) (w : List (Fin s)) (hw : w.length = d) :
    longWord (indexLong j w hw) = w := by
  apply List.ext_getElem
  · simpa [longWord] using hw.symm
  · intro i hi hj
    simp [longWord, indexLong, List.get_eq_getElem]

private theorem unit_rows_valid (A : Fin s → Mat d) (b : Chart s d) (γ : Fin s → Kˣ)
    (h : ∀ i : Fin d, (1 : Matrix (Fin d) (Fin d) K) i ∈ Submodule.span O
      (Set.range (fun j k => (scalar γ (shortWord (b j)) : K) * ι (rows A b j k)))) : Valid A b := by
  classical
  have expand (i : Fin d) := (Submodule.mem_span_range_iff_exists_fun O).mp (h i)
  choose a ha using expand
  let C : Matrix (Fin d) (Fin d) K := fun i j => (a i j : K) * (scalar γ (shortWord (b j)) : K)
  have inverse : C * (rows A b).map ι = 1 := by
    ext i k
    have hk := congrFun (ha i) k
    simpa only [C, Matrix.mul_apply, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply, mul_assoc] using hk
  have det := congrArg Matrix.det inverse
  have mapdet : ((rows A b).map ι).det = ι (rows A b).det := (ι.map_det _).symm
  rw [Matrix.det_mul, mapdet, Matrix.det_one] at det
  apply isUnit_iff_ne_zero.mpr
  intro hz
  simp [hz] at det

/-- Source boundedness after the common shift, in the normalized convention
v(p)=1 and v(0)=∞. -/
def Admitted (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime] (n : Fin s → ℤ) (t : ℚ) : Prop :=
  ∃ C : ℚ, ∀ (w : List (Fin s)) (i j : Fin d),
    (C : WithTop ℚ) ≤ (shift D n t w : WithTop ℚ) + Switching.rationalOrder p (actual A w i j)

/-- A valued extension realizing the letter orders
identifies the rational source's boundedness predicate with finite chart admission. -/
theorem bounded_iff_chart [IsPrincipalIdealRing O] (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime]
    (hD : 0 < D) (n : Fin s → ℤ) (t : ℚ) (hi : ∀ z, v (ι z) = Switching.rationalOrder p z)
    (γ : Fin s → Kˣ) (hγ : ∀ a, v (γ a : K) = ((t - (n a : ℚ)/D : ℚ) : WithTop ℚ)) :
    Admitted A p D n t ↔ ∃ b, ChartAdmits A p D n b t := by
  classical
  let Y := letterMatrix ι γ A
  let I : Matrix (Fin d) (Fin d) K := 1
  let L := BoundedOrbitLattice.orbit v Y I
  let P := BoundedOrbitLattice.shortSpan v Y I d
  have liftval := scalar_value v γ D n t hγ
  have same : Admitted A p D n t ↔ BoundedOrbitLattice.Bounded v Y I := by
    unfold Admitted BoundedOrbitLattice.Bounded
    simp only [Y, I, row_action, v.map_mul, liftval, hi]
    exact exists_congr (fun _ => ⟨fun h i w j => h w i j, fun h w i j => h i w j⟩)
  let π := Units.mk0 (ι (p : ℚ)) ((map_ne_zero ι).2 (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero))
  have hπ : v (π : K) = ((1 : ℚ) : WithTop ℚ) := by
    change v (ι (p : ℚ)) = _
    rw [hi, Switching.rationalOrder_prime]
    rfl
  rw [same]
  constructor
  · intro bounded
    have short := BoundedOrbitLattice.exists_short_basis v Y I π 1 zero_lt_one hπ bounded
    dsimp only at short
    rw [BoundedOrbitLattice.identity_seed_rank v Y π 1 zero_lt_one hπ bounded, Fintype.card_fin] at short
    obtain ⟨tags, basis, htags⟩ := short
    let b : Chart s d := fun j => indexShort (tags j).val.1 (tags j).val.2 (tags j).property
    let G (j : Fin d) (k : Fin d) := (scalar γ (shortWord (b j)) : K) * ι (rows A b j k)
    have basisVal (j : Fin d) : (basis j).val = G j := by
      rw [htags, row_action]
      simp [G,b,rows,indexShort,shortWord]
    have spans : Submodule.span O (Set.range G) = L := by
      have map := congrArg (Submodule.map L.subtype) basis.span_eq
      rw [Submodule.map_span, Submodule.map_top, L.range_subtype, ← Set.range_comp] at map
      simpa only [Function.comp_def, Submodule.subtype_apply, basisVal] using map
    have orbit_mem (i : Fin d) (w : List (Fin s)) : BoundedOrbitLattice.row Y (I i) w ∈ L :=
      Submodule.subset_span ⟨(i,w),rfl⟩
    have valid : Valid A b := unit_rows_valid v ι A b γ (fun i => by
      change I i ∈ Submodule.span O (Set.range G)
      rw [spans]
      simpa [BoundedOrbitLattice.row] using orbit_mem i [])
    refine ⟨b, (chart_iff A p D hD n b t).2 ⟨valid, ?_⟩⟩
    intro e he
    obtain ⟨⟨u,j⟩, hmem, rfl⟩ := Finset.mem_image.mp he
    apply (scaled_row_iff v ι p D hD n t hi _ liftval A b valid u).1 _ j (Finset.mem_filter.mp hmem).2
    change (fun k => (scalar γ (longWord u) : K) * ι (actual A (longWord u) u.2 k)) ∈ Submodule.span O (Set.range G)
    rw [spans, ← row_action ι]
    exact orbit_mem _ _
  · rintro ⟨b,hb⟩
    have small (i : Fin d) (w : List (Fin s)) (hw : w.length < d) : BoundedOrbitLattice.row Y (I i) w ∈ P :=
      Submodule.subset_span ⟨(i,w),⟨trivial,hw⟩,rfl⟩
    apply (BoundedOrbitLattice.bounded_iff_short_closure v Y I π 1 zero_lt_one hπ).2
    simp only [Fintype.card_fin]
    refine ⟨fun i => ?_, fun a i w hw => ?_⟩
    · simpa [BoundedOrbitLattice.row] using small i [] (Nat.zero_lt_of_lt i.isLt)
    · by_cases hs : (w++[a]).length < d
      · exact small i _ hs
      have hw' : (w++[a]).length = d := by simp only [List.length_append, List.length_singleton] at hs ⊢; omega
      let u := indexLong i (w++[a]) hw'
      have hword : longWord u = w++[a] := long_roundtrip _ _ _
      have member := (scaled_row_iff v ι p D hD n t hi _ liftval A b hb.1 u).2
        (fun j hz => (cut_test p D hD n u (b j) _ t).1 (hb.2 u j hz))
      have inclusion : Submodule.span O (Set.range (fun j k =>
          (scalar γ (shortWord (b j)) : K) * ι (rows A b j k))) ≤ P := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        simpa [Y,I,row_action,rows] using small (b j).2 (shortWord (b j))
          (by simp [shortWord])
      have target := inclusion member
      rw [row_action, ← hword]
      exact target

end Boundedness

section Classification

variable {s d : ℕ}

private theorem nonzero_row (A : Fin s → Mat d) :
    (∃ u : LongTag s d, actual A (longWord u) u.2 ≠ 0) ↔
      ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0 := by
  constructor
  · rintro ⟨u,hu⟩ zero
    apply hu
    funext j
    simp [actual, zero (longWord u) (by simp [longWord])]
  · contrapose!
    intro rows w hw
    ext i j
    let u := indexLong i w hw
    have row := rows u
    rw [long_roundtrip i w hw] at row
    exact congrFun row j

private theorem finite_bounds (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime] (n : Fin s → ℤ) (t : ℚ) :
    Admitted A p D n t ↔ ∃ C : ℚ, ∀ w i j, actual A w i j ≠ 0 →
      C ≤ shift D n t w + (padicValRat p (actual A w i j) : ℚ) := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,fun w i j hz => ?_⟩
    simpa [Switching.rationalOrder,hz, ← WithTop.coe_add] using h w i j
  · rintro ⟨C,h⟩
    refine ⟨C,fun w i j => ?_⟩
    by_cases hz : actual A w i j = 0
    · simp [hz,Switching.rationalOrder]
    · simpa [hz,Switching.rationalOrder, ← WithTop.coe_add] using h w i j hz

/-- The same normalized-entry bound for a real common shift; zero entries
have valuation infinity and impose no lower bound. -/
def RealAdmitted (A : Fin s → Mat d) (p D : ℕ) (n : Fin s → ℤ) (u : ℝ) : Prop :=
  ∃ C : ℝ, ∀ w i j, actual A w i j ≠ 0 →
    C ≤ u * w.length - (total n w : ℝ) / D + (padicValRat p (actual A w i j) : ℝ)

private theorem lift_lower (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime] (n : Fin s → ℤ)
    {f : ℚ} {u : ℝ} (hi : (f : ℝ) ≤ u) (h : Admitted A p D n f) : RealAdmitted A p D n u := by
  obtain ⟨C,hC⟩ := (finite_bounds A p D n f).1 h
  refine ⟨C,fun w i j hz => ?_⟩
  have first : (C : ℝ) ≤ (f : ℝ) * w.length - (total n w : ℝ)/D + (padicValRat p (actual A w i j) : ℝ) := by
    have := hC w i j hz
    dsimp [shift] at this
    exact_mod_cast this
  exact first.trans (by gcongr)

/-- An attained rational closed-ray threshold is the exact threshold for
real shifts. A rational strictly between two distinct real shifts detects rejection. -/
theorem real_shift_threshold (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime] (n : Fin s → ℤ)
    (f : ℚ) (exactQ : ∀ r : ℚ, Admitted A p D n r ↔ f ≤ r) (u : ℝ) :
    RealAdmitted A p D n u ↔ (f : ℝ) ≤ u := by
  constructor
  · rintro ⟨C, h⟩
    by_contra! bad
    obtain ⟨r, hur, hrf⟩ := exists_rat_btwn bad
    obtain ⟨m,hm⟩ := exists_int_le C
    have ar : Admitted A p D n r := by
      apply (finite_bounds A p D n r).2
      refine ⟨m,fun w i j hz => ?_⟩
      have realBound : (m : ℝ) ≤ (r : ℝ) * w.length - (total n w : ℝ)/D + (padicValRat p (actual A w i j) : ℝ) :=
        (hm.trans (h w i j hz)).trans (by gcongr)
      dsimp [shift]
      exact_mod_cast realBound
    exact (not_lt_of_ge (show (f : ℝ) ≤ r by exact_mod_cast (exactQ r).1 ar)) hrf
  · intro hu
    exact lift_lower A p D n hu ((exactQ f).2 le_rfl)

/-- The jointly nilpotent case admits every rational shift. A lower bound is
the minimum of the finite normalized valuations before the whole product vanishes.
This direction uses no extension or ramification hypothesis. -/
theorem nilpotent_all_shifts (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime] (n : Fin s → ℤ)
    (hnil : ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) (t : ℚ) :
    Admitted A p D n t := by
  classical
  obtain ⟨N,hN⟩ := (eventual_zero_iff_length_d A).2 hnil
  let W := (List.finite_length_lt (Fin s) N).toFinset
  let tags := W ×ˢ ((Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset (Fin d)))
  let val (j : List (Fin s) × Fin d × Fin d) :=
    shift D n t j.1 + (padicValRat p (actual A j.1 j.2.1 j.2.2) : ℚ)
  let values := insert 0 (tags.image val)
  refine ⟨values.min' (Finset.insert_nonempty _ _),fun w i j => ?_⟩
  by_cases hz : actual A w i j = 0
  · simp [Switching.rationalOrder,hz]
  · have short : w.length < N := by
      by_contra! h
      exact hz (by simp [actual,hN w h])
    have ht : (w,i,j) ∈ tags := by simpa [tags,W] using short
    have min := Finset.min'_le values (val (w,i,j)) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem val ht))
    simpa only [Switching.rationalOrder, AddValuation.of_apply, hz, if_false, ← WithTop.coe_add,
      WithTop.coe_le_coe] using min

theorem nilpotent_real_shifts (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime] (n : Fin s → ℤ)
    (hnil : ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) (u : ℝ) : RealAdmitted A p D n u := by
  obtain ⟨m,hm⟩ := exists_int_le u
  exact lift_lower A p D n (by simpa using hm : ((m : ℚ) : ℝ) ≤ u) (nilpotent_all_shifts A p D n hnil m)

/-- The constructed finite valued field realizes every rational source shift. -/
theorem rational_chart_bounds (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime] (hD : 0 < D)
    (n : Fin s → ℤ) (t : ℚ) : Admitted A p D n t ↔ ∃ b, ChartAdmits A p D n b t := by
  let K := RamifiedValuation.RateField p D t
  exact bounded_iff_chart (RamifiedValuation.valuation p K) (Rat.castHom K) A p D hD n t
    (RamifiedValuation.valuation_rational p K) (fun a => RamifiedValuation.rateUnit p D hD t (n a))
    (fun a => RamifiedValuation.rateUnit_value p D hD t (n a))

/-- For nonnilpotent rational sources, the boundedness region is a finite union of closed upper rays. The least
admitted shift is itself the threshold of a nonzero coefficient of an actual tagged row. -/
theorem source_critical (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime] (hD : 0 < D) (n : Fin s → ℤ)
    (nonzero : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) :
    ∃ (E : Finset ℚ) (f : ℚ), f ∈ E ∧ f.den ≤ D*d ∧
      IsLeast {t | Admitted A p D n t} f ∧ (∀ t, Admitted A p D n t ↔ f ≤ t) ∧
      (∀ u : ℝ, RealAdmitted A p D n u ↔ (f : ℝ) ≤ u) ∧
      (∀ t, Admitted A p D n t ↔ ∃ e ∈ E, e ≤ t) ∧
      (∀ e ∈ E, ∃ (b : Chart s d) (u : LongTag s d) (j : Fin d), Valid A b ∧ coordinate A b u j ≠ 0 ∧
        e = cut p D n u (b j) (coordinate A b u j) ∧ (∀ t, ChartAdmits A p D n b t ↔ e ≤ t)) := by
  obtain ⟨E,f,hf,den,provenance,rays,least⟩ := critical_endpoints A p D hD n ((nonzero_row A).2 nonzero)
  have compare := rational_chart_bounds A p D hD n
  have isRay (t : ℚ) : Admitted A p D n t ↔ f ≤ t := (compare t).trans (least t)
  exact ⟨E,f,hf,den,⟨(isRay f).2 le_rfl, fun x hx => (isRay x).1 hx⟩,isRay,
    real_shift_threshold A p D n f isRay,
    fun t => (compare t).trans (rays t),provenance⟩

end Classification

section RealVector

variable {s d : ℕ}

def charge (q : Fin s → ℝ) (w : List (Fin s)) : ℝ := (w.map q).sum

def VectorAdmitted (A : Fin s → Mat d) (p : ℕ) (q : Fin s → ℝ) : Prop :=
  ∃ C : ℝ, ∀ w i j, actual A w i j ≠ 0 → charge q w - (padicValRat p (actual A w i j) : ℝ) ≤ C

/-- The common-shift predicate is exactly admission of the actual rate vector q−t·1. -/
theorem shifted_vector_iff (A : Fin s → Mat d) (p D : ℕ) (n : Fin s → ℤ) (t : ℝ) :
    VectorAdmitted A p (fun i => (n i : ℝ)/D - t) ↔ RealAdmitted A p D n t := by
  have shifted (w : List (Fin s)) :
      charge (fun i => (n i : ℝ)/D - t) w = (total n w : ℝ)/D - t * w.length := by
    induction w with
    | nil => simp [charge,total]
    | cons a w ih =>
      change (n a : ℝ)/D - t + charge _ w = (((n a + total n w : ℤ) : ℝ)/D - t * (a::w).length)
      rw [ih,List.length_cons]
      push_cast
      ring
  constructor <;> rintro ⟨C,hC⟩ <;> refine ⟨-C,fun w i j nz => ?_⟩
  · have bound := hC w i j nz
    rw [shifted] at bound
    linarith
  · rw [shifted]
    linarith [hC w i j nz]

private theorem charged_append (q : Fin s → ℝ) (w z : List (Fin s)) :
    charge q (w++z) = charge q w + charge q z := by simp [charge]

private theorem charged_counts (q : Fin s → ℝ) (w : List (Fin s)) :
    charge q w = ∑ i, (w.count i : ℝ) * q i := by
  induction w with
  | nil => simp [charge]
  | cons j w ih =>
    have count (i : Fin s) : ((j::w).count i : ℝ) = (w.count i : ℝ) + (if i=j then 1 else 0) := by
      by_cases h : i=j
      · subst i; simp [List.count_cons]
      · simp [List.count_cons,h,Ne.symm h]
    change q j + charge q w = _
    simp [count, ih, add_mul, Finset.sum_add_distrib, ite_mul, add_comm]

/-- Each valid chart contributes finitely many closed half-spaces with integer normals
and integer intercepts. All words, indices and nonzero coefficients come from A. -/
def polyhedron (A : Fin s → Mat d) (p : ℕ) (b : Chart s d) : Set (Fin s → ℝ) :=
  {q | ∀ (u : LongTag s d) (j : Fin d), coordinate A b u j ≠ 0 →
    (∑ a, (((longWord u).count a : ℝ) - ((shortWord (b j)).count a : ℝ)) * q a) ≤
      (padicValRat p (coordinate A b u j) : ℝ)}

def chartUnion (A : Fin s → Mat d) (p : ℕ) : Set (Fin s → ℝ) :=
  ⋃ b : {b : Chart s d // Valid A b}, polyhedron A p b.val

private theorem membership (A : Fin s → Mat d) (p : ℕ) (b : Chart s d) (q : Fin s → ℝ) :
    q ∈ polyhedron A p b ↔ ∀ u j, coordinate A b u j ≠ 0 →
      charge q (longWord u) - charge q (shortWord (b j)) ≤ (padicValRat p (coordinate A b u j) : ℝ) := by
  simp [polyhedron,charged_counts,sub_mul,Finset.sum_sub_distrib]

theorem closed_chart_union (A : Fin s → Mat d) (p : ℕ) : IsClosed (chartUnion A p) := by
  apply isClosed_iUnion_of_finite
  intro b
  unfold polyhedron
  simp only [Set.setOf_forall]
  repeat' apply isClosed_iInter; intro _
  apply isClosed_le
  · fun_prop
  · exact continuous_const

private theorem finite_sum_order (p : ℕ) [Fact p.Prime] {ι : Type*} (f : ι → ℚ) (S : Finset ι) (u : ℝ)
    (h : ∀ i ∈ S, f i ≠ 0 → u ≤ (padicValRat p (f i) : ℝ)) (hz : ∑ i ∈ S, f i ≠ 0) :
    u ≤ (padicValRat p (∑ i ∈ S, f i) : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hz
  | insert i I hi ih =>
    rw [Finset.sum_insert hi] at hz ⊢
    have tail : ∀ j ∈ I, f j ≠ 0 → u ≤ (padicValRat p (f j) : ℝ) :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    by_cases front : f i = 0
    · rw [front,zero_add] at hz ⊢
      exact ih tail hz
    by_cases rest : ∑ j ∈ I, f j = 0
    · rw [rest,add_zero]
      exact h i (Finset.mem_insert_self _ _) front
    have minimum := padicValRat.min_le_padicValRat_add (p := p) hz
    exact (le_min (h i (Finset.mem_insert_self _ _) front) (ih tail rest)).trans (by exact_mod_cast minimum)

private theorem expanded_tail (A : Fin s → Mat d) (b : Chart s d) (hb : Valid A b)
    (u : LongTag s d) (tail : List (Fin s)) (k : Fin d) :
    actual A (longWord u ++ tail) u.2 k = ∑ j, coordinate A b u j *
      actual A (shortWord (b j) ++ tail) (b j).2 k := by
  have eq := congrFun (congrArg (fun x : Fin d → ℚ => x ᵥ* (tail.map A).prod) (expansion A b hb u)) k
  dsimp only at eq
  rw [Matrix.vecMul_vecMul] at eq
  simpa [actual, rows, Matrix.vecMul, dotProduct, Matrix.mul_apply] using eq.symm

/-- A checked real chart gives the same feasible intercepts on all words as on
short words. Expanding a length-d prefix and continuing with the unchanged
tail strictly shortens each replacement word. -/
theorem all_words_iff_short (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (b : Chart s d)
    (hb : Valid A b) (q : Fin s → ℝ) (hq : q ∈ polyhedron A p b) (C : ℝ) :
    (∀ w i k, actual A w i k ≠ 0 → charge q w - (padicValRat p (actual A w i k) : ℝ) ≤ C) ↔
    (∀ w : List (Fin s), w.length < d → ∀ i k, actual A w i k ≠ 0 →
      charge q w - (padicValRat p (actual A w i k) : ℝ) ≤ C) := by
  constructor
  · exact fun all w _ => all w
  · intro short w
    have weights := (membership A p b q).1 hq
    suffices result : ∀ m (w : List (Fin s)), w.length = m → ∀ i k, actual A w i k ≠ 0 →
        charge q w - (padicValRat p (actual A w i k) : ℝ) ≤ C from result _ w rfl
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro w hw i k hnz
      by_cases small : w.length < d
      · exact short w small i k hnz
      have hd : d ≤ w.length := le_of_not_gt small
      let tail := w.drop d
      have hlen : (w.take d).length = d := by simp [List.length_take, hd]
      let u := indexLong i (w.take d) hlen
      have word : longWord u ++ tail = w := (congrArg (· ++ tail) (long_roundtrip i (w.take d) hlen)).trans
        (List.take_append_drop _ _)
      have eq := expanded_tail A b hb u tail k
      rw [word] at eq
      change actual A w i k = _ at eq
      have sumNZ := hnz
      rw [eq] at sumNZ
      suffices enough : charge q w - C ≤ (padicValRat p (actual A w i k) : ℝ) by linarith
      rw [eq]
      apply finite_sum_order p _ _ _ _ sumNZ
      intro j _ nz
      have cnz := left_ne_zero_of_mul nz
      have rnz := right_ne_zero_of_mul nz
      have shorter : (shortWord (b j) ++ tail).length < m := by
        simp only [List.length_append,shortWord,List.length_ofFn,tail,List.length_drop]
        have lt := (b j).1.1.isLt
        omega
      have prev := ih _ shorter _ rfl (b j).2 k rnz
      have test := weights u j cnz
      rw [padicValRat.mul cnz rnz, Int.cast_add, ← word, charged_append]
      rw [charged_append] at prev
      linarith

private noncomputable def shortDefects (A : Fin s → Mat d) (p : ℕ) (q : Fin s → ℝ) : Finset ℝ := by
  classical
  let eligible := Finset.univ.filter (fun jk : ShortTag s d × Fin d =>
    actual A (shortWord jk.1) jk.1.2 jk.2 ≠ 0)
  exact eligible.image fun jk => charge q (shortWord jk.1) - (padicValRat p (actual A (shortWord jk.1) jk.1.2 jk.2) : ℝ)

private theorem defect_mem (A : Fin s → Mat d) (p : ℕ) (q : Fin s → ℝ)
    (w : List (Fin s)) (hw : w.length < d) (i k : Fin d) (hz : actual A w i k ≠ 0) :
    charge q w - (padicValRat p (actual A w i k) : ℝ) ∈ shortDefects A p q := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨(indexShort i w hw,k), ?_,?_⟩
  · simpa [indexShort,shortWord] using hz
  · simp [indexShort,shortWord]

/-- For a real vector admitted by any actual chart, every feasible scalar
intercept is precisely an upper bound on one worst, attained short-word entry. -/
theorem chart_sharp_intercept (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (hd : 0 < d)
    (b : Chart s d) (hb : Valid A b) (q : Fin s → ℝ) (hq : q ∈ polyhedron A p b) :
    ∃ (j : ShortTag s d) (k : Fin d), actual A (shortWord j) j.2 k ≠ 0 ∧
      (∀ C : ℝ, (∀ w i l, actual A w i l ≠ 0 → charge q w - (padicValRat p (actual A w i l) : ℝ) ≤ C) ↔
        charge q (shortWord j) - (padicValRat p (actual A (shortWord j) j.2 k) : ℝ) ≤ C) := by
  classical
  let S := shortDefects A p q
  let i : Fin d := ⟨0,hd⟩
  have ne : S.Nonempty := ⟨_,defect_mem A p q [] hd i i (by simp [actual])⟩
  let c := S.max' ne
  have mem : c ∈ S := Finset.max'_mem _ _
  obtain ⟨⟨j,k⟩,hjk,hc⟩ := Finset.mem_image.mp mem
  have nz := (Finset.mem_filter.mp hjk).2
  refine ⟨j,k,nz,fun C => ⟨fun good => good _ _ _ nz,fun high => ?_⟩⟩
  apply (all_words_iff_short A p b hb q hq C).2
  intro w hw i l hnonzero
  apply (Finset.le_max' S _ (defect_mem A p q w hw i l hnonzero)).trans
  change c ≤ C
  rw [← hc]
  exact high

private theorem admitted_of_union (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (q : Fin s → ℝ)
    (hq : q ∈ chartUnion A p) : VectorAdmitted A p q := by
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hq
  by_cases hd : 0 < d
  · obtain ⟨j,k,_,bounds⟩ := chart_sharp_intercept A p hd b.val b.property q hb
    exact ⟨_,(bounds _).2 le_rfl⟩
  · have z : d=0 := by omega
    subst d
    exact ⟨0,fun _ i => Fin.elim0 i⟩

private theorem common_denominator (r : Fin s → ℚ) :
    ∃ (D : ℕ) (n : Fin s → ℤ), 0 < D ∧ ∀ i, r i = (n i : ℚ)/D := by
  let D := Finset.univ.lcm (fun i => (r i).den)
  have hD : 0 < D := by
    apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨i,_,hi⟩ := Finset.lcm_eq_zero_iff.mp h
    exact (r i).den_nz hi
  have dv (i : Fin s) : (r i).den ∣ D := Finset.dvd_lcm (f := fun i => (r i).den) (Finset.mem_univ i)
  choose k hk using dv
  refine ⟨D,fun i => (r i).num * (k i : ℤ),hD,fun i => ?_⟩
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hD.ne')).2
  have rc := (div_eq_iff (Nat.cast_ne_zero.mpr (r i).den_nz)).1 (Rat.num_div_den (r i))
  rw [hk i]
  push_cast
  rw [← mul_assoc, ← rc]

private theorem rational_charge (D : ℕ) (n : Fin s → ℤ) (r : Fin s → ℚ)
    (hr : ∀ i, r i = (n i : ℚ)/D) (w : List (Fin s)) :
    charge (fun i => (r i : ℝ)) w = (((total n w : ℚ)/D : ℚ) : ℝ) := by
  induction w with
  | nil => simp [charge,total]
  | cons a w ih =>
    change (r a : ℝ) + charge _ w = (((n a + total n w : ℤ) : ℚ)/D : ℚ)
    rw [ih,hr]
    push_cast
    ring

private theorem rational_admitted_union (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (r : Fin s → ℚ) (h : VectorAdmitted A p (fun i => (r i : ℝ))) :
    (fun i => (r i : ℝ)) ∈ chartUnion A p := by
  obtain ⟨D,n,hD,hr⟩ := common_denominator r
  obtain ⟨C,hC⟩ := h
  obtain ⟨m,hm⟩ := exists_int_ge C
  have χ := rational_charge D n r hr
  have accepts : Admitted A p D n 0 := by
    apply (finite_bounds A p D n 0).2
    refine ⟨-(m:ℚ),fun w i j nz => ?_⟩
    have original := (hC w i j nz).trans hm
    rw [χ] at original
    have transferred : ((total n w : ℚ)/D) - (padicValRat p (actual A w i j) : ℚ) ≤ (m:ℚ) := by
      exact_mod_cast original
    simp only [shift,zero_mul,zero_sub]
    linarith
  obtain ⟨b,valid,hb⟩ := (rational_chart_bounds A p D hD n 0).1 accepts
  apply Set.mem_iUnion.mpr
  refine ⟨⟨b,valid⟩,(membership A p b _).2 (fun u j nz => ?_)⟩
  rw [χ,χ]
  have inequality := hb u j nz
  simp only [shift,zero_mul,zero_sub] at inequality
  exact_mod_cast (show (total n (longWord u):ℚ)/D - (total n (shortWord (b j)):ℚ)/D ≤
    (padicValRat p (coordinate A b u j):ℚ) by linarith)

/-- For arbitrary real rates the source-admissible region is precisely the finite union of
closed rational polyhedra indexed by the rational bases of actual short tagged rows. -/
theorem source_vector_region (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] :
    {q | VectorAdmitted A p q} = chartUnion A p ∧ IsClosed {q | VectorAdmitted A p q} := by
  have inclusion (q : Fin s → ℝ) (admitted : VectorAdmitted A p q) : q ∈ chartUnion A p := by
    apply (closure_subset_iff_isClosed.mpr (closed_chart_union A p))
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    choose r below above using fun i : Fin s => exists_rat_btwn (show q i - ε < q i by linarith)
    have rationalInput : VectorAdmitted A p (fun i => (r i : ℝ)) := by
      obtain ⟨C,hC⟩ := admitted
      refine ⟨C,fun w i j nz => (sub_le_sub_right ?_ _).trans (hC w i j nz)⟩
      rw [charged_counts,charged_counts]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (above a).le (by positivity)
    refine ⟨fun i => (r i : ℝ),rational_admitted_union A p r rationalInput,?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [below i,above i]
  have eq : {q | VectorAdmitted A p q} = chartUnion A p :=
    Set.ext fun q => ⟨inclusion q,admitted_of_union A p q⟩
  exact ⟨eq,by rw [eq]; exact closed_chart_union A p⟩

/-- In positive dimension one nonzero entry of an actual word of length less than d attains
the nonnegative sharp intercept. This applies also to irrational and boundary rate vectors. -/
theorem sharp_real_intercept (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (hd : 0 < d)
    (q : Fin s → ℝ) (hq : VectorAdmitted A p q) :
    ∃ (w : List (Fin s)) (i k : Fin d), w.length < d ∧ actual A w i k ≠ 0 ∧
      0 ≤ charge q w - (padicValRat p (actual A w i k) : ℝ) ∧
      ∀ C : ℝ, (∀ z j l, actual A z j l ≠ 0 → charge q z - (padicValRat p (actual A z j l) : ℝ) ≤ C) ↔
        charge q w - (padicValRat p (actual A w i k) : ℝ) ≤ C := by
  have mem : q ∈ chartUnion A p := by
    rw [← (source_vector_region A p).1]
    exact hq
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp mem
  obtain ⟨j,k,nz,bounds⟩ := chart_sharp_intercept A p hd b.val b.property q hb
  refine ⟨shortWord j,j.2,k,by simp [shortWord],nz,?_,bounds⟩
  have all := (bounds _).2 le_rfl
  let i : Fin d := ⟨0,hd⟩
  have atOne := all [] i i (by simp [actual])
  simpa [charge,actual] using atOne

/-- The real-rate region is the entire space exactly for jointly nilpotent families.
The test is at the exact ambient dimension, including dimension zero. -/
theorem all_rates_iff_nilpotent (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] :
    (∀ q : Fin s → ℝ, VectorAdmitted A p q) ↔
      ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0 := by
  constructor
  · intro all
    by_contra bad
    obtain ⟨_,f,_,_,_,_,realRay,_⟩ := source_critical A p 1 (by decide) (fun _ => 0) bad
    let t := (f:ℝ)-1
    have admitted := (shifted_vector_iff A p 1 (fun _ => 0) t).1 (all _)
    have impossible := (realRay t).1 admitted
    dsimp [t] at impossible
    linarith
  · intro hnil q
    by_cases hd : 0 < d
    · obtain ⟨b,hb⟩ := existing_chart A hd
      apply admitted_of_union A p q (Set.mem_iUnion.mpr ⟨⟨b,hb⟩,?_⟩)
      apply (membership A p b q).2
      intro u j nz
      have row : actual A (longWord u) u.2 = 0 := by
        ext k
        simp [actual,hnil (longWord u) (by simp [longWord])]
      simp [coordinate,row] at nz
    · have z : d = 0 := by omega
      subst d
      exact ⟨0,fun _ i => Fin.elim0 i⟩

end RealVector

section SharpExample

def halfSlope : Fin 1 → Mat 2 := fun _ => !![0,1;2,0]

/-- The denominator bound is attained by actual rational matrices: the square
of the one letter is twice the identity. At prime two and rate one third the
least common shift is minus one sixth, with reduced denominator D*d = 6. -/
theorem sharp_denominator_example :
    (∀ t : ℚ, Admitted halfSlope 2 3 (fun _ => 1) t ↔ -(1/6 : ℚ) ≤ t) ∧
    (∀ u : ℝ, RealAdmitted halfSlope 2 3 (fun _ => 1) u ↔ -(1/6 : ℝ) ≤ u) ∧
    (-(1/6 : ℚ)).den = 3 * 2 := by
  let A : Mat 2 := halfSlope 0
  have square : A^2 = (2 : ℚ) • (1 : Mat 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,halfSlope,pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  have even (k : ℕ) : A^(2*k) = ((2 : ℚ)^k) • (1 : Mat 2) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, ih, square, Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_succ]
  have odd (k : ℕ) : A^(2*k+1) = ((2 : ℚ)^k) • A := by rw [pow_succ,even,Matrix.smul_mul, Matrix.one_mul]
  have orderTwo : padicValRat 2 (2 : ℚ) = 1 := by
    exact padicValRat.self (by decide : 1 < 2)
  have ord (k : ℕ) : padicValRat 2 ((2 : ℚ)^k) = k := by
    simpa [orderTwo] using
      (padicValRat.pow (p := 2) (by decide : (2 : ℚ) ≠ 0) (k := k))
  have entries (i j : Fin 2) : 0 ≤ padicValRat 2 (A i j) := by
    fin_cases i <;> fin_cases j <;> norm_num [A,halfSlope,orderTwo]
  have lower (m : ℕ) (i j : Fin 2) (hz : (A^m) i j ≠ 0) :
      ((m : ℚ)-1)/2 ≤ (padicValRat 2 ((A^m) i j) : ℚ) := by
    let k := m/2
    have cases : m=2*k ∨ m=2*k+1 := by dsimp [k]; omega
    rcases cases with h | h
    · rw [h, even] at hz ⊢
      by_cases identical : i=j
      · subst j
        simp [Matrix.one_apply,ord]
        linarith
      · simp [Matrix.one_apply, identical] at hz
    · rw [h, odd] at hz ⊢
      change (2^k : ℚ) * A i j ≠ 0 at hz
      change ((↑(2*k+1 : ℕ) : ℚ)-1)/2 ≤ (padicValRat 2 ((2^k : ℚ) * A i j) : ℚ)
      rw [padicValRat.mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz),ord]
      push_cast
      linarith [show (0 : ℚ) ≤ padicValRat 2 (A i j) by exact_mod_cast entries i j]
  have prod (w : List (Fin 1)) : (w.map halfSlope).prod = A^w.length := by
    induction w with
    | nil => simp
    | cons a w ih => simp [ih,pow_succ', show halfSlope a = A from rfl]
  have tot (w : List (Fin 1)) : total (fun _ => 1) w = w.length := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change 1 + total (fun _ => 1) w = (w.length + 1 : ℕ)
      rw [ih]
      push_cast
      ring
  have sharp (t : ℚ) : Admitted halfSlope 2 3 (fun _ => 1) t ↔ -(1/6 : ℚ) ≤ t := by
    rw [finite_bounds]
    constructor
    · rintro ⟨C,hC⟩
      have bound (k : ℕ) : C ≤ k * (2*t+1/3) := by
        let w : List (Fin 1) := List.replicate (2*k) 0
        have entry : actual halfSlope w 0 0 = (2 : ℚ)^k := by
          rw [actual, prod, show w.length = 2*k by simp [w], even]
          simp
        have hc := hC w 0 0 (by rw [entry]; positivity)
        rw [shift,tot,entry,ord] at hc
        simp only [w, List.length_replicate, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hc
        push_cast at hc
        nlinarith only [hc]
      apply le_of_not_gt
      intro tooLow
      have hp : 0 < -(2*t+1/3) := by linarith
      obtain ⟨k,hk⟩ := exists_nat_gt (-C / -(2*t+1/3))
      have more := (div_lt_iff₀ hp).1 hk
      nlinarith [bound k]
    · intro ht
      refine ⟨-1/2,fun w i j hz => ?_⟩
      simp only [actual, prod] at hz ⊢
      rw [shift,tot]
      push_cast
      nlinarith [lower w.length i j hz, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℚ) w.length)]
  refine ⟨sharp,fun u => ?_, by with_unfolding_all rfl⟩
  simpa using real_shift_threshold halfSlope 2 3 (fun _ => 1) _ sharp u

end SharpExample

section JointRates

variable {s d : ℕ}

private theorem charge_mix (x y : Fin s → ℝ) (u v : ℝ) (w : List (Fin s)) :
    charge (u • x + v • y) w = u * charge x w + v * charge y w := by
  induction w with
  | nil => simp [charge]
  | cons i w ih =>
    change u * x i + v * y i + charge _ w = u * (x i + charge x w) + v * (y i + charge y w)
    rw [ih]
    ring

private theorem charge_le {x y : Fin s → ℝ} (h : x ≤ y) (w : List (Fin s)) :
    charge x w ≤ charge y w := by
  induction w with
  | nil => rfl
  | cons i w ih => exact add_le_add (h i) ih

/-- Mixing admissible rate vectors mixes their uniform intercepts. Decreasing every
component of a rate preserves the same intercept on every chronological word. -/
theorem convex_downward_rates (A : Fin s → Mat d) (p : ℕ) :
    Convex ℝ {q | VectorAdmitted A p q} ∧
      ∀ x y : Fin s → ℝ, x ≤ y → VectorAdmitted A p y → VectorAdmitted A p x := by
  constructor
  · rintro x ⟨C,hC⟩ y ⟨D,hD⟩ u v hu hv huv
    refine ⟨u*C+v*D,fun w i j nz => ?_⟩
    rw [charge_mix]
    have low := mul_le_mul_of_nonneg_left (hC w i j nz) hu
    have high := mul_le_mul_of_nonneg_left (hD w i j nz) hv
    have mass := congrArg (· * (padicValRat p (actual A w i j) : ℝ)) huv
    dsimp at mass
    rw [add_mul,one_mul] at mass
    rw [mul_sub] at low high
    linarith
  · rintro x y h ⟨C,hw⟩
    exact ⟨C,fun w i j nz => (sub_le_sub_right (charge_le h w) _).trans (hw w i j nz)⟩

end JointRates



open RationalPolyhedron

section ConvexUnion

variable {s : ℕ}

private def hset (H : Finset (RationalInequality s 0)) : Set (Fin s → ℝ) :=
  {x | ∀ f ∈ H, (f.offset : ℝ) + linearEval f.source x ≤ 0}

private def perspective (H : Finset (RationalInequality s 0)) (u : ℝ) (y : Fin s → ℝ) :=
  ∀ f ∈ H, u*(f.offset : ℝ) + linearEval f.source y ≤ 0

private theorem linear_smul (a : Fin s → ℚ) (x : Fin s → ℝ) (t : ℝ) :
    linearEval a (t • x) = t * linearEval a x := by
  unfold linearEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (a i : ℝ)*(t*x i) = _
  ring

private theorem linear_add (a : Fin s → ℚ) (x y : Fin s → ℝ) :
    linearEval a (x+y) = linearEval a x + linearEval a y := by
  simp [linearEval,mul_add,Finset.sum_add_distrib]

private theorem linear_sub (a : Fin s → ℚ) (x y : Fin s → ℝ) :
    linearEval a (x-y) = linearEval a x - linearEval a y := by
  simp [linearEval,mul_sub,Finset.sum_sub_distrib]

private theorem perspective_one (H : Finset (RationalInequality s 0)) (x : Fin s → ℝ) :
    perspective H 1 x ↔ x ∈ hset H := by simp [perspective,hset]

private theorem perspective_zero (H : Finset (RationalInequality s 0)) : perspective H 0 0 := by
  simp [perspective,linearEval]

private theorem perspective_mix (H : Finset (RationalInequality s 0)) {u v a b : ℝ} {x y : Fin s → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : perspective H u x) (hy : perspective H v y) :
    perspective H (a*u+b*v) (a • x + b • y) := by
  intro f hf
  rw [linear_add,linear_smul,linear_smul]
  have p := mul_le_mul_of_nonneg_left (hx f hf) ha
  have q := mul_le_mul_of_nonneg_left (hy f hf) hb
  linarith

private theorem perspective_normalize (H : Finset (RationalInequality s 0)) {u : ℝ} (hu : 0 < u)
    {y : Fin s → ℝ} (h : perspective H u y) : u⁻¹ • y ∈ hset H := by
  intro f hf
  rw [linear_smul]
  calc (f.offset : ℝ) + u⁻¹ * linearEval f.source y
      = (u*(f.offset:ℝ) + linearEval f.source y)/u := by field_simp; ring
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (h f hf) hu.le

private noncomputable def joinedForms (H K : Finset (RationalInequality s 0)) :
    Finset (RationalInequality s (s+1)) := by
  classical
  let lower : RationalInequality s (s+1) := ⟨0,0,Fin.cons (-1) 0⟩
  let upper : RationalInequality s (s+1) := ⟨-1,0,Fin.cons 1 0⟩
  let left (f : RationalInequality s 0) : RationalInequality s (s+1) := ⟨0,0,Fin.cons f.offset f.source⟩
  let right (f : RationalInequality s 0) : RationalInequality s (s+1) :=
    ⟨f.offset,f.source,Fin.cons (-f.offset) (-f.source)⟩
  exact {lower,upper} ∪ H.image left ∪ K.image right

private theorem join_feasible (H K : Finset (RationalInequality s 0)) (x : Fin s → ℝ) :
    (∃ z : Fin (s+1) → ℝ, ∀ f ∈ joinedForms H K, affineValue f x z ≤ 0) ↔
      ∃ (u : ℝ) (y : Fin s → ℝ), 0 ≤ u ∧ u ≤ 1 ∧ perspective H u y ∧ perspective K (1-u) (x-y) := by
  have split (u : ℝ) (y : Fin s → ℝ) : (∀ f ∈ joinedForms H K, affineValue f x (Fin.cons u y) ≤ 0) ↔
      0 ≤ u ∧ u ≤ 1 ∧ perspective H u y ∧ perspective K (1-u) (x-y) := by
    classical
    simp only [joinedForms,Finset.forall_mem_union,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,
      Finset.forall_mem_image,affineValue,linearEval,perspective,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      Pi.zero_apply,Pi.neg_apply,Pi.sub_apply,Rat.cast_zero,Rat.cast_one,Rat.cast_neg,zero_mul,neg_mul,
      Finset.sum_const_zero,one_mul,mul_sub,Finset.sum_sub_distrib,Finset.sum_neg_distrib,zero_add,add_zero]
    constructor
    · rintro ⟨⟨⟨lower,upper⟩,left⟩,right⟩
      exact ⟨by linarith,by linarith,fun f hf => by linarith [left hf],fun f hf => by linarith [right hf]⟩
    · rintro ⟨lower,upper,left,right⟩
      exact ⟨⟨⟨by linarith,by linarith⟩,fun f hf => by linarith [left f hf]⟩,fun f hf => by linarith [right f hf]⟩
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z 0,Fin.tail z,(split _ _).1 ?_⟩
    simpa only [Fin.cons_self_tail] using h
  · rintro ⟨u,y,h⟩
    exact ⟨Fin.cons u y,(split u y).2 h⟩

private theorem binary_envelope (H K : Finset (RationalInequality s 0)) (C : Set (Fin s → ℝ))
    (cv : Convex ℝ C) (closed : IsClosed C) (hH : hset H ⊆ C) (hK : hset K ⊆ C)
    (nonH : (hset H).Nonempty) (nonK : (hset K).Nonempty) :
    ∃ G : Finset (RationalInequality s 0), hset H ⊆ hset G ∧ hset K ⊆ hset G ∧ hset G ⊆ C := by
  obtain ⟨G,project⟩ := project_rational_inequalities (joinedForms H K)
  have feasible (x : Fin s → ℝ) : x ∈ hset G ↔
      ∃ (u : ℝ) (y : Fin s → ℝ), 0 ≤ u ∧ u ≤ 1 ∧ perspective H u y ∧ perspective K (1-u) (x-y) :=
    (project x).symm.trans (join_feasible H K x)
  refine ⟨G,fun x hx => (feasible x).2 ⟨1,x,zero_le_one,le_rfl,(perspective_one H x).2 hx,?_⟩,
    fun x hx => (feasible x).2 ⟨0,0,le_rfl,zero_le_one,perspective_zero H,?_⟩,?_⟩
  · simpa using perspective_zero K
  · simpa using (perspective_one K x).2 hx
  intro x hx
  obtain ⟨u,y,hu,hu',hy,hz⟩ := (feasible x).1 hx
  obtain ⟨a,ha⟩ := nonH
  obtain ⟨b,hb⟩ := nonK
  let center := (1/2:ℝ) • (a+b)
  have interior : openSegment ℝ x center ⊆ C := by
    rintro _ ⟨r,t,hr,ht,hrt,rfl⟩
    let v := r*u+t/2
    let w := r*(1-u)+t/2
    let Y := r • y + (t/2) • a
    let Z := r • (x-y) + (t/2) • b
    have vp : 0 < v := add_pos_of_nonneg_of_pos (mul_nonneg hr.le hu) (half_pos ht)
    have wp : 0 < w := add_pos_of_nonneg_of_pos (mul_nonneg hr.le (sub_nonneg.mpr hu')) (half_pos ht)
    have sum : v+w=1 := by dsimp [v,w]; linarith
    have hY : perspective H v Y := by
      simpa [v,Y] using perspective_mix H hr.le (half_pos ht).le hy ((perspective_one H a).2 ha)
    have hZ : perspective K w Z := by
      simpa [w,Z] using perspective_mix K hr.le (half_pos ht).le hz ((perspective_one K b).2 hb)
    have m := cv (hH (perspective_normalize H vp hY)) (hK (perspective_normalize K wp hZ)) vp.le wp.le sum
    rw [smul_smul,smul_smul,mul_inv_cancel₀ vp.ne',mul_inv_cancel₀ wp.ne',one_smul,one_smul] at m
    have eq : r • x + t • center = Y + Z := by
      ext i
      simp [center,Y,Z,Pi.smul_apply,smul_eq_mul]
      ring
    exact eq ▸ m
  exact (closed.closure_subset_iff.mpr interior)
    (segment_subset_closure_openSegment (left_mem_segment ℝ x center))

private theorem finite_envelope {ι : Type*} (I : Finset ι) (B : ι → Finset (RationalInequality s 0))
    (C : Set (Fin s → ℝ)) (cv : Convex ℝ C) (closed : IsClosed C)
    (inside : ∀ i ∈ I, hset (B i) ⊆ C) :
    ∃ G : Finset (RationalInequality s 0), (∀ i ∈ I, hset (B i) ⊆ hset G) ∧ hset G ⊆ C := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    let impossible : RationalInequality s 0 := ⟨1,0,0⟩
    refine ⟨{impossible},by simp,fun x hx => ?_⟩
    have := hx impossible (Finset.mem_singleton_self _)
    norm_num [impossible,linearEval] at this
  | insert i I fresh ih =>
    obtain ⟨G,cover,hG⟩ := ih (fun j hj => inside j (Finset.mem_insert_of_mem hj))
    have hB := inside i (Finset.mem_insert_self _ _)
    by_cases hasB : (hset (B i)).Nonempty
    · by_cases hasG : (hset G).Nonempty
      · obtain ⟨P,hP,hQ,hC⟩ := binary_envelope (B i) G C cv closed hB hG hasB hasG
        exact ⟨P,fun j hj => (Finset.mem_insert.mp hj).elim (fun eq => eq ▸ hP)
          (fun mem => (cover j mem).trans hQ),hC⟩
      · exact ⟨B i,fun j hj => (Finset.mem_insert.mp hj).elim (fun eq => eq ▸ Set.Subset.rfl)
          (fun mem x hx => (hasG ⟨x,cover j mem hx⟩).elim),hB⟩
    · exact ⟨G,fun j hj => (Finset.mem_insert.mp hj).elim
        (fun eq x hx => (hasB ⟨x,eq ▸ hx⟩).elim) (fun mem => cover j mem),hG⟩

private noncomputable def chartInequalities {d : ℕ} (A : Fin s → Mat d) (p : ℕ) (b : Chart s d) :
    Finset (RationalInequality s 0) := by
  classical
  let nonzero := Finset.univ.filter (fun i : LongTag s d × Fin d => coordinate A b i.1 i.2 ≠ 0)
  exact nonzero.image fun i => ⟨-(padicValRat p (coordinate A b i.1 i.2):ℚ),
    fun j => ((longWord i.1).count j:ℚ)-((shortWord (b i.2)).count j:ℚ),0⟩

private theorem chart_hset {d : ℕ} (A : Fin s → Mat d) (p : ℕ) (b : Chart s d) :
    hset (chartInequalities A p b) = polyhedron A p b := by
  classical
  ext x
  simp only [hset,Set.mem_setOf_eq,chartInequalities,Finset.forall_mem_image,Finset.mem_filter,
    Finset.mem_univ,true_and,Prod.forall,linearEval,Rat.cast_neg,Rat.cast_intCast,Rat.cast_sub,Rat.cast_natCast,
    polyhedron]
  constructor <;> intro h a i j nz <;> linarith [h a i j nz]

/-- The all-word source contract is a single finite intersection of closed rational
half-spaces, obtained by eliminating the variables of the finite family of tagged row charts. -/
theorem single_rate_system {d : ℕ} (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] :
    ∃ H : Finset ((Fin s → ℚ) × ℚ), ∀ x : Fin s → ℝ, VectorAdmitted A p x ↔
      ∀ row ∈ H, (∑ i, (row.1 i : ℝ)*x i) ≤ (row.2 : ℝ) := by
  classical
  let I := {b : Chart s d // Valid A b}
  let C := {x | VectorAdmitted A p x}
  have source : C = chartUnion A p := (source_vector_region A p).1
  have contains (b : I) : hset (chartInequalities A p b.val) ⊆ C := by
    rw [source,chart_hset]
    exact Set.subset_iUnion (fun c : I => polyhedron A p c.val) b
  obtain ⟨G,cover,within⟩ := finite_envelope (Finset.univ : Finset I) (fun b => chartInequalities A p b.val) C
    (convex_downward_rates A p).1 (source_vector_region A p).2 (fun b _ => contains b)
  have eq : C = hset G := by
    apply Set.Subset.antisymm _ within
    intro x hx
    rw [source] at hx
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hx
    exact cover b (Finset.mem_univ _) (by rwa [chart_hset])
  refine ⟨G.image (fun f => (f.source,-f.offset)),fun x => ?_⟩
  change x ∈ C ↔ _
  rw [eq]
  simp only [hset,Set.mem_setOf_eq,Finset.forall_mem_image,linearEval,Rat.cast_neg]
  constructor
  · intro h f hf
    linarith [h f hf]
  · intro h f hf
    linarith [h hf]

end ConvexUnion

section CoupledExample

/-- The two source actions E₁₂ and pᵃE₂₁ act on rows in chronological order. -/
def coupledUnits (p a : ℕ) : Fin 2 → Mat 2 :=
  ![!![0,1;0,0],!![0,0;(p:ℚ)^a,0]]

private theorem coupled_pair (p a : ℕ) (v t : Fin 2) (w : List (Fin 2)) (i k : Fin 2) :
    actual (coupledUnits p a) (v::t::w) i k =
      if v=t then 0 else if i=v then (p:ℚ)^a * actual (coupledUnits p a) w i k else 0 := by
  fin_cases v <;> fin_cases t <;> fin_cases i <;>
    norm_num [actual,coupledUnits,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

private theorem prime_power_order (p : ℕ) [Fact p.Prime] (n : ℕ) : padicValRat p ((p:ℚ)^n) = n := by
  simpa [padicValRat.self (Fact.out : p.Prime).one_lt] using
    (padicValRat.pow (p := p) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:ℚ)≠0) (k := n))

/-- For every prime, exponent and real rate vector, all chronological words obey an
intercept C exactly on the coupled half-space and above the stated sharp piecewise-affine bound. -/
theorem coupled_rate_contract (p a : ℕ) [Fact p.Prime] (q : Fin 2 → ℝ) (C : ℝ) :
    (∀ w i j, actual (coupledUnits p a) w i j ≠ 0 →
      charge q w - (padicValRat p (actual (coupledUnits p a) w i j) : ℝ) ≤ C) ↔
    q 0 + q 1 ≤ (a:ℝ) ∧ max 0 (max (q 0) (q 1 - (a:ℝ))) ≤ C := by
  let A := coupledUnits p a
  have pnz : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  constructor
  · intro all
    let pair (k : ℕ) := (List.replicate k ([0,1] : List (Fin 2))).flatten
    have atPair (k : ℕ) : actual A (pair k) 0 0 = (p:ℚ)^(a*k) ∧
        charge q (pair k) = (k:ℝ)*(q 0+q 1) := by
      induction k with
      | zero => simp [pair,actual,charge]
      | succ k ih =>
        have step : pair (k+1) = 0::1::pair k := by simp [pair,List.replicate_succ]
        rw [step]
        constructor
        · rw [coupled_pair]
          simpa [Nat.mul_succ,pow_add,mul_comm] using congrArg ((p:ℚ)^a * ·) ih.1
        · change q 0 + (q 1 + charge q (pair k)) = _
          rw [ih.2]
          push_cast
          ring
    have ray (k : ℕ) : (k:ℝ)*(q 0+q 1) - (a:ℝ)*k ≤ C := by
      obtain ⟨entry,total⟩ := atPair k
      have h := all (pair k) 0 0 (by change actual A _ _ _ ≠ 0; rw [entry]; exact pow_ne_zero _ pnz)
      change charge q (pair k) - (padicValRat p (actual A (pair k) 0 0) : ℝ) ≤ C at h
      rw [entry,total,prime_power_order] at h
      exact_mod_cast h
    have slope : q 0 + q 1 ≤ (a:ℝ) := by
      by_contra! high
      have pos : 0 < q 0+q 1-(a:ℝ) := by linarith
      obtain ⟨k,hk⟩ := exists_nat_gt (C/(q 0+q 1-(a:ℝ)))
      have larger := (div_lt_iff₀ pos).1 hk
      nlinarith [ray k]
    have empty := all [] 0 0 (by simp [actual])
    have first := all [0] 0 1 (by norm_num [actual,coupledUnits])
    have second := all [1] 1 0 (by simpa [actual,coupledUnits] using pow_ne_zero a pnz)
    exact ⟨slope,max_le (by simpa [charge,actual] using empty) (max_le
      (by simpa [charge,actual,coupledUnits] using first)
      (by simpa [charge,actual,coupledUnits,prime_power_order] using second))⟩
  · rintro ⟨slope,bound⟩
    obtain ⟨zero,bound⟩ := max_le_iff.mp bound
    obtain ⟨first,second⟩ := max_le_iff.mp bound
    have short (w : List (Fin 2)) (hw : w.length < 2) (i j : Fin 2) (nz : actual A w i j ≠ 0) :
        charge q w - (padicValRat p (actual A w i j) : ℝ) ≤ C := by
      cases w with
      | nil =>
        by_cases same : i=j
        · subst j; simpa [charge,actual] using zero
        · exact (nz (by simp [actual,Matrix.one_apply,same])).elim
      | cons v tail =>
        have noTail : tail = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at hw
          omega
        subst tail
        fin_cases v <;> fin_cases i <;> fin_cases j <;>
          norm_num [A,actual,coupledUnits,charge,prime_power_order] at nz ⊢ <;> linarith
    suffices all : ∀ n (w : List (Fin 2)), w.length = n → ∀ i j, actual A w i j ≠ 0 →
        charge q w - (padicValRat p (actual A w i j) : ℝ) ≤ C from fun w => all _ w rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw i j nz
      by_cases small : w.length < 2
      · exact short w small i j nz
      obtain ⟨v,t,tail,rfl⟩ : ∃ v t tail, w=v::t::tail := by
        cases w with
        | nil => simp at small
        | cons v w =>
          cases w with
          | nil => simp at small
          | cons t w => exact ⟨v,t,w,rfl⟩
      rw [coupled_pair] at nz ⊢
      by_cases repeated : v=t
      · simp [repeated] at nz
      by_cases row : i=v
      · simp only [repeated,row,if_false,if_true] at nz ⊢
        have tnz := right_ne_zero_of_mul nz
        have shorter : tail.length < n := by simp at hw; omega
        have prev := ih tail.length shorter tail rfl v j tnz
        have letters : q v + q t = q 0 + q 1 := by
          fin_cases v <;> fin_cases t <;> simp_all [add_comm]
        change q v + (q t + charge q tail) - _ ≤ C
        rw [padicValRat.mul (pow_ne_zero _ pnz) tnz,prime_power_order]
        push_cast
        linarith
      · simp [repeated,row] at nz

end CoupledExample

/-! ## Exact word-length slopes and the joint spectral radius -/

open Filter Topology Set

section LengthRates

variable {s d : ℕ}

private noncomputable def lengthTags (s d k : ℕ) : Finset (List (Fin s) × Fin d × Fin d) :=
  (List.finite_length_eq (Fin s) k).toFinset ×ˢ Finset.univ

private theorem mem_lengthTags {k : ℕ} {w : List (Fin s)} {i j : Fin d} :
    (w,i,j) ∈ lengthTags s d k ↔ w.length = k := by simp [lengthTags]

private noncomputable def orderValues (A : Fin s → Mat d) (p k : ℕ) : Finset ℤ := by
  classical
  exact ((lengthTags s d k).filter (fun z => actual A z.1 z.2.1 z.2.2 ≠ 0)).image
    (fun z => padicValRat p (actual A z.1 z.2.1 z.2.2))

private theorem mem_orderValues (A : Fin s → Mat d) (p k : ℕ) (a : ℤ) :
    a ∈ orderValues A p k ↔ ∃ (w : List (Fin s)) (i j : Fin d),
      w.length = k ∧ actual A w i j ≠ 0 ∧ padicValRat p (actual A w i j) = a := by
  classical
  simp only [orderValues,Finset.mem_image,Finset.mem_filter,Prod.exists,mem_lengthTags]
  constructor
  · rintro ⟨w,i,j,⟨hw,hz⟩,he⟩
    exact ⟨w,i,j,hw,hz,he⟩
  · rintro ⟨w,i,j,hw,hz,he⟩
    exact ⟨w,i,j,⟨hw,hz⟩,he⟩

/-- The minimum of the valuations of the nonzero entries of all products of exactly k
letters. An empty layer has value infinity, including a layer with no words. -/
noncomputable def wordOrder (A : Fin s → Mat d) (p k : ℕ) : WithTop ℤ := (orderValues A p k).min

theorem wordOrder_top (A : Fin s → Mat d) (p k : ℕ) :
    wordOrder A p k = ⊤ ↔ ∀ w : List (Fin s), w.length = k → (w.map A).prod = 0 := by
  classical
  rw [wordOrder,Finset.min_eq_top,Finset.eq_empty_iff_forall_not_mem]
  constructor
  · intro h w hw
    ext i j
    by_contra bad
    exact h _ ((mem_orderValues A p k _).2 ⟨w,i,j,hw,bad,rfl⟩)
  · rintro h a ha
    obtain ⟨w,i,j,hw,nz,_⟩ := (mem_orderValues A p k a).1 ha
    exact nz (by simp [actual,h w hw])

private theorem longer_zero (A : Fin s → Mat d) {k : ℕ}
    (h : ∀ w : List (Fin s), w.length = k → (w.map A).prod = 0)
    (w : List (Fin s)) (hw : k ≤ w.length) : (w.map A).prod = 0 := by
  have eq : (w.take k ++ w.drop k).map A = w.map A := by rw [List.take_append_drop]
  rw [← eq,List.map_append,List.prod_append,h _ (by simp [Nat.min_eq_left hw]),zero_mul]

private theorem orderValues_nonempty (A : Fin s → Mat d) (p : ℕ)
    (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) (k : ℕ) :
    (orderValues A p k).Nonempty := by
  classical
  by_contra empty
  have top : wordOrder A p k = ⊤ :=
    Finset.min_eq_top.mpr (Finset.not_nonempty_iff_eq_empty.mp empty)
  exact live ((eventual_zero_iff_length_d A).1 ⟨k,longer_zero A ((wordOrder_top A p k).1 top)⟩)

/-- In the nonnilpotent case the canonical integer member of each exact length layer. -/
noncomputable def finiteBeta (A : Fin s → Mat d) (p : ℕ)
    (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) (k : ℕ) : ℤ :=
  (orderValues A p k).min' (orderValues_nonempty A p live k)

theorem beta_attained (A : Fin s → Mat d) (p : ℕ)
    (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) (k : ℕ) :
    wordOrder A p k = (finiteBeta A p live k : ℤ) ∧
    (∃ (w : List (Fin s)) (i j : Fin d), w.length = k ∧ actual A w i j ≠ 0 ∧
      padicValRat p (actual A w i j) = finiteBeta A p live k) ∧
    ∀ (w : List (Fin s)) (i j : Fin d), w.length = k → actual A w i j ≠ 0 →
      finiteBeta A p live k ≤ padicValRat p (actual A w i j) := by
  refine ⟨(Finset.coe_min' _).symm, (mem_orderValues A p k _).1 (Finset.min'_mem _ _),?_⟩
  exact fun w i j hw nz => Finset.min'_le _ _ ((mem_orderValues A p k _).2 ⟨w,i,j,hw,nz,rfl⟩)

theorem beta_superadditive (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) (m n : ℕ) :
    finiteBeta A p live m + finiteBeta A p live n ≤ finiteBeta A p live (m+n) := by
  obtain ⟨w,i,j,hw,nz,eq⟩ := (beta_attained A p live (m+n)).2.1
  let u := w.take m
  let v := w.drop m
  have hu : u.length = m := by simp [u,hw]
  have hv : v.length = n := by simp [v,hw]
  have split : actual A w i j = ∑ l, actual A u i l * actual A v l j := by
    have words : u ++ v = w := List.take_append_drop .. 
    rw [← words]
    simp only [actual,List.map_append,List.prod_append,Matrix.mul_apply]
  have bound := finite_sum_order p (fun l => actual A u i l * actual A v l j) Finset.univ
    ((finiteBeta A p live m : ℝ) + finiteBeta A p live n) (fun l _ both => by
      have left := left_ne_zero_of_mul both
      have right := right_ne_zero_of_mul both
      rw [padicValRat.mul left right,Int.cast_add]
      exact_mod_cast add_le_add ((beta_attained A p live m).2.2 u i l hu left)
        ((beta_attained A p live n).2.2 v l j hv right)) (split ▸ nz)
  rw [← split,eq] at bound
  exact_mod_cast bound

/-- A constant common rate allows one uniform real intercept for all actual word entries. -/
def CommonRate (A : Fin s → Mat d) (p : ℕ) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ w i j, actual A w i j ≠ 0 →
    a * w.length - C ≤ (padicValRat p (actual A w i j) : ℝ)

private theorem common_real (A : Fin s → Mat d) (p : ℕ) (a : ℝ) :
    CommonRate A p a ↔ RealAdmitted A p 1 (fun _ => 0) (-a) := by
  have zero (w : List (Fin s)) : total (fun _ => 0) w = 0 := by simp [total]
  constructor <;> rintro ⟨C,h⟩ <;> refine ⟨-C, fun w i j nz => ?_⟩
  · have := h w i j nz
    simp only [zero,Int.cast_zero,zero_div,sub_zero,neg_mul]
    linarith
  · have e := h w i j nz
    simp only [zero,Int.cast_zero,zero_div,sub_zero,neg_mul] at e
    linarith

private theorem common_beta (A : Fin s → Mat d) (p : ℕ)
    (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) (a : ℝ) :
    CommonRate A p a ↔ ∃ C : ℝ, ∀ k : ℕ, a * k - C ≤ (finiteBeta A p live k : ℝ) := by
  constructor <;> rintro ⟨C,h⟩ <;> refine ⟨C,?_⟩
  · intro k
    obtain ⟨w,i,j,hw,nz,eq⟩ := (beta_attained A p live k).2.1
    simpa only [hw,eq] using h w i j nz
  · intro w i j nz
    exact (h w.length).trans (by exact_mod_cast (beta_attained A p live w.length).2.2 w i j rfl nz)

private theorem block_rate (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) (k : ℕ) (hk : 0 < k) :
    CommonRate A p ((finiteBeta A p live k : ℝ) / k) := by
  let B : ℕ → ℝ := fun j => finiteBeta A p live j
  let a := B k / k
  have sub : Subadditive (fun j => -B j) := by
    intro i j
    have h : B i + B j ≤ B (i+j) := by dsimp [B]; exact_mod_cast beta_superadditive A p live i j
    change -B (i+j) ≤ -B i + -B j
    linarith
  let offsets := (Finset.range k).image (fun j => a * j - B j)
  have inhabited : offsets.Nonempty := (Finset.nonempty_range_iff.mpr hk.ne').image _
  apply (common_beta A p live _).2
  refine ⟨offsets.max' inhabited,fun t => ?_⟩
  let q := t / k
  let r := t % k
  have decomp : q * k + r = t := by simpa only [q,r,Nat.mul_comm] using Nat.div_add_mod t k
  have base : a * k = B k := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')
  have step := sub.apply_mul_add_le q k r
  change -B (q*k+r) ≤ (q : ℝ) * -B k + -B r at step
  rw [decomp] at step
  have rem : a * r - B r ≤ offsets.max' inhabited := Finset.le_max' offsets _
    (Finset.mem_image_of_mem (fun j : ℕ => a * j - B j) (Finset.mem_range.mpr (Nat.mod_lt t hk)))
  have time : (q : ℝ) * k + r = t := by exact_mod_cast decomp
  change a * t - offsets.max' inhabited ≤ B t
  rw [← time,mul_add,← mul_assoc,mul_comm a (q:ℝ),mul_assoc,base]
  linarith

/-- The maximum genuine p-adic absolute value among all length-k product entries,
with zero included so this is defined for empty alphabets and zero layers. -/
noncomputable def maxLengthNorm (A : Fin s → Mat d) (p k : ℕ) : ℝ :=
  let values := insert (0 : ℝ) ((lengthTags s d k).image
    (fun z => (padicNorm p (actual A z.1 z.2.1 z.2.2) : ℝ)))
  values.max' (Finset.insert_nonempty _ _)

private theorem maxNorm_eq (A : Fin s → Mat d) (p k : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (all : ∀ w i j, w.length = k → (padicNorm p (actual A w i j) : ℝ) ≤ a)
    (hits : a = 0 ∨ ∃ w i j, w.length = k ∧ (padicNorm p (actual A w i j) : ℝ) = a) :
    maxLengthNorm A p k = a := by
  classical
  let f (z : List (Fin s) × Fin d × Fin d) := (padicNorm p (actual A z.1 z.2.1 z.2.2) : ℝ)
  let values := insert (0 : ℝ) ((lengthTags s d k).image f)
  change values.max' _ = a
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · obtain ⟨⟨w,i,j⟩,hw,rfl⟩ := Finset.mem_image.mp hx
      exact all w i j (mem_lengthTags.mp hw)
  · apply Finset.le_max'
    rcases hits with rfl | ⟨w,i,j,hw,eq⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(w,i,j),mem_lengthTags.mpr hw,eq⟩)

/-- The attained worst max-entry norm at each exact length uses the exponent of the same
actual product entries whose minimum defines beta. Negative valuations are allowed. -/
theorem beta_max_norm (A : Fin s → Mat d) (p : ℕ) [hp : Fact p.Prime]
    (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) (k : ℕ) :
    maxLengthNorm A p k = (p : ℝ) ^ (-(finiteBeta A p live k : ℝ)) := by
  have one : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have cv (x : ℚ) (nz : x ≠ 0) : (padicNorm p x : ℝ) = (p : ℝ) ^ (-(padicValRat p x : ℝ)) := by
    rw [padicNorm.eq_zpow_of_nonzero nz,Rat.cast_zpow,Rat.cast_natCast,← Real.rpow_intCast,Int.cast_neg]
  apply maxNorm_eq A p k _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro w i j hw
    by_cases zero : actual A w i j = 0
    · simp [zero,Real.rpow_nonneg (Nat.cast_nonneg p)]
    · rw [cv _ zero]
      apply Real.rpow_le_rpow_of_exponent_le one
      exact neg_le_neg (by exact_mod_cast (beta_attained A p live k).2.2 w i j hw zero)
  · obtain ⟨w,i,j,hw,nz,eq⟩ := (beta_attained A p live k).2.1
    exact Or.inr ⟨w,i,j,hw,by rw [cv _ nz,eq]⟩

/-- For every nonnilpotent finite family of rational matrices, the maximal uniform common
rate is attained, has reduced denominator at most the dimension, and is both the
limit and supremum of the actual length-k normalized minima. The last limit is the
non-Archimedean joint spectral radius, using the maximum of the actual entry norms. -/
theorem exact_word_rate (A : Fin s → Mat d) (p : ℕ) [hp : Fact p.Prime]
    (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) :
    ∃ μ : ℚ, μ.den ≤ d ∧ IsGreatest {a | CommonRate A p a} (μ : ℝ) ∧
      IsLUB ((fun k : ℕ => (finiteBeta A p live k : ℝ) / k) '' Ici 1) (μ : ℝ) ∧
      Tendsto (fun k : ℕ => (finiteBeta A p live k : ℝ) / k) atTop (𝓝 (μ : ℝ)) ∧
      Tendsto (fun k : ℕ => (maxLengthNorm A p k) ^ (1 / (k : ℝ))) atTop (𝓝 ((p : ℝ) ^ (-(μ : ℝ)))) := by
  obtain ⟨_,f,_,den,_,_,ray,_⟩ := source_critical A p 1 (by decide) (fun _ => 0) live
  let μ : ℚ := -f
  have threshold (a : ℝ) : CommonRate A p a ↔ a ≤ (μ : ℝ) := by
    rw [common_real,ray]
    simp only [μ,Rat.cast_neg]
    constructor <;> intro h <;> linarith
  have top : IsGreatest {a | CommonRate A p a} (μ : ℝ) :=
    ⟨(threshold _).2 le_rfl,fun _ h => (threshold _).1 h⟩
  have upper (k : ℕ) (hk : 0 < k) :
      (finiteBeta A p live k : ℝ)/k ≤ (μ : ℝ) := (threshold _).1 (block_rate A p live k hk)
  obtain ⟨C,hC⟩ := (common_beta A p live (μ:ℝ)).1 top.1
  have lower (k : ℕ) (hk : 0 < k) : (μ : ℝ) - C/k ≤ (finiteBeta A p live k : ℝ)/k := by
    have pos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [le_div_iff₀ pos,sub_mul,div_mul_cancel₀ C pos.ne']
    exact hC k
  have van : Tendsto (fun k : ℕ => C / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have conv : Tendsto (fun k : ℕ => (finiteBeta A p live k : ℝ)/k) atTop (𝓝 (μ : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k : ℕ => (μ : ℝ) - C/k)
      (h := fun _ : ℕ => (μ : ℝ))
    · simpa using (tendsto_const_nhds (x := (μ : ℝ))).sub van
    · exact tendsto_const_nhds
    · exact eventually_atTop.2 ⟨1,fun k hk => lower k hk⟩
    · exact eventually_atTop.2 ⟨1,fun k hk => upper k hk⟩
  refine ⟨μ,by simpa [μ] using den, top, ?_,conv,?_⟩
  · constructor
    · rintro _ ⟨k,hk,rfl⟩
      exact upper k hk
    · intro t ht
      apply le_of_tendsto conv
      exact eventually_atTop.2 ⟨1,fun k hk => ht ⟨k,hk,rfl⟩⟩
  · have pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    have powlim : Tendsto (fun k : ℕ => (p : ℝ) ^ (-((finiteBeta A p live k : ℝ)/k)))
        atTop (𝓝 ((p : ℝ) ^ (-(μ : ℝ)))) :=
      (tendsto_const_nhds.rpow conv.neg (Or.inl pos.ne'))
    apply powlim.congr
    intro k
    rw [beta_max_norm,← Real.rpow_mul pos.le]
    congr 1
    ring

/-- In the jointly nilpotent branch every real common rate is admissible, each layer from
the ambient dimension onward has order infinity, and its joint spectral radius is zero. -/
theorem nilpotent_profile (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (h : ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) :
    (∀ a : ℝ, CommonRate A p a) ∧ (∀ k, d ≤ k → wordOrder A p k = ⊤ ∧ maxLengthNorm A p k = 0) ∧
    Tendsto (fun k : ℕ => (maxLengthNorm A p k) ^ (1 / (k : ℝ))) atTop (𝓝 0) := by
  have zero (k : ℕ) (hk : d ≤ k) :
      wordOrder A p k = ⊤ ∧ maxLengthNorm A p k = 0 := by
    have none (w : List (Fin s)) (hw : w.length = k) :=
      longer_zero A h w (hk.trans_eq hw.symm)
    refine ⟨(wordOrder_top A p k).2 none, maxNorm_eq A p k 0 le_rfl ?_ (Or.inl rfl)⟩
    intro w i j hw
    simp [actual,none w hw]
  refine ⟨fun a => (common_real A p a).2 (nilpotent_real_shifts A p 1 _ h _), zero,?_⟩
  apply tendsto_const_nhds.congr'
  refine eventually_atTop.2 ⟨max 1 d,fun k hk => ?_⟩
  have pos : 0 < k := (le_max_left 1 d).trans hk
  change 0 = (maxLengthNorm A p k) ^ (1 / (k:ℝ))
  rw [(zero k ((le_max_right 1 d).trans hk)).2,Real.zero_rpow (by positivity : 1 / (k:ℝ) ≠ 0)]

private theorem constant_charge (a : ℝ) (w : List (Fin s)) :
    charge (fun _ => a) w = a * w.length := by
  induction w with
  | nil => simp [charge]
  | cons i w ih =>
    change a + charge (fun _ => a) w = _
    simp only [ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

/-- The sharp uniform intercept for any admissible common rate is the maximal deficit
at a length strictly below the dimension. The short length is attained by a genuine word. -/
theorem short_length_intercept (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0)
    (a : ℝ) (ha : CommonRate A p a) :
    ∃ j : ℕ, j < d ∧ 0 ≤ a * j - (finiteBeta A p live j : ℝ) ∧
      ∀ C : ℝ, (∀ k : ℕ, a * k - C ≤ (finiteBeta A p live k : ℝ)) ↔
        a * j - (finiteBeta A p live j : ℝ) ≤ C := by
  have hd : 0 < d := by
    by_contra! hz
    obtain rfl : d = 0 := by omega
    exact live fun _ _ => funext fun i => i.elim0
  have compare (C : ℝ) :
      (∀ k : ℕ, a * k - C ≤ (finiteBeta A p live k : ℝ)) ↔
      (∀ w i l, actual A w i l ≠ 0 →
        charge (fun _ => a) w - (padicValRat p (actual A w i l) : ℝ) ≤ C) := by
    constructor
    · intro h w i l nz
      have min : (finiteBeta A p live w.length : ℝ) ≤ padicValRat p (actual A w i l) :=
        by exact_mod_cast (beta_attained A p live w.length).2.2 w i l rfl nz
      rw [constant_charge]
      linarith [h w.length]
    · intro h k
      obtain ⟨w,i,l,hw,nz,eq⟩ := (beta_attained A p live k).2.1
      have b := h w i l nz
      rw [constant_charge,hw,eq] at b
      linarith
  obtain ⟨C,hC⟩ := (common_beta A p live a).1 ha
  obtain ⟨w,i,l,hw,nz,nonneg,sharp⟩ := sharp_real_intercept A p hd (fun _ => a) ⟨C,(compare C).1 hC⟩
  have min : (finiteBeta A p live w.length : ℝ) ≤ padicValRat p (actual A w i l) :=
    by exact_mod_cast (beta_attained A p live w.length).2.2 w i l rfl nz
  have all := (compare _).2 ((sharp _).2 le_rfl) w.length
  rw [constant_charge] at all nonneg
  have same : (padicValRat p (actual A w i l) : ℝ) = finiteBeta A p live w.length := by linarith
  refine ⟨w.length,hw,by rwa [← same],fun t => ?_⟩
  simpa only [constant_charge,same] using (compare t).trans (sharp t)

private theorem beta_zero (A : Fin s → Mat d) (p : ℕ)
    (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) : finiteBeta A p live 0 = 0 := by
  obtain ⟨w,i,j,hw,nz,eq⟩ := (beta_attained A p live 0).2.1
  have emp := List.length_eq_zero_iff.mp hw
  subst w
  by_cases ij : i = j
  · subst j
    simpa [actual] using eq.symm
  · simp [actual,Matrix.one_apply,ij] at nz

/-- For p-integral letters, the uniform error in the optimal slope is at most μ(d−1) in
every order, including zero. Consequently μ is nonnegative and bounded by beta at depth d. -/
theorem integral_order_bounds (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0)
    (integral : ∀ a i j, A a i j ≠ 0 → 0 ≤ padicValRat p (A a i j))
    {μ : ℝ} (optimal : IsGreatest {a | CommonRate A p a} μ) :
    0 ≤ μ ∧ μ ≤ finiteBeta A p live d ∧ ∀ k : ℕ,
      μ * k - μ * (d-1 : ℕ) ≤ (finiteBeta A p live k : ℝ) ∧ (finiteBeta A p live k : ℝ) ≤ μ * k := by
  have first : 0 ≤ finiteBeta A p live 1 := by
    obtain ⟨w,i,j,hw,nz,eq⟩ := (beta_attained A p live 1).2.1
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hw
    simp only [actual,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at eq nz
    rw [← eq]
    exact integral a i j nz
  have positive (k : ℕ) : 0 ≤ finiteBeta A p live k := by
    induction k with
    | zero => rw [beta_zero]
    | succ k ih => exact (add_nonneg ih first).trans (beta_superadditive A p live k 1)
  have nonneg : 0 ≤ μ := optimal.2 ((common_beta A p live 0).2
    ⟨0,fun k => by simpa using (show (0 : ℝ) ≤ finiteBeta A p live k by exact_mod_cast positive k)⟩)
  obtain ⟨j,hj,_,sharp⟩ := short_length_intercept A p live μ optimal.1
  have bound (k : ℕ) : μ*k-μ*(d-1 : ℕ) ≤ (finiteBeta A p live k : ℝ) := by
    apply (sharp _).2 _ k
    exact (sub_le_self _ (by exact_mod_cast positive j)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show j ≤ d-1 by omega)) nonneg)
  refine ⟨nonneg,?_,fun k => ⟨bound k,?_⟩⟩
  · have hd : 1 ≤ d := by omega
    have lower := bound d
    rw [Nat.cast_sub hd,Nat.cast_one] at lower
    linarith
  · cases k with
    | zero => simp [beta_zero]
    | succ k =>
      have h := optimal.2 (block_rate A p live (k+1) (by omega))
      exact (div_le_iff₀ (by positivity)).1 h

end LengthRates

/-- All positive-length normalized orders are strictly below the optimal rate.
For the source [[2,1],[0,0]] one has beta at length k+1 exactly k. -/
theorem strict_finite_ratios :
    let A : Fin 1 → Mat 2 := fun _ => !![2,1;0,0]
    ∃ (live : ¬ ∀ w : List (Fin 1), w.length = 2 → (w.map A).prod = 0),
      (∀ k : ℕ, finiteBeta A 2 live (k+1) = k) ∧
      IsGreatest {a | CommonRate A 2 a} 1 ∧
      ∀ k : ℕ, 0 < k → (finiteBeta A 2 live k : ℝ)/k < 1 := by
  intro A
  let M := A 0
  have fro (w : List (Fin 1)) : (w.map A).prod = M^w.length := by
    induction w with
    | nil => simp
    | cons a w ih =>
      have e : a = 0 := Subsingleton.elim _ _
      simp [e,ih,pow_succ',M]
  have square : M*M = (2:ℚ) • M := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M,A,Matrix.mul_apply,Fin.sum_univ_two]
  have pow (k : ℕ) : M^(k+1) = (2:ℚ)^k • M := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ M (k+1),ih,Matrix.smul_mul,square,smul_smul,pow_succ]
  have form {w : List (Fin 1)} {k : ℕ} (l : w.length = k+1) (i j : Fin 2) :
      actual A w i j = (2:ℚ)^k * M i j := by
    rw [actual,fro,l,pow]
    rfl
  have ordTwo : padicValRat 2 (2:ℚ) = 1 := padicValRat.self (by decide)
  have ord (k : ℕ) : padicValRat 2 ((2:ℚ)^k) = k := by
    simpa [ordTwo] using padicValRat.pow (p:=2) (by decide : (2:ℚ) ≠ 0) (k:=k)
  have live : ¬ ∀ w : List (Fin 1), w.length = 2 → (w.map A).prod = 0 := by
    intro z
    have e := congrFun (congrFun (z [0,0] rfl) 0) 1
    change actual A [0,0] 0 1 = 0 at e
    rw [form (k:=1) rfl] at e
    norm_num [M,A] at e
  have profile (k : ℕ) : finiteBeta A 2 live (k+1) = k := by
    obtain ⟨w,i,j,hw,nz,eq⟩ := (beta_attained A 2 live (k+1)).2.1
    have fromEntry := (beta_attained A 2 live (k+1)).2.2 w 0 1 hw
    rw [form hw] at fromEntry
    have b : M 0 1 = 1 := rfl
    rw [b,mul_one,ord] at fromEntry
    apply (fromEntry (by positivity)).antisymm
    rw [form hw] at nz eq
    rw [← eq]
    have nn := right_ne_zero_of_mul nz
    rw [padicValRat.mul (by positivity) nn,ord]
    have integral : 0 ≤ padicValRat 2 (M i j) := by
      fin_cases i <;> fin_cases j <;> norm_num [A,M,ordTwo]
    omega
  obtain ⟨μ,_,top,lub,hlim,_⟩ := exact_word_rate A 2 live
  have explicitLimit : Tendsto (fun k : ℕ => (finiteBeta A 2 live k : ℝ)/k) atTop (𝓝 1) := by
    have vanish : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h : Tendsto (fun k : ℕ => 1-1/(k:ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:= (1:ℝ))).sub vanish
    apply h.congr'
    refine eventually_atTop.2 ⟨1,fun k hk => ?_⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    change 1 - 1 / ((l+1 : ℕ) : ℝ) = (finiteBeta A 2 live (l+1) : ℝ) / (l+1 : ℕ)
    rw [profile]
    push_cast
    field_simp
  have e : (μ:ℝ) = 1 := tendsto_nhds_unique hlim explicitLimit
  refine ⟨live,profile,e ▸ top,fun k hk => ?_⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [profile,div_lt_iff₀ (by positivity)]
  push_cast
  linarith

end SpectralCertificates.CriticalRate
