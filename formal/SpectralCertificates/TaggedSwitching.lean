import SpectralCertificates.Switching
import SpectralCertificates.Robust

/-! Scalar normalization, coefficient restrictions and a finite breaker for RS.01. -/

namespace SpectralCertificates.Switching

open scoped Pointwise

noncomputable section

/-- Rational p-adic order with the mathematical value +∞ at zero. -/
def rationalOrder (p : ℕ) [Fact p.Prime] : AddValuation ℚ (WithTop ℚ) :=
  AddValuation.of (fun x => if x = 0 then ⊤ else ↑(padicValRat p x : ℚ))
    (by simp) (by simp)
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      by_cases hs : x + y = 0
      · simp [hs]
      simp only [if_neg hx, if_neg hy, if_neg hs]
      exact_mod_cast padicValRat.min_le_padicValRat_add (p := p) hs)
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy), padicValRat.mul hx hy]
      norm_cast)

theorem rationalOrder_prime (p : ℕ) [Fact p.Prime] : rationalOrder p (p : ℚ) = 1 := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp [rationalOrder, hp, (Fact.out : p.Prime).ne_zero, padicValRat.self (Fact.out : p.Prime).one_lt]

variable {K d α : Type*} [Field K]

/-- Integer powers of an actual nonzero scalar have the expected additive value. -/
theorem unit_power_value (v : AddValuation K (WithTop ℚ)) (π : Kˣ) (a : ℚ)
    (hπ : v (π : K) = (a : WithTop ℚ)) (n : ℤ) :
    v ((π ^ n : Kˣ) : K) = (((n : ℚ) * a : ℚ) : WithTop ℚ) := by
  cases n with
  | ofNat m =>
    simp [v.map_pow, hπ, ← WithTop.coe_nsmul, nsmul_eq_mul]
  | negSucc m =>
    rw [Units.val_zpow_eq_zpow_val, zpow_negSucc, v.map_inv, v.map_pow, hπ,
      ← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
    apply congrArg (fun x : ℚ => (x : WithTop ℚ))
    simp [nsmul_eq_mul]
    ring

/-- For q=n/D, one parent contributes -q and an error of strength M contributes
M-q. The unit π and the equation π^D=p are explicit data of the chosen extension. -/
theorem parent_and_port_values (v : AddValuation K (WithTop ℚ)) (π p : Kˣ)
    (D : ℕ) (hD : D ≠ 0) (hp : π ^ D = p)
    (hπ : v (π : K) = ((1 / (D : ℚ) : ℚ) : WithTop ℚ)) (M n : ℤ) :
    v ((π ^ (-n) : Kˣ) : K) = ((-((n : ℚ) / D) : ℚ) : WithTop ℚ) ∧
    v ((π ^ (-n) * p ^ M : Kˣ) : K) = (((M : ℚ) - (n : ℚ) / D : ℚ) : WithTop ℚ) := by
  have hd : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  constructor
  · rw [unit_power_value v π _ hπ]
    apply congrArg (fun x : ℚ => (x : WithTop ℚ))
    push_cast
    ring
  · rw [tag_normalization π p D hp, unit_power_value v π _ hπ]
    apply congrArg (fun x : ℚ => (x : WithTop ℚ))
    push_cast
    field_simp [hd]
    ring

variable [Fintype d] [DecidableEq d]

/-- Restrict a valuation-preserving field embedding to its rings of integers. -/
def mapIntegral {F : Type*} [Field F] (u : AddValuation F (WithTop ℚ))
    (v : AddValuation K (WithTop ℚ)) (i : F →+* K) (hi : ∀ x, v (i x) = u x) :
    integers u →+* integers v where
  toFun x := ⟨i x, (mem_integers v _).mpr (by rw [hi]; exact x.property)⟩
  map_zero' := Subtype.ext i.map_zero
  map_one' := Subtype.ext i.map_one
  map_add' x y := Subtype.ext (i.map_add x y)
  map_mul' x y := Subtype.ext (i.map_mul x y)

omit [DecidableEq d] in
theorem entryOrder_eq_top (v : AddValuation K (WithTop ℚ)) (X : Matrix d d K) :
    entryOrder v X = ⊤ ↔ X = 0 := by
  rw [← top_le_iff, le_entryOrder_iff]
  constructor
  · intro h
    ext i j
    exact v.top_iff.mp (top_le_iff.mp (h i j))
  · rintro rfl
    simp

/-- Scaling an affine letter by its parent's scalar scales the nominal action
and every allowed generator, preserving the same coefficient for each port. -/
theorem scale_actual (v : AddValuation K (WithTop ℚ)) {J : Type*} [Fintype J]
    (s : K) (A : Matrix d d K) (E : J → Matrix d d K) :
    (fun X => s • X) '' actual (integers v) A E =
      actual (integers v) (s • A) (fun j => s • E j) := by
  have expand (z : J → integers v) :
      s • (A + ∑ j, z j • E j) = s • A + ∑ j, z j • (s • E j) := by
    rw [smul_add, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm s (z j) (E j)
  ext X
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, (expand z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, expand z⟩

/-- Exact normalization of the entire product in written parent-word order. -/
theorem scale_products (s : α → K) (L : α → Set (Matrix d d K)) (w : List α) :
    products (fun a => (fun X => s a • X) '' L a) w =
      (fun X => (w.map s).prod • X) '' products L w := by
  induction w with
  | nil => simp [products]
  | cons a w ih =>
    simp only [products, ih, List.map_cons, List.prod_cons]
    have factor (P Q : Matrix d d K) :
        (s a • P) * ((w.map s).prod • Q) = (s a * (w.map s).prod) • (P * Q) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext X
    constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, rfl⟩
      exact ⟨P * Q, Set.mul_mem_mul hP hQ, (factor P Q).symm⟩
    · rintro ⟨_, ⟨P, hP, Q, hQ, rfl⟩, rfl⟩
      exact ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, factor P Q⟩

/-- The same minimum is attained for every intermediate choice family. This
includes restricting the integral coefficients to an embedded coefficient field
when zero and unit coefficient choices are available. -/
theorem switching_minimum_between (v : AddValuation K (WithTop ℚ))
    {J : α → Type*} [∀ a, Fintype (J a)] (A : α → Matrix d d K)
    (E : (a : α) → J a → Matrix d d K) (L : α → Set (Matrix d d K))
    (hSmall : ∀ a, variants (A a) (E a) ⊆ L a)
    (hLarge : ∀ a, L a ⊆ actual (integers v) (A a) (E a)) (w : List α) :
    ∃ u ∈ products (fun a => variants (A a) (E a)) w,
      IsLeast (entryOrder v '' products L w) (entryOrder v u) ∧
      IsLeast (entryOrder v '' products (fun a => augmented (A a) (E a)) w) (entryOrder v u) := by
  obtain ⟨g, hg, u, hu, _, heq, hgmin, humin⟩ := switching_minimum v A E w
  refine ⟨u, hu, ⟨⟨u, products_mono hSmall w hu, rfl⟩, ?_⟩, ⟨⟨g, hg, heq⟩, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact humin x (products_mono hLarge w hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact heq ▸ hgmin x hx

/-- Coefficients can be restricted through any unital homomorphism into the
valuation ring, in particular the inclusion of integral rational coefficients. -/
def restrictedActual {R J : Type*} [CommRing R] [Fintype J]
    {v : AddValuation K (WithTop ℚ)} (φ : R →+* integers v)
    (A : Matrix d d K) (E : J → Matrix d d K) : Set (Matrix d d K) :=
  Set.range fun z : J → R => A + ∑ j, (φ (z j)) • E j

theorem restricted_between {R J : Type*} [CommRing R] [Fintype J]
    {v : AddValuation K (WithTop ℚ)} (φ : R →+* integers v)
    (A : Matrix d d K) (E : J → Matrix d d K) :
    variants A E ⊆ restrictedActual φ A E ∧ restrictedActual φ A E ⊆ actual (integers v) A E := by
  classical
  constructor
  · rintro _ (rfl | ⟨j, rfl⟩)
    · exact ⟨fun _ => 0, by simp⟩
    · exact ⟨fun i => if i = j then 1 else 0, by simp [apply_ite φ, ite_smul]⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨fun j => φ (z j), rfl⟩

omit [Fintype d] [DecidableEq d] in
theorem scale_restricted {R J : Type*} [CommRing R] [Fintype J]
    {v : AddValuation K (WithTop ℚ)} (φ : R →+* integers v)
    (s : K) (A : Matrix d d K) (E : J → Matrix d d K) :
    (fun X => s • X) '' restrictedActual φ A E =
      restrictedActual φ (s • A) (fun j => s • E j) := by
  have h (z : J → R) :
      s • (A + ∑ j, φ (z j) • E j) = s • A + ∑ j, φ (z j) • (s • E j) := by
    rw [smul_add, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm s (φ (z j)) (E j)
  ext X
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, (h z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, h z⟩

omit [Fintype d] [DecidableEq d] in
theorem normalize_rankOne (π p : Kˣ) (D : ℕ) (hp : π ^ D = p) (n M : ℤ) (b c : d → K) :
    ((π ^ (-n) : Kˣ) : K) • (((p ^ M : Kˣ) : K) • rankOne b c) =
      ((π ^ ((D : ℤ) * M - n) : Kˣ) : K) • rankOne b c := by
  rw [smul_smul]
  exact congrArg (fun t : Kˣ => (t : K) • rankOne b c) (tag_normalization π p D hp M n)

/-- RS.01 with the actual tagged source, rank-one factors, and a specified
integral coefficient ring. The extension and its chosen units are parameters. -/
theorem tagged_rankOne_minimum {R : Type*} [CommRing R] (v : AddValuation K (WithTop ℚ))
    (φ : R →+* integers v) (π p : Kˣ) (D : ℕ) (hp : π ^ D = p) (n : α → ℤ)
    {J : α → Type*} [∀ a, Fintype (J a)] (T : α → Matrix d d K)
    (M : (a : α) → J a → ℤ) (b c : (a : α) → J a → d → K) (w : List α) :
    let s := fun a => ((π ^ (-(n a)) : Kˣ) : K)
    let A := fun a => s a • T a
    let F := fun a j => ((π ^ ((D : ℤ) * M a j - n a) : Kˣ) : K) • rankOne (b a j) (c a j)
    let L := fun a => (fun X => s a • X) '' restrictedActual φ (T a)
      (fun j => ((p ^ M a j : Kˣ) : K) • rankOne (b a j) (c a j))
    ∃ u ∈ products (fun a => variants (A a) (F a)) w,
      IsLeast (entryOrder v '' products L w) (entryOrder v u) ∧
      IsLeast (entryOrder v '' products (fun a => augmented (A a) (F a)) w) (entryOrder v u) := by
  dsimp only
  simp_rw [scale_restricted, normalize_rankOne π p D hp]
  apply switching_minimum_between
  · exact fun a => (restricted_between φ _ _).1
  · exact fun a => (restricted_between φ _ _).2

/-- Any prescribed wordwise entry bound transfers in both directions.
Constant bounds give identical feasible intercepts at each normalized rate. -/
theorem uniform_bounds_between (v : AddValuation K (WithTop ℚ))
    {J : α → Type*} [∀ a, Fintype (J a)] (A : α → Matrix d d K)
    (E : (a : α) → J a → Matrix d d K) (L : α → Set (Matrix d d K))
    (hSmall : ∀ a, variants (A a) (E a) ⊆ L a)
    (hLarge : ∀ a, L a ⊆ actual (integers v) (A a) (E a)) (t : List α → WithTop ℚ) :
    (∀ w, ∀ x ∈ products L w, t w ≤ entryOrder v x) ↔
    (∀ w, ∀ x ∈ products (fun a => augmented (A a) (E a)) w, t w ≤ entryOrder v x) := by
  constructor <;> intro h w x hx
  · obtain ⟨u, hu, _, hg⟩ := switching_minimum_between v A E L hSmall hLarge w
    exact (h w u (products_mono hSmall w hu)).trans (hg.2 ⟨x, hx, rfl⟩)
  · obtain ⟨u, _, hl, hg⟩ := switching_minimum_between v A E L hSmall hLarge w
    obtain ⟨g, hmem, heq⟩ := hg.1
    exact (heq ▸ h w g hmem : t w ≤ entryOrder v u).trans (hl.2 ⟨x, hx, rfl⟩)

omit [DecidableEq d] in
/-- The actual variant can be obtained one marked position at a time.
Arbitrary left and right contexts stay fixed in this replacement step. -/
theorem branch_replacement (v : AddValuation K (WithTop ℚ)) (L A E R : Matrix d d K) :
    entryOrder v (L * A * R) ≤ entryOrder v (L * E * R) ∨
    entryOrder v (L * (A + E) * R) ≤ entryOrder v (L * E * R) := by
  let t := min (entryOrder v (L * A * R)) (entryOrder v (L * (A + E) * R))
  have h₀ : L * A * R ∈ entryBall v t := (le_entryOrder_iff v t _).mp (min_le_left _ _)
  have h₁ : L * (A + E) * R ∈ entryBall v t := (le_entryOrder_iff v t _).mp (min_le_right _ _)
  have hE : L * E * R ∈ entryBall v t := by
    simpa only [Matrix.mul_add, Matrix.add_mul, add_sub_cancel_left] using
      (entryBall v t).sub_mem h₁ h₀
  exact min_le_iff.mp ((le_entryOrder_iff v t _).mpr hE)

/-- A tag stores the nominal factor and, at a marked position, the selected raw error. -/
def rawMarked {X : Type*} (q : X × Option X) : X := q.2.getD q.1

def actualMarked {X : Type*} [Add X] (q : X × Option X) (x : X) : Prop :=
  match q.2 with
  | none => x = q.1
  | some e => x = q.1 ∨ x = q.1 + e

/-- For any given augmented witness, replace each marked position once.
The resulting word has the same length, preserves every parent and has
valuation no greater, even in arbitrary left and right contexts. -/
theorem replace_marked_word (v : AddValuation K (WithTop ℚ))
    (w : List (Matrix d d K × Option (Matrix d d K))) (L R : Matrix d d K) :
    ∃ xs, List.Forall₂ actualMarked w xs ∧
      entryOrder v (L * xs.prod * R) ≤ entryOrder v (L * (w.map rawMarked).prod * R) := by
  induction w generalizing L with
  | nil => exact ⟨[], .nil, le_rfl⟩
  | cons q w ih =>
    obtain ⟨a, e⟩ := q
    have choose : ∃ x, actualMarked (a, e) x ∧
        entryOrder v (L * x * ((w.map rawMarked).prod * R)) ≤
          entryOrder v (L * rawMarked (a, e) * ((w.map rawMarked).prod * R)) := by
      cases e with
      | none => exact ⟨a, rfl, le_rfl⟩
      | some e =>
        rcases branch_replacement v L a e ((w.map rawMarked).prod * R) with h | h
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨a + e, Or.inr rfl, h⟩
    obtain ⟨x, hx, hbound⟩ := choose
    obtain ⟨xs, hxs, htail⟩ := ih (L * x)
    refine ⟨x :: xs, .cons hx hxs, ?_⟩
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc] at hbound htail ⊢
    exact htail.trans hbound

/-- At residue characteristic two a fixed coefficient can hide a switching product. -/
def tiedLetter (z : ZMod 2) : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, z; 1-z, 0]

theorem tied_choice_breaker :
    (∀ z : ZMod 2, tiedLetter z * tiedLetter z = 0) ∧
    tiedLetter 1 * tiedLetter 0 ≠ 0 := by decide

end
end SpectralCertificates.Switching
