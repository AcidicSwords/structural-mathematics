import SpectralCertificates.TaggedSwitching
import Mathlib.NumberTheory.NumberField.FinitePlaces
import Mathlib.FieldTheory.SplittingField.Construction

/-! Finite extensions with a normalized rational p-adic order. -/

noncomputable section

namespace SpectralCertificates.RamifiedValuation

open Polynomial
open scoped NumberField

private abbrev Value := WithZero (Multiplicative ℤ)

private def readOrder (s : ℚ) : Value → WithTop ℚ :=
  WithZero.recZeroCoe ⊤ fun k => ((-(k.toAdd : ℚ) / s : ℚ) : WithTop ℚ)

private theorem read_antitone {s : ℚ} (hs : 0 < s) : Antitone (readOrder s) := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => exact le_top
  | coe x =>
    induction y using WithZero.recZeroCoe with
    | zero => exact False.elim ((not_le_of_gt (WithZero.zero_lt_coe x)) h)
    | coe y =>
      apply WithTop.coe_le_coe.mpr
      apply div_le_div_of_nonneg_right _ hs.le
      apply neg_le_neg
      exact_mod_cast (WithZero.coe_le_coe.mp h : x.toAdd ≤ y.toAdd)

private theorem read_mul (s : ℚ) (x y : Value) :
    readOrder s (x*y) = readOrder s x + readOrder s y := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [readOrder]
  | coe x =>
    induction y using WithZero.recZeroCoe with
    | zero => simp [readOrder]
    | coe y =>
      rw [← WithZero.coe_mul]
      change ((-(((x.toAdd + y.toAdd : ℤ) : ℚ)) / s : ℚ) : WithTop ℚ) =
        ((-(x.toAdd : ℚ) / s : ℚ) : WithTop ℚ) + ((-(y.toAdd : ℚ) / s : ℚ) : WithTop ℚ)
      rw [← WithTop.coe_add]
      apply WithTop.coe_eq_coe.mpr
      push_cast
      ring

private def normalize {K : Type*} [Field K] (u : Valuation K Value) (s : ℚ) (hs : 0 < s) :
    AddValuation K (WithTop ℚ) :=
  AddValuation.of (fun x => readOrder s (u x)) (by simp [readOrder]) (by
    change readOrder s (u 1) = 0
    rw [u.map_one]
    change ((-(0 : ℚ) / s : ℚ) : WithTop ℚ) = 0
    simp)
    (fun x y => by
      have h := read_antitone hs (u.map_add x y)
      cases le_total (u x) (u y) with
      | inl hxy => simpa [max_eq_right hxy, min_eq_right (read_antitone hs hxy)] using h
      | inr hyx => simpa [max_eq_left hyx, min_eq_left (read_antitone hs hyx)] using h)
    (fun x y => by simpa only [u.map_mul] using read_mul s (u x) (u y))

private theorem read_nonneg {s : ℚ} (hs : 0 < s) (u : Value) :
    0 ≤ readOrder s u ↔ u ≤ 1 := by
  induction u using WithZero.recZeroCoe with
  | zero => simp [readOrder]
  | coe k =>
    change ((0 : ℚ) : WithTop ℚ) ≤ ((-(k.toAdd : ℚ) / s : ℚ) : WithTop ℚ) ↔
      (k : Value) ≤ ((1 : Multiplicative ℤ) : Value)
    rw [WithTop.coe_le_coe, WithZero.coe_le_coe, le_div_iff₀ hs, zero_mul, neg_nonneg]
    exact_mod_cast (Iff.rfl : k.toAdd ≤ (0 : ℤ) ↔ k ≤ 1)

private theorem discrete_principal {K : Type*} [Field K] (u : Valuation K Value) :
    IsPrincipalIdealRing u.integer := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · subst I
    infer_instance
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let P : ℤ → Prop := fun n => ∃ x ∈ I, u (x : K) = ((Multiplicative.ofAdd n : Multiplicative ℤ) : Value)
  have hbounded : ∃ B : ℤ, ∀ n, P n → n ≤ B := by
    refine ⟨0, ?_⟩
    rintro n ⟨x, _, he⟩
    have hx : u (x : K) ≤ 1 := x.property
    rw [he] at hx
    exact WithZero.coe_le_coe.mp hx
  have hnonempty : ∃ n, P n := by
    have hu : u (a : K) ≠ 0 := u.ne_zero_iff.mpr (fun h => ha0 (Subtype.ext h))
    exact ⟨(WithZero.unzero hu).toAdd, a, ha, (WithZero.coe_unzero hu).symm⟩
  obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd hbounded hnonempty
  obtain ⟨b, hb, hval⟩ := hm
  apply ((Valuation.integer.integers u).isPrincipal_iff_exists_isGreatest).mpr
  refine ⟨u (b : K), ⟨b, hb, rfl⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  change u (c : K) ≤ u (b : K)
  rw [hval]
  rcases eq_or_ne (u (c : K)) 0 with h0 | h0
  · simp [h0]
  · rw [← WithZero.coe_unzero h0, WithZero.coe_le_coe]
    exact hmax _ ⟨c, hc, (WithZero.coe_unzero h0).symm⟩

private theorem normalized_principal {K : Type*} [Field K] (u : Valuation K Value)
    (s : ℚ) (hs : 0 < s) : IsPrincipalIdealRing (Switching.integers (normalize u s hs)) := by
  have h : (Switching.integers (normalize u s hs)).toSubring = u.integer := by
    ext x
    exact read_nonneg hs (u x)
  change IsPrincipalIdealRing (Switching.integers (normalize u s hs)).toSubring
  rw [h]
  exact discrete_principal u

/-- The splitting field contains an actual e-th root of p. -/
abbrev FieldAt (p e : ℕ) := (X ^ e - C (p : ℚ)).SplittingField

instance fieldAtNumberField (p e : ℕ) : NumberField (FieldAt p e) where

private theorem root_exists (p e : ℕ) (he : 0 < e) :
    ∃ x : FieldAt p e, x ^ e = (p : FieldAt p e) := by
  let f := (X ^ e - C (p : ℚ))
  have hd : f.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C he]
    exact_mod_cast he.ne'
  obtain ⟨x, hx⟩ := Polynomial.exists_root_of_splits _ (Polynomial.SplittingField.splits f) hd
  exact ⟨x, sub_eq_zero.mp (by simpa [f] using hx)⟩

private theorem place_exists (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :
    ∃ P : IsDedekindDomain.HeightOneSpectrum (𝓞 K), P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp := (Fact.out : p.Prime)
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  haveI : I.IsMaximal := ((Ideal.span_singleton_prime hpz).mpr
    (Nat.prime_iff_prime_int.mp hp)).isMaximal (mt Ideal.span_singleton_eq_bot.mp hpz)
  obtain ⟨J, maxJ, lie⟩ := Ideal.exists_ideal_liesOver_maximal_of_isIntegral I (𝓞 K)
  letI := lie
  have hmem : (p : 𝓞 K) ∈ J := by
    simpa using (Ideal.mem_of_liesOver J I (p : ℤ)).mp (Ideal.mem_span_singleton_self _)
  have hne : J ≠ ⊥ := by
    rintro rfl
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.mem_bot.mp hmem)
  exact ⟨⟨J, maxJ.isPrime, hne⟩, lie⟩

private noncomputable def place (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :=
  Classical.choose (place_exists p K)

private abbrev raw (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :=
  (place p K).valuation K

private theorem raw_nat_lt_one (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    (n : ℕ) : raw p K (n : K) < 1 ↔ p ∣ n := by
  let P := place p K
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  letI : P.asIdeal.LiesOver I := Classical.choose_spec (place_exists p K)
  have h1 := P.valuation_lt_one_iff_dvd (K := K) (n : 𝓞 K)
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at h1
  have h2 := Ideal.mem_of_liesOver P.asIdeal I (n : ℤ)
  change (n : ℤ) ∈ Ideal.span {(p : ℤ)} ↔ _ at h2
  rw [Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at h2
  simpa [P, raw] using h1.trans (by simpa using h2.symm)

private theorem raw_nat_le_one (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    (n : ℕ) : raw p K (n : K) ≤ 1 := by
  simpa [raw] using (place p K).valuation_le_one (K := K) (n : 𝓞 K)

private def primeLog (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :
    Multiplicative ℤ := WithZero.unzero ((raw p K).ne_zero_iff.mpr
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

private theorem raw_prime (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :
    raw p K (p : K) = (primeLog p K : Value) := (WithZero.coe_unzero _).symm

private def scale (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] : ℚ :=
  -((primeLog p K).toAdd : ℚ)

private theorem scale_pos (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :
    0 < scale p K := by
  have h := (raw_nat_lt_one p K p).mpr (dvd_refl _)
  rw [raw_prime] at h
  have h0 : (primeLog p K).toAdd < (0 : ℤ) := WithZero.coe_lt_coe.mp h
  exact neg_pos.mpr (by exact_mod_cast h0)

/-- A normalized finite-place valuation on any number field that restricts to ord_p on ℚ. -/
def valuation (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :
    AddValuation K (WithTop ℚ) := normalize (raw p K) (scale p K) (scale_pos p K)

instance principal (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :
    IsPrincipalIdealRing (Switching.integers (valuation p K)) :=
  normalized_principal _ _ _

theorem valuation_prime (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K] :
    valuation p K (p : K) = 1 := by
  change readOrder (scale p K) (raw p K (p : K)) = 1
  rw [raw_prime]
  change ((scale p K / scale p K : ℚ) : WithTop ℚ) = 1
  rw [div_self (scale_pos p K).ne']
  rfl

private theorem valuation_nat (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    (n : ℕ) : valuation p K (n : K) = Switching.rationalOrder p (n : ℚ) := by
  induction n using Nat.recOnMul with
  | h0 => simp
  | h1 => simp
  | hp q hq =>
    rcases eq_or_ne p q with rfl | hpq
    · rw [valuation_prime, Switching.rationalOrder_prime]
    · have hnd := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq).not.mpr hpq
      have hraw : raw p K (q : K) = 1 :=
        le_antisymm (raw_nat_le_one p K q) (not_lt.mp ((raw_nat_lt_one p K q).not.mpr hnd))
      change readOrder (scale p K) (raw p K (q : K)) = _
      rw [hraw]
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
      simp [Switching.rationalOrder, hq0, hq.ne_zero, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd,
        readOrder, ← WithZero.coe_one]
  | h a b ha hb =>
    simp only [Nat.cast_mul, AddValuation.map_mul, ha, hb]

private theorem valuation_int (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    (z : ℤ) : valuation p K (z : K) = Switching.rationalOrder p (z : ℚ) := by
  cases z with
  | ofNat n => simpa using valuation_nat p K n
  | negSucc n => simpa only [Int.cast_negSucc, AddValuation.map_neg, Nat.cast_add, Nat.cast_one]
      using valuation_nat p K (n+1)

/-- The restriction agrees at every rational, including zero. -/
theorem valuation_rational (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    (x : ℚ) : valuation p K (Rat.castHom K x) = Switching.rationalOrder p x := by
  conv_lhs => rw [← Rat.num_div_den x]
  conv_rhs => rw [← Rat.num_div_den x]
  rw [map_div₀, map_intCast, map_natCast, AddValuation.map_div, AddValuation.map_div,
    valuation_int, valuation_nat]

/-- An actual unit in a finite characteristic-zero field with its e-th power equal to p. -/
def rootUnit (p e : ℕ) [Fact p.Prime] (he : 0 < e) : (FieldAt p e)ˣ :=
  Units.mk0 (Classical.choose (root_exists p e he)) (by
    intro h
    have heq := Classical.choose_spec (root_exists p e he)
    rw [h, zero_pow he.ne'] at heq
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) heq.symm)

theorem rootUnit_pow (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    (rootUnit p e he : FieldAt p e)^e = (p : FieldAt p e) :=
  Classical.choose_spec (root_exists p e he)

/-- Its normalized order is exactly 1/e, with no choice of a ramification index as a premise. -/
theorem rootUnit_value (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    valuation p (FieldAt p e) (rootUnit p e he : FieldAt p e) = ((1 / (e : ℚ) : ℚ) : WithTop ℚ) := by
  let v := valuation p (FieldAt p e)
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (rootUnit p e he).ne_zero)
  have h := congrArg v (rootUnit_pow p e he)
  rw [v.map_pow, ← hq, valuation_prime] at h
  rw [← WithTop.coe_nsmul] at h
  have h' : (e : ℚ) * q = 1 := by
    exact_mod_cast (by simpa [nsmul_eq_mul] using h : (((e : ℚ)*q : ℚ) : WithTop ℚ) = (1 : ℚ))
  rw [← hq]
  apply WithTop.coe_eq_coe.mpr
  apply (eq_div_iff (Nat.cast_ne_zero.mpr he.ne')).mpr
  simpa [mul_comm] using h'

/-- One finite field supplies all the shifts t−n/D for a fixed threshold and denominator. -/
abbrev RateField (p D : ℕ) (t : ℚ) := FieldAt p (D * t.den)

def rateUnit (p D : ℕ) [Fact p.Prime] (hD : 0 < D) (t : ℚ) (n : ℤ) : (RateField p D t)ˣ :=
  rootUnit p (D * t.den) (Nat.mul_pos hD t.den_pos) ^ (t.num * (D : ℤ) - n * (t.den : ℤ))

theorem rateUnit_value (p D : ℕ) [Fact p.Prime] (hD : 0 < D) (t : ℚ) (n : ℤ) :
    valuation p (RateField p D t) (rateUnit p D hD t n : RateField p D t) =
      ((t - (n : ℚ) / (D : ℚ) : ℚ) : WithTop ℚ) := by
  unfold rateUnit
  rw [Switching.unit_power_value _ _ _ (rootUnit_value p _ _)]
  apply WithTop.coe_eq_coe.mpr
  have hd : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have ht : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_pos.ne'
  have hn := (div_eq_iff ht).mp (Rat.num_div_den t)
  push_cast
  rw [hn]
  field_simp
  rw [hn]
  ring

end SpectralCertificates.RamifiedValuation

