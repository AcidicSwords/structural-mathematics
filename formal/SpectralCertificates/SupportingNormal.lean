import SpectralCertificates.SpectralEnvelope
import SpectralCertificates.KroneckerIdentity
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Size

/-! Recovering a supporting inequality of the original spectral region from two exact values. -/

namespace SpectralCertificates.SupportingNormal

open CriticalRate SpectralEnvelope
open scoped BigOperators

variable {s d : ℕ}

/-- An upper certificate from the source and an equality on its submitted word certify the exact shift. -/
theorem certify_shift (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (q : Fin s → ℝ) (t : ℝ)
    (z : WordIndex s) (hz : z ∈ indices A) (upper : VectorAdmitted A p (fun i => q i-t))
    (lower : piece A p z q = t) :
    IsLeast {v : ℝ | VectorAdmitted A p (fun i => q i-v)} t := by
  let live : (indices A).Nonempty := ⟨z,hz⟩
  have spec := finite_spectral_excess A p live q
  have lo : t ≤ excess A p live q := by
    rw [← lower]
    exact Finset.le_sup' (fun i => piece A p i q) hz
  have eq := le_antisymm ((spec.1 t).1 upper) lo
  exact eq ▸ spec.2

/-- A word attaining the true source excess supplies a supporting inequality and an exact
separation whenever the query exceeds its bound. The same normal is evaluated on every input. -/
theorem supporting_word (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (live : (indices A).Nonempty)
    (q : Fin s → ℝ) (z : WordIndex s) (hz : z ∈ indices A) (active : excess A p live q = piece A p z q) :
    let b := (∑ i, slope z i*q i) - excess A p live q
    (∀ x : Fin s → ℝ, VectorAdmitted A p x → (∑ i, slope z i*x i) ≤ b) ∧
    (∑ i, slope z i*(q i-excess A p live q)) = b ∧
    (b < ∑ i, slope z i*q i ↔ 0 < excess A p live q) := by
  dsimp only
  obtain ⟨_,mass,aff⟩ := simplex_piece A p hz
  refine ⟨?_,?_,by constructor <;> intro h <;> linarith⟩
  · intro x hx
    have hr := (finite_spectral_excess A p live x).1 0
    have bound := hr.mp (by simpa using hx)
    have one : piece A p z x ≤ excess A p live x := Finset.le_sup' (fun i => piece A p i x) hz
    rw [aff x] at one
    have atQ := (aff q).symm.trans active.symm
    linarith
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass, one_mul]

noncomputable def rationalWeights (D : ℕ) (n : Fin s → ℤ) (i : Fin s) : ℝ := (n i : ℝ)/D

private theorem charge_weights (D : ℕ) (n : Fin s → ℤ) (w : List (Fin s)) :
    charge (rationalWeights D n) w = (total n w : ℝ)/D := by
  induction w with
  | nil => simp [charge,total]
  | cons i w ih =>
    change rationalWeights D n i + charge (rationalWeights D n) w = ((n i + total n w : ℤ) : ℝ)/D
    rw [ih]
    push_cast
    simp [rationalWeights,add_div]

private theorem piece_fraction (A : Fin s → Mat d) (p D : ℕ) (hD : 0 < D)
    (n : Fin s → ℤ) (z : WordIndex s) (hz : z ∈ indices A) :
    let u : ℤ := z.2 * total n z.1 - (D : ℤ) * padicValRat p (coefficient A z)
    let v := D * z.2 * z.1.length
    piece A p z (rationalWeights D n) = (u : ℝ)/v ∧ 0 < v ∧ v ≤ D*d*(d^2) := by
  obtain ⟨⟨hp,hh⟩,⟨hk,hd⟩,_⟩ := (mem_indices A z).1 hz
  dsimp only
  refine ⟨?_,by positivity,Nat.mul_le_mul (Nat.mul_le_mul_left D hd) hh⟩
  rw [piece,charge_weights]
  push_cast
  field_simp
  ring

private theorem integer_gap {a b M : ℕ} (ha : 0 < a) (hb : 0 < b) (am : a ≤ M) (bm : b ≤ M)
    (u v : ℤ) (lt : (u:ℝ)/a < (v:ℝ)/b) :
    1/(M:ℝ)^2 ≤ (v:ℝ)/b - (u:ℝ)/a := by
  have aa : (0:ℝ)<a := by exact_mod_cast ha
  have bb : (0:ℝ)<b := by exact_mod_cast hb
  have cross : u*(b:ℤ) < v*(a:ℤ) := by exact_mod_cast (div_lt_div_iff₀ aa bb).1 lt
  have one : (1:ℤ) ≤ v*a-u*b := by omega
  have big : (a:ℝ)*b ≤ (M:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul am bm
  calc
    1/(M:ℝ)^2 ≤ 1/((a:ℝ)*b) := one_div_le_one_div_of_le (mul_pos aa bb) big
    _ ≤ ((v:ℝ)*a-u*b)/((a:ℝ)*b) := by
      apply div_le_div_of_nonneg_right _ (mul_pos aa bb).le
      exact_mod_cast one
    _ = _ := by field_simp; ring

/-- Distinct values of actual word forms at rational input weights have a uniform explicit gap. -/
theorem value_gap (A : Fin s → Mat d) (p D : ℕ) (hD : 0 < D) (n : Fin s → ℤ)
    (z y : WordIndex s) (hz : z ∈ indices A) (hy : y ∈ indices A)
    (lt : piece A p z (rationalWeights D n) < piece A p y (rationalWeights D n)) :
    1/((D*d*(d^2):ℕ):ℝ)^2 ≤ piece A p y (rationalWeights D n) - piece A p z (rationalWeights D n) := by
  obtain ⟨fz,pz,bz⟩ := piece_fraction A p D hD n z hz
  obtain ⟨fy,py,bY⟩ := piece_fraction A p D hD n y hy
  rw [fz,fy] at lt
  rw [fy,fz]
  exact integer_gap pz py bz bY _ _ lt

private theorem affine_change (A : Fin s → Mat d) (p : ℕ) (z : WordIndex s)
    (hz : z ∈ indices A) (q h : Fin s → ℝ) :
    piece A p z (q+h) = piece A p z q + ∑ i, slope z i*h i := by
  have eq := (simplex_piece A p hz).2.2
  rw [eq (q+h),eq q]
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

private theorem perturb_bounds (A : Fin s → Mat d) (z : WordIndex s) (hz : z ∈ indices A)
    (h : Fin s → ℝ) (η : ℝ) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ η) :
    0 ≤ (∑ i, slope z i*h i) ∧ (∑ i, slope z i*h i) ≤ η := by
  obtain ⟨pos,mass,_⟩ := simplex_piece A 2 hz
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (pos i) (hh i).1),?_⟩
  calc
    _ ≤ ∑ i, slope z i*η := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hh i).2 (pos i))
    _ = η := by rw [← Finset.sum_mul,mass,one_mul]

/-- Every maximizing word under a sufficiently small one-sided perturbation was
already active at the original rational query. Its weighted slope is the exact value change. -/
theorem perturbation_selects (A : Fin s → Mat d) (p D : ℕ) (hD : 0 < D)
    (live : (indices A).Nonempty) (n : Fin s → ℤ) (h : Fin s → ℝ) (η : ℝ)
    (small : η < 1/((D*d*(d^2):ℕ):ℝ)^2) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ η)
    (z : WordIndex s) (hz : z ∈ indices A)
    (selected : excess A p live (rationalWeights D n + h) = piece A p z (rationalWeights D n + h)) :
    excess A p live (rationalWeights D n) = piece A p z (rationalWeights D n) ∧
    excess A p live (rationalWeights D n + h) - excess A p live (rationalWeights D n) =
      ∑ i, slope z i*h i := by
  let q := rationalWeights D n
  obtain ⟨y,hy,atQ⟩ := attained A p live q
  have best : piece A p y (q+h) ≤ piece A p z (q+h) :=
    (Finset.le_sup' (fun i => piece A p i (q+h)) hy).trans_eq selected
  have base : piece A p z q ≤ piece A p y q :=
    (Finset.le_sup' (fun i => piece A p i q) hz).trans_eq atQ
  have same : piece A p z q = piece A p y q := by
    by_contra distinct
    have gap := value_gap A p D hD n z y hz hy (lt_of_le_of_ne base distinct)
    change _ ≤ piece A p y q - piece A p z q at gap
    rw [affine_change A p y hy,affine_change A p z hz] at best
    linarith [(perturb_bounds A z hz h η hh).2, (perturb_bounds A y hy h η hh).1]
  have active : excess A p live q = piece A p z q := atQ.trans same.symm
  refine ⟨active,?_⟩
  change excess A p live (q+h) - excess A p live q = _
  rw [selected,active,affine_change A p z hz]
  ring

/-- The common denominator of every short-word slope. -/
def commonScale (d : ℕ) : ℕ := (Finset.Icc 1 (d^2)).lcm id

private theorem scale_pos (d : ℕ) : 0 < commonScale d := by
  apply Nat.pos_of_ne_zero
  intro zero
  obtain ⟨j,hj,eq⟩ := (Finset.lcm_eq_zero_iff.mp zero)
  have pos := (Finset.mem_Icc.mp hj).1
  change j = 0 at eq
  omega

private theorem length_dvd (A : Fin s → Mat d) (z : WordIndex s) (hz : z ∈ indices A) :
    z.1.length ∣ commonScale d := by
  have h := ((mem_indices A z).1 hz).1
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨h.1,h.2⟩)

def digit (d : ℕ) (z : WordIndex s) (i : Fin s) : ℕ :=
  (commonScale d / z.1.length) * z.1.count i

private theorem digit_eq (A : Fin s → Mat d) (z : WordIndex s) (hz : z ∈ indices A) (i : Fin s) :
    (digit d z i : ℝ) = (commonScale d : ℝ) * slope z i := by
  have hp := ((mem_indices A z).1 hz).1.1
  have mul := Nat.div_mul_cancel (length_dvd A z hz)
  have cast : ((commonScale d/z.1.length:ℕ):ℝ)*z.1.length = (commonScale d:ℝ) := by exact_mod_cast mul
  rw [digit,SpectralEnvelope.slope,Nat.cast_mul,← cast]
  field_simp
  ring

private theorem digit_lt (A : Fin s → Mat d) (z : WordIndex s) (hz : z ∈ indices A) (i : Fin s) :
    digit d z i < commonScale d + 1 := by
  have le : z.1.count i ≤ z.1.length := List.count_le_length
  exact Nat.lt_succ_of_le ((Nat.mul_le_mul_left _ le).trans_eq (Nat.div_mul_cancel (length_dvd A z hz)))

/-- The first letter is the most significant digit of the perturbation code. -/
def encoded (d : ℕ) (z : WordIndex s) : ℕ :=
  KroneckerIdentity.encodeDigits (commonScale d+1) (fun i => digit d z i.rev)

noncomputable def radius (D d : ℕ) : ℝ := 1/(4*((D*d*(d^2):ℕ):ℝ)^2)

noncomputable def perturbation (d : ℕ) (η : ℝ) (i : Fin s) : ℝ :=
  η * ((commonScale d+1 : ℕ):ℝ)^i.rev.val / ((commonScale d+1 : ℕ):ℝ)^s

private theorem perturbation_bounds (d : ℕ) (η : ℝ) (hη : 0 ≤ η) (i : Fin s) :
    0 ≤ perturbation d η i ∧ perturbation d η i ≤ η := by
  let b : ℝ := (commonScale d+1 : ℕ)
  have one : 1 ≤ b := by dsimp [b]; exact_mod_cast Nat.le_add_left 1 _
  have bp : 0 < b := lt_of_lt_of_le zero_lt_one one
  change 0 ≤ η*b^i.rev.val/b^s ∧ η*b^i.rev.val/b^s ≤ η
  exact ⟨by positivity, (div_le_iff₀ (pow_pos bp s)).2
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one i.rev.isLt.le) hη)⟩

private theorem real_code (d : ℕ) (z : WordIndex s) :
    (∑ i, (digit d z i : ℝ)*((commonScale d+1 : ℕ):ℝ)^i.rev.val) = (encoded d z : ℝ) := by
  let B : ℝ := (commonScale d+1 : ℕ)
  let term := fun i : Fin s => (digit d z i : ℝ)*B^i.rev.val
  have reverse := Equiv.sum_comp (Fin.revPerm (n := s)) term
  change (∑ i, term i) = _
  rw [← reverse]
  unfold encoded KroneckerIdentity.encodeDigits
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  change (digit d z i.rev : ℝ)*B^i.rev.rev.val = _
  rw [Fin.rev_rev,mul_comm]
  simp [B]

private theorem perturbation_code (A : Fin s → Mat d) (z : WordIndex s) (hz : z ∈ indices A)
    (η : ℝ) (hη : 0 < η) :
    (∑ i, slope z i*perturbation d η i) * commonScale d * ((commonScale d+1:ℕ):ℝ)^s / η =
      (encoded d z : ℝ) := by
  rw [← real_code,Finset.sum_mul,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [digit_eq A z hz i,perturbation]
  have hb : (0:ℝ) < ((commonScale d+1:ℕ):ℝ) := by positivity
  field_simp
  ring

/-- This integer uses only the values before and after the prescribed perturbation. -/
noncomputable def valueCode (s d : ℕ) (η lo hi : ℝ) : ℕ :=
  ⌊(hi-lo)*commonScale d*((commonScale d+1:ℕ):ℝ)^s/η⌋₊

/-- Extract one coordinate from the base-(lcm+1) expansion, including leading zeroes. -/
def readDigit (d : ℕ) (c : ℕ) (i : Fin s) : ℕ :=
  c / (commonScale d+1)^i.rev.val % (commonScale d+1)

open private encode_eq_ofDigits from SpectralCertificates.KroneckerIdentity in
private theorem read_encoded (A : Fin s → Mat d) (z : WordIndex s) (hz : z ∈ indices A) (i : Fin s) :
    readDigit d (encoded d z) i = digit d z i := by
  let B := commonScale d+1
  let ds : Fin s → ℕ := fun j => digit d z j.rev
  have lt : ∀ x ∈ List.ofFn ds, x < B := List.forall_mem_ofFn_iff.mpr (fun j => digit_lt A z hz j.rev)
  have idx : i.rev.val < (List.ofFn ds).length := by simpa using i.rev.isLt
  unfold readDigit encoded
  rw [encode_eq_ofDigits]
  change Nat.ofDigits B (List.ofFn ds) / B^i.rev.val % B = _
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (Nat.zero_lt_succ _) _ lt,
    Nat.ofDigits_mod_eq_head!,List.drop_eq_getElem_cons idx]
  simp only [List.head!_cons,List.getElem_ofFn]
  change digit d z i.rev.rev % B = digit d z i
  rw [Fin.rev_rev]
  exact Nat.mod_eq_of_lt (digit_lt A z hz i)

/-- Two exact values of the original excess determine every coordinate of one supporting
normal. The decoded digits belong to an actual attaining word, even in a tie. -/
theorem two_value_normal (A : Fin s → Mat d) (p D : ℕ) (hD : 0 < D)
    (live : (indices A).Nonempty) (n : Fin s → ℤ) :
    let q := rationalWeights D n
    let η := radius D d
    let h := perturbation (s := s) d η
    let f := excess A p live
    let c := valueCode s d η (f q) (f (q+h))
    ∃ z ∈ indices A, f q = piece A p z q ∧ f (q+h) = piece A p z (q+h) ∧
      c = encoded d z ∧ ∀ i, (readDigit d c i : ℝ) / commonScale d = slope z i := by
  let q := rationalWeights D n
  let η := radius D d
  let h := perturbation (s := s) d η
  dsimp only
  obtain ⟨z,hz,best⟩ := attained A p live (q+h)
  have dp : 0 < d := lt_of_lt_of_le ((mem_indices A z).1 hz).2.1.1 ((mem_indices A z).1 hz).2.1.2
  have hp : 0 < ((D*d*(d^2):ℕ):ℝ)^2 := by positivity
  have pos : 0 < η := by dsimp [η,radius]; positivity
  have small : η < 1/((D*d*(d^2):ℕ):ℝ)^2 := by
    dsimp [η,radius]
    exact one_div_lt_one_div_of_lt hp (by linarith)
  obtain ⟨act,delta⟩ := perturbation_selects A p D hD live n h η small (perturbation_bounds d η pos.le) z hz best
  have digits : valueCode s d η (excess A p live q) (excess A p live (q+h)) = encoded d z := by
    rw [valueCode,delta,perturbation_code A z hz η pos,Nat.floor_natCast]
  refine ⟨z,hz,act,best,digits,fun i => ?_⟩
  rw [digits,read_encoded A z hz i,digit_eq A z hz i]
  have nonzero : (commonScale d : ℝ) ≠ 0 := by exact_mod_cast (scale_pos d).ne'
  field_simp

private def bigEndian (B : ℕ) (u : Fin s → ℕ) : ℕ :=
  KroneckerIdentity.encodeDigits B (fun i => u i.rev)

private theorem leading_digit (B : ℕ) (u : Fin (s+1) → ℕ) :
    bigEndian B u = B^s*u 0 + bigEndian B (fun i : Fin s => u i.succ) := by
  unfold bigEndian KroneckerIdentity.encodeDigits
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.rev_castSucc,Fin.val_last,Fin.rev_last]
  exact Nat.add_comm _ _

private theorem lex_less {B : ℕ} (hB : 1 < B) (u v : Fin s → ℕ)
    (hu : ∀ i, u i < B) (hv : ∀ i, v i < B) (i : Fin s)
    (earlier : ∀ j < i, u j = v j) (less : u i < v i) :
    bigEndian B u < bigEndian B v := by
  induction s with
  | zero => exact i.elim0
  | succ s ih =>
    rw [leading_digit,leading_digit]
    cases i using Fin.cases with
    | zero =>
      have cap := KroneckerIdentity.encode_lt hB
        (v := fun i : Fin s => u i.rev.succ) (fun i => hu i.rev.succ)
      change bigEndian B (fun i : Fin s => u i.succ) < B^s at cap
      have gap := Nat.mul_le_mul_left (B^s) less
      rw [Nat.mul_succ] at gap
      omega
    | succ i =>
      have first := earlier 0 (show (0 : Fin (s+1)) < i.succ from Nat.zero_lt_succ i.val)
      have next := ih (fun j => u j.succ) (fun j => v j.succ) (fun j => hu j.succ) (fun j => hv j.succ) i
        (fun j hj => earlier j.succ (Fin.succ_lt_succ_iff.mpr hj)) less
      rw [first]
      exact Nat.add_lt_add_left next _

/-- When pieces tie, the admissible perturbation picks the lexicographically largest
active slope in the manuscript's letter order. Earlier coordinates take precedence. -/
theorem largest_active_normal (A : Fin s → Mat d) (p : ℕ) (live : (indices A).Nonempty)
    (q : Fin s → ℝ) (η : ℝ) (pos : 0 < η) (z y : WordIndex s)
    (hz : z ∈ indices A) (hy : y ∈ indices A)
    (active : excess A p live q = piece A p z q) (tie : excess A p live q = piece A p y q)
    (best : excess A p live (q+perturbation d η) = piece A p z (q+perturbation d η)) (i : Fin s)
    (earlier : ∀ j < i, slope y j = slope z j) : slope y i ≤ slope z i := by
  let h := perturbation (s := s) d η
  have ord : piece A p y (q+h) ≤ piece A p z (q+h) :=
    (Finset.le_sup' (fun u => piece A p u (q+h)) hy).trans_eq best
  rw [affine_change A p y hy,affine_change A p z hz,← tie,← active] at ord
  have weighted := le_of_add_le_add_left ord
  have c := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right weighted (Nat.cast_nonneg (commonScale d)))
        (show (0:ℝ) ≤ ((commonScale d+1:ℕ):ℝ)^s by positivity)) pos.le
  rw [perturbation_code A y hy η pos,perturbation_code A z hz η pos] at c
  have ordNat : encoded d y ≤ encoded d z := by exact_mod_cast c
  by_contra! decrease
  have first (j : Fin s) (hj : j < i) : digit d z j = digit d y j := by
    have eq := congrArg (fun t : ℝ => commonScale d*t) (earlier j hj).symm
    dsimp only at eq
    rw [← digit_eq A z hz j,← digit_eq A y hy j] at eq
    exact_mod_cast eq
  have down := mul_lt_mul_of_pos_left decrease (show (0:ℝ) < commonScale d by exact_mod_cast scale_pos d)
  rw [← digit_eq A z hz i,← digit_eq A y hy i] at down
  have counter := lex_less (show 1 < commonScale d+1 by have := scale_pos d; omega)
    (digit d z) (digit d y) (digit_lt A z hz) (digit_lt A y hy) i first (by exact_mod_cast down)
  exact (not_lt_of_ge ordNat) counter

/-- The perturbation sent to the second value query is exactly η/B^(i+1). -/
theorem perturbation_coordinate (d : ℕ) (η : ℝ) (i : Fin s) :
    perturbation d η i = η / ((commonScale d+1:ℕ):ℝ)^(i.val+1) := by
  let B : ℝ := (commonScale d+1 : ℕ)
  have hb : 0 < B := by dsimp [B]; positivity
  have power : B^s = B^i.rev.val * B^(i.val+1) := by
    rw [← pow_add]
    congr 1
    rw [Fin.val_rev]
    omega
  change η * B^i.rev.val / B^s = η / B^(i.val+1)
  rw [power]
  field_simp
  ring

/-- The finite row-basis and one-letter checks in the source certificate.
Rows are reconstructed from actual short words in the submitted order. -/
def BasisChecks (A : Fin s → Mat d) (p : ℕ) (q : Fin s → ℝ) (b : Chart s d)
    (S : Fin d → ℝ) : Prop :=
  Valid A b ∧ (∀ j, S j = -charge q (shortWord (b j))) ∧
    (∀ i j, (rows A b)⁻¹ i j ≠ 0 → S j ≤ (padicValRat p ((rows A b)⁻¹ i j) : ℝ)) ∧
    ∀ a i j, (rows A b * A a * (rows A b)⁻¹) i j ≠ 0 →
      q a + S j - S i ≤ (padicValRat p ((rows A b * A a * (rows A b)⁻¹) i j) : ℝ)

open private finite_sum_order membership from SpectralCertificates.CriticalRate in
/-- Invariance is checked only on the submitted rows and letters. It bounds every
coordinate of every chronological source word and proves admission. -/
theorem checked_basis_admits (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (q : Fin s → ℝ)
    (b : Chart s d) (S : Fin d → ℝ) (tests : BasisChecks A p q b S) :
    VectorAdmitted A p q := by
  obtain ⟨valid,scales,unit,step⟩ := tests
  let B := rows A b
  let X := fun w : List (Fin s) => (w.map A).prod*B⁻¹
  let C := fun a => B*A a*B⁻¹
  have next (w : List (Fin s)) (a : Fin s) : X (w++[a]) = X w*C a := by
    have eq : B⁻¹*B = 1 := Matrix.nonsing_inv_mul B valid
    change _ = (_*B⁻¹)*(B*A a*B⁻¹)
    calc
      _ = ((w.map A).prod*A a)*B⁻¹ := by simp [X]
      _ = ((w.map A).prod*(B⁻¹*B))*A a*B⁻¹ := by rw [eq,mul_one]
      _ = _ := by simp only [mul_assoc]
  have bounded (w : List (Fin s)) (i j : Fin d) (nz : X w i j ≠ 0) :
      charge q w + S j ≤ (padicValRat p (X w i j) : ℝ) := by
    induction w using List.reverseRecOn generalizing i j with
    | nil =>
      simpa only [X,List.map_nil,List.prod_nil,one_mul,charge,List.sum_nil,zero_add] using
        unit i j (by simpa [X,B] using nz)
    | append_singleton w a ih =>
      have chargeNext : charge q (w++[a]) = charge q w + q a := by simp [charge]
      rw [next,Matrix.mul_apply] at nz ⊢
      rw [chargeNext]
      apply finite_sum_order p _ _ _ _ nz
      intro k _ nonzero
      have l := left_ne_zero_of_mul nonzero
      have r := right_ne_zero_of_mul nonzero
      have old := ih i k l
      have extra := step a k j r
      change _ ≤ (padicValRat p (C a k j) : ℝ) at extra
      rw [padicValRat.mul l r,Int.cast_add]
      linarith
  have poly : q ∈ polyhedron A p b := by
    apply (membership A p b q).2
    intro u j nz
    have h := bounded (longWord u) u.2 j nz
    rw [scales] at h
    simpa only [sub_eq_add_neg] using h
  have member : q ∈ chartUnion A p := Set.mem_iUnion.mpr ⟨⟨b,valid⟩,poly⟩
  rw [← (source_vector_region A p).1] at member
  exact member

open private charge_shift from SpectralCertificates.SpectralEnvelope in
/-- An independently checked source-tagged basis and one exact spectral equality
on the submitted word determine the true critical value and the original admission bit. -/
theorem checked_critical_certificate (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (q : Fin s → ℝ) (f : ℝ) (b : Chart s d) (S : Fin d → ℝ) (z : WordIndex s)
    (upper : BasisChecks A p (fun i => q i-f) b S) (hz : z ∈ indices A)
    (same : charge (fun i => q i-f) z.1 = (padicValRat p (coefficient A z) : ℝ)/z.2) :
    IsLeast {t : ℝ | VectorAdmitted A p (fun i => q i-t)} f ∧
      (VectorAdmitted A p q ↔ f ≤ 0) := by
  let live : (indices A).Nonempty := ⟨z,hz⟩
  have good := checked_basis_admits A p _ b S upper
  have length : (0:ℝ) < z.1.length := by exact_mod_cast ((mem_indices A z).1 hz).1.1
  have eq : piece A p z q = f := by
    rw [piece,div_eq_iff length.ne']
    rw [charge_shift] at same
    linarith
  have least := certify_shift A p q f z hz good eq
  have ray := finite_spectral_excess A p live q
  have id := least.unique ray.2
  refine ⟨least,?_⟩
  simpa [id] using ray.1 0

/-- A common unreduced denominator for all prescribed perturbation coordinates has
polynomial binary width in the word horizon, alphabet size and input bit widths. -/
theorem perturbation_bit_bounds (s d D : ℕ) :
    let H := d^2
    let M := D*d*H
    let E := commonScale d
    E ∣ H.factorial ∧ E.size ≤ H.size*H+1 ∧
      (4*M^2*(E+1)^s).size ≤ 2+(D.size+d.size+d.size*2)*2+(H.size*H+1)*s+1 := by
  let H := d^2
  let E := commonScale d
  have dvd : E ∣ H.factorial := Finset.lcm_dvd (fun j hj =>
    Nat.dvd_factorial (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  have epow : E ≤ 2^(H.size*H) := calc
    E ≤ H.factorial := Nat.le_of_dvd (Nat.factorial_pos _) dvd
    _ ≤ H^H := Nat.factorial_le_pow H
    _ ≤ (2^H.size)^H := Nat.pow_le_pow_left (Nat.lt_size_self H).le _
    _ = _ := (pow_mul _ _ _).symm
  have bp : E+1 ≤ 2^(H.size*H+1) := by
    rw [pow_succ]
    have pos : 0 < 2^(H.size*H) := by positivity
    omega
  have mp : D*d*H ≤ 2^(D.size+d.size+d.size*2) := calc
    _ ≤ (2^D.size)*(2^d.size)*(2^d.size)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.lt_size_self D).le (Nat.lt_size_self d).le)
        (Nat.pow_le_pow_left (Nat.lt_size_self d).le 2)
    _ = _ := by rw [← pow_mul,← pow_add,← pow_add]
  have bound : 4*(D*d*H)^2*(E+1)^s ≤ 2^(2+(D.size+d.size+d.size*2)*2+(H.size*H+1)*s) := calc
    _ ≤ (2^2)*(2^(D.size+d.size+d.size*2))^2*(2^(H.size*H+1))^s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left mp 2)) (Nat.pow_le_pow_left bp s)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact ⟨dvd,(Nat.size_le_size epow).trans_eq Nat.size_pow,(Nat.size_le_size bound).trans_eq Nat.size_pow⟩

end SpectralCertificates.SupportingNormal

/-! The counts (1,1) of a primitive spectral normal need not come from an attaining word. -/

namespace SpectralCertificates.SupportingNormal.PrimitiveCounts

open CriticalRate SpectralEnvelope Matrix

attribute [local irreducible] SpectralEnvelope.indices

/-- The labelled length-four cycle, before scalar extension to the rational input field. -/
def integralLetter (a : Fin 2) : Matrix (Fin 4) (Fin 4) ℤ :=
  if a = 0 then stdBasisMatrix 0 1 1 + stdBasisMatrix 1 2 1
  else stdBasisMatrix 2 3 1 + stdBasisMatrix 3 0 1

def family (a : Fin 2) : Mat 4 := (Int.castRingHom ℚ).mapMatrix (integralLetter a)

def candidate : WordIndex 2 := ([0,0,1,1], 1)

private theorem cast_unit (i j : Fin 4) :
    (Int.castRingHom ℚ).mapMatrix (stdBasisMatrix i j 1) = stdBasisMatrix i j 1 := by
  ext a b
  simp [stdBasisMatrix,Matrix.map_apply,apply_ite]

private theorem first_letter : family 0 = stdBasisMatrix 0 1 1 + stdBasisMatrix 1 2 1 := by
  change (Int.castRingHom ℚ).mapMatrix (_ + _) = _
  rw [map_add,cast_unit,cast_unit]

private theorem second_letter : family 1 = stdBasisMatrix 2 3 1 + stdBasisMatrix 3 0 1 := by
  change (Int.castRingHom ℚ).mapMatrix (_ + _) = _
  rw [map_add,cast_unit,cast_unit]

/-- The chronological word AABB is the rank-one diagonal projection, while both
primitive orders AB and BA square to zero. -/
theorem word_products :
    (candidate.1.map family).prod = stdBasisMatrix 0 0 1 ∧
    (([0,1] : List (Fin 2)).map family).prod ^ 2 = 0 ∧
    (([1,0] : List (Fin 2)).map family).prod ^ 2 = 0 := by
  simp (disch := decide) only [candidate,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    first_letter,second_letter,pow_two,add_mul,mul_add,Matrix.StdBasisMatrix.mul_same,
    Matrix.StdBasisMatrix.mul_of_ne,mul_zero,zero_mul,mul_one,zero_add,add_zero,and_self]

private theorem unit_coefficient : coefficient family candidate = -1 := by
  have trace : (candidate.1.map family).prod.trace = 1 := by
    rw [word_products.1]
    norm_num [Matrix.trace,Fin.sum_univ_four,stdBasisMatrix]
  have e := Matrix.trace_eq_neg_charpoly_coeff (candidate.1.map family).prod
  change (candidate.1.map family).prod.charpoly.coeff 3 = -1
  rw [trace] at e
  simpa using congrArg Neg.neg e.symm

/-- The original word has both counts equal to two, normalized slope (1/2,1/2),
and its signed characteristic coefficient is the unit -1. -/
theorem candidate_data :
    candidate ∈ indices family ∧ (∀ i, candidate.1.count i = 2 ∧ slope candidate i = 1/2) ∧
    coefficient family candidate = -1 := by
  constructor
  · apply (mem_indices family candidate).2
    refine ⟨by decide,by decide,unit_coefficient.trans_ne (by norm_num)⟩
  · refine ⟨?_,unit_coefficient⟩
    intro i
    fin_cases i <;> norm_num [candidate,SpectralEnvelope.slope,List.count_cons]

/-- All actual word entries are rational images of integers, so the unshifted
zero charge is admitted with intercept zero, uniformly at every prime. -/
theorem zero_admitted (p : ℕ) [Fact p.Prime] : VectorAdmitted family p 0 := by
  refine ⟨0, fun w i j _ => ?_⟩
  have images : (w.map family).prod =
      (Int.castRingHom ℚ).mapMatrix (w.map integralLetter).prod := by
    rw [map_list_prod,List.map_map]
    rfl
  have zero (u : List (Fin 2)) : charge 0 u = 0 := by
    induction u with
    | nil => rfl
    | cons a u ih => simpa [charge] using ih
  rw [zero, actual, images]
  change 0 - (padicValRat p (((w.map integralLetter).prod i j : ℤ) : ℚ) : ℝ) ≤ 0
  rw [padicValRat.of_int,zero_sub,neg_nonpos]
  exact_mod_cast Nat.zero_le (padicValInt p _)

/-- The same original test attains the true source excess zero at the zero query. -/
theorem candidate_attains (p : ℕ) [Fact p.Prime] :
    let live : (indices family).Nonempty := ⟨candidate, candidate_data.1⟩
    piece family p candidate 0 = 0 ∧ excess family p live 0 = piece family p candidate 0 := by
  have pc : piece family p candidate 0 = 0 := by
    rw [piece,unit_coefficient]
    norm_num [charge,candidate,padicValRat.neg]
  refine ⟨pc, le_antisymm ?_ (Finset.le_sup' (fun z => piece family p z 0) candidate_data.1)⟩
  rw [pc]
  apply ((finite_spectral_excess family p _ 0).1 0).1
  simpa using zero_admitted p

/-- Every possible order with primitive counts (1,1) gives a square-zero matrix.
Consequently no characteristic coefficient below the leading term survives. -/
theorem primitive_failure (w : List (Fin 2)) (cw : ∀ a, w.count a = 1) :
    (w = [0,1] ∨ w = [1,0]) ∧ (w.map family).prod ^ 2 = 0 ∧
    ∀ j < 4, (w.map family).prod.charpoly.coeff j = 0 := by
  have perm : w.Perm [0,1] := List.perm_iff_count.2 (fun a => by
    rw [cw]; fin_cases a <;> decide)
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.1 perm.length_eq
  have orders : [a,b] = [0,1] ∨ [a,b] = [1,0] := by
    fin_cases a <;> fin_cases b <;> first | decide | exfalso; simpa using cw 0
  have sq : ([a,b].map family).prod ^ 2 = 0 := by
    rcases orders with h|h <;> rw [h]
    · exact word_products.2.1
    · exact word_products.2.2
  refine ⟨orders,sq,fun j hj => ?_⟩
  by_contra nz
  exact (SpectralWords.lower_coefficient_iff _).1 ⟨j,hj,nz⟩ ⟨2,sq⟩

private def height : Fin 4 → ℤ := ![0,1,2,1]

private def changeOf (a : Fin 2) : ℤ := if a = 0 then 1 else -1

private theorem edge_height (a : Fin 2) (i j : Fin 4) (nz : family a i j ≠ 0) :
    height j-height i = changeOf a := by
  have endpoints {u v x y : Fin 4}
      (h : (stdBasisMatrix u v (1:ℚ) + stdBasisMatrix x y 1 : Mat 4) i j ≠ 0) :
      (u = i ∧ v = j) ∨ (x = i ∧ y = j) := by
    by_cases uv : u = i ∧ v = j
    · exact Or.inl uv
    by_cases xy : x = i ∧ y = j
    · exact Or.inr xy
    exact (h (by simp [Matrix.add_apply,stdBasisMatrix,uv,xy])).elim
  fin_cases a
  · change family 0 i j ≠ 0 at nz
    rw [first_letter] at nz
    rcases endpoints nz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · change family 1 i j ≠ 0 at nz
    rw [second_letter] at nz
    rcases endpoints nz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private theorem path_height (w : List (Fin 2)) (i j : Fin 4)
    (nz : (w.map family).prod i j ≠ 0) :
    height j-height i = (w.count 0 : ℤ) - (w.count 1 : ℤ) := by
  induction w generalizing i with
  | nil =>
    by_cases e : i = j
    · subst j; simp
    · simp [Matrix.one_apply,e] at nz
  | cons a w ih =>
    change (family a * (w.map family).prod) i j ≠ 0 at nz
    rw [Matrix.mul_apply] at nz
    obtain ⟨l,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    obtain ⟨head,tail⟩ := mul_ne_zero_iff.mp hn
    have e := edge_height a i l head
    have t := ih l tail
    fin_cases a <;> simp [List.count_cons,changeOf] at e ⊢ <;> omega

/-- Every source word with a contributing coefficient has equal numbers of A and B.
Three repetitions of any unbalanced word would leave the height range [0,2]. -/
theorem surviving_normal (z : WordIndex 2) (hz : z ∈ indices family) :
    z.1.count 0 = z.1.count 1 ∧ ∀ i, SpectralEnvelope.slope z i = 1/2 := by
  obtain ⟨⟨wp,_⟩,⟨kp,kd⟩,nz⟩ := (mem_indices family z).1 hz
  have persists : ¬ IsNilpotent (z.1.map family).prod :=
    (SpectralWords.lower_coefficient_iff _).1 ⟨4-z.2,by omega,nz⟩
  let u := z.1 ++ z.1 ++ z.1
  have value : (u.map family).prod = (z.1.map family).prod ^ 3 := by
    simp [u,pow_succ,mul_assoc]
  have someEntry : ∃ i j, (u.map family).prod i j ≠ 0 := by
    by_contra! none
    apply persists
    refine ⟨3,?_⟩
    rw [← value]
    ext i j
    exact none i j
  obtain ⟨i,j,live⟩ := someEntry
  have heightBound : ∀ a : Fin 4, 0 ≤ height a ∧ height a ≤ 2 := by decide
  have h := path_height u i j live
  simp only [u,List.count_append,Nat.cast_add] at h
  have equal : z.1.count 0 = z.1.count 1 := by
    have := heightBound i
    have := heightBound j
    omega
  have lengths (w : List (Fin 2)) : w.length = w.count 0 + w.count 1 := by
    induction w with
    | nil => rfl
    | cons a w ih => fin_cases a <;> simp [List.count_cons,ih] <;> omega
  refine ⟨equal,fun a => ?_⟩
  apply (div_eq_iff (Nat.cast_ne_zero.mpr wp.ne' : (z.1.length : ℝ) ≠ 0)).2
  rw [lengths, equal,Nat.cast_add]
  fin_cases a <;> simp [equal] <;> ring

/-- The spectral region of the example is exactly the half-space with primitive
normal (1,1); the real excess is attained by the four-letter word at every query. -/
theorem cycle_excess (p : ℕ) [Fact p.Prime] (q : Fin 2 → ℝ) :
    let live : (indices family).Nonempty := ⟨candidate,candidate_data.1⟩
    excess family p live q = (q 0+q 1)/2 ∧
    excess family p live q = piece family p candidate q ∧
    (VectorAdmitted family p q ↔ q 0+q 1 ≤ 0) := by
  let live : (indices family).Nonempty := ⟨candidate,candidate_data.1⟩
  let avg := (q 0+q 1)/2
  have drift (z : WordIndex 2) (hz : z ∈ indices family) :
      piece family p z q = piece family p z 0 + avg := by
    have aff := (simplex_piece family p hz).2.2
    rw [aff q,aff 0]
    simp only [Fin.sum_univ_two,(surviving_normal z hz).2,Pi.zero_apply,mul_zero,add_zero,
      zero_sub,avg]
    ring
  have zero := candidate_attains p
  have origin : excess family p live 0 = 0 := zero.2.trans zero.1
  have cogn : piece family p candidate q = avg := by
    rw [drift candidate candidate_data.1,zero.1,zero_add]
  obtain ⟨z,hz,maximal⟩ := attained family p live q
  have base : piece family p z 0 ≤ excess family p live 0 :=
    Finset.le_sup' (fun i => piece family p i 0) hz
  rw [origin] at base
  have lower : piece family p candidate q ≤ excess family p live q :=
    Finset.le_sup' (fun i => piece family p i q) candidate_data.1
  have eq : excess family p live q = avg :=
    le_antisymm (by rw [maximal,drift z hz]; linarith) (cogn ▸ lower)
  refine ⟨eq,eq.trans cogn.symm,?_⟩
  have region := (finite_spectral_excess family p live q).1 0
  have same : avg ≤ 0 ↔ q 0 + q 1 ≤ 0 := by dsimp [avg]; constructor <;> intro h <;> linarith
  simpa only [sub_zero,eq,same] using region

end SpectralCertificates.SupportingNormal.PrimitiveCounts
