import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Matrix.Notation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Coefficient-wise exactness and the separate size of real evaluations in RR.08. -/

namespace SpectralCertificates.FormalMagnitude

open scoped PowerSeries Polynomial Matrix
open Matrix Filter

section Coefficients

variable {R ι : Type*} [CommRing R] {d : ℕ}

private theorem residue_iff (N : ℕ) (f g : PowerSeries R) :
    let I := Ideal.span {(PowerSeries.X : PowerSeries R)^N}
    Ideal.Quotient.mk I f = Ideal.Quotient.mk I g ↔
      ∀ j < N, PowerSeries.coeff R j f = PowerSeries.coeff R j g := by
  dsimp only
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff]
  simp only [map_sub,sub_eq_zero]

/-- Agreement of the original letter matrices through degree N−1 is preserved by
every finite ordered product, including empty words and precision zero. -/
theorem word_congruence (A B : ι → Matrix (Fin d) (Fin d) (PowerSeries R)) (N : ℕ)
    (agree : ∀ a i j q, q < N → PowerSeries.coeff R q (A a i j) = PowerSeries.coeff R q (B a i j))
    (w : List ι) (i j : Fin d) (q : ℕ) (low : q < N) :
    PowerSeries.coeff R q ((w.map A).prod i j) = PowerSeries.coeff R q ((w.map B).prod i j) := by
  let I := Ideal.span {(PowerSeries.X : PowerSeries R)^N}
  let h : Matrix (Fin d) (Fin d) (PowerSeries R) →+* Matrix (Fin d) (Fin d) (PowerSeries R ⧸ I) :=
    (Ideal.Quotient.mk I).mapMatrix
  have letters (a : ι) : h (A a) = h (B a) := by
    ext i j
    exact (residue_iff N _ _).2 (agree a i j)
  have words : h (w.map A).prod = h (w.map B).prod := by
    simp only [map_list_prod,List.map_map,Function.comp_def,letters]
  exact (residue_iff N _ _).1 (congrFun (congrFun words i) j) q low

/-- Replacing every formal entry by its truncated polynomial before multiplying
produces exactly the same low-order output polynomial at every word. -/
theorem trunc_word (A : ι → Matrix (Fin d) (Fin d) (PowerSeries R)) (N : ℕ) (w : List ι) (i j : Fin d) :
    PowerSeries.trunc N ((w.map A).prod i j) =
      PowerSeries.trunc N ((w.map fun a => (A a).map fun f => ((PowerSeries.trunc N f) : PowerSeries R)).prod i j) := by
  have letters (a : ι) (i j : Fin d) (q : ℕ) (h : q < N) :
      PowerSeries.coeff R q (A a i j) = PowerSeries.coeff R q (((PowerSeries.trunc N (A a i j)) : Polynomial R) : PowerSeries R) := by
    rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc,if_pos h]
  ext q
  simp only [PowerSeries.coeff_trunc]
  split_ifs with h
  · exact word_congruence A _ N letters w i j q h
  · rfl

end Coefficients

/-- A single formal defect of order k, and one ordinary letter that doubles the output. -/
noncomputable def letter (k : ℕ) : Bool → Polynomial ℝ
  | false => Polynomial.C 2
  | true => 1 + Polynomial.X^k

noncomputable def contextDifference (k n : ℕ) : Polynomial ℝ :=
  (((List.replicate n false) ++ [true]).map (letter k)).prod - ((List.replicate n false).map (letter k)).prod

private theorem difference_is_monomial (k n : ℕ) :
    contextDifference k n = Polynomial.monomial k ((2:ℝ)^n) := by
  simp only [contextDifference,List.map_append,List.prod_append,List.map_replicate,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,List.prod_replicate,letter,mul_one,
    mul_add,add_sub_cancel_left,← map_pow,Polynomial.C_mul_X_pow_eq_monomial]

/-- All contextual differences have the same exact formal order k, while their real
evaluations are unbounded at each fixed positive t, however small. -/
theorem uniform_order_unbounded_evaluation (k : ℕ) (t : ℝ) (ht : 0 < t) :
    (∀ n : ℕ, PowerSeries.order ((contextDifference k n : Polynomial ℝ) : PowerSeries ℝ) = k ∧
      (contextDifference k n).eval t = 2^n * t^k) ∧
      Tendsto (fun n : ℕ => (contextDifference k n).eval t) atTop atTop := by
  have formula (n : ℕ) : (contextDifference k n).eval t = 2^n * t^k := by
    rw [difference_is_monomial,Polynomial.eval_monomial]
  refine ⟨fun n => ⟨?_,formula n⟩,?_⟩
  · rw [difference_is_monomial,Polynomial.coe_monomial]
    exact PowerSeries.order_monomial_of_ne_zero _ _ (by positivity)
  · simp only [formula]
    exact Filter.Tendsto.atTop_mul_const (by positivity : 0 < t^k)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))

/-- An arbitrarily small residual can have unit-size preimage under a nonsingular
diagonal map. The inverse gain exceeds any prescribed positive bound. -/
theorem inverse_amplification (C δ : ℝ) (hc : 0 < C) (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ C < t⁻¹ ∧
      let A := Matrix.diagonal ![(1:ℝ),t]
      let H := Matrix.diagonal ![(1:ℝ),t⁻¹]
      A*H = 1 ∧ H*A = 1 ∧ A *ᵥ ![0,1] = ![0,t] ∧ H *ᵥ ![0,t] = ![0,1] := by
  let t := min (δ/2) ((C+1)⁻¹)
  have pos : 0 < t := lt_min (by positivity) (by positivity)
  refine ⟨t,pos,(min_le_left ..).trans_lt (by linarith),?_,?_⟩
  · have h := inv_anti₀ pos (show t ≤ (C+1)⁻¹ from min_le_right ..)
    rw [inv_inv] at h
    linarith
  · dsimp
    refine ⟨?_,?_,?_,?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [diagonal_mul_diagonal,Matrix.diagonal_apply,Matrix.one_apply,pos.ne']
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [diagonal_mul_diagonal,Matrix.diagonal_apply,Matrix.one_apply,pos.ne']
    · ext i
      fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.diagonal_apply]
    · ext i
      fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.diagonal_apply,pos.ne']

section InfiniteResidue

variable (K : Type*) [Field K]

noncomputable def jordanAction : Matrix (Fin 2) (Fin 2) (PowerSeries K) :=
  !![PowerSeries.X, 1; 0, PowerSeries.X]

/-- Right multiplication converts a row to coordinates by multiplying its second entry by t. -/
noncomputable def jordanChart : Matrix (Fin 2) (Fin 2) (PowerSeries K) :=
  !![1, 0; 0, PowerSeries.X]

noncomputable def jordanCoordinates (k : ℕ) : Matrix (Fin 2) (Fin 2) (PowerSeries K) :=
  !![1, (k : PowerSeries K); 0, PowerSeries.X]

/-- The actual matrix power before passing to lattice coordinates. -/
theorem jordan_power_succ (k : ℕ) :
    jordanAction K ^ (k+1) =
      !![PowerSeries.X ^ (k+1), ((k+1 : ℕ) : PowerSeries K) * PowerSeries.X ^ k;
         0, PowerSeries.X ^ (k+1)] := by
  induction k with
  | zero => simp [jordanAction]
  | succ k ih =>
    rw [pow_succ _ (k+1), ih]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [jordanAction, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    ring

/-- Dividing the coordinate matrix by t^k inside the integral series ring has one solution. -/
theorem jordan_normalization (k : ℕ) (N : Matrix (Fin 2) (Fin 2) (PowerSeries K)) :
    jordanAction K ^ k * jordanChart K = (PowerSeries.X ^ k : PowerSeries K) • N ↔
      N = jordanCoordinates K k := by
  have formula : jordanAction K ^ k * jordanChart K =
      (PowerSeries.X ^ k : PowerSeries K) • jordanCoordinates K k := by
    cases k with
    | zero => simp [jordanChart, jordanCoordinates]
    | succ k =>
      rw [jordan_power_succ]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [jordanChart, jordanCoordinates, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      ring
  refine ⟨fun h => ?_, fun h => h ▸ formula⟩
  apply Matrix.ext
  intro i j
  have eq := congrFun (congrFun (h.symm.trans formula) i) j
  exact PowerSeries.X_pow_mul_injective eq

/-- The integral coordinate transition is a fixed unipotent matrix. -/
theorem jordan_transition (k : ℕ) :
    let U : Matrix (Fin 2) (Fin 2) (PowerSeries K) := !![1, 1; 0, 1]
    jordanAction K * jordanChart K = (PowerSeries.X : PowerSeries K) • (jordanChart K * U) ∧
      jordanCoordinates K (k+1) = jordanCoordinates K k * U := by
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [jordanAction, jordanChart, jordanCoordinates, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Rows of the coordinate matrix reduced modulo t using the residue map K[[t]] → K. -/
noncomputable def residueRows (N : Matrix (Fin 2) (Fin 2) (PowerSeries K)) :
    Submodule K (Fin 2 → K) :=
  Submodule.span K (Set.range fun i j => PowerSeries.constantCoeff K (N i j))

/-- Reducing the entire integral row submodule gives precisely this span in the residue space. -/
theorem residueRows_full (N : Matrix (Fin 2) (Fin 2) (PowerSeries K)) :
    (residueRows K N : Set (Fin 2 → K)) =
      (fun (x : Fin 2 → PowerSeries K) j => PowerSeries.constantCoeff K (x j)) ''
        (Submodule.span (PowerSeries K) (Set.range N) : Set (Fin 2 → PowerSeries K)) := by
  let red : (Fin 2 → PowerSeries K) →ₛₗ[PowerSeries.constantCoeff K] (Fin 2 → K) :=
    { toFun := fun x j => PowerSeries.constantCoeff K (x j)
      map_add' := by intro x y; funext j; simp
      map_smul' := by intro a x; funext j; simp [Pi.smul_apply, smul_eq_mul] }
  letI : RingHomSurjective (PowerSeries.constantCoeff K) := ⟨PowerSeries.constantCoeff_surj⟩
  change (residueRows K N : Set (Fin 2 → K)) = ↑((Submodule.span (PowerSeries K) (Set.range N)).map red)
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem jordan_residue_line (k : ℕ) :
    residueRows K (jordanCoordinates K k) = Submodule.span K {![1, (k : K)]} := by
  have rows :
      (fun j => PowerSeries.constantCoeff K (jordanCoordinates K k 0 j)) = ![1, (k : K)] ∧
      (fun j => PowerSeries.constantCoeff K (jordanCoordinates K k 1 j)) = 0 := by
    constructor <;> funext j <;> fin_cases j <;> simp [jordanCoordinates]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change (fun j => PowerSeries.constantCoeff K (jordanCoordinates K k 0 j)) ∈ _
      rw [rows.1]
      exact Submodule.mem_span_singleton_self _
    · change (fun j => PowerSeries.constantCoeff K (jordanCoordinates K k 1 j)) ∈ _
      rw [rows.2]
      exact Submodule.zero_mem _
  · rw [Submodule.span_singleton_le_iff_mem, ← rows.1]
    exact Submodule.subset_span ⟨0, rfl⟩

/-- Full row spans in the residue space remember exactly the natural index viewed in K. -/
theorem jordan_residue_separation (k l : ℕ) (M N : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (hk : jordanAction K ^ k * jordanChart K = (PowerSeries.X ^ k : PowerSeries K) • M)
    (hl : jordanAction K ^ l * jordanChart K = (PowerSeries.X ^ l : PowerSeries K) • N) :
    residueRows K M = residueRows K N ↔ (k : K) = (l : K) := by
  rw [(jordan_normalization K k M).mp hk, (jordan_normalization K l N).mp hl,
    jordan_residue_line, jordan_residue_line]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have member := h.le (Submodule.mem_span_singleton_self (![1, (k : K)] : Fin 2 → K))
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp member
  have head := congrFun hq 0
  have tail := congrFun hq 1
  simp at head tail
  simpa [head] using tail.symm

/-- The return criterion is exact even for the integral normalized matrices before reduction.
The set of all return shifts is the set of multiples of the field characteristic. -/
theorem jordan_state_shift (k P : ℕ) :
    (jordanCoordinates K k = jordanCoordinates K (k+P) ↔ (P : K) = 0) ∧
    (residueRows K (jordanCoordinates K k) = residueRows K (jordanCoordinates K (k+P)) ↔
      (P : K) = 0) ∧ ((P : K) = 0 ↔ ringChar K ∣ P) := by
  have sep := jordan_residue_separation K k (k+P) _ _
    ((jordan_normalization K _ _).mpr rfl) ((jordan_normalization K _ _).mpr rfl)
  have ret : residueRows K (jordanCoordinates K k) = residueRows K (jordanCoordinates K (k+P)) ↔
      (P : K) = 0 := by
    rw [sep, Nat.cast_add]
    constructor
    · intro h
      linear_combination -h
    · intro h
      rw [h, add_zero]
  refine ⟨⟨fun h => ret.mp (congrArg (residueRows K) h), fun h => ?_⟩, ret, ringChar.spec K P⟩
  have hc : (P : PowerSeries K) = 0 := by simpa using congrArg (PowerSeries.C K) h
  simp [jordanCoordinates, hc]

/-- In characteristic zero, including K = ℚ, the full-state orbit is injective. -/
theorem jordan_char_zero [CharZero K] (k l : ℕ) :
    residueRows K (jordanCoordinates K k) = residueRows K (jordanCoordinates K l) ↔ k = l :=
  (jordan_residue_separation K k l _ _ ((jordan_normalization K _ _).mpr rfl)
    ((jordan_normalization K _ _).mpr rfl)).trans Nat.cast_inj

/-- In every field of positive characteristic p, finite or infinite, the least positive
period of the full-state orbit is exactly p. -/
theorem jordan_least_period (p : ℕ) [CharP K p] (hp : 0 < p) :
    IsLeast {P : ℕ | 0 < P ∧ ∀ k, residueRows K (jordanCoordinates K k) =
      residueRows K (jordanCoordinates K (k+P))} p := by
  refine ⟨⟨hp, fun k => (jordan_state_shift K k p).2.1.mpr (CharP.cast_eq_zero K p)⟩, ?_⟩
  intro P hP
  exact Nat.le_of_dvd hP.1 ((CharP.cast_eq_zero_iff K p P).mp
    ((jordan_state_shift K 0 P).2.1.mp (hP.2 0)))

/-- The raw minimum at k is k when the coefficient k vanishes in K, and k−1 otherwise.
The k=0 branch recovers the minimum order of the identity. -/
theorem jordan_raw_order (k : ℕ) :
    IsLeast (Set.range (fun ij : Fin 2 × Fin 2 => PowerSeries.order ((jordanAction K ^ k) ij.1 ij.2)))
      (if ringChar K ∣ k then (k : ℕ∞) else ((k-1 : ℕ) : ℕ∞)) := by
  cases k with
  | zero =>
    simp only [dvd_zero, if_true, Nat.cast_zero]
    refine ⟨⟨(0, 0), ?_⟩, fun _ _ => zero_le _⟩
    simp [Matrix.one_apply]
  | succ k =>
    by_cases h : ((k+1 : ℕ) : K) = 0
    · rw [if_pos ((ringChar.spec K _).mp h)]
      have hs : ((k : PowerSeries K) + 1) = 0 := by simpa using congrArg (PowerSeries.C K) h
      refine ⟨⟨(0, 0), ?_⟩, ?_⟩
      · simp [jordan_power_succ]
      · rintro _ ⟨⟨i, j⟩, rfl⟩
        fin_cases i <;> fin_cases j <;>
          simp [jordan_power_succ, hs]
    · rw [if_neg (fun hd => h ((ringChar.spec K _).mpr hd))]
      have cunit : PowerSeries.order ((k : PowerSeries K) + 1) = 0 := by
        apply (PowerSeries.order_eq_nat (n := 0)).2
        have h' : (k : K) + 1 ≠ 0 := by simpa using h
        simp [PowerSeries.coeff_zero_eq_constantCoeff, h']
      simp only [Nat.succ_sub_one]
      refine ⟨⟨(0, 1), ?_⟩, ?_⟩
      · simp [jordan_power_succ, PowerSeries.order_mul, cunit]
      · rintro _ ⟨⟨i, j⟩, rfl⟩
        fin_cases i <;> fin_cases j <;> simp [jordan_power_succ, PowerSeries.order_mul, cunit]

end InfiniteResidue

/-- An infinite residue field with a finite full-state orbit for the original formal
Jordan family. Its least positive period can be any prime. -/
theorem jordan_infinite_finite_orbit (p : ℕ) [hp : Fact p.Prime] :
    Infinite (RatFunc (ZMod p)) ∧
      IsLeast {P : ℕ | 0 < P ∧ ∀ k,
        residueRows (RatFunc (ZMod p)) (jordanCoordinates (RatFunc (ZMod p)) k) =
        residueRows (RatFunc (ZMod p)) (jordanCoordinates (RatFunc (ZMod p)) (k+P))} p := by
  letI : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap' (ZMod p) (RatFunc (ZMod p)) p
  exact ⟨Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p)),
    jordan_least_period _ p hp.out.pos⟩

end SpectralCertificates.FormalMagnitude
