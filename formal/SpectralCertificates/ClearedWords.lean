import SpectralCertificates.ExteriorObservation
import Mathlib.Algebra.GCDMonoid.Finset

/-! Prime-independent integral clearing and the exact count correction on actual word coefficients. -/

namespace SpectralCertificates.ClearedWords

open CriticalRate ExteriorObservation Matrix

variable {s d : ℕ}

abbrev ZMat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

/-- The least common multiple of the reduced entry denominators of one original letter. -/
def denominator (A : Mat d) : ℕ :=
  (Finset.univ : Finset (Fin d × Fin d)).lcm (fun ij => (A ij.1 ij.2).den)

def integerMatrix (A : Mat d) : ZMat d := fun i j =>
  ((denominator A / (A i j).den : ℕ) : ℤ) * (A i j).num

def Clears (A : Fin s → Mat d) (D : Fin s → ℕ) (B : Fin s → ZMat d) : Prop :=
  ∀ a, (Int.castRingHom ℚ).mapMatrix (B a) = (D a : ℚ) • A a

/-- The factorization-free LCM construction clears the actual source entries.
It includes the empty matrix, whose common denominator is one. -/
theorem canonical_clearing (A : Fin s → Mat d) :
    (∀ a, 0 < denominator (A a)) ∧
    Clears A (fun a => denominator (A a)) (fun a => integerMatrix (A a)) := by
  constructor
  · intro a
    apply Nat.pos_of_ne_zero
    intro hz
    obtain ⟨ij,_,eq⟩ := Finset.lcm_eq_zero_iff.mp hz
    exact (A a ij.1 ij.2).den_ne_zero eq
  · intro a
    ext i j
    let x := A a i j
    let b := denominator (A a)
    have divides : x.den ∣ b := Finset.dvd_lcm (s := Finset.univ)
      (f := fun ij : Fin d × Fin d => (A a ij.1 ij.2).den) (Finset.mem_univ (i,j))
    have cancel : ((b/x.den : ℕ) : ℚ) * x.den = b := by exact_mod_cast Nat.div_mul_cancel divides
    have num : (x.num : ℚ) = x*x.den := (div_eq_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)).1 x.num_div_den
    change ((((b / x.den : ℕ) : ℤ)*x.num : ℤ) : ℚ) = (b : ℚ)*x
    rw [Int.cast_mul,Int.cast_natCast,num]
    linear_combination x * cancel

/-- The actual integral trace on the product of this word's exterior letters. -/
def integerTrace (B : Fin s → ZMat d) (k : ℕ) (w : List (Fin s)) : ℤ :=
  (w.map (fun a => compound k (B a))).prod.trace

/-- The denominator order accumulated by a specified count vector. -/
def denominatorOrder (p : ℕ) (D : Fin s → ℕ) (n : Fin s → ℕ) : ℤ :=
  ∑ a, (n a : ℤ) * (padicValNat p (D a) : ℤ)

private theorem word_clear (A : Fin s → Mat d) (D : Fin s → ℕ) (B : Fin s → ZMat d)
    (clear : Clears A D B) (w : List (Fin s)) :
    (Int.castRingHom ℚ).mapMatrix (w.map B).prod =
      ((w.map D).prod : ℚ) • (w.map A).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.prod_cons,map_mul,clear a,ih,Nat.cast_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_comm ((w.map D).prod : ℚ) (D a : ℚ)]

private theorem compound_cast (B : ZMat d) (k : ℕ) :
    (Int.castRingHom ℚ).mapMatrix (compound k B) =
      compound k ((Int.castRingHom ℚ).mapMatrix B) := by
  ext I J
  change (Int.castRingHom ℚ) ((B.submatrix (index I) (index J)).det) = _
  rw [RingHom.map_det]
  rfl

private theorem compound_scale (c : ℚ) (A : Mat d) (k : ℕ) :
    compound k (c • A) = c^k • compound k A := by
  ext I J
  change (c • A.submatrix (index I) (index J)).det = c^k * _
  rw [Matrix.det_smul,Fintype.card_fin]
  rfl

/-- Exact signed coefficient identity, without division or a nonzero hypothesis.
The empty word and k=0 are both included. -/
theorem trace_normalization (A : Fin s → Mat d) (D : Fin s → ℕ) (B : Fin s → ZMat d)
    (clear : Clears A D B) (k : ℕ) (w : List (Fin s)) (hk : k ≤ d) :
    (integerTrace B k w : ℚ) =
      ((w.map D).prod : ℚ)^k * ((-1:ℚ)^k * (w.map A).prod.charpoly.coeff (d-k)) := by
  rw [integerTrace,compound_word]
  change (Int.castRingHom ℚ) ((compound k (w.map B).prod).trace) = _
  rw [AddMonoidHom.map_trace]
  change ((Int.castRingHom ℚ).mapMatrix (compound k (w.map B).prod)).trace = _
  rw [compound_cast,word_clear A D B clear,compound_scale,Matrix.trace_smul,
    trace_coefficient _ _ hk,smul_eq_mul]

private theorem product_pos (D : Fin s → ℕ) (pos : ∀ a, 0 < D a) (w : List (Fin s)) :
    0 < (w.map D).prod := by
  induction w with
  | nil => simp
  | cons a w ih => exact Nat.mul_pos (pos a) ih

/-- A missing integer trace is exactly a missing source coefficient. -/
theorem trace_zero_iff (A : Fin s → Mat d) (D : Fin s → ℕ) (B : Fin s → ZMat d)
    (clear : Clears A D B) (pos : ∀ a, 0 < D a) (k : ℕ) (w : List (Fin s)) (hk : k ≤ d) :
    integerTrace B k w = 0 ↔ (w.map A).prod.charpoly.coeff (d-k) = 0 := by
  have nz : (((w.map D).prod : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (product_pos D pos w).ne'
  have eq := trace_normalization A D B clear k w hk
  rw [← Int.cast_eq_zero (α := ℚ),eq]
  have denNZ := pow_ne_zero k nz
  have signNZ : (-1:ℚ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_eq_zero,mul_eq_zero]
  tauto

private theorem product_order (p : ℕ) [Fact p.Prime] (D : Fin s → ℕ)
    (pos : ∀ a, 0 < D a) (w : List (Fin s)) :
    (padicValNat p (w.map D).prod : ℤ) = denominatorOrder p D w.count := by
  have add (u : List (Fin s)) : (padicValNat p (u.map D).prod : ℤ) =
      (u.map (fun a => (padicValNat p (D a) : ℤ))).sum := by
    induction u with
    | nil => simp
    | cons a u ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons,
        padicValNat.mul (pos a).ne' (product_pos D pos u).ne',Nat.cast_add,ih]
  have all : ∑ a ∈ w.toFinset, (w.count a : ℤ) * padicValNat p (D a) =
      ∑ a, (w.count a : ℤ) * padicValNat p (D a) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    simp [List.count_eq_zero.mpr (by simpa using ha)]
  rw [add,denominatorOrder,← all]
  simpa [nsmul_eq_mul] using (Finset.sum_list_map_count w (fun a => (padicValNat p (D a) : ℤ)))

/-- For every nonzero actual trace, clearing adds exactly k times the sum of the
letter-denominator orders counted in the original word. -/
theorem order_normalization (A : Fin s → Mat d) (D : Fin s → ℕ) (B : Fin s → ZMat d)
    (clear : Clears A D B) (pos : ∀ a, 0 < D a) (p : ℕ) [Fact p.Prime]
    (k : ℕ) (w : List (Fin s)) (hk : k ≤ d) (nz : integerTrace B k w ≠ 0) :
    (padicValInt p (integerTrace B k w) : ℤ) =
      k * denominatorOrder p D w.count + padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) := by
  have nonzero := (trace_zero_iff A D B clear pos k w hk).not.mp nz
  have den : (((w.map D).prod : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (product_pos D pos w).ne'
  have sign : (-1:ℚ) ≠ 0 := by norm_num
  rw [← padicValRat.of_int,trace_normalization A D B clear k w hk,
    padicValRat.mul (pow_ne_zero _ den) (mul_ne_zero (pow_ne_zero _ sign) nonzero),
    padicValRat.mul (pow_ne_zero _ sign) nonzero,padicValRat.pow den,padicValRat.pow sign,
    padicValRat.neg,padicValRat.one,padicValRat.of_nat,product_order p D pos]
  simp

/-- The coefficient bound can be read from the integer trace with precisely one
denominator-order correction after division by the positive exterior degree. -/
theorem normalized_coefficient_order (A : Fin s → Mat d) (D : Fin s → ℕ) (B : Fin s → ZMat d)
    (clear : Clears A D B) (pos : ∀ a, 0 < D a) (p : ℕ) [Fact p.Prime]
    (k : ℕ) (w : List (Fin s)) (hk : k ≤ d) (kp : 0 < k) (nz : integerTrace B k w ≠ 0) :
    (padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℝ)/k =
      (padicValInt p (integerTrace B k w) : ℝ)/k - (denominatorOrder p D w.count : ℝ) := by
  have h := order_normalization A D B clear pos p k w hk nz
  have real : (padicValInt p (integerTrace B k w) : ℝ) =
      (k : ℝ) * (denominatorOrder p D w.count : ℝ) +
      (padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℝ) := by exact_mod_cast h
  rw [real]
  field_simp

/-- Division of the submitted integer observation recovers the exact signed coefficient.
Its positive denominator uses the actual multiplicities of letters in the source word. -/
theorem coefficient_recovery (A : Fin s → Mat d) (D : Fin s → ℕ) (B : Fin s → ZMat d)
    (clear : Clears A D B) (pos : ∀ a, 0 < D a) (k : ℕ) (w : List (Fin s)) (hk : k ≤ d) :
    (-1:ℚ)^k * (w.map A).prod.charpoly.coeff (d-k) =
      (integerTrace B k w : ℚ) / ∏ a, (D a : ℚ)^(k*w.count a) := by
  have all : ∏ a ∈ w.toFinset, (D a : ℚ)^w.count a = ∏ a, (D a : ℚ)^w.count a := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro a _ ha
    simp [List.count_eq_zero.mpr (by simpa using ha)]
  have counts : ((w.map D).prod : ℚ) = ∏ a, (D a : ℚ)^w.count a := by
    rw [← all,← Finset.prod_list_map_count]
    simp [Function.comp_def]
  have den : (∏ a, (D a : ℚ)^(k*w.count a)) = ((w.map D).prod : ℚ)^k := by
    rw [counts,← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro a _
    rw [← pow_mul,Nat.mul_comm]
  rw [den]
  apply (eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (product_pos D pos w).ne'))).2
  rw [trace_normalization A D B clear k w hk,mul_comm]

/-- At zero count the actual identity trace is the dimension of the exterior space. -/
theorem empty_trace (B : Fin s → ZMat d) (k : ℕ) :
    integerTrace B k [] = d.choose k := by
  simp [integerTrace,Matrix.trace_one,dimension]

/-- Exterior degree zero gives trace one, the leading characteristic coefficient of every word. -/
theorem degree_zero_trace (B : Fin s → ZMat d) (w : List (Fin s)) :
    integerTrace B 0 w = 1 := by
  rw [integerTrace,word_trace_coefficient B 0 (Nat.zero_le _) w]
  simpa [Matrix.charpoly_natDegree_eq_dim] using (w.map B).prod.charpoly_monic.coeff_natDegree

/-- Exterior degrees above the matrix dimension have no minor rows and give zero trace. -/
theorem above_dimension_trace (B : Fin s → ZMat d) (k : ℕ) (h : d < k) (w : List (Fin s)) :
    integerTrace B k w = 0 := by
  letI : IsEmpty (Selection d k) := ⟨fun S => by
    have bound := Finset.card_le_univ S.val
    rw [S.property,Fintype.card_fin] at bound
    omega⟩
  simp [integerTrace,Matrix.trace]

end SpectralCertificates.ClearedWords
