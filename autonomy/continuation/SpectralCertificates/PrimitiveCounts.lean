import SpectralCertificates.SpectralEnvelope
import Mathlib.Data.Matrix.Basis

/-! The counts (1,1) of a primitive spectral normal need not come from an attaining word. -/

namespace SpectralCertificates.PrimitiveCounts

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

end SpectralCertificates.PrimitiveCounts
