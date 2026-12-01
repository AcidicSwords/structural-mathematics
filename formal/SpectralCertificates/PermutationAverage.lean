import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.ZMod.Basic

/-! Labelled permutation averaging and first-letter conditioning in RR.07. -/

noncomputable section

namespace SpectralCertificates.PermutationAverage

open scoped BigOperators

variable {A J : Type*} [Ring A] [Algebra ℚ A]

/-- The chronological product of the labelled tuple in the supplied permutation. -/
def ordered {n : ℕ} (v : Fin n → A) (σ : Equiv.Perm (Fin n)) : A :=
  (List.ofFn fun i => v (σ i)).prod

/-- The uniform average over all labelled permutations. -/
def average {n : ℕ} (v : Fin n → A) : A :=
  (n.factorial : ℚ)⁻¹ • ∑ σ, ordered v σ

private def remaining {n : ℕ} {X : Type*} (v : Fin (n+1) → X) (j : Fin (n+1)) (i : Fin n) : X :=
  v (Equiv.swap 0 j i.succ)

private theorem average_first {n : ℕ} (v : Fin (n+1) → A) :
    average v = (n+1 : ℚ)⁻¹ • ∑ j, v j * average (remaining v j) := by
  classical
  have first (j : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
      ordered v (Equiv.Perm.decomposeFin.symm (j,σ)) = v j * ordered (remaining v j) σ := by
    simp only [ordered,List.ofFn_succ,List.prod_cons,Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ,remaining]
  have split : (∑ σ, ordered v σ) = ∑ j, v j * ∑ σ, ordered (remaining v j) σ := by
    rw [← Equiv.Perm.decomposeFin.symm.sum_comp (ordered v),Fintype.sum_prod_type]
    simp only [first,Finset.mul_sum]
  simp only [average,split,mul_smul_comm,← Finset.smul_sum,smul_smul,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_inv_rev]
  rw [mul_comm]

/-- The multiset of types of a labelled tuple, with every occurrence retained. -/
def multiplicities {n : ℕ} (v : Fin n → J) : Multiset J := Finset.univ.val.map v

private theorem multiplicities_relabel {n : ℕ} (v : Fin n → J) (e : Equiv.Perm (Fin n)) :
    multiplicities (v ∘ e) = multiplicities v := by
  change Finset.univ.val.map (v ∘ e) = Finset.univ.val.map v
  rw [←Multiset.map_map]
  congr 1
  exact congrArg Finset.val (Finset.univ_map_equiv_to_embedding e)

private theorem multiplicities_first {n : ℕ} (v : Fin (n+1) → J) (j : Fin (n+1)) :
    multiplicities v = v j ::ₘ multiplicities (remaining v j) := by
  rw [← multiplicities_relabel v (Equiv.swap 0 j)]
  simp only [multiplicities,Fin.univ_val_map,List.ofFn_succ,Function.comp_apply,
    Equiv.swap_apply_left,remaining]
  rfl

private theorem multiplicities_card {n : ℕ} (v : Fin n → J) : (multiplicities v).card = n := by
  simp [multiplicities]

variable [DecidableEq J]

/-- Symmetrization indexed only by the multiplicities of the factors. -/
def symProduct (E : J → A) (s : Multiset J) : A :=
  if s = 0 then 1 else (s.card : ℚ)⁻¹ • ∑ j : s.toFinset,
    s.count (j : J) • (E j * symProduct E (s.erase j))
termination_by s.card
decreasing_by exact Multiset.card_erase_lt_of_mem (Multiset.mem_toFinset.mp j.property)

@[simp] theorem symProduct_zero (E : J → A) : symProduct E 0 = 1 := by rw [symProduct]; simp

/-- Conditioning the first factor gives one term for each distinct type, with weight αⱼ / |α|. -/
theorem symProduct_first (E : J → A) {s : Multiset J} (h : s ≠ 0) :
    symProduct E s = ∑ j ∈ s.toFinset, ((s.count j : ℚ) / s.card) • (E j * symProduct E (s.erase j)) := by
  rw [symProduct,if_neg h,Finset.sum_coe_sort s.toFinset (fun j => s.count j • (E j * symProduct E (s.erase j))),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,div_eq_inv_mul]

private theorem symProduct_occurrence (E : J → A) {s : Multiset J} (h : s ≠ 0) :
    symProduct E s = (s.card : ℚ)⁻¹ • (s.map fun j => E j * symProduct E (s.erase j)).sum := by
  rw [symProduct,if_neg h,Finset.sum_coe_sort s.toFinset (fun j => s.count j • (E j * symProduct E (s.erase j))),
    Finset.sum_multiset_map_count]

/-- Actual labelled permutation averages agree with the count-based product, even for repeated labels. -/
theorem average_eq_symProduct (E : J → A) {n : ℕ} (v : Fin n → J) :
    average (fun i => E (v i)) = symProduct E (multiplicities v) := by
  induction n with
  | zero => simp [multiplicities,average,ordered]
  | succ n ih =>
    have nz : multiplicities v ≠ 0 := fun h => by
      have eq := multiplicities_card v
      rw [h,Multiset.card_zero] at eq
      omega
    have erased (i : Fin (n+1)) : (multiplicities v).erase (v i) = multiplicities (remaining v i) := by
      rw [multiplicities_first v i,Multiset.erase_cons_head]
    rw [average_first,symProduct_occurrence E nz,multiplicities_card, Nat.cast_add,Nat.cast_one]
    congr 1
    rw [Finset.sum_eq_multiset_sum]
    change (Finset.univ.val.map _).sum = ((Finset.univ.val.map v).map _).sum
    rw [Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro i hi
    change E (v i) * average (fun t => E (remaining v i t)) = E (v i) * symProduct E ((multiplicities v).erase (v i))
    rw [ih,erased]

/-- Distinct type orders of the labelled tuple, with repeated occurrences identified. -/
def distinctOrders {n : ℕ} (v : Fin n → J) : Finset (Fin n → J) :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin n) => v ∘ σ)

/-- Uniform averaging over the distinct orders gives exactly the original labelled average. -/
theorem average_distinct_orders (E : J → A) {n : ℕ} (v : Fin n → J) :
    average (fun i => E (v i)) = ((distinctOrders v).card : ℚ)⁻¹ •
      ∑ u ∈ distinctOrders v, (List.ofFn (fun i => E (u i))).prod := by
  classical
  let S := distinctOrders v
  let H (u : Fin n → J) := (List.ofFn fun i => E (u i)).prod
  let G := Equiv.Perm (Fin n)
  have rotate (σ : G) (u : Fin n → J) (hu : u ∈ S) : u ∘ σ ∈ S := by
    obtain ⟨τ,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨τ*σ,Finset.mem_univ _,rfl⟩
  have byWord (u : Fin n → J) (hu : u ∈ S) : (∑ σ : G, H (u ∘ σ)) = ∑ σ : G, H (v ∘ σ) := by
    obtain ⟨τ,_,rfl⟩ := Finset.mem_image.mp hu
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : G => H (v ∘ σ))
  have byPermutation (σ : G) : (∑ u ∈ S, H (u ∘ σ)) = ∑ u ∈ S, H u := by
    apply Finset.sum_bij' (fun u _ => u ∘ σ) (fun u _ => u ∘ σ.symm)
    · exact rotate σ
    · exact rotate σ.symm
    · intro u hu; funext i; exact congrArg u (σ.apply_symm_apply i)
    · intro u hu; funext i; exact congrArg u (σ.symm_apply_apply i)
    · intro u hu; rfl
  have cross : (S.card : ℚ) • (∑ σ : G, H (v ∘ σ)) = (n.factorial : ℚ) • ∑ u ∈ S, H u := by
    simp only [Nat.cast_smul_eq_nsmul]
    calc
      S.card • (∑ σ : G, H (v ∘ σ)) = ∑ u ∈ S, ∑ σ : G, H (u ∘ σ) := by
        rw [Finset.sum_congr rfl byWord,Finset.sum_const]
      _ = ∑ σ : G, ∑ u ∈ S, H (u ∘ σ) := Finset.sum_comm
      _ = n.factorial • ∑ u ∈ S, H u := by simp only [byPermutation,Finset.sum_const,Finset.card_univ,
        G,Fintype.card_perm,Fintype.card_fin]
  have ns : (S.card : ℚ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    apply Finset.card_ne_zero.mpr
    exact ⟨v,Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩⟩
  have nf : (n.factorial : ℚ) ≠ 0 := by positivity
  change (n.factorial : ℚ)⁻¹ • (∑ σ : G, H (v ∘ σ)) = (S.card : ℚ)⁻¹ • ∑ u ∈ S, H u
  calc
    _ = (n.factorial : ℚ)⁻¹ • ((S.card : ℚ)⁻¹ • ((S.card : ℚ) • (∑ σ : G, H (v ∘ σ)))) := by
      rw [smul_smul (S.card : ℚ)⁻¹ (S.card : ℚ),inv_mul_cancel₀ ns,one_smul]
    _ = _ := by
      rw [cross,smul_comm (n.factorial : ℚ)⁻¹ (S.card : ℚ)⁻¹,smul_smul (n.factorial : ℚ)⁻¹ (n.factorial : ℚ),
        inv_mul_cancel₀ nf,one_smul]

omit [DecidableEq J] in
private theorem represented (s : Multiset J) : ∃ n, ∃ v : Fin n → J, multiplicities v = s :=
  ⟨s.toList.length,s.toList.get,by rw [multiplicities,Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩

private theorem symProduct_map {K : Type*} [DecidableEq K] (E : K → A) (f : J → K) (s : Multiset J) :
    symProduct E (s.map f) = symProduct (E ∘ f) s := by
  obtain ⟨n,v,rfl⟩ := represented s
  have comp : (multiplicities v).map f = multiplicities (f ∘ v) := by
    exact Multiset.map_map _ _ _
  rw [comp,← average_eq_symProduct,← average_eq_symProduct]
  rfl

/-- Inserting a central scalar at any labelled position multiplies the average by that scalar. -/
theorem symProduct_cons_scalar (E : J → A) (a : J) (q : ℚ) (ha : E a = algebraMap ℚ A q) (s : Multiset J) :
    symProduct E (a ::ₘ s) = q • symProduct E s := by
  have mass (t : Multiset J) : (t.map fun j => E j * symProduct E (t.erase j)).sum =
      (t.card : ℚ) • symProduct E t := by
    by_cases h : t = 0
    · subst t; simp
    · rw [symProduct_occurrence E h,smul_smul,mul_inv_cancel₀,one_smul]
      exact_mod_cast fun (z : t.card = 0) => h (Multiset.card_eq_zero.mp z)
  induction s using Multiset.strongInductionOn with
  | ih s ih =>
    have terms : (s.map fun j => E j * symProduct E ((a ::ₘ s).erase j)).sum =
        q • (s.map fun j => E j * symProduct E (s.erase j)).sum := by
      rw [Multiset.smul_sum,Multiset.map_map]
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro j hj
      rw [Multiset.erase_cons_tail_of_mem hj,ih (s.erase j) (Multiset.erase_lt.mpr hj),mul_smul_comm]
      rfl
    have combine (x : A) : q • x + q • ((s.card : ℚ) • x) = ((s.card : ℚ)+1) • (q • x) := by
      rw [add_smul,one_smul,smul_comm (s.card : ℚ) q]
      exact add_comm _ _
    rw [symProduct_occurrence E Multiset.cons_ne_zero,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
      Multiset.map_cons,Multiset.sum_cons,Multiset.erase_cons_head,ha,← Algebra.smul_def,terms,mass,
      combine,smul_smul,inv_mul_cancel₀,one_smul]
    positivity

/-- The relative order of the selected labelled factors is uniform after deleting all identity slots. -/
theorem average_optional (E : J → A) {n : ℕ} (v : Fin n → Option J) :
    average (fun i => (v i).elim 1 E) = symProduct E ((multiplicities v).filterMap id) := by
  let E' (x : Option J) := x.elim (1 : A) E
  have onlySome (s : Multiset (Option J)) (h : none ∉ s) : (s.filterMap id).map some = s := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      cases a with
      | none => simp at h
      | some _ => simp only [Multiset.mem_cons,reduceCtorEq,false_or] at h; simp [ih h]
  have drop (s : Multiset (Option J)) : symProduct E' s = symProduct E (s.filterMap id) := by
    induction s using Multiset.strongInductionOn with
    | ih s ih =>
      by_cases h : none ∈ s
      · have eq := Multiset.cons_erase h
        calc
          symProduct E' s = symProduct E' (none ::ₘ s.erase none) := congrArg _ eq.symm
          _ = symProduct E' (s.erase none) := by rw [symProduct_cons_scalar E' none 1 (by simp [E']),one_smul]
          _ = symProduct E ((s.erase none).filterMap id) := ih _ (Multiset.erase_lt.mpr h)
          _ = symProduct E (s.filterMap id) := by conv_rhs => rw [← eq]; simp
      · calc
          symProduct E' s = symProduct E' ((s.filterMap id).map some) := congrArg _ (onlySome s h).symm
          _ = _ := symProduct_map E' some (s.filterMap id)
  exact (average_eq_symProduct E' v).trans (drop _)

/-- Every homogeneous symmetrized term above the stated nilpotence degree vanishes. -/
theorem symProduct_above_degree (E : J → A) (D : ℕ)
    (nil : ∀ w : List J, D < w.length → (w.map E).prod = 0)
    (s : Multiset J) (hs : D < s.card) : symProduct E s = 0 := by
  obtain ⟨n,v,rfl⟩ := represented s
  rw [multiplicities_card] at hs
  rw [← average_eq_symProduct,average]
  have each (σ : Equiv.Perm (Fin n)) : ordered (fun i => E (v i)) σ = 0 := by
    simpa [ordered,List.map_ofFn,Function.comp_def] using
      nil (List.ofFn fun i => v (σ i)) (by simpa using hs)
  simp [each]

end SpectralCertificates.PermutationAverage

namespace SpectralCertificates.PermutationAverage

open MvPolynomial
open scoped BigOperators

variable {A J : Type*} [Ring A] [Algebra ℚ A] [Fintype J] {n : ℕ}

/-- The ordinary commutative polynomial whose coefficients collect labelled choices.
The degree cutoff can be applied after multiplication or at every stage. -/
noncomputable def coefficientChart (a : Fin n → ℚ) (b : Fin n → J → ℚ) : MvPolynomial J ℚ :=
  ∏ i, (C (a i) + ∑ j, C (b i j) * X j)

private noncomputable def degreeOfChoice : Option J → (J →₀ ℕ)
  | none => 0
  | some j => Finsupp.single j 1

private def weight (a : Fin n → ℚ) (b : Fin n → J → ℚ) (i : Fin n) : Option J → ℚ
  | none => a i
  | some j => b i j

private noncomputable def exponent (f : Fin n → Option J) : J →₀ ℕ := ∑ i, degreeOfChoice (f i)

private theorem chart_expansion (a : Fin n → ℚ) (b : Fin n → J → ℚ) :
    coefficientChart a b =
      ∑ f : Fin n → Option J, monomial (exponent f) (∏ i, weight a b i (f i)) := by
  classical
  have factor (i : Fin n) :
      C (a i) + ∑ j, C (b i j) * X j =
        ∑ z : Option J, monomial (degreeOfChoice z) (weight a b i z) := by
    rw [Fintype.sum_option]
    simp only [degreeOfChoice,weight,MvPolynomial.X,MvPolynomial.C_mul_monomial, mul_one]
    rfl
  unfold coefficientChart
  simp only [factor,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  have packed (S : Finset (Fin n)) :
      ∏ i ∈ S, monomial (degreeOfChoice (f i)) (weight a b i (f i)) =
        monomial (∑ i ∈ S, degreeOfChoice (f i)) (∏ i ∈ S, weight a b i (f i)) := by
    induction S using Finset.induction with
    | empty => simp
    | insert i S hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, monomial_mul]
  exact packed Finset.univ

private noncomputable def averageMap (n : ℕ) : MultilinearMap ℚ (fun _ : Fin n => A) A :=
  ((Nat.factorial n : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin n),
    MultilinearMap.domDomCongr σ (MultilinearMap.mkPiAlgebraFin ℚ n A)

private theorem averageMap_source (v : Fin n → A) :
    averageMap n v = average v := by
  simp [averageMap,average,ordered,MultilinearMap.sum_apply,MultilinearMap.domDomCongr_apply,
    MultilinearMap.mkPiAlgebraFin_apply]

private theorem expanded_average (a : Fin n → ℚ) (b : Fin n → J → ℚ) (E : J → A) :
    averageMap n (fun i => a i • (1 : A) + ∑ j, b i j • E j) =
      ∑ f : Fin n → Option J, (∏ i, weight a b i (f i)) •
        averageMap n (fun i => (f i).elim 1 E) := by
  classical
  have row (i : Fin n) : a i • (1:A) + ∑ j, b i j • E j =
      ∑ q : Option J, weight a b i q • q.elim (1:A) E := by
    rw [Fintype.sum_option]
    rfl
  simp only [row,MultilinearMap.map_sum,MultilinearMap.map_smul_univ]

private noncomputable def readChart (v : (J →₀ ℕ) → A) : MvPolynomial J ℚ →ₗ[ℚ] A :=
  Finsupp.lsum ℚ (fun m => LinearMap.toSpanSingleton ℚ A (v m))

omit [Fintype J] in
private theorem read_monomial (v : (J →₀ ℕ) → A) (m : J →₀ ℕ) (q : ℚ) :
    readChart v (monomial m q) = q • v m := by
  change Finsupp.lsum ℚ _ (Finsupp.single m q) = _
  rw [Finsupp.lsum_single]
  rfl

private theorem evaluation_of_choices (a : Fin n → ℚ) (b : Fin n → J → ℚ) (E : J → A)
    (v : (J →₀ ℕ) → A) (correct : ∀ f : Fin n → Option J,
      averageMap n (fun i => (f i).elim 1 E) = v (exponent f)) :
    averageMap n (fun i => a i • (1 : A) + ∑ j, b i j • E j) =
      ∑ m ∈ (coefficientChart a b).support, (coefficientChart a b).coeff m • v m := by
  have read : averageMap n (fun i => a i • (1 : A) + ∑ j, b i j • E j) =
      readChart v (coefficientChart a b) := by
    rw [expanded_average, chart_expansion,map_sum]
    simp only [correct,read_monomial]
  rw [read]
  conv_lhs => rw [(coefficientChart a b).as_sum, map_sum]
  simp only [read_monomial]

omit [Fintype J] in
private theorem choice_multiset (f : Fin n → Option J) :
    (multiplicities f).filterMap id = (exponent f).toMultiset := by
  classical
  have h (S : Finset (Fin n)) : (S.val.map f).filterMap id =
      (∑ i ∈ S, degreeOfChoice (f i)).toMultiset := by
    induction S using Finset.induction with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi,Finsupp.toMultiset_add,Finset.insert_val_of_not_mem hi,Multiset.map_cons]
      cases he : f i with
      | none => simp [degreeOfChoice,ih]
      | some j => simp [degreeOfChoice,ih]
  exact h Finset.univ

/-- The coefficient update has one scalar term and one predecessor for each allowed
deviation type. It uses only the previous coefficient table. -/
theorem coefficient_update [DecidableEq J] (P : MvPolynomial J ℚ) (a : ℚ) (b : J → ℚ) (m : J →₀ ℕ) :
    (P*(C a + ∑ j, C (b j)*X j)).coeff m = a*P.coeff m +
      ∑ j, if j ∈ m.support then b j*P.coeff (m-Finsupp.single j 1) else 0 := by
  classical
  rw [mul_comm,add_mul,Finset.sum_mul,MvPolynomial.coeff_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X_mul']
  split <;> simp

/-- There are exactly binom(h+D,D) retained multi-indices and h+1 possible terms
per index and input row, including the scalar term when the deviation space is empty. -/
theorem coefficient_table_size (J : Type*) [Fintype J] (D n : ℕ) :
    let K := {m : J →₀ ℕ // m.toMultiset.card ≤ D}
    Nat.card K = (Fintype.card J+D).choose D ∧
      Nat.card (Fin n × K × Option J) = n*((Fintype.card J+D).choose D)*(Fintype.card J+1) := by
  classical
  let K := {m : J →₀ ℕ // m.toMultiset.card ≤ D}
  have split (s : Multiset (Option J)) : (s.filterMap id).map some +
      Multiset.replicate (s.count none) none = s := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih => cases a <;> simp [Multiset.count_cons,ih,Multiset.add_cons]
  have unpack (s : Multiset J) (k : ℕ) :
      ((s.map some + Multiset.replicate k (none : Option J)).filterMap id) = s := by
    induction k with
    | zero =>
      simp only [Multiset.replicate_zero,add_zero]
      induction s using Multiset.induction with
      | empty => simp
      | cons x s ih => simp [ih]
    | succ k ih => rw [Multiset.replicate_succ,Multiset.add_cons]; simpa using ih
  have tally (s : Multiset (Option J)) :
      (s.filterMap id).card + s.count none = s.card := by
    simpa only [Multiset.card_add,Multiset.card_map,Multiset.card_replicate] using congrArg Multiset.card (split s)
  let eqv : K ≃ Sym (Option J) D := {
    toFun := fun m => ⟨m.val.toMultiset.map some + Multiset.replicate (D-m.val.toMultiset.card) none,
      by simp only [Multiset.card_add,Multiset.card_map,Multiset.card_replicate]; exact Nat.add_sub_of_le m.property⟩
    invFun := fun s => ⟨(s.val.filterMap id).toFinsupp,by
      rw [Multiset.toFinsupp_toMultiset]
      have := tally s.val
      rw [s.property] at this
      omega⟩
    left_inv := fun m => Subtype.ext (by change ((m.val.toMultiset.map some + _).filterMap id).toFinsupp = _; rw [unpack,Finsupp.toMultiset_toFinsupp])
    right_inv := fun s => Subtype.ext (by
      change (Finsupp.toMultiset ((s.val.filterMap id).toFinsupp)).map some + _ = _
      simp only [Multiset.toFinsupp_toMultiset]
      have h := tally s.val
      rw [s.property] at h
      rw [show D - (s.val.filterMap id).card = s.val.count none by omega]
      exact split _) }
  have card : Nat.card K = (Fintype.card J+D).choose D := by
    rw [Nat.card_congr eqv,Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,Fintype.card_option]
    congr 1
    omega
  refine ⟨card,?_⟩
  change Nat.card (Fin n × K × Option J) = _
  simp only [Nat.card_prod,card,Nat.card_eq_fintype_card,Fintype.card_fin,Fintype.card_option,mul_assoc]

/-- The full permutation average is a linear readout of the ordinary commutative
coefficient polynomial. Matrix factors can fail to commute and scalar parts can vanish. -/
theorem permutation_chart [DecidableEq J] (a : Fin n → ℚ) (b : Fin n → J → ℚ) (E : J → A) :
    average (fun i => a i • (1:A) + ∑ j, b i j • E j) =
      ∑ m ∈ (coefficientChart a b).support, (coefficientChart a b).coeff m • symProduct E m.toMultiset := by
  rw [← averageMap_source]
  apply evaluation_of_choices a b E (fun m => symProduct E m.toMultiset)
  intro f
  rw [averageMap_source,average_optional,choice_multiset]

/-- Discard coefficients above the total number of deviation factors allowed. -/
noncomputable def truncate (D : ℕ) (P : MvPolynomial J ℚ) : MvPolynomial J ℚ :=
  Finsupp.filter (fun m : J →₀ ℕ => m.toMultiset.card ≤ D) P

omit [Fintype J] in
private theorem coeff_truncate (D : ℕ) (P : MvPolynomial J ℚ) (m : J →₀ ℕ) :
    (truncate D P).coeff m = if m.toMultiset.card ≤ D then P.coeff m else 0 := by
  rfl

omit [Fintype J] in
/-- Truncation can be performed after every multiplication. No discarded high-degree
coefficient can contribute to a retained coefficient at a later stage. -/
theorem truncate_mul (D : ℕ) (P Q : MvPolynomial J ℚ) :
    truncate D (truncate D P * Q) = truncate D (P*Q) := by
  classical
  ext m
  rw [coeff_truncate,coeff_truncate]
  by_cases keep : m.toMultiset.card ≤ D
  · simp only [keep,if_true,MvPolynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro z hz
    have eq := Finset.mem_antidiagonal.mp hz
    have degree := congrArg (fun m : J →₀ ℕ => m.toMultiset.card) eq
    simp only [Finsupp.toMultiset_add,Multiset.card_add] at degree
    rw [coeff_truncate,if_pos (by omega)]
  · simp only [if_neg keep]

omit [Fintype J] in
/-- The degree-bounded polynomial obtained by streaming a list of input factors. -/
noncomputable def truncatedProduct (D : ℕ) (factors : List (MvPolynomial J ℚ)) : MvPolynomial J ℚ :=
  factors.foldl (fun P Q => truncate D (P*Q)) (truncate D 1)

omit [Fintype J] in
theorem truncated_product_exact (D : ℕ) (factors : List (MvPolynomial J ℚ)) :
    truncatedProduct D factors = truncate D factors.prod := by
  have h (L : List (MvPolynomial J ℚ)) (P : MvPolynomial J ℚ) :
      L.foldl (fun U V => truncate D (U*V)) (truncate D P) = truncate D (P*L.prod) := by
    induction L generalizing P with
    | nil => simp
    | cons Q L ih => simp only [List.foldl_cons,truncate_mul,ih,List.prod_cons,mul_assoc]
  simpa [truncatedProduct] using h factors 1

/-- Equation (14), with nilpotence required only on ordered basis products of length
D+1. The cutoff applies to the coefficient table, including vanishing scalar parts
and the empty input family. -/
theorem nilpotent_permutation_chart [DecidableEq J] (a : Fin n → ℚ) (b : Fin n → J → ℚ)
    (E : J → A) (D : ℕ) (nil : ∀ w : List J, w.length = D+1 → (w.map E).prod = 0) :
    let P := coefficientChart a b
    average (fun i => a i • (1:A) + ∑ j, b i j • E j) =
      ∑ m ∈ P.support.filter (fun m => m.toMultiset.card ≤ D), P.coeff m • symProduct E m.toMultiset := by
  classical
  rw [permutation_chart]
  apply (Finset.sum_subset (Finset.filter_subset ..) _).symm
  intro m hm skip
  have long : D < m.toMultiset.card := lt_of_not_ge fun h => skip (Finset.mem_filter.2 ⟨hm,h⟩)
  have kills (w : List J) (hw : D < w.length) : (w.map E).prod = 0 := by
    rw [←List.take_append_drop (D+1) w,List.map_append,List.prod_append,nil,zero_mul]
    simp [Nat.min_eq_left (show D+1 ≤ w.length from hw)]
  rw [symProduct_above_degree E D kills _ long,smul_zero]

/-- The readout of the degree-limited coefficient table produced one original factor
at a time equals the full labelled permutation average. -/
theorem streamed_permutation_chart [DecidableEq J] (a : Fin n → ℚ) (b : Fin n → J → ℚ)
    (E : J → A) (D : ℕ) (nil : ∀ w : List J, w.length = D+1 → (w.map E).prod = 0) :
    let P := truncatedProduct D (List.ofFn fun i => C (a i) + ∑ j, C (b i j) * X j)
    average (fun i => a i • (1:A) + ∑ j, b i j • E j) =
      ∑ m ∈ P.support, P.coeff m • symProduct E m.toMultiset := by
  classical
  rw [nilpotent_permutation_chart a b E D nil]
  simp only [truncated_product_exact,Fin.prod_ofFn]
  change _ = ∑ m ∈ (coefficientChart a b).support.filter (fun m => m.toMultiset.card ≤ D),
    (truncate D (coefficientChart a b)).coeff m • symProduct E m.toMultiset
  apply Finset.sum_congr rfl
  intro m hm
  rw [coeff_truncate,if_pos (Finset.mem_filter.1 hm).2]

end SpectralCertificates.PermutationAverage

noncomputable section
namespace SpectralCertificates.PermutationAverage

open scoped BigOperators Matrix
variable {n d : ℕ}

/-- The sum over the n! labelled permutations, retaining repetitions of equal matrices. -/
def permutationSum {A : Type*} [Ring A] (v : Fin n → A) : A :=
  ∑ σ : Equiv.Perm (Fin n), ordered v σ

private theorem sum_map {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (v : Fin n → A) :
    f (permutationSum v) = permutationSum (fun i => f (v i)) := by
  simp [permutationSum,ordered,map_list_prod,List.map_ofFn,Function.comp_def]

private theorem optional_sum_rat {A : Type*} [Ring A] [Algebra ℚ A]
    (E : Fin n → A) (S : Finset (Fin n)) :
    permutationSum (S.piecewise E (fun _ => 1)) =
      (n.factorial / S.card.factorial) • permutationSum (fun i => E (S.orderEmbOfFin rfl i)) := by
  let v := Option.guard (fun i : Fin n => i ∈ S)
  have selected : (multiplicities v).filterMap id = S.val := by
    rw [multiplicities,Multiset.filterMap_map,Function.id_comp]
    change Multiset.filterMap (Option.guard (fun i : Fin n => i ∈ S)) _ = _
    rw [Multiset.filterMap_eq_filter]
    exact congrArg Finset.val (show Finset.univ.filter (fun i : Fin n => i∈S) = S by ext i; simp)
  have orderedSet : multiplicities (S.orderEmbOfFin rfl) = S.val :=
    congrArg Finset.val (Finset.map_orderEmbOfFin_univ S rfl)
  have labels : (fun i => (v i).elim (1:A) E) = S.piecewise E (fun _ => 1) := by
    funext i
    by_cases hi : i ∈ S <;> simp [v,Option.guard,hi,Finset.piecewise]
  have same := average_optional E v
  rw [labels,selected,← orderedSet,← average_eq_symProduct] at same
  have divides : S.card.factorial ∣ n.factorial := Nat.factorial_dvd_factorial (by simpa using S.card_le_univ)
  have q : (n.factorial:ℚ) = ((n.factorial / S.card.factorial : ℕ):ℚ) * (S.card.factorial:ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel divides).symm
  have cancel {k : ℕ} (u : Fin k → A) : (k.factorial:ℚ) • average u = permutationSum u := by
    rw [average,smul_smul,mul_inv_cancel₀ (by positivity),one_smul,permutationSum]
  calc permutationSum _ = (n.factorial:ℚ) • average _ := (cancel _).symm
    _ = (n.factorial:ℚ) • average (fun i => E (S.orderEmbOfFin rfl i)) := congrArg _ same
    _ = _ := by rw [q,mul_smul,cancel,Nat.cast_smul_eq_nsmul]

/-- Fix a labelled subset S. Each order of the selected factors contributes
n!/|S|! times to the integer matrix sum, with the remaining positions equal to I. -/
theorem selected_integer_sum (E : Fin n → Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin n)) :
    permutationSum (S.piecewise E (fun _ => 1)) =
      (n.factorial / S.card.factorial) • permutationSum (fun i => E (S.orderEmbOfFin rfl i)) := by
  let h : Matrix (Fin d) (Fin d) ℤ →+* Matrix (Fin d) (Fin d) ℚ := (Int.castRingHom ℚ).mapMatrix
  have inj : Function.Injective h := by
    intro M N eq
    ext i j
    have val : (M i j:ℚ) = (N i j:ℚ) := congrFun (congrFun eq i) j
    exact_mod_cast val
  apply inj
  rw [sum_map,map_nsmul,sum_map]
  have piece : (fun i => h (S.piecewise E (fun _ => 1) i)) = S.piecewise (fun i => h (E i)) (fun _ => 1) := by
    funext i
    by_cases hi : i∈S <;> simp [Finset.piecewise,hi]
  rw [piece]
  exact optional_sum_rat (fun i => h (E i)) S

private def sumMultilinear (A : Type*) [Ring A] (n : ℕ) :
    MultilinearMap ℤ (fun _ : Fin n => A) A :=
  ∑ σ : Equiv.Perm (Fin n), MultilinearMap.domDomCongr σ (MultilinearMap.mkPiAlgebraFin ℤ n A)

private theorem sumMultilinear_apply {A : Type*} [Ring A] (u : Fin n → A) :
    sumMultilinear A n u = permutationSum u := by
  simp [sumMultilinear,permutationSum,ordered,MultilinearMap.sum_apply,
    MultilinearMap.domDomCongr_apply,MultilinearMap.mkPiAlgebraFin_apply]

private theorem integer_subset_expansion {A : Type*} [Ring A] (a : Fin n → ℤ) (B : Fin n → A) :
    permutationSum (fun i => a i • (1:A) + B i) =
      ∑ S : Finset (Fin n), (∏ i ∈ Sᶜ, a i) • permutationSum (S.piecewise B (fun _ => 1)) := by
  classical
  let positive i := a i • (1:A)
  have eq : (fun i => a i • (1:A) + B i) = B + positive := funext (fun i => add_comm _ _)
  simp only [←sumMultilinear_apply,eq]
  rw [MultilinearMap.map_add_univ]
  apply Finset.sum_congr rfl
  intro S _
  let weight (i : Fin n) : ℤ := if i∈S then 1 else a i
  have factor : S.piecewise B positive = fun i => weight i • S.piecewise B (fun _ => 1) i := by
    funext i
    by_cases hi : i ∈ S <;> simp [weight,positive,Finset.piecewise,hi]
  have scalars : (∏ i, weight i) = ∏ i ∈ Sᶜ, a i := by
    rw [show Sᶜ = Finset.univ.filter (fun i => i ∉ S) by ext i; simp]
    simp [weight,Finset.prod_ite]
  rw [factor,MultilinearMap.map_smul_univ,scalars]

/-- The division-free permutation sum of scalar-plus-matrix factors over the integers.
Its only factorial quotient is an exact natural-number multiplicity. -/
theorem integer_permutation_sum (a : Fin n → ℤ) (B : Fin n → Matrix (Fin d) (Fin d) ℤ) :
    permutationSum (fun i => a i • (1:Matrix (Fin d) (Fin d) ℤ) + B i) =
      ∑ S : Finset (Fin n), (∏ i ∈ Sᶜ, a i) • ((n.factorial / S.card.factorial) •
        permutationSum (fun i => B (S.orderEmbOfFin rfl i))) := by
  simp only [integer_subset_expansion,selected_integer_sum]

/-- Reduction to every modulus, including moduli sharing factors with n!. Each
relative-order multiplicity is computed in the naturals before taking residues. -/
theorem modular_permutation_sum (m : ℕ) (a : Fin n → ℤ) (B : Fin n → Matrix (Fin d) (Fin d) ℤ) :
    let h : Matrix (Fin d) (Fin d) ℤ →+* Matrix (Fin d) (Fin d) (ZMod m) := (Int.castRingHom (ZMod m)).mapMatrix
    permutationSum (fun i => a i • (1:Matrix (Fin d) (Fin d) (ZMod m)) + h (B i)) =
      ∑ S : Finset (Fin n), (∏ i ∈ Sᶜ, a i) • ((n.factorial / S.card.factorial) •
        permutationSum (fun i => h (B (S.orderEmbOfFin rfl i)))) := by
  intro h
  have result := congrArg h (integer_permutation_sum a B)
  simpa only [sum_map,map_sum,map_zsmul,map_nsmul,map_add,map_one] using result

private theorem two_slot_sum {A : Type*} [Ring A] (X Y : A) :
    permutationSum ![X,Y] = X*Y + Y*X := by
  let v : Fin 2 → A := ![X,Y]
  change (∑ σ : Equiv.Perm (Fin 2), ordered v σ) = _
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp (ordered v), Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [ordered,List.ofFn_succ,Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, v, Equiv.swap_apply_def, Fin.sum_univ_one]

/-- The ordered input factors are the opposite matrix units E₁₂ and E₂₁. -/
def opposedUnits (R : Type*) [Ring R] : Fin 2 → Matrix (Fin 2) (Fin 2) R :=
  ![!![0,1;0,0], !![0,0;1,0]]

private theorem opposed_sum (R : Type*) [Ring R] : permutationSum (opposedUnits R) = 1 := by
  unfold opposedUnits
  rw [two_slot_sum]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

/-- The integer sum of the two labelled orders is I. The rational average is I/2,
and the same sum over ℤ/2 has no matrix half. -/
theorem modular_average_obstruction :
    permutationSum (opposedUnits ℤ) = 1 ∧
    average (opposedUnits ℚ) = (1/2:ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) (ZMod 2), (2:ℕ) • X = permutationSum (opposedUnits (ZMod 2)) := by
  refine ⟨opposed_sum ℤ, ?_, ?_⟩
  · change ((Nat.factorial 2 : ℚ)⁻¹) • permutationSum (opposedUnits ℚ) = _
    rw [opposed_sum]
    norm_num
  · rintro ⟨X,hX⟩
    rw [opposed_sum] at hX
    have atZero := congrFun (congrFun hX 0) 0
    change (2:ℕ) • X 0 0 = (1:ZMod 2) at atZero
    rw [nsmul_eq_mul,show ((2:ℕ) : ZMod 2) = 0 by decide,zero_mul] at atZero
    exact zero_ne_one atZero

/-- Consecutive strictly upper-triangular units E₁₂ and E₂₃. -/
def chainUnits (R : Type*) [Ring R] : Fin 2 → Matrix (Fin 3) (Fin 3) R :=
  ![!![0,1,0;0,0,0;0,0,0], !![0,0,0;0,0,1;0,0,0]]

set_option maxHeartbeats 800000 in
/-- The same modular obstruction occurs within the source's nilpotent hypothesis.
All products of length three or more vanish over the integers. The two labelled
orders sum to E₁₃, whose residue at 2 has no matrix half. -/
theorem nilpotent_modular_obstruction :
    (∀ w : List (Fin 2), 2 < w.length → (w.map (chainUnits ℤ)).prod = 0) ∧
    permutationSum (chainUnits ℤ) = !![0,0,1;0,0,0;0,0,0] ∧
    ¬ ∃ X : Matrix (Fin 3) (Fin 3) (ZMod 2), (2:ℕ) • X = permutationSum (chainUnits (ZMod 2)) := by
  have triple (a b c : Fin 2) : (chainUnits ℤ a * chainUnits ℤ b) * chainUnits ℤ c = 0 := by
    decide +revert
  have sum (R : Type) [Ring R] : permutationSum (chainUnits R) = !![0,0,1;0,0,0;0,0,0] := by
    unfold chainUnits
    rw [two_slot_sum]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]
  refine ⟨?_,sum ℤ,?_⟩
  · intro w hw
    obtain _ | ⟨a,w⟩ := w
    · simp at hw
    obtain _ | ⟨b,w⟩ := w
    · simp at hw
    obtain _ | ⟨c,w⟩ := w
    · simp at hw
    simp only [List.map_cons,List.prod_cons,←mul_assoc,triple,zero_mul]
  · rintro ⟨X,equality⟩
    rw [sum] at equality
    have entry := congrFun (congrFun equality 0) 2
    change (2:ℕ) • X 0 2 = (1:ZMod 2) at entry
    rw [nsmul_eq_mul,show ((2:ℕ) : ZMod 2) = 0 by decide,zero_mul] at entry
    exact zero_ne_one entry

end SpectralCertificates.PermutationAverage
