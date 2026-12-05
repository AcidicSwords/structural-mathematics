import Mathlib

/-! Arithmetic kernels of integer winding acquisition. No graph-algorithm
or unrestricted complexity claim is encoded as a premise-free theorem. -/
namespace SpectralCertificates.ColorPeriodAcquisition

-- The rounded closed-walk budget. Arc costs move by multiples of three.
theorem residue_round (a k : ℤ) :
    0 ≤ a-3*k ↔ k ≤ a/3 := by omega

theorem nonnegative_residue (a k : ℤ) (h : 0 ≤ a+3*k) :
    a%3 ≤ a+3*k := by omega

theorem residue_add (a b : ℤ) : (a+b)%3 ≤ a%3+b%3 := by omega

theorem residue_walk (xs : List ℤ) :
    xs.sum%3 ≤ (xs.map (fun a => a%3)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.sum_cons, List.map_cons]
    have h := residue_add a xs.sum
    omega

-- General floor lemma, used for the second difference system on periods.
theorem floor_difference (x y : ℝ) (k : ℤ)
    (h : x ≤ y+(k : ℝ)) : Int.floor x ≤ Int.floor y+k := by
  have hx : (Int.floor x : ℝ) ≤ x := Int.floor_le x
  have hy : y < (Int.floor y : ℝ)+1 := Int.lt_floor_add_one y
  have hz : (Int.floor x : ℝ) < (Int.floor y : ℝ)+(k : ℝ)+1 := by linarith
  have hz' : Int.floor x < Int.floor y+k+1 := by exact_mod_cast hz
  omega

-- In a star, an actual cycle sees at most one entering and one leaving
-- free chord. Once other periods are integral, every rounded row is such
-- a difference bound. The theorem is uniform in all index types.
theorem star_integral {V E : Type*} (u v : E → V) (c : E → ℤ) :
    (∃ x : V → ℝ, ∀ e, x (v e) ≤ x (u e)+(↑(c e/3) : ℝ)) ↔
    (∃ z : V → ℤ, ∀ e, 3*(z (v e)-z (u e)) ≤ c e) := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun v => Int.floor (x v), fun e => ?_⟩
    change 3*(Int.floor (x (v e))-Int.floor (x (u e))) ≤ c e
    have h := floor_difference (x (v e)) (x (u e)) (c e/3) (hx e)
    omega
  · rintro ⟨z,hz⟩
    refine ⟨fun v => (z v : ℝ), fun e => ?_⟩
    change (z (v e) : ℝ) ≤ (z (u e) : ℝ)+((c e/3 : ℤ) : ℝ)
    have h : z (v e) ≤ z (u e)+c e/3 := by have := hz e; omega
    have h' : ((z (v e) : ℤ) : ℝ) ≤ ((z (u e)+c e/3 : ℤ) : ℝ) :=
      Int.cast_le.mpr h
    push_cast at h'
    exact h'

-- Exact nearest-integer error and simultaneous shared capacity.
theorem nearest_error (x : ℝ) :
    |(Int.floor (x+1/2) : ℝ)-x| ≤ 1/2 := by
  have h1 : (Int.floor (x+1/2) : ℝ) ≤ x+1/2 := Int.floor_le _
  have h2 : x+1/2 < (Int.floor (x+1/2) : ℝ)+1 := Int.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

lemma sum_abs_bound {ι : Type*} (I : Finset ι) (f : ι → ℝ) :
    |∑ i ∈ I, f i| ≤ ∑ i ∈ I, |f i| := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    calc
      |f a + ∑ i ∈ I, f i| ≤ |f a| + |∑ i ∈ I, f i| := abs_add_le _ _
      _ ≤ |f a| + ∑ i ∈ I, |f i| := add_le_add_left ih _

theorem simultaneous_rounding {ι : Type*} (I : Finset ι)
    (s : ℝ) (x u : ι → ℝ)
    (h : |s| + ∑ i ∈ I, |u i|/2 ≤ 1) :
    |s+∑ i ∈ I, ((Int.floor (x i+1/2) : ℝ)-x i)*u i| ≤ 1 := by
  let d : ι → ℝ := fun i => ((Int.floor (x i+1/2) : ℝ)-x i)*u i
  change |s+∑ i ∈ I, d i| ≤ 1
  have hsum : (∑ i ∈ I, |d i|) ≤ ∑ i ∈ I, |u i|/2 := by
    apply Finset.sum_le_sum
    intro i hi
    dsimp [d]
    rw [abs_mul]
    calc
      |(Int.floor (x i+1/2) : ℝ)-x i| * |u i| ≤ (1/2)*|u i| :=
        mul_le_mul_of_nonneg_right (nearest_error _) (abs_nonneg _)
      _ = |u i|/2 := by ring
  calc
    |s+∑ i ∈ I, d i| ≤ |s|+|∑ i ∈ I, d i| := abs_add_le _ _
    _ ≤ |s|+∑ i ∈ I, |d i| := add_le_add_left (sum_abs_bound I d) _
    _ ≤ |s|+∑ i ∈ I, |u i|/2 := add_le_add_left hsum _
    _ ≤ 1 := h

-- The exact binary-hull theorem: majority closure plus all pair projections
-- implies attainment of a complete Boolean word, not just its affine span.
def maj (a b c : Bool) : Bool := if a=b then a else c

theorem maj_pairs : ∀ a b c d : Bool,
    ((a=d ∧ b=d) ∨ (a=d ∧ c=d) ∨ (b=d ∧ c=d)) → maj a b c=d := by decide

theorem majority_hull {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : (ι → Bool) → Prop) (x : ι → Bool)
    (hne : ∃ w, R w)
    (hm : ∀ a b c, R a → R b → R c → R (fun i => maj (a i) (b i) (c i)))
    (hp : ∀ i j, ∃ w, R w ∧ w i=x i ∧ w j=x j) : R x := by
  have allScopes : ∀ n : ℕ, ∀ S : Finset ι, S.card ≤ n →
      ∃ w, R w ∧ ∀ i ∈ S, w i=x i := by
    intro n
    induction n with
    | zero =>
      intro S hS
      obtain ⟨w,hw⟩ := hne
      have h0 : S.card=0 := by omega
      rw [Finset.card_eq_zero.mp h0]
      exact ⟨w,hw,by simp⟩
    | succ n ih =>
      intro S hS
      by_cases small : S.card ≤ n
      · exact ih S small
      · have card : S.card=n+1 := by omega
        by_cases h1 : S.Nonempty
        · obtain ⟨i,hi⟩ := h1
          by_cases h2 : (S.erase i).Nonempty
          · obtain ⟨j,hj⟩ := h2
            have hji := (Finset.mem_erase.mp hj).1
            have hjS := (Finset.mem_erase.mp hj).2
            by_cases h3 : ((S.erase i).erase j).Nonempty
            · obtain ⟨k,hk⟩ := h3
              have hkj := (Finset.mem_erase.mp hk).1
              have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              have hkS := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
              have ci : (S.erase i).card ≤ n := by rw [Finset.card_erase_of_mem hi,card]; omega
              have cj : (S.erase j).card ≤ n := by rw [Finset.card_erase_of_mem hjS,card]; omega
              have ck : (S.erase k).card ≤ n := by rw [Finset.card_erase_of_mem hkS,card]; omega
              obtain ⟨a,ha,haS⟩ := ih (S.erase i) ci
              obtain ⟨b,hb,hbS⟩ := ih (S.erase j) cj
              obtain ⟨c,hc,hcS⟩ := ih (S.erase k) ck
              refine ⟨fun u => maj (a u) (b u) (c u),hm a b c ha hb hc,?_⟩
              intro u hu
              have A : u≠i → a u=x u := fun h => haS u (Finset.mem_erase.mpr ⟨h,hu⟩)
              have B : u≠j → b u=x u := fun h => hbS u (Finset.mem_erase.mpr ⟨h,hu⟩)
              have C : u≠k → c u=x u := fun h => hcS u (Finset.mem_erase.mpr ⟨h,hu⟩)
              apply maj_pairs
              by_cases ui : u=i
              · exact Or.inr (Or.inr ⟨B (by rw [ui]; exact Ne.symm hji),C (by rw [ui]; exact Ne.symm hki)⟩)
              · by_cases uj : u=j
                · exact Or.inr (Or.inl ⟨A ui,C (by rw [uj]; exact Ne.symm hkj)⟩)
                · exact Or.inl ⟨A ui,B uj⟩
            · obtain ⟨w,hw,wi,wj⟩ := hp i j
              refine ⟨w,hw,?_⟩
              intro u hu
              by_cases ui : u=i
              · simpa [ui] using wi
              · by_cases uj : u=j
                · simpa [uj] using wj
                · exact (h3 ⟨u,Finset.mem_erase.mpr ⟨uj,Finset.mem_erase.mpr ⟨ui,hu⟩⟩⟩).elim
          · obtain ⟨w,hw,wi,_⟩ := hp i i
            refine ⟨w,hw,?_⟩
            intro u hu
            by_cases ui : u=i
            · simpa [ui] using wi
            · exact (h2 ⟨u,Finset.mem_erase.mpr ⟨ui,hu⟩⟩).elim
        · obtain ⟨w,hw⟩ := hne
          exact ⟨w,hw,fun i hi => (h1 ⟨i,hi⟩).elim⟩
  obtain ⟨w,hw,he⟩ := allScopes (Finset.univ : Finset ι).card Finset.univ le_rfl
  have h : w=x := funext (fun i => he i (Finset.mem_univ i))
  rwa [h] at hw

-- A primitive integer direction may have lattice spacing much larger than
-- six after the actual square/cycle equations have been imposed.
theorem thin_unique (x y g l u : ℤ) (hg : 0 < g) (hw : u-l < g)
    (hx : l ≤ x ∧ x ≤ u) (hy : l ≤ y ∧ y ≤ u)
    (hd : g ∣ x-y) : x=y := by
  obtain ⟨k,hk⟩ := hd
  by_cases hz : k=0
  · have h : x-y=0 := by simpa [hz] using hk
    omega
  · by_cases hp : 0<k
    · have h1 : 0≤g*(k-1) := mul_nonneg (le_of_lt hg) (by omega)
      nlinarith [hx.1,hx.2,hy.1,hy.2]
    · have h1 : 0≤g*(-k-1) := mul_nonneg (le_of_lt hg) (by omega)
      nlinarith [hx.1,hx.2,hy.1,hy.2]

#print axioms thin_unique
#print axioms residue_round
#print axioms nonnegative_residue
#print axioms residue_walk
#print axioms star_integral
#print axioms simultaneous_rounding
#print axioms majority_hull
end SpectralCertificates.ColorPeriodAcquisition
