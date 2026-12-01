import SpectralCertificates.ContextualInteraction
import SpectralCertificates.ClearedWords
import SpectralCertificates.GradedLayers
import SpectralCertificates.LargePrimeTrace
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The integer content and finite count coordinates of the prime-independent spectral chart. -/

namespace SpectralCertificates.PrimeChart

open scoped BigOperators

noncomputable def content (V : Set ℤ) : ℕ :=
  (Submodule.IsPrincipal.generator (Ideal.span V)).natAbs

open private generator_divides from SpectralCertificates.ContextualInteraction in
theorem content_divisibility (V : Set ℤ) (m : ℤ) :
    m ∣ (content V : ℤ) ↔ ∀ x ∈ V, m ∣ x :=
  generator_divides V m

theorem content_zero (V : Set ℤ) : content V = 0 ↔ ∀ x ∈ V, x = 0 := by
  simpa using content_divisibility V 0

open private prime_power_test from SpectralCertificates.ContextualInteraction in
/-- The integer gcd may be absent from the observed traces. Its valuation at each
prime occurs on an actual nonzero member, even for an infinite family of observations. -/
theorem content_minimum (V : Set ℤ) (p : ℕ) (hp : p.Prime) (nz : content V ≠ 0) :
    let g := padicValNat p (content V)
    (∃ x ∈ V, x ≠ 0 ∧ padicValNat p x.natAbs = g) ∧
      ∀ x ∈ V, x ≠ 0 → g ≤ padicValNat p x.natAbs := by
  let g := padicValNat p (content V)
  have test (m : ℕ) : (p : ℤ)^m ∣ (content V : ℤ) ↔ m ≤ g := by
    simpa [g] using prime_power_test hp m (content V : ℤ) (Nat.cast_ne_zero.mpr nz)
  have lower (x : ℤ) (hx : x ∈ V) (hn : x ≠ 0) : g ≤ padicValNat p x.natAbs :=
    (prime_power_test hp g x hn).1 ((content_divisibility V _).1 ((test g).2 le_rfl) x hx)
  refine ⟨?_, lower⟩
  by_contra missing
  have next : (p : ℤ)^(g+1) ∣ (content V : ℤ) := by
    apply (content_divisibility V _).2
    intro x hx
    by_cases zero : x = 0
    · rw [zero]; exact dvd_zero _
    · apply (prime_power_test hp _ _ zero).2
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (lower x hx zero)
        (fun eq => missing ⟨x,hx,zero,eq.symm⟩))
  have := (test _).1 next
  omega

variable {s H : ℕ}

private def project (u : Sym (Option (Fin s)) H) (i : Fin s) : ℕ :=
  (u : Multiset (Option (Fin s))).count (some i)

private theorem projection_sum (u : Sym (Option (Fin s)) H) :
    (u : Multiset (Option (Fin s))).count none + ∑ i, project u i = H := by
  have law : ∑ i, (u : Multiset (Option (Fin s))).count i = H :=
    (Multiset.sum_count_eq_card (m := (u : Multiset (Option (Fin s)))) (fun _ _ => Finset.mem_univ _)).trans u.prop
  simpa only [Fintype.sum_option,project] using law

private theorem project_injective : Function.Injective (project (s := s) (H := H)) := by
  intro u v eq
  apply Sym.ext
  apply Multiset.ext.mpr
  intro a
  cases a with
  | some i => exact congrFun eq i
  | none =>
    have uSum := projection_sum u
    have vSum := projection_sum v
    rw [eq] at uSum
    omega

private def padded (H : ℕ) (n : Fin s → ℕ) : Multiset (Option (Fin s)) :=
  (∑ i, Multiset.replicate (n i) (some i)) + Multiset.replicate (H-∑ i,n i) none

private theorem padded_card (n : Fin s → ℕ) (h : ∑ i,n i ≤ H) : (padded H n).card = H := by
  simp [padded,Multiset.card_sum]
  omega

private theorem padded_count (n : Fin s → ℕ) (i : Fin s) : (padded H n).count (some i) = n i := by
  simp [padded,Multiset.count_sum',Multiset.count_replicate]

/-- One slack coordinate supplies an exact finite enumeration of all possible
nonzero count vectors through a word horizon, including alphabets of size zero. -/
noncomputable def keys (s H : ℕ) : Finset (Fin s → ℕ) :=
  ((Finset.univ : Finset (Sym (Option (Fin s)) H)).image project).erase 0

theorem mem_keys (n : Fin s → ℕ) : n ∈ keys s H ↔ n ≠ 0 ∧ ∑ i,n i ≤ H := by
  classical
  constructor
  · intro hn
    obtain ⟨non,mem⟩ := Finset.mem_erase.mp hn
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp mem
    have := projection_sum v
    exact ⟨non,by omega⟩
  · rintro ⟨non,bound⟩
    refine Finset.mem_erase.mpr ⟨non,Finset.mem_image.mpr ⟨Sym.mk (padded H n) (padded_card n bound),
      Finset.mem_univ _,funext (fun i => ?_)⟩⟩
    exact padded_count n i

theorem count_layers (s H : ℕ) : (keys s H).card+1 = (H+s).choose s := by
  classical
  let S := (Finset.univ : Finset (Sym (Option (Fin s)) H)).image project
  have zero : 0 ∈ S := by
    refine Finset.mem_image.mpr ⟨Sym.mk (Multiset.replicate H none) (by simp),Finset.mem_univ _,?_⟩
    funext i
    simp [project,Multiset.count_replicate]
  change (S.erase 0).card+1 = _
  rw [Finset.card_erase_add_one zero]
  change (Finset.univ.image project).card = _
  rw [Finset.card_image_of_injective _ project_injective,Finset.card_univ,Sym.card_sym_eq_choose]
  simp only [Fintype.card_option,Fintype.card_fin]
  rw [show s+1+H-1=H+s by omega]
  exact Nat.choose_symm_add

open ClearedWords CriticalRate GradedLayers

variable {d : ℕ}

/-- The trace values are obtained from the exterior letters of this cleared source. -/
def sourceTraces (B : Fin s → ZMat d) (k : ℕ) (n : Fin s → ℕ) : Set ℤ :=
  traceValues (fun a => ExteriorObservation.compound k (B a)) n

noncomputable def traceContent (B : Fin s → ZMat d) (k : ℕ) (n : Fin s → ℕ) : ℕ :=
  content (sourceTraces B k n)

/-- A vanishing content imposes no inequality. The integer contents and
letter denominators are independent of the prime and of the real query. -/
def DegreeCuts (D : Fin s → ℕ) (B : Fin s → ZMat d) (p : ℕ) (q : Fin s → ℝ)
    (degrees : Finset ℕ) : Prop :=
  ∀ n ∈ keys s (d^2), ∀ k ∈ degrees, traceContent B k n ≠ 0 →
    (∑ i, (n i : ℝ) * q i) ≤ (padicValNat p (traceContent B k n) : ℝ) / k -
      (denominatorOrder p D n : ℝ)

abbrev CountCuts (D : Fin s → ℕ) (B : Fin s → ZMat d) (p : ℕ) (q : Fin s → ℝ) : Prop :=
  DegreeCuts D B p q (Finset.Icc 1 d)

private theorem count_sum (w : List (Fin s)) : (∑ i, counts w i) = w.length := by
  simpa [counts] using Multiset.sum_count_eq_card (m := (w : Multiset (Fin s)))
    (fun _ _ => Finset.mem_univ _)

open private counts_zero from SpectralCertificates.GradedLayers in
private theorem short_count (w : List (Fin s)) :
    counts w ∈ keys s H ↔ 0 < w.length ∧ w.length ≤ H := by
  rw [mem_keys, count_sum]
  simp only [ne_eq, counts_zero, List.length_pos_iff]

open private charged_counts from SpectralCertificates.CriticalRate in
/-- The gcd cut at each count is exactly the original family of characteristic
coefficient cuts. At each prime its least valuation is attained by an actual word
of that count, and each source word satisfies the same lower bound. -/
private theorem group_source_cuts (A : Fin s → Mat d) (D : Fin s → ℕ) (B : Fin s → ZMat d)
    (clear : Clears A D B) (pos : ∀ a, 0 < D a) (p : ℕ) [Fact p.Prime] (q : Fin s → ℝ)
    (degrees : Finset ℕ) (valid : ∀ k ∈ degrees, 0 < k ∧ k ≤ d) :
    (∀ w : List (Fin s), 0 < w.length → w.length ≤ d^2 → ∀ k ∈ degrees,
      (w.map A).prod.charpoly.coeff (d-k) ≠ 0 →
      charge q w ≤ (padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℝ)/k) ↔
      DegreeCuts D B p q degrees := by
  constructor
  · intro tests n hn k inK gn
    obtain ⟨kp,kd⟩ := valid k inK
    obtain ⟨x, ⟨w, hw, ht⟩, nz, eq⟩ :=
      (content_minimum (sourceTraces B k n) p Fact.out gn).1
    change integerTrace B k w = x at ht
    subst x
    subst n
    obtain ⟨lp, limit⟩ := (short_count w).1 hn
    have coeff := mt (trace_zero_iff A D B clear pos k w kd).2 nz
    have bound := tests w lp limit k inK coeff
    rw [normalized_coefficient_order A D B clear pos p k w kd kp nz, charged_counts] at bound
    change padicValInt p (integerTrace B k w) = padicValNat p (traceContent B k (counts w)) at eq
    rw [← eq]
    exact bound
  · intro cuts w lp limit k inK coeff
    obtain ⟨kp,kd⟩ := valid k inK
    have nz := mt (trace_zero_iff A D B clear pos k w kd).1 coeff
    have mem : integerTrace B k w ∈ sourceTraces B k (counts w) := ⟨w, rfl, rfl⟩
    have gn : traceContent B k (counts w) ≠ 0 := fun zero =>
      nz ((content_zero _).1 zero _ mem)
    have ord := (content_minimum (sourceTraces B k (counts w)) p Fact.out gn).2 _ mem nz
    have leReal : (padicValNat p (traceContent B k (counts w)) : ℝ) ≤
        (padicValInt p (integerTrace B k w) : ℝ) := by exact_mod_cast ord
    rw [normalized_coefficient_order A D B clear pos p k w kd kp nz, charged_counts]
    exact (cuts _ ((short_count w).2 ⟨lp, limit⟩) k inK gn).trans
      (sub_le_sub_right (div_le_div_of_nonneg_right leReal (Nat.cast_nonneg k)) _)

/-- Each exact count gives the intersection of its nonzero exterior-degree cuts. -/
theorem count_chart (A : Fin s → Mat d) (D : Fin s → ℕ) (B : Fin s → ZMat d)
    (clear : Clears A D B) (pos : ∀ a, 0 < D a) (p : ℕ) [Fact p.Prime] (q : Fin s → ℝ) :
    VectorAdmitted A p q ↔ CountCuts D B p q := by
  rw [SpectralEnvelope.spectral_halfspaces]
  simpa only [Finset.mem_Icc, and_imp, SpectralEnvelope.ShortTests] using
    group_source_cuts A D B clear pos p q (Finset.Icc 1 d) (fun _ hk => Finset.mem_Icc.mp hk)

/-- Formula (4) for the same rational matrices at every prime and every real query.
Both the letter clearings and every count content are fixed by the original source. -/
theorem universal_chart (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (q : Fin s → ℝ) :
    VectorAdmitted A p q ↔
      CountCuts (fun a => denominator (A a)) (fun a => integerMatrix (A a)) p q :=
  count_chart A _ _ (canonical_clearing A).2 (canonical_clearing A).1 p q

open private first_coeff from SpectralCertificates.LargePrimeTrace in
/-- Above the dimension, the same count chart only needs degree one.
In dimension zero there are no eligible degrees or positive short words. -/
theorem large_prime_chart (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (large : d < p)
    (q : Fin s → ℝ) : VectorAdmitted A p q ↔
      DegreeCuts (fun a => denominator (A a)) (fun a => integerMatrix (A a))
        p q (Finset.Icc 1 (min d 1)) := by
  have valid (k : ℕ) (hk : k ∈ Finset.Icc 1 (min d 1)) : 0 < k ∧ k ≤ d := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
    exact ⟨lo,hi.trans (min_le_left _ _)⟩
  rw [LargePrimeTrace.trace_halfspaces A p large, ← group_source_cuts A _ _
    (canonical_clearing A).2 (canonical_clearing A).1 p q _ valid]
  constructor
  · intro traces w lo hi k hk nz
    obtain ⟨lb,ub⟩ := Finset.mem_Icc.mp hk
    have eq : k = 1 := by omega
    subst k
    letI : Nonempty (Fin d) := ⟨⟨0,(valid 1 hk).2⟩⟩
    rw [first_coeff] at nz ⊢
    simpa only [padicValRat.neg,Nat.cast_one,div_one] using traces w lo hi (neg_ne_zero.mp nz)
  · intro cuts w lo hi nz
    have hd : 0 < d := by
      by_contra! h
      have zero : d = 0 := by omega
      subst d
      exact (not_lt_of_ge (by decide : 0^2 ≤ (0:ℕ))) (lo.trans_le hi)
    letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    have member : 1 ∈ Finset.Icc 1 (min d 1) := Finset.mem_Icc.mpr ⟨le_rfl,le_min hd le_rfl⟩
    have coef : (w.map A).prod.charpoly.coeff (d-1) ≠ 0 := by simpa only [first_coeff,neg_ne_zero] using nz
    simpa only [first_coeff,padicValRat.neg,Nat.cast_one,div_one] using cuts w lo hi 1 member coef

/-- Coordinates that can impose a cut, across all primes. -/
noncomputable def liveCoordinates (B : Fin s → ZMat d) (degrees : Finset ℕ) :
    Finset ((Fin s → ℕ) × ℕ) := by
  classical
  exact ((keys s (d^2)).product degrees).filter (fun z => traceContent B z.2 z.1 ≠ 0)

/-- The least common multiple of the source denominators and the nonzero trace
contents for the selected exterior degrees. No factorization enters its definition. -/
noncomputable def exceptionalInteger (D : Fin s → ℕ) (B : Fin s → ZMat d)
    (degrees : Finset ℕ) : ℕ :=
  Nat.lcm (Finset.univ.lcm D)
    ((liveCoordinates B degrees).lcm (fun z => traceContent B z.2 z.1))

theorem exceptional_positive (D : Fin s → ℕ) (pos : ∀ a, 0 < D a)
    (B : Fin s → ZMat d) (degrees : Finset ℕ) : 0 < exceptionalInteger D B degrees := by
  apply Nat.lcm_pos <;> apply Nat.pos_of_ne_zero
  · intro zero
    obtain ⟨a,_,eq⟩ := Finset.lcm_eq_zero_iff.mp zero
    exact (pos a).ne' eq
  · intro zero
    obtain ⟨z,mem,eq⟩ := Finset.lcm_eq_zero_iff.mp zero
    exact (Finset.mem_filter.mp mem).2 eq

set_option maxHeartbeats 800000 in
/-- Outside the prime divisors of the single source integer, precisely the same
nonzero count normals remain and all their right-hand sides are zero. -/
theorem generic_cuts (D : Fin s → ℕ) (B : Fin s → ZMat d) (degrees : Finset ℕ)
    (p : ℕ) (away : ¬ p ∣ exceptionalInteger D B degrees) (q : Fin s → ℝ) :
    DegreeCuts D B p q degrees ↔
      ∀ z ∈ liveCoordinates B degrees, (∑ i, (z.1 i : ℝ) * q i) ≤ 0 := by
  let retained := liveCoordinates B degrees
  let entry := fun z : (Fin s → ℕ) × ℕ => traceContent B z.2 z.1
  change ¬ p ∣ Nat.lcm (Finset.univ.lcm D) (retained.lcm entry) at away
  have dval (i : Fin s) : padicValNat p (D i) = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun divides => away (divides.trans
      ((Finset.dvd_lcm (f := D) (Finset.mem_univ i)).trans (Nat.dvd_lcm_left _ _))))
  have shift (n : Fin s → ℕ) : denominatorOrder p D n = 0 := by simp [denominatorOrder,dval]
  have value (z : (Fin s → ℕ) × ℕ) (hz : z ∈ liveCoordinates B degrees) :
      padicValNat p (traceContent B z.2 z.1) = 0 := by
    have divisor := Finset.dvd_lcm (s := retained) (f := entry) (b := z) hz
    exact padicValNat.eq_zero_of_not_dvd (fun divides => away (divides.trans
      (divisor.trans (Nat.dvd_lcm_right (Finset.univ.lcm D) (retained.lcm entry)))))
  constructor
  · intro cuts z hz
    obtain ⟨mem,nz⟩ := Finset.mem_filter.mp hz
    obtain ⟨hn,hk⟩ := Finset.mem_product.mp mem
    have bound := cuts z.1 hn z.2 hk nz
    rw [value z hz,shift] at bound
    simpa only [Nat.cast_zero,Int.cast_zero,zero_div,sub_zero] using bound
  · intro homogeneous n hn k hk nz
    have hz : (n,k) ∈ liveCoordinates B degrees :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn,hk⟩,nz⟩
    have vz : padicValNat p (traceContent B k n) = 0 := value (n,k) hz
    rw [vz,shift]
    simpa only [Nat.cast_zero,Int.cast_zero,zero_div,sub_zero] using homogeneous (n,k) hz

/-- Every prime outside the finite divisors of the full chart's exceptional
integer has this single real rate region, including possible unbounded directions. -/
theorem generic_region (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime]
    (away : ¬ p ∣ exceptionalInteger (fun a => denominator (A a)) (fun a => integerMatrix (A a))
      (Finset.Icc 1 d)) (q : Fin s → ℝ) :
    VectorAdmitted A p q ↔ ∀ z ∈ liveCoordinates (fun a => integerMatrix (A a)) (Finset.Icc 1 d),
      (∑ i, (z.1 i : ℝ) * q i) ≤ 0 :=
  (universal_chart A p q).trans (generic_cuts _ _ _ p away q)

/-- For primes above the dimension only the ordinary-trace contents enter the
exceptional integer and the surviving count normals. -/
theorem large_prime_generic_region (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (large : d < p)
    (away : ¬ p ∣ exceptionalInteger (fun a => denominator (A a)) (fun a => integerMatrix (A a))
      (Finset.Icc 1 (min d 1))) (q : Fin s → ℝ) :
    VectorAdmitted A p q ↔
      ∀ z ∈ liveCoordinates (fun a => integerMatrix (A a)) (Finset.Icc 1 (min d 1)),
        (∑ i, (z.1 i : ℝ) * q i) ≤ 0 :=
  (large_prime_chart A p large q).trans (generic_cuts _ _ _ p away q)

open private prime_power_test from SpectralCertificates.ContextualInteraction in
/-- Descending through any integral spanning rows returns a word of the requested
count whose source coefficient has exactly the order claimed by the chart. -/
theorem attaining_descent (A : Fin s → Mat d) (D : Fin s → ℕ) (B : Fin s → ZMat d)
    (clear : Clears A D B) (pos : ∀ a, 0 < D a) (p : ℕ) [Fact p.Prime]
    (k : ℕ) (kp : 0 < k) (kd : k ≤ d) (n : Fin s → ℕ) (ng : traceContent B k n ≠ 0)
    (rows : (Fin s → ℕ) → Set (Matrix (ExteriorObservation.Selection d k)
      (ExteriorObservation.Selection d k) ℤ))
    (spans : ∀ m, Submodule.span ℤ (rows m) =
      layer (fun a => ExteriorObservation.compound k (B a)) m) :
    let T := fun a => ExteriorObservation.compound k (B a)
    let v := padicValNat p (traceContent B k n)
    ∃ w, Descent T rows ((p : ℤ)^(v+1)) n 1 w ∧ counts w = n ∧
      integerTrace B k w ≠ 0 ∧ padicValInt p (integerTrace B k w) = v ∧
      (w.map A).prod.charpoly.coeff (d-k) ≠ 0 ∧
      (padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℝ) / k =
        (v : ℝ)/k - (denominatorOrder p D n : ℝ) := by
  let T := fun a => ExteriorObservation.compound k (B a)
  let v := padicValNat p (traceContent B k n)
  let modulus := (p : ℤ)^(v+1)
  have minima := content_minimum (sourceTraces B k n) p Fact.out ng
  obtain ⟨x, ⟨u,uc,ut⟩, nz, attained⟩ := minima.1
  have bad : ¬ modulus ∣ x := by
    intro h
    have hle : v+1 ≤ padicValNat p x.natAbs := (prime_power_test Fact.out _ _ nz).1 h
    change padicValNat p x.natAbs = v at attained
    omega
  have visible : Visible (rows n) modulus (1 : Matrix _ _ ℤ) := by
    apply (visible_iff_word T n (rows n) (spans n) modulus 1).2
    refine ⟨u,uc,?_⟩
    change (u.map T).prod.trace = x at ut
    simpa only [mul_one,ut] using bad
  obtain ⟨w,hw⟩ := modular_descent T rows spans modulus n 1 visible
  obtain ⟨cw,obstruction⟩ := descent_sound T rows hw
  have wbad : ¬ modulus ∣ integerTrace B k w := by simpa only [mul_one] using obstruction
  have wn : integerTrace B k w ≠ 0 := fun zero => wbad (zero ▸ dvd_zero _)
  have mem : integerTrace B k w ∈ sourceTraces B k n := ⟨w,cw,rfl⟩
  have lower : v ≤ padicValInt p (integerTrace B k w) := minima.2 _ mem wn
  have upper : ¬ v+1 ≤ padicValInt p (integerTrace B k w) :=
    fun h => wbad ((prime_power_test Fact.out _ _ wn).2 h)
  have order : padicValInt p (integerTrace B k w) = v := by omega
  refine ⟨w, hw, cw, wn, order, mt (trace_zero_iff A D B clear pos k w kd).2 wn, ?_⟩
  change w.count = n at cw
  rw [normalized_coefficient_order A D B clear pos p k w kd kp wn, order, cw]

/-- For the scalar identity and zero letters, only the weight of the identity
is bounded. The zero letter leaves an unrestricted real coordinate at every prime. -/
theorem free_nilpotent_direction (p : ℕ) [Fact p.Prime] (q : Fin 2 → ℝ) :
    VectorAdmitted (fun i : Fin 2 => if i=0 then (1 : Mat 1) else 0) p q ↔ q 0 ≤ 0 := by
  let A := fun i : Fin 2 => if i=0 then (1 : Mat 1) else 0
  change VectorAdmitted A p q ↔ q 0 ≤ 0
  rw [LargePrimeTrace.trace_halfspaces A p (Fact.out : p.Prime).one_lt]
  constructor
  · intro traces
    have nz : (([0] : List (Fin 2)).map A).prod.trace ≠ 0 := by simp [A,Matrix.trace_one]
    simpa [A,charge,Matrix.trace_one] using traces [0] (by decide) (by decide) nz
  · intro h w lo hi nz
    have len : w.length = 1 := Nat.le_antisymm hi lo
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp len
    by_cases active : i=0
    · subst i
      simpa [A,charge,Matrix.trace_one] using h
    · simp [A,active] at nz

end SpectralCertificates.PrimeChart
