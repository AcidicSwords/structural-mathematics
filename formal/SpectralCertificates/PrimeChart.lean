import SpectralCertificates.ContextualInteraction
import SpectralCertificates.ClearedWords
import SpectralCertificates.GradedLayers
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
def CountCuts (D : Fin s → ℕ) (B : Fin s → ZMat d) (p : ℕ) (q : Fin s → ℝ) : Prop :=
  ∀ n ∈ keys s (d^2), ∀ k : ℕ, 0 < k → k ≤ d → traceContent B k n ≠ 0 →
    (∑ i, (n i : ℝ) * q i) ≤ (padicValNat p (traceContent B k n) : ℝ) / k -
      (denominatorOrder p D n : ℝ)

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
theorem count_chart (A : Fin s → Mat d) (D : Fin s → ℕ) (B : Fin s → ZMat d)
    (clear : Clears A D B) (pos : ∀ a, 0 < D a) (p : ℕ) [Fact p.Prime] (q : Fin s → ℝ) :
    VectorAdmitted A p q ↔ CountCuts D B p q := by
  rw [SpectralEnvelope.spectral_halfspaces]
  constructor
  · intro tests n hn k kp kd gn
    obtain ⟨x, ⟨w, hw, ht⟩, nz, eq⟩ :=
      (content_minimum (sourceTraces B k n) p Fact.out gn).1
    change integerTrace B k w = x at ht
    subst x
    subst n
    obtain ⟨lp, limit⟩ := (short_count w).1 hn
    have coeff := mt (trace_zero_iff A D B clear pos k w kd).2 nz
    have bound := tests w lp limit k kp kd coeff
    rw [normalized_coefficient_order A D B clear pos p k w kd kp nz, charged_counts] at bound
    change padicValInt p (integerTrace B k w) = padicValNat p (traceContent B k (counts w)) at eq
    rw [← eq]
    exact bound
  · intro cuts w lp limit k kp kd coeff
    have nz := mt (trace_zero_iff A D B clear pos k w kd).1 coeff
    have mem : integerTrace B k w ∈ sourceTraces B k (counts w) := ⟨w, rfl, rfl⟩
    have gn : traceContent B k (counts w) ≠ 0 := fun zero =>
      nz ((content_zero _).1 zero _ mem)
    have ord := (content_minimum (sourceTraces B k (counts w)) p Fact.out gn).2 _ mem nz
    have leReal : (padicValNat p (traceContent B k (counts w)) : ℝ) ≤
        (padicValInt p (integerTrace B k w) : ℝ) := by exact_mod_cast ord
    rw [normalized_coefficient_order A D B clear pos p k w kd kp nz, charged_counts]
    exact (cuts _ ((short_count w).2 ⟨lp, limit⟩) k kp kd gn).trans
      (sub_le_sub_right (div_le_div_of_nonneg_right leReal (Nat.cast_nonneg k)) _)

/-- Formula (4) for the same rational matrices at every prime and every real query.
Both the letter clearings and every count content are fixed by the original source. -/
theorem universal_chart (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (q : Fin s → ℝ) :
    VectorAdmitted A p q ↔
      CountCuts (fun a => denominator (A a)) (fun a => integerMatrix (A a)) p q :=
  count_chart A _ _ (canonical_clearing A).2 (canonical_clearing A).1 p q

end SpectralCertificates.PrimeChart
