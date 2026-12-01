import SpectralCertificates.MatrixNewton
import SpectralCertificates.SpectralEnvelope

/-! Ordinary traces of the original short words determine real source rates at large primes. -/

namespace SpectralCertificates.LargePrimeTrace

open Matrix CriticalRate RamifiedValuation SpectralEndpoint
variable {s d : ℕ}

open private integral_unit_order from SpectralCertificates.SpectralEndpoint in
/-- The actual residue of the normalized number-field valuation has
characteristic p, including at every ramified critical shift used below. -/
theorem residue_characteristic (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K] :
    CharP (IsLocalRing.ResidueField (Switching.integers (valuation p K))) p := by
  let O := Switching.integers (valuation p K)
  apply (CharP.charP_iff_prime_eq_zero hp.out).2
  have nonunit : ¬ IsUnit (p : O) := by
    intro unit
    have vzero := (integral_unit_order (valuation p K) (p : O)).1 unit
    have cast_eq : ((p : O) : K) = (p : K) := Subring.coe_natCast _ _
    rw [cast_eq, valuation_prime] at vzero
    exact one_ne_zero vzero
  rw [← map_natCast (IsLocalRing.residue O) p]
  exact (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 nonunit)

private theorem first_coeff {R : Type*} [CommRing R] [Nonempty (Fin d)]
    (M : Matrix (Fin d) (Fin d) R) : M.charpoly.coeff (d-1) = -M.trace := by
  simpa using (congrArg Neg.neg (M.trace_eq_neg_charpoly_coeff)).symm

open private rational_cost from SpectralCertificates.SpectralEndpoint in
/-- The least rational shift has a trace witness on the original full space.
The witnessing word is obtained from the residue of that same integral chart. -/
theorem critical_trace_attainment (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime]
    (large : d < p) (hD : 0 < D) (n : Fin s → ℤ)
    (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) :
    ∃ f : ℚ, f.den ≤ D*d ∧ IsLeast {t | Admitted A p D n t} f ∧
      ∃ w : List (Fin s), 0 < w.length ∧ w.length ≤ d^2 ∧ (w.map A).prod.trace ≠ 0 ∧
        (padicValRat p (w.map A).prod.trace : ℚ) + shift D n f w = 0 := by
  have hd : 0 < d := by
    by_contra! empty
    have eq : d = 0 := by omega
    subst d
    exact live (fun _ _ => Subsingleton.elim _ _)
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨f,den,least,Q,B,chart,active⟩ := EndpointChart.source_endpoint_chart A p D hD n live
  let K := RateField p D f
  let v := valuation p K
  let O := Switching.integers v
  let emb := Rat.castHom K
  let res := IsLocalRing.residue O
  let scale := fun a => (rateUnit p D hD f (n a) : K)
  let original := fun a => (A a).map emb
  letI : CharP (IsLocalRing.ResidueField O) p := residue_characteristic p K
  obtain ⟨w,pos,bound,survives⟩ := (MatrixNewton.short_trace_iff p (Or.inr large)
    (fun a => (B a).map res)).1 active
  have residue_word : (w.map (fun a => (B a).map res)).prod = ((w.map B).prod).map res := by
    change _ = res.mapMatrix ((w.map B).prod)
    rw [map_list_prod,List.map_map]
    rfl
  have unitTrace : IsUnit ((w.map B).prod.trace) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).1
    rw [AddMonoidHom.map_trace]
    change (((w.map B).prod).map res).trace ≠ 0
    rw [← residue_word]
    exact survives
  have unit : IsUnit ((w.map B).prod.charpoly.coeff (d-1)) := by
    rw [first_coeff]
    exact unitTrace.neg
  have words : (w.map original).prod = ((w.map A).prod).map emb := by
    change _ = emb.mapMatrix ((w.map A).prod)
    rw [map_list_prod,List.map_map]
    rfl
  have identity := SpectralReduction.chart_word_coefficient (algebraMap O K) original B
    scale Q chart w 1 hd
  rw [words, Matrix.charpoly_map, Polynomial.coeff_map] at identity
  have nz : (w.map A).prod.charpoly.coeff (d-1) ≠ 0 := by
    intro zero
    apply (unit.map (algebraMap O K)).ne_zero
    rw [identity,zero,map_zero,zero_mul]
  have costs (a : Fin s) : v (scale a) = ((f-(n a:ℚ)/D : ℚ) : WithTop ℚ) :=
    rateUnit_value p D hD f (n a)
  have slack := (coefficient_slack v emb p (valuation_rational p K) A B scale
    (fun a => f-(n a:ℚ)/D) costs Q chart w 1 hd nz).2.mp unit
  rw [first_coeff] at nz slack
  refine ⟨f,den,least,w,pos,bound,neg_ne_zero.mp nz,?_⟩
  simpa only [padicValRat.neg, Nat.cast_one, one_mul, rational_cost] using slack

/-- Short nonempty source words whose ordinary trace is nonzero. -/
def TraceTests (A : Fin s → Mat d) (p : ℕ) (q : Fin s → ℝ) : Prop :=
  ∀ w : List (Fin s), 0 < w.length → w.length ≤ d^2 → (w.map A).prod.trace ≠ 0 →
    charge q w ≤ (padicValRat p (w.map A).prod.trace : ℝ)

private theorem necessary (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (q : Fin s → ℝ)
    (admitted : VectorAdmitted A p q) : TraceTests A p q := by
  intro w pos bound nz
  have hd : 0 < d := by
    by_contra! empty
    have eq : d=0 := by omega
    simp [eq] at bound
    subst w
    simp at pos
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have coeff : (w.map A).prod.charpoly.coeff (d-1) ≠ 0 := by
    rw [first_coeff]
    exact neg_ne_zero.mpr nz
  simpa only [first_coeff, padicValRat.neg,Nat.cast_one,div_one] using
    (SpectralEnvelope.spectral_halfspaces A p q).1 admitted w pos bound 1 Nat.zero_lt_one hd coeff

open private common_denominator rational_charge from SpectralCertificates.CriticalRate in
private theorem rational_sufficient (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (large : d < p)
    (r : Fin s → ℚ) (tests : TraceTests A p (fun i => (r i : ℝ))) :
    VectorAdmitted A p (fun i => (r i : ℝ)) := by
  classical
  by_cases nil : ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0
  · exact (all_rates_iff_nilpotent A p).2 nil _
  obtain ⟨D,n,hD,rep⟩ := common_denominator r
  obtain ⟨f,_,least,w,pos,bound,nz,attains⟩ := critical_trace_attainment A p D large hD n nil
  obtain ⟨_,g,_,_,leastG,_,realRay,_⟩ := source_critical A p D hD n nil
  have same := least.unique leastG
  subst g
  have signal := tests w pos bound nz
  rw [rational_charge D n r rep] at signal
  have atWord : (total n w : ℚ)/D ≤ (padicValRat p (w.map A).prod.trace : ℚ) := by
    exact_mod_cast signal
  have below : f ≤ 0 := by
    have len : (0:ℚ) < w.length := by exact_mod_cast pos
    unfold shift at attains
    by_contra! above
    linarith [mul_pos above len]
  have vector : (fun i => (r i : ℝ)) = (fun i => (n i : ℝ)/D-0) := by
    funext i
    simp [rep i]
  rw [vector,shifted_vector_iff,realRay]
  exact_mod_cast below

open private rational_below charge_mono from SpectralCertificates.SpectralEnvelope in
/-- At primes larger than the state dimension the full real rate region is
exactly the intersection of ordinary-trace half-spaces on nonempty original
words of length at most d². It includes irrational weights and boundary points. -/
theorem trace_halfspaces (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (large : d < p)
    (q : Fin s → ℝ) :
    VectorAdmitted A p q ↔ ∀ w : List (Fin s), 0 < w.length → w.length ≤ d^2 →
      (w.map A).prod.trace ≠ 0 → charge q w ≤ (padicValRat p (w.map A).prod.trace : ℝ) := by
  refine ⟨necessary A p q,fun tests => ?_⟩
  apply rational_below (C := {x | TraceTests A p x}) (D := {x | VectorAdmitted A p x})
    (fun x y xy hy w lo hi nz => (charge_mono xy w).trans (hy w lo hi nz))
    (source_vector_region A p).2 (rational_sufficient A p large) tests

open private shortWords mem_shortWords charge_shift from SpectralCertificates.SpectralEnvelope in
/-- For every real query, a genuine nonzero short ordinary trace attains the
full spectral excess. Every other contributing short trace has smaller or
equal normalized excess. -/
theorem real_trace_attainment (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (large : d < p)
    (live : (SpectralEnvelope.indices A).Nonempty) (q : Fin s → ℝ) :
    let f := SpectralEnvelope.excess A p live q
    ∃ w : List (Fin s), 0 < w.length ∧ w.length ≤ d^2 ∧ (w.map A).prod.trace ≠ 0 ∧
      (charge q w - (padicValRat p (w.map A).prod.trace : ℝ)) / w.length = f ∧
      ∀ u : List (Fin s), 0 < u.length → u.length ≤ d^2 → (u.map A).prod.trace ≠ 0 →
        (charge q u - (padicValRat p (u.map A).prod.trace : ℝ)) / u.length ≤ f := by
  classical
  dsimp only
  let f := SpectralEnvelope.excess A p live q
  let S := (shortWords s (d^2)).filter (fun w => (w.map A).prod.trace ≠ 0)
  let val (w : List (Fin s)) := (charge q w - (padicValRat p (w.map A).prod.trace : ℝ)) / w.length
  have mem (w : List (Fin s)) : w ∈ S ↔ (0 < w.length ∧ w.length ≤ d^2) ∧ (w.map A).prod.trace ≠ 0 :=
    by simp only [S, Finset.mem_filter, mem_shortWords]
  have criterion (t : ℝ) : f ≤ t ↔ ∀ w ∈ S, val w ≤ t := by
    rw [← show VectorAdmitted A p (fun i => q i-t) ↔ f ≤ t from
      (SpectralEnvelope.finite_spectral_excess A p live q).1 t, trace_halfspaces A p large]
    have half (w : List (Fin s)) (hw : 0 < w.length) :
        charge (fun i => q i-t) w ≤ (padicValRat p (w.map A).prod.trace : ℝ) ↔ val w ≤ t := by
      have positive : (0 : ℝ) < w.length := by exact_mod_cast hw
      simp only [charge_shift, val, div_le_iff₀ positive]
      constructor <;> intro h <;> linarith
    constructor
    · intro h w hw
      obtain ⟨⟨wl,wb⟩,nz⟩ := (mem w).1 hw
      exact (half w wl).1 (h w wl wb nz)
    · intro h w wl wb nz
      exact (half w wl).2 (h w ((mem w).2 ⟨⟨wl,wb⟩,nz⟩))
  have ne : S.Nonempty := by
    apply Classical.byContradiction
    intro absent
    have impossible : f ≤ f-1 := (criterion (f-1)).2 (fun w hw => False.elim (absent ⟨w,hw⟩))
    linarith
  have top : S.sup' ne val = f := le_antisymm (Finset.sup'_le ne val ((criterion f).1 le_rfl))
    ((criterion _).2 (fun w hw => Finset.le_sup' val hw))
  obtain ⟨w,hw,attains⟩ := S.exists_mem_eq_sup' ne val
  obtain ⟨⟨wl,wb⟩,nz⟩ := (mem w).1 hw
  exact ⟨w,wl,wb,nz,attains.symm.trans top,fun u ul ub good =>
    (criterion f).1 le_rfl u ((mem u).2 ⟨⟨ul,ub⟩,good⟩)⟩

end SpectralCertificates.LargePrimeTrace
