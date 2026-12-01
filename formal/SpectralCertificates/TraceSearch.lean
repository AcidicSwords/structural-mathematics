import SpectralCertificates.LargePrimeTrace
import SpectralCertificates.ExteriorObservation

/-! Integral search bases selected from actual chronological source words. -/

namespace SpectralCertificates.TraceSearch

open Matrix

variable {α m K : Type*} [Fintype α] [DecidableEq α] [Fintype m] [DecidableEq m] [Field K]
variable (O : Type*) [CommRing O] [Algebra O K]

/-- Reinsert every letter, keep the previous tags, and append one actual letter
on the right of each previous tag. -/
def candidates (B : Finset (List α)) : Finset (List α) :=
  ((Finset.univ.image (fun a : α => [a])) ∪ B) ∪
    (B.product Finset.univ).image (fun t : List α × α => t.1++[t.2])

private theorem mem_candidates (B : Finset (List α)) (w : List α) :
    w ∈ candidates B ↔ (∃ a : α, [a] = w) ∨ w ∈ B ∨ ∃ u ∈ B, ∃ a : α, u++[a] = w := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with left | right
    · rcases Finset.mem_union.mp left with letter | keep
      · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp letter
        exact Or.inl ⟨a,ha⟩
      · exact Or.inr (Or.inl keep)
    · obtain ⟨⟨u,a⟩,h,eq⟩ := Finset.mem_image.mp right
      exact Or.inr (Or.inr ⟨u,(Finset.mem_product.mp h).1,a,eq⟩)
  · rintro (⟨a,rfl⟩ | h | ⟨u,hu,a,rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,by simp,rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(u,a),Finset.mem_product.mpr ⟨hu,by simp⟩,rfl⟩)

variable (T : α → Matrix m m K)

def tagSpan (B : Finset (List α)) : Submodule O (Matrix m m K) :=
  Submodule.span O (Set.range fun w : B => (w.val.map T).prod)

omit [Fintype α] [DecidableEq α] in
private theorem tag_mem (B : Finset (List α)) {w : List α} (hw : w ∈ B) :
    (w.map T).prod ∈ tagSpan O T B := Submodule.subset_span ⟨⟨w,hw⟩,rfl⟩

/-- The full, uncompressed integral span up to a fixed positive word horizon. -/
def fullSpan (n : ℕ) : Submodule O (Matrix m m K) :=
  Submodule.span O {X | ∃ w : List α, 0 < w.length ∧ w.length ≤ n ∧ (w.map T).prod = X}

/-- A selected subset consists of actual independent word matrices and spans
all candidate matrices over the given scalar ring. -/
structure BasisStep (S B : Finset (List α)) : Prop where
  subset : B ⊆ S
  spans : tagSpan O T B = tagSpan O T S
  independent : LinearIndependent O (fun w : B => (w.val.map T).prod)

/-- This accepts every sequence of actual generating-basis choices, including
different choices at tied pivots. -/
structure Replay (B : ℕ → Finset (List α)) : Prop where
  start : B 0 = ∅
  step : ∀ n, BasisStep O T (candidates (B n)) (B (n+1))

section Existence

variable [IsDomain O] [IsFractionRing O K] [IsPrincipalIdealRing O] [IsLocalRing O]

omit [Fintype α] in
/-- A finite candidate span over a local PID has a basis consisting of its own
tagged input matrices, including the empty basis when the span is zero. -/
theorem actual_basis (S : Finset (List α)) : ∃ B, BasisStep O T S B := by
  classical
  let L := tagSpan O T S
  let t (w : S) : L := ⟨(w.val.map T).prod, tag_mem O T S w.property⟩
  letI : Module.Finite O L := Module.Finite.span_of_finite O (Set.finite_range _)
  letI : NoZeroSMulDivisors O (Matrix m m K) := NoZeroSMulDivisors.trans_faithfulSMul O K _
  letI : Module.Free O L := Module.free_of_finite_type_torsion_free'
  letI : Module.FinitePresentation O L := Module.finitePresentation_of_finite O _
  have all : Submodule.span O (Set.range t) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := L.subtype) Subtype.val_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  obtain ⟨κ,pick,b,tag⟩ := Module.exists_basis_of_span_of_flat t all
  letI : Finite κ := Module.Finite.finite_basis b
  letI := Fintype.ofFinite κ
  let name (i : κ) := (pick i).val
  let B := Finset.univ.image name
  have inB (i : κ) : name i ∈ B := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have back (w : B) : ∃ i : κ, name i = w.val := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp w.property
    exact ⟨i,eq⟩
  choose back hback using back
  have restore (i : κ) : (b i : Matrix m m K) = ((name i).map T).prod := congrArg Subtype.val (tag i)
  have sub : B ⊆ S := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact (pick i).property
  have gen : Submodule.span O (Set.range (fun i : κ => (b i : Matrix m m K))) = L := by
    have h := congrArg (Submodule.map L.subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
    exact h
  have names : Set.range (fun i : κ => (b i : Matrix m m K)) =
      Set.range (fun w : B => (w.val.map T).prod) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨⟨name i,inB i⟩,(restore i).symm⟩
    · rintro ⟨w,rfl⟩
      exact ⟨back w,(restore (back w)).trans (congrArg (fun u : List α => (u.map T).prod) (hback w))⟩
  have inj : Function.Injective back := fun a b h =>
    Subtype.ext ((hback a).symm.trans ((congrArg name h).trans (hback b)))
  have ind : LinearIndependent O (fun i : κ => (b i : Matrix m m K)) :=
    b.linearIndependent.map' L.subtype L.ker_subtype
  refine ⟨B,sub, ?_, ?_⟩
  · rw [names] at gen
    exact gen
  · simpa only [Function.comp_def, restore, hback] using ind.comp back inj

theorem replay_exists : ∃ B, Replay O T B := by
  classical
  choose select good using fun S : Finset (List α) => actual_basis O T S
  let B : ℕ → Finset (List α) := Nat.rec ∅ (fun _ prev => select (candidates prev))
  exact ⟨B,rfl,fun j => good (candidates (B j))⟩

end Existence

variable {T}

/-- Linear independence over the integral ring persists over its fraction
field, so each retained matrix basis has at most m² tags. -/
theorem card_bound [IsDomain O] [IsFractionRing O K] {B : ℕ → Finset (List α)}
    (hb : Replay O T B) (n : ℕ) : (B n).card ≤ (Fintype.card m)^2 := by
  cases n with
  | zero => simp [hb.start]
  | succ n =>
    have hi := (LinearIndependent.iff_fractionRing O K).1 (hb.step n).independent
    simpa [Module.finrank_matrix,pow_two] using hi.fintype_card_le_finrank

/-- At every iteration the selected words cover exactly the integral span of
all source words of lengths 1 through that iteration, with the order preserved. -/
theorem replay_span {B : ℕ → Finset (List α)} (hb : Replay O T B) (n : ℕ) :
    (∀ w ∈ B n, 0 < w.length ∧ w.length ≤ n) ∧ tagSpan O T (B n) = fullSpan O T n := by
  induction n with
  | zero =>
    rw [hb.start]
    constructor
    · simp
    · have empty : {X | ∃ w : List α, 0 < w.length ∧ w.length ≤ 0 ∧ (w.map T).prod = X} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨w,wp,wl,_⟩
        omega
      simp [tagSpan,fullSpan,empty]
  | succ n ih =>
    let S := candidates (B n)
    have words (w : List α) (hw : w ∈ S) : 0 < w.length ∧ w.length ≤ n+1 := by
      rcases (mem_candidates _ _).1 hw with ⟨a,rfl⟩ | old | ⟨u,hu,a,rfl⟩
      · simp
      · exact ⟨(ih.1 w old).1,(ih.1 w old).2.trans (Nat.le_succ _)⟩
      · simpa using Nat.succ_le_succ (ih.1 u hu).2
    have extend (a : α) {X : Matrix m m K} (hx : X ∈ fullSpan O T n) : X*T a ∈ tagSpan O T S := by
      let U := (LinearMap.mulRight K (T a)).restrictScalars O
      have incl : tagSpan O T (B n) ≤ (tagSpan O T S).comap U := by
        apply Submodule.span_le.mpr
        rintro _ ⟨u,rfl⟩
        change (u.val.map T).prod*T a ∈ tagSpan O T S
        simpa using tag_mem O T S ((mem_candidates _ _).2 (Or.inr (Or.inr ⟨u.val,u.property,a,rfl⟩)))
      exact incl (ih.2.symm ▸ hx)
    refine ⟨fun w hw => words _ ((hb.step n).subset hw), (hb.step n).spans.trans ?_⟩
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      exact Submodule.subset_span ⟨u.val,(words _ u.property).1,(words _ u.property).2,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨w,wp,wl,rfl⟩
      induction w using List.reverseRecOn with
      | nil => simp at wp
      | append_singleton u a _ =>
        cases u with
        | nil =>
          simpa using tag_mem O T S ((mem_candidates _ _).2 (Or.inl ⟨a,rfl⟩))
        | cons b u =>
          have len : (b::u).length ≤ n := by simpa using wl
          have prev : ((b::u).map T).prod ∈ fullSpan O T n :=
            Submodule.subset_span ⟨b::u,by simp,len,rfl⟩
          simpa [mul_assoc] using extend a prev

/-- A linear output misses its target submodule somewhere in the full horizon
span exactly when it misses on an actual retained input tag. -/
theorem failure_iff_retained {B : ℕ → Finset (List α)} (hb : Replay O T B) (n : ℕ)
    (f : Matrix m m K →ₗ[O] K) (P : Submodule O K) :
    (∃ X ∈ fullSpan O T n, f X ∉ P) ↔ ∃ w ∈ B n, f ((w.map T).prod) ∉ P := by
  classical
  rw [← (replay_span O hb n).2]
  constructor
  · rintro ⟨X,hX,bad⟩
    by_contra! all
    apply bad
    have incl : tagSpan O T (B n) ≤ P.comap f := Submodule.span_le.mpr
      (by rintro _ ⟨w,rfl⟩; exact all w.val w.property)
    exact incl hX
  · rintro ⟨w,hw,bad⟩
    exact ⟨_,tag_mem O T _ hw,bad⟩

section Source

open RamifiedValuation CriticalRate
variable {s d : ℕ}

/-- The unscaled, independently replayable rational trace test of this word. -/
def WordTest (A : Fin s → Matrix m m ℚ) (p : ℕ) (r : Fin s → ℚ) (w : List (Fin s)) : Prop :=
  (w.map A).prod.trace ≠ 0 → charge (fun i => (r i : ℝ)) w ≤ (padicValRat p (w.map A).prod.trace : ℝ)

/-- Source-level guarantees of the retained words at every horizon. -/
structure Summary (A : Fin s → Matrix m m ℚ) (p : ℕ) (r : Fin s → ℚ)
    (B : ℕ → Finset (List (Fin s))) : Prop where
  start : B 0 = ∅
  extensions : ∀ j, B (j+1) ⊆ candidates (B j)
  size : ∀ j, (B j).card ≤ (Fintype.card m)^2
  tags : ∀ j w, w ∈ B j → 0 < w.length ∧ w.length ≤ j
  tests : ∀ j, (∀ w : List (Fin s), 0 < w.length → w.length ≤ j → WordTest A p r w) ↔
    ∀ w ∈ B j, WordTest A p r w

/-- A rational rate vector is realized by multiplying each submitted letter by
the indicated power of a single element of valuation 1/D. -/
noncomputable def scaled (A : Fin s → Matrix m m ℚ) (p D : ℕ) [Fact p.Prime] (hD : 0 < D)
    (n : Fin s → ℤ) : Fin s → Matrix m m (FieldAt p D) :=
  BoundedOrbitLattice.normalized (Rat.castHom _) (rootUnit p D hD) n A

open private rational_charge from SpectralCertificates.CriticalRate in
private theorem source_trace_integral (A : Fin s → Matrix m m ℚ) (p D : ℕ) [Fact p.Prime]
    (hD : 0 < D) (n : Fin s → ℤ) (r : Fin s → ℚ) (rep : ∀ i, r i = (n i : ℚ)/D)
    (w : List (Fin s)) :
    0 ≤ valuation p (FieldAt p D) ((w.map (scaled A p D hD n)).prod.trace) ↔ WordTest A p r w := by
  let K := FieldAt p D
  let v := valuation p K
  let emb := Rat.castHom K
  let π := rootUnit p D hD
  let x := (w.map A).prod.trace
  have value : v ((w.map (scaled A p D hD n)).prod.trace) =
      ((-(total n w : ℚ)/D : ℚ) : WithTop ℚ) + Switching.rationalOrder p x := by
    rw [scaled, BoundedOrbitLattice.normalized_product, Matrix.trace_smul]
    change v (((π ^ (-(w.map n).sum) : Kˣ) : K) * (((w.map A).prod).map emb).trace) = _
    rw [show (((w.map A).prod).map emb).trace = emb x from (AddMonoidHom.map_trace emb _).symm,
      v.map_mul, valuation_rational, Switching.unit_power_value v π _ (rootUnit_value p D hD)]
    congr 2
    push_cast
    simp [total, div_eq_mul_inv]
  change 0 ≤ v ((w.map (scaled A p D hD n)).prod.trace) ↔
    x ≠ 0 → charge (fun i => (r i : ℝ)) w ≤ (padicValRat p x : ℝ)
  rw [value,rational_charge D n r rep]
  by_cases zero : x = 0
  · simp [zero]
  · change _ + (if x=0 then (⊤ : WithTop ℚ) else ↑(padicValRat p x : ℚ)) ≥ 0 ↔ _
    rw [if_neg zero, ← WithTop.coe_add]
    rw [imp_iff_right zero]
    refine (show ((0:ℚ):WithTop ℚ) ≤ ((-(total n w : ℚ)/D+(padicValRat p x : ℚ) : ℚ):WithTop ℚ) ↔
      (0:ℚ) ≤ -(total n w : ℚ)/D+(padicValRat p x : ℚ) from WithTop.coe_le_coe).trans ?_
    change (0:ℚ) ≤ -(total n w : ℚ)/D+(padicValRat p x : ℚ) ↔
      (((total n w : ℚ)/D : ℚ) : ℝ) ≤ (padicValRat p x : ℝ)
    rw [show (0:ℚ) ≤ -(total n w : ℚ)/D+(padicValRat p x : ℚ) ↔
      (total n w : ℚ)/D ≤ (padicValRat p x : ℚ) by rw [neg_div]; constructor <;> intro h <;> linarith]
    exact_mod_cast Iff.rfl

open private ball from SpectralCertificates.BoundedOrbitLattice in
/-- Every accepted sequence of actual integral-basis selections replays all
rational trace tests at all intermediate horizons, including zero traces. -/
theorem weighted_replay (A : Fin s → Matrix m m ℚ) (p D : ℕ) [Fact p.Prime] (hD : 0 < D)
    (n : Fin s → ℤ) (r : Fin s → ℚ) (rep : ∀ i, r i = (n i : ℚ)/D)
    {B : ℕ → Finset (List (Fin s))}
    (hb : Replay (Switching.integers (valuation p (FieldAt p D))) (scaled A p D hD n) B) :
    Summary A p r B := by
  let K := FieldAt p D
  let v := valuation p K
  let O := Switching.integers v
  let Y := scaled A p D hD n
  let f := (Matrix.traceLinearMap m K K).restrictScalars O
  let P := ball v 0
  have ok (w : List (Fin s)) : f ((w.map Y).prod) ∈ P ↔ WordTest A p r w :=
    source_trace_integral A p D hD n r rep w
  refine ⟨hb.start,fun j => (hb.step j).subset,card_bound O hb,
    fun j => (replay_span O hb j).1,fun j => ?_⟩
  constructor
  · intro h w hw
    exact h w ((replay_span O hb j).1 w hw).1 ((replay_span O hb j).1 w hw).2
  · intro checked w wp wl
    apply (ok w).1
    by_contra bad
    have mem : (w.map Y).prod ∈ fullSpan O Y j := Submodule.subset_span ⟨w,wp,wl,rfl⟩
    obtain ⟨u,hu,violates⟩ := (failure_iff_retained O hb j f P).1 ⟨_,mem,bad⟩
    exact violates ((ok u).2 (checked u hu))

open private common_denominator from SpectralCertificates.CriticalRate in
/-- The sequence exists for every actual rational query. The proof constructs
a basis at each stage from that stage's candidates. -/
theorem rational_summary (A : Fin s → Matrix m m ℚ) (p : ℕ) [Fact p.Prime] (r : Fin s → ℚ) :
    ∃ B, Summary A p r B := by
  obtain ⟨D,n,hD,rep⟩ := common_denominator r
  obtain ⟨B,hB⟩ := replay_exists (Switching.integers (valuation p (FieldAt p D))) (scaled A p D hD n)
  exact ⟨B,weighted_replay A p D hD n r rep hB⟩

/-- At p>d, the final at-most-d² retained ordinary word traces decide the
full source predicate. Intermediate stages are certified by the same summary. -/
theorem large_prime_search (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (large : d < p)
    (r : Fin s → ℚ) : ∃ B, Summary A p r B ∧
      (VectorAdmitted A p (fun i => (r i : ℝ)) ↔ ∀ w ∈ B (d^2), WordTest A p r w) := by
  obtain ⟨B,hB⟩ := rational_summary A p r
  exact ⟨B,hB,(LargePrimeTrace.trace_halfspaces A p large _).trans (hB.tests (d^2))⟩

/-- At every prime each degree uses at most choose(d,k)² retained words, at the
original horizon d². Their trace tests jointly decide the original source. -/
theorem exterior_search (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (r : Fin s → ℚ) :
    ∃ B : ℕ → ℕ → Finset (List (Fin s)),
      (∀ k, Summary (fun a => ExteriorObservation.compound k (A a)) p (fun a => k*r a) (B k)) ∧
      (∀ k j, (B k j).card ≤ (d.choose k)^2) ∧
      (VectorAdmitted A p (fun i => (r i : ℝ)) ↔ ∀ k : ℕ, 0 < k → k ≤ d →
        ∀ w ∈ B k (d^2), WordTest (fun a => ExteriorObservation.compound k (A a)) p (fun a => k*r a) w) := by
  choose B law using fun k : ℕ => rational_summary (fun a => ExteriorObservation.compound k (A a)) p
    (fun a => (k : ℚ)*r a)
  refine ⟨B,law,fun k j => by simpa only [ExteriorObservation.dimension] using (law k).size j,?_⟩
  rw [ExteriorObservation.exterior_halfspaces]
  constructor
  · intro h k hk kd
    apply ((law k).tests (d^2)).1
    intro w wp wl nz
    simpa only [Rat.cast_mul, Rat.cast_natCast] using h w wp wl k hk kd nz
  · intro h w wp wl k hk kd nz
    have obs := ((law k).tests (d^2)).2 (h k hk kd) w wp wl nz
    simpa only [Rat.cast_mul,Rat.cast_natCast] using obs

open private scale_charge from SpectralCertificates.ExteriorObservation in
open private charged_counts from SpectralCertificates.CriticalRate in
/-- A failed exterior trace, at any retained tag, gives the strict rational
halfspace cut with the original word's multiplicities and characteristic coefficient. -/
theorem replayed_cut (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (r : Fin s → ℚ)
    (w : List (Fin s)) (k : ℕ) (hk : 0 < k) (kd : k ≤ d) :
    ¬ WordTest (fun a => ExteriorObservation.compound k (A a)) p (fun a => k*r a) w ↔
      let c := (w.map A).prod.charpoly.coeff (d-k)
      c ≠ 0 ∧ (padicValRat p c : ℝ)/k < ∑ i, (w.count i : ℝ)*(r i : ℝ) := by
  unfold WordTest
  rw [ExteriorObservation.word_trace_coefficient A k kd w]
  dsimp only
  set c := (w.map A).prod.charpoly.coeff (d-k)
  by_cases zero : c = 0
  · simp [zero]
  · have signed := mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr (one_ne_zero : (1:ℚ) ≠ 0))) zero
    have ord : padicValRat p ((-1:ℚ)^k*c) = padicValRat p c := by
      rw [padicValRat.mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) zero,
        padicValRat.pow (neg_ne_zero.mpr one_ne_zero),padicValRat.neg,padicValRat.one]
      simp
    rw [imp_iff_right signed,not_le,ord,and_iff_right zero]
    simp only [Rat.cast_mul, Rat.cast_natCast, scale_charge, charged_counts]
    rw [div_lt_iff₀ (show 0 < (k:ℝ) by exact_mod_cast hk),Finset.sum_mul]
    simp only [mul_assoc,mul_comm,mul_left_comm]

end Source

end SpectralCertificates.TraceSearch
