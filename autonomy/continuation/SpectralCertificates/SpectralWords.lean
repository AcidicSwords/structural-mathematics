import SpectralCertificates.Horizon
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Short spectral witnesses for families of matrices over arbitrary fields (SC.02). -/

namespace SpectralCertificates.SpectralWords.WordHorizon

open Horizon

variable (K : Type*) [Field K] {A ι : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]

/-- The nonunital word span contains exactly the linear combinations of products
of one or more original generators. -/
def wordSpan (T : ι → A) : Submodule K A :=
  Submodule.span K {x | ∃ (a : ι) (w : List ι), T a * (w.map T).prod = x}

omit [FiniteDimensional K A] in
private theorem product_mem (T : ι → A) (w : List ι) (hw : 0 < w.length) :
    (w.map T).prod ∈ wordSpan K T := by
  cases w with
  | nil => simp at hw
  | cons a u => exact Submodule.subset_span ⟨a, u, rfl⟩

/-- Nonempty words of length at most the dimension of their own span generate that span. -/
theorem nonempty_word_span (T : ι → A) :
    Submodule.span K {x | ∃ w : List ι, 0 < w.length ∧
      w.length ≤ Module.finrank K (wordSpan K T) ∧ (w.map T).prod = x} = wordSpan K T := by
  let L := wordSpan K T
  let step (a : ι) := LinearMap.mulRight K (T a)
  have stable : ∀ a x, x ∈ L → step a x ∈ L := by
    apply span_invariant
    rintro a _ ⟨b, u, rfl⟩
    exact Submodule.subset_span ⟨b, u ++ [a], by simp [step, mul_assoc]⟩
  let U (a : ι) : L →ₗ[K] L := (step a).restrict (p := L) (q := L) (stable a)
  let seed (a : ι) : L := ⟨T a, Submodule.subset_span ⟨a, [], by simp⟩⟩
  have runs (x : L) (w : List ι) : ((run U x w : L) : A) = x.val * (w.map T).prod := by
    induction w generalizing x with
    | nil => simp [run]
    | cons a w ih =>
      change (run U (U a x) w).val = _
      rw [ih]
      simp [U, step, mul_assoc]
  have transport (P : List ι → Prop) : L.subtype '' wordValues U (Set.range seed) P =
      {x : A | ∃ a w, P w ∧ T a * (w.map T).prod = x} := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨a, rfl⟩, w, hw, rfl⟩, rfl⟩
      exact ⟨a, w, hw, (runs (seed a) w).symm⟩
    · rintro ⟨a, w, hw, rfl⟩
      exact ⟨run U (seed a) w, ⟨seed a, ⟨a, rfl⟩, w, hw, rfl⟩, runs (seed a) w⟩
  have gen : Submodule.span K (wordValues U (Set.range seed) (fun _ => True)) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := L.subtype) Subtype.val_injective
    rw [Submodule.map_span, transport, Submodule.map_top, Submodule.range_subtype]
    simp [L, wordSpan]
  have short := congrArg (Submodule.map L.subtype) (field_horizon U (Set.range seed) gen)
  rw [layer, Submodule.map_span, transport, Submodule.map_top, Submodule.range_subtype] at short
  refine Eq.trans (congrArg (Submodule.span K) ?_) short
  ext x
  constructor
  · rintro ⟨w, hn, hl, he⟩
    cases w with
    | nil => simp at hn
    | cons a u => exact ⟨a, u, Nat.lt_of_succ_le hl, he⟩
  · rintro ⟨a, u, hu, h⟩
    exact ⟨a :: u, Nat.zero_lt_succ _, Nat.succ_le_of_lt hu, h⟩

/-- Every nonzero linear functional on the nonunital algebra is witnessed by one
of its genuine short words. The functional need only be defined on that span. -/
theorem intrinsic_short_word (T : ι → A) (f : wordSpan K T →ₗ[K] K) (hf : f ≠ 0) :
    ∃ (w : List ι) (hw : 0 < w.length), w.length ≤ Module.finrank K (wordSpan K T) ∧
      f ⟨(w.map T).prod, product_mem K T w hw⟩ ≠ 0 := by
  by_contra! no
  let ker := f.ker.map (wordSpan K T).subtype
  have contains : wordSpan K T ≤ ker := by
    rw [← nonempty_word_span K T]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, hlen, rfl⟩
    exact ⟨⟨_, product_mem K T w hw⟩, no w hw hlen, rfl⟩
  apply hf
  ext x
  obtain ⟨y, hy, hxy⟩ := contains x.property
  have eq : y = x := Subtype.ext hxy
  simpa [eq, LinearMap.mem_ker] using hy

/-- Compression of an arbitrary observed word, with the dimension of the ambient algebra
as a bound independent of the generating family. -/
theorem short_algebra_word (T : ι → A) (f : A →ₗ[K] K)
    (hit : ∃ w : List ι, 0 < w.length ∧ f (w.map T).prod ≠ 0) :
    ∃ w : List ι, 0 < w.length ∧ w.length ≤ Module.finrank K A ∧ f (w.map T).prod ≠ 0 := by
  obtain ⟨w, hw, obs⟩ := hit
  let g := f.comp (wordSpan K T).subtype
  have ng : g ≠ 0 := by
    intro e
    exact obs (LinearMap.congr_fun e ⟨_, product_mem K T w hw⟩)
  obtain ⟨u, hu, bound, seen⟩ := intrinsic_short_word K T g ng
  exact ⟨u, hu, bound.trans (Submodule.finrank_le _), seen⟩

theorem short_endomorphism_word {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : ι → Module.End K V) (f : Module.End K V →ₗ[K] K)
    (hit : ∃ w : List ι, 0 < w.length ∧ f (w.map T).prod ≠ 0) :
    ∃ w : List ι, 0 < w.length ∧ w.length ≤ (Module.finrank K V)^2 ∧ f (w.map T).prod ≠ 0 := by
  simpa [Module.End, Module.finrank_linearMap, pow_two] using short_algebra_word K T f hit

/-- A short word of matrices with nonzero ordinary trace exists whenever any nonempty word
has nonzero trace; matrix multiplication follows the submitted list order. -/
theorem short_matrix_trace {d : ℕ} (T : ι → Matrix (Fin d) (Fin d) K)
    (hit : ∃ w : List ι, 0 < w.length ∧ Matrix.trace (w.map T).prod ≠ 0) :
    ∃ w : List ι, 0 < w.length ∧ w.length ≤ d^2 ∧ Matrix.trace (w.map T).prod ≠ 0 := by
  simpa [Module.finrank_matrix, pow_two, Matrix.traceLinearMap] using
    short_algebra_word K T (Matrix.traceLinearMap (Fin d) K K) hit

end SpectralCertificates.SpectralWords.WordHorizon

namespace SpectralCertificates.SpectralWords.IrreducibleTrace

open Module LinearMap
open scoped Pointwise

variable {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]

private def wordSet (A : α → Module.End K V) : Set (Module.End K V) :=
  {T | ∃ w : List α, w ≠ [] ∧ (w.map A).prod = T}

private abbrev wordSpan (A : α → Module.End K V) := Submodule.span K (wordSet A)

private theorem letter_mem (A : α → Module.End K V) (a : α) : A a ∈ wordSpan A :=
  Submodule.subset_span ⟨[a], by simp, by simp⟩

private theorem mul_mem (A : α → Module.End K V) {S T : Module.End K V}
    (hS : S ∈ wordSpan A) (hT : T ∈ wordSpan A) : S * T ∈ wordSpan A := by
  have hclosed : wordSpan A * wordSpan A ≤ wordSpan A := by
    unfold wordSpan
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨u ++ v, by simp [hu], by simp⟩
  exact hclosed (Submodule.mul_mem_mul hS hT)

/-- A nonzero irreducible action already acts transitively on each nonzero vector
through the linear span of its nonempty products. -/
private theorem span_transitive (A : α → Module.End K V)
    (irr : ∀ W : Submodule K V, (∀ a, W ≤ W.comap (A a)) → W = ⊥ ∨ W = ⊤)
    (active : ∃ a, A a ≠ 0) {x : V} (hx : x ≠ 0) (y : V) :
    ∃ S ∈ wordSpan A, S x = y := by
  let P : Submodule K V := ⨅ a, LinearMap.ker (A a)
  have hP (z : V) : z ∈ P ↔ ∀ a, A a z = 0 := Submodule.mem_iInf _
  have pinv (a : α) : P ≤ P.comap (A a) := by
    intro z hz
    change A a z ∈ P
    rw [hP]
    simp [(hP z).mp hz a]
  have pbot : P = ⊥ := (irr P pinv).resolve_right (by
    intro htop
    obtain ⟨a, ha⟩ := active
    apply ha
    ext z
    exact (hP z).mp (htop.symm ▸ Submodule.mem_top) a)
  have moved : ∃ a, A a x ≠ 0 := by
    by_contra! hall
    exact hx ((Submodule.mem_bot K).mp (pbot ▸ (hP x).mpr hall))
  let ev : Module.End K V →ₗ[K] V := LinearMap.applyₗ x
  let Q := (wordSpan A).map ev
  have qinv (a : α) : Q ≤ Q.comap (A a) := by
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨A a * S, mul_mem A (letter_mem A a) hS, rfl⟩
  have qtop : Q = ⊤ := (irr Q qinv).resolve_left (by
    intro hbot
    obtain ⟨a, ha⟩ := moved
    apply ha
    have mem : A a x ∈ Q := ⟨A a, letter_mem A a, rfl⟩
    exact (Submodule.mem_bot K).mp (hbot ▸ mem))
  have mem : y ∈ Q := qtop.symm ▸ Submodule.mem_top
  exact mem

variable [FiniteDimensional K V] [IsAlgClosed K]

/-- Compression through a minimum-positive-rank element makes every semigroup
linear combination scalar on its range. -/
private theorem scalar_on_range (A : α → Module.End K V)
    {T : Module.End K V} (ht : T ∈ wordSpan A) (ht0 : T ≠ 0)
    (hmin : ∀ S ∈ wordSpan A, S ≠ 0 → finrank K (range T) ≤ finrank K (range S))
    {C : Module.End K V} (hc : C ∈ wordSpan A) :
    ∃ mu : K, T.rangeRestrict.comp (C.comp (range T).subtype) = mu • LinearMap.id := by
  let W := range T
  letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr (mt range_eq_bot.mp ht0)
  let H : Module.End K W := T.rangeRestrict.comp (C.comp W.subtype)
  obtain ⟨mu, heig⟩ := Module.End.exists_eigenvalue H
  obtain ⟨x, hx⟩ := heig.exists_hasEigenvector
  let D : Module.End K W := H - mu • LinearMap.id
  let U : Module.End K V := W.subtype.comp (D.comp T.rangeRestrict)
  have deq : D x = 0 := sub_eq_zero.mpr hx.apply_eq_smul
  have notinj : ¬ Function.Injective D := fun hi => hx.2 (hi (deq.trans D.map_zero.symm))
  have notsurj : ¬ Function.Surjective D := fun hs =>
    notinj ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs)
  have drop : finrank K (range D) < finrank K W := by
    have hlt : range D < ⊤ := lt_top_iff_ne_top.mpr (mt range_eq_top.mp notsurj)
    simpa using Submodule.finrank_lt_finrank_of_lt hlt
  have ueq : U = T * C * T - mu • T := by ext z; rfl
  have umem : U ∈ wordSpan A := ueq ▸ (wordSpan A).sub_mem
    (mul_mem A (mul_mem A ht hc) ht) ((wordSpan A).smul_mem mu ht)
  have rankU : finrank K (range U) ≤ finrank K (range D) := by
    have hr : range U = (range D).map W.subtype := by
      change range (W.subtype.comp (D.comp T.rangeRestrict)) = _
      rw [range_comp, range_comp_of_range_eq_top D T.range_rangeRestrict]
    rw [hr]
    exact Submodule.finrank_map_le _ _
  have uzero : U = 0 := Classical.byContradiction fun h =>
    (not_lt_of_ge (hmin U umem h)) (lt_of_le_of_lt rankU drop)
  refine ⟨mu, sub_eq_zero.mp ?_⟩
  change D = 0
  ext y
  obtain ⟨z, rfl⟩ := T.surjective_rangeRestrict y
  exact LinearMap.congr_fun uzero z

/-- In every characteristic, the linear span of actual nonempty words in a
nonzero irreducible action contains an endomorphism of trace one. -/
private theorem span_trace_one (A : α → Module.End K V)
    (irr : ∀ W : Submodule K V, (∀ a, W ≤ W.comap (A a)) → W = ⊥ ∨ W = ⊤)
    (active : ∃ a, A a ≠ 0) :
    ∃ S ∈ wordSpan A, trace K V S = 1 := by
  classical
  let P (k : ℕ) := ∃ T ∈ wordSpan A, T ≠ 0 ∧ finrank K (range T) = k
  have existsRank : ∃ k, P k := by
    obtain ⟨a, ha⟩ := active
    exact ⟨_, A a, letter_mem A a, ha, rfl⟩
  obtain ⟨T, ht, ht0, hr⟩ := Nat.find_spec existsRank
  have hmin (S : Module.End K V) (hs : S ∈ wordSpan A) (hs0 : S ≠ 0) :
      finrank K (range T) ≤ finrank K (range S) := by
    rw [hr]
    exact Nat.find_min' existsRank ⟨S, hs, hs0, rfl⟩
  let W := range T
  letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr (mt range_eq_bot.mp ht0)
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  have hxV : (x : V) ≠ 0 := fun eq => hx (Subtype.ext eq)
  have hit (y : W) : ∃ C ∈ wordSpan A, T.rangeRestrict (C x) = y := by
    obtain ⟨z, hz⟩ := T.surjective_rangeRestrict y
    obtain ⟨C, hc, hcz⟩ := span_transitive A irr active hxV z
    exact ⟨C, hc, hcz ▸ hz⟩
  have onedim : finrank K W = 1 := by
    apply finrank_eq_one x hx
    intro y
    obtain ⟨C, hc, hy⟩ := hit y
    obtain ⟨mu, hmu⟩ := scalar_on_range A ht ht0 hmin hc
    exact ⟨mu, (LinearMap.congr_fun hmu x).symm.trans hy⟩
  obtain ⟨C, hc, hfix⟩ := hit x
  obtain ⟨mu, hmu⟩ := scalar_on_range A ht ht0 hmin hc
  have mu_eq : mu = 1 := by
    apply smul_left_injective K hx
    exact ((LinearMap.congr_fun hmu x).symm.trans hfix).trans (one_smul K x).symm
  have hid : T.rangeRestrict.comp (C.comp W.subtype) = LinearMap.id := by
    simpa [mu_eq] using hmu
  refine ⟨T * C, mul_mem A ht hc, ?_⟩
  calc
    trace K V (T * C) = trace K W (T.rangeRestrict.comp (C.comp W.subtype)) :=
      LinearMap.trace_comp_comm' (T.rangeRestrict.comp C) W.subtype
    _ = 1 := by rw [hid, LinearMap.trace_id, onedim, Nat.cast_one]

/-- A nonzero irreducible family over an algebraically closed field has an
actual nonempty product of nonzero trace, even when the field characteristic
divides the dimension. The alphabet may be infinite. -/
theorem exists_trace_word (A : α → Module.End K V)
    (irr : ∀ W : Submodule K V, (∀ a, W ≤ W.comap (A a)) → W = ⊥ ∨ W = ⊤)
    (active : ∃ a, A a ≠ 0) :
    ∃ w : List α, w ≠ [] ∧ LinearMap.trace K V ((w.map A).prod) ≠ 0 := by
  by_contra! hall
  obtain ⟨S, hS, heq⟩ := span_trace_one A irr active
  have vanish : wordSpan A ≤ LinearMap.ker (trace K V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact hall w hw
  exact one_ne_zero (heq.symm.trans (vanish hS))

end SpectralCertificates.SpectralWords.IrreducibleTrace

namespace SpectralCertificates.SpectralWords.SimpleFactor

universe u v z
variable {K : Type u} [Field K] {α : Type z}
variable {V : Type v} [AddCommGroup V] [Module K V]

abbrev Invariant (A : α → Module.End K V) (U : Submodule K V) := ∀ i, U ≤ U.comap (A i)

abbrev JointlyNilpotent (A : α → Module.End K V) :=
  ∃ N : ℕ, ∀ w : List α, N ≤ w.length → (w.map A).prod = 0

def restriction (A : α → Module.End K V) (U : Submodule K V) (inv : Invariant A U) (i : α) :
    Module.End K U := (A i).restrict (fun _ hx => inv i hx)

def quotientAction (A : α → Module.End K V) (U : Submodule K V) (inv : Invariant A U) (i : α) :
    Module.End K (V ⧸ U) := U.mapQ U (A i) (inv i)

/-- All products on the invariant subspace and quotient use the very same word in the
same order. Restrictions commute with inclusion and quotient actions with projection. -/
theorem word_transport (A : α → Module.End K V) (U : Submodule K V) (inv : Invariant A U)
    (w : List α) :
    (∀ x : U, (((w.map (restriction A U inv)).prod x : U) : V) = (w.map A).prod x) ∧
    (∀ x : V, (w.map (quotientAction A U inv)).prod (U.mkQ x) = U.mkQ ((w.map A).prod x)) := by
  induction w with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons i w ih =>
    constructor
    · intro x
      change A i (((w.map (restriction A U inv)).prod x : U) : V) = A i ((w.map A).prod x)
      rw [ih.1]
    · intro x
      change quotientAction A U inv i ((w.map (quotientAction A U inv)).prod (U.mkQ x)) =
        U.mkQ (A i ((w.map A).prod x))
      rw [ih.2]
      rfl

private theorem powers_transport {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] (F : Module.End K X) (G : Module.End K Y) (f : X →ₗ[K] Y)
    (comm : ∀ x, f (F x) = G (f x)) (m : ℕ) (x : X) : f ((F^m) x) = (G^m) (f x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pow_succ',Module.End.mul_apply,comm,ih]

/-- Nilpotence of one specific source product passes to both actions on that same word. -/
theorem nilpotent_word_factors (A : α → Module.End K V) (U : Submodule K V) (inv : Invariant A U)
    (w : List α) (nil : IsNilpotent (w.map A).prod) :
    IsNilpotent (w.map (restriction A U inv)).prod ∧
    IsNilpotent (w.map (quotientAction A U inv)).prod := by
  obtain ⟨m,hm⟩ := nil
  have commute := word_transport A U inv w
  constructor
  · refine ⟨m,LinearMap.ext fun x => Subtype.ext ?_⟩
    have h := powers_transport _ _ U.subtype commute.1 m x
    rw [hm] at h
    exact h
  · refine ⟨m,LinearMap.ext fun z => ?_⟩
    obtain ⟨x,rfl⟩ := U.mkQ_surjective z
    have h := powers_transport _ _ U.mkQ (fun x => (commute.2 x).symm) m x
    rw [hm] at h
    simpa using h.symm

/-- If the restricted action dies after r letters and the quotient after q, any source
product of length at least r+q vanishes. Its final q-or-longer suffix lands in U,
and its initial r letters annihilate that image. -/
theorem joint_nilpotence_extension (A : α → Module.End K V) (U : Submodule K V) (inv : Invariant A U)
    (r q : ℕ) (hr : ∀ w : List α, r ≤ w.length → (w.map (restriction A U inv)).prod = 0)
    (hq : ∀ w : List α, q ≤ w.length → (w.map (quotientAction A U inv)).prod = 0)
    (w : List α) (len : r+q ≤ w.length) : (w.map A).prod = 0 := by
  let pre := w.take r
  let suffix := w.drop r
  have prefix0 := hr pre (by simp [pre]; omega)
  have suffix0 := hq suffix (by simp [suffix]; omega)
  have join : pre ++ suffix = w := List.take_append_drop _ _
  rw [← join,List.map_append,List.prod_append]
  apply LinearMap.ext
  intro x
  have inU : (suffix.map A).prod x ∈ U := by
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ ((suffix.map A).prod x) = 0
    rw [← (word_transport A U inv suffix).2, suffix0]
    rfl
  let y : U := ⟨(suffix.map A).prod x,inU⟩
  have h := (word_transport A U inv pre).1 y
  rw [prefix0] at h
  exact h.symm

private theorem has_generator (A : α → Module.End K V) (live : ¬JointlyNilpotent A) :
    ∃ a, A a ≠ 0 := by
  by_contra! all
  apply live
  refine ⟨1,fun w len => ?_⟩
  cases w with
  | nil => simp at len
  | cons a w => simp [all]

/-- An irreducible short-word witness theorem implies the same theorem for every
finite-dimensional action. The original letters are retained in their original order.
The field and alphabet are arbitrary, and no invariant decomposition is input. -/
theorem short_witness_from_irreducibles
    (irreducibleCase : ∀ (W : Type v) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (F : α → Module.End K W), 0 < Module.finrank K W →
      (∀ S : Submodule K W, Invariant F S → S = ⊥ ∨ S = ⊤) → (∃ i, F i ≠ 0) →
      ∃ w : List α, 0 < w.length ∧ w.length ≤ (Module.finrank K W)^2 ∧ ¬IsNilpotent (w.map F).prod)
    [FiniteDimensional K V] (A : α → Module.End K V) (live : ¬JointlyNilpotent A) :
    ∃ w : List α, 0 < w.length ∧ w.length ≤ (Module.finrank K V)^2 ∧ ¬IsNilpotent (w.map A).prod := by
  classical
  have go (d : ℕ) : ∀ (W : Type v) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (F : α → Module.End K W), Module.finrank K W = d → ¬JointlyNilpotent F →
      ∃ w : List α, 0 < w.length ∧ w.length ≤ (Module.finrank K W)^2 ∧ ¬IsNilpotent (w.map F).prod := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro W _ _ _ F dim nonnil
      by_cases irred : ∀ S : Submodule K W, Invariant F S → S = ⊥ ∨ S = ⊤
      · have gen := has_generator F nonnil
        have pos : 0 < Module.finrank K W := by
          by_contra! small
          letI : Subsingleton W := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero small)
          obtain ⟨i,hi⟩ := gen
          exact hi (Subsingleton.elim _ _)
        exact irreducibleCase W F pos irred gen
      · push_neg at irred
        obtain ⟨S,hS,proper⟩ := irred
        have smallS : Module.finrank K S < Module.finrank K W := Submodule.finrank_lt proper.2
        have spos : 0 < Module.finrank K S := by
          have h := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr proper.1)
          simpa using h
        have smallQ : Module.finrank K (W ⧸ S) < Module.finrank K W := by
          have h := S.finrank_quotient_add_finrank
          omega
        by_cases dead : JointlyNilpotent (restriction F S hS)
        · have alive : ¬JointlyNilpotent (quotientAction F S hS) := by
            rintro ⟨q,hq⟩
            obtain ⟨r,hr⟩ := dead
            exact nonnil ⟨r+q,joint_nilpotence_extension F S hS r q hr hq⟩
          obtain ⟨w,hw,hlen,hn⟩ := ih _ (smallQ.trans_eq dim) (W ⧸ S) (quotientAction F S hS) rfl alive
          exact ⟨w,hw,hlen.trans (Nat.pow_le_pow_left smallQ.le _),
            fun h => hn (nilpotent_word_factors F S hS w h).2⟩
        · obtain ⟨w,hw,hlen,hn⟩ := ih _ (smallS.trans_eq dim) S (restriction F S hS) rfl dead
          exact ⟨w,hw,hlen.trans (Nat.pow_le_pow_left smallS.le _),
            fun h => hn (nilpotent_word_factors F S hS w h).1⟩
  exact go _ V A rfl live

end SpectralCertificates.SpectralWords.SimpleFactor

namespace SpectralCertificates.SpectralWords

open Matrix Polynomial
variable {ι K : Type*} [Field K] {d : ℕ}

private theorem nilpotent_iff_charpoly (A : Matrix (Fin d) (Fin d) K) :
    IsNilpotent A ↔ A.charpoly = X^d := by
  constructor
  · intro h
    have eq := (A.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
    simpa using sub_eq_zero.mp eq
  · intro h
    refine ⟨d, ?_⟩
    have eq := A.aeval_self_charpoly
    simpa [h] using eq

/-- Nilpotence over a field is exactly vanishing of every characteristic coefficient
below the leading one. The index is a degree of the original characteristic polynomial. -/
theorem lower_coefficient_iff (A : Matrix (Fin d) (Fin d) K) :
    (∃ j < d, A.charpoly.coeff j ≠ 0) ↔ ¬ IsNilpotent A := by
  rw [nilpotent_iff_charpoly]
  constructor
  · rintro ⟨j,hj,nonzero⟩ eq
    apply nonzero
    rw [eq, coeff_X_pow, if_neg hj.ne]
  · contrapose!
    intro h
    ext j
    obtain lt | eq | gt := lt_trichotomy j d
    · simp [h j lt,coeff_X_pow,lt.ne]
    · subst j
      have mon := A.charpoly_monic.coeff_natDegree
      simpa using mon
    · have deg : A.charpoly.natDegree < j := by simpa using gt
      simp [coeff_eq_zero_of_natDegree_lt deg, coeff_X_pow,Ne.symm gt.ne]

/-- Passing the actual source letters to an extension and then to endomorphisms
preserves each word exactly, including its nilpotence and zero status. -/
private theorem extend_word {L : Type*} [Field L] (f : K →+* L)
    (A : ι → Matrix (Fin d) (Fin d) K) (w : List ι) :
    let lift : Matrix (Fin d) (Fin d) K →+* Module.End L (Fin d → L) :=
      Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp f.mapMatrix
    (w.map (fun a => lift (A a))).prod = lift ((w.map A).prod) ∧
      ((w.map (fun a => lift (A a))).prod = 0 ↔ (w.map A).prod = 0) ∧
      (IsNilpotent ((w.map (fun a => lift (A a))).prod) ↔ IsNilpotent ((w.map A).prod)) := by
  dsimp only
  let lift : Matrix (Fin d) (Fin d) K →+* Module.End L (Fin d → L) :=
    Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp f.mapMatrix
  have inj : Function.Injective lift := Matrix.toLinAlgEquiv'.injective.comp (Matrix.map_injective f.injective)
  have eq : (w.map (fun a => lift (A a))).prod = lift ((w.map A).prod) := by
    rw [map_list_prod,List.map_map]
    rfl
  exact ⟨eq,eq ▸ map_eq_zero_iff lift inj,eq ▸ IsNilpotent.map_iff inj⟩

/-- Over every field, eventual joint nilpotence fails exactly when a genuine nonempty
word of length at most d² has a nonzero nonleading characteristic coefficient. -/
theorem short_spectral_word (A : ι → Matrix (Fin d) (Fin d) K) :
    (¬ ∃ N : ℕ, ∀ w : List ι, N ≤ w.length → (w.map A).prod = 0) ↔
      ∃ w : List ι, 0 < w.length ∧ w.length ≤ d^2 ∧
        ∃ j < d, (w.map A).prod.charpoly.coeff j ≠ 0 := by
  classical
  constructor
  · intro live
    let L := AlgebraicClosure K
    let f := algebraMap K L
    let lift : Matrix (Fin d) (Fin d) K →+* Module.End L (Fin d → L) :=
      Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp f.mapMatrix
    let F := fun a => lift (A a)
    have active : ¬ SimpleFactor.JointlyNilpotent F := by
      rintro ⟨N,hN⟩
      exact live ⟨N,fun w hw => (extend_word f A w).2.1.mp (hN w hw)⟩
    have small := SimpleFactor.short_witness_from_irreducibles (K := L) (α := ι)
      (V := Fin d → L) (fun W _ _ _ G _ irreducible nonzero => by
        obtain ⟨v,hv,positive⟩ := IrreducibleTrace.exists_trace_word G irreducible nonzero
        obtain ⟨u,hu,bound,signal⟩ := WordHorizon.short_endomorphism_word L G (LinearMap.trace L W)
          ⟨v,List.length_pos_iff.mpr hv,positive⟩
        exact ⟨u,hu,bound,fun nil => signal (LinearMap.isNilpotent_trace_of_isNilpotent nil).eq_zero⟩)
      F active
    obtain ⟨w,positive,bound,notnil⟩ := small
    refine ⟨w,positive,by simpa [L] using bound,(lower_coefficient_iff _).2 ?_⟩
    exact fun nil => notnil ((extend_word f A w).2.2.mpr nil)
  · rintro ⟨w,positive,_,hc⟩ ⟨N,hN⟩
    apply (lower_coefficient_iff _).1 hc
    refine ⟨N, ?_⟩
    let v := (List.replicate N w).flatten
    have length : v.length = N*w.length := by
      simp [v,List.length_flatten]
    have nv : N ≤ v.length := length ▸ Nat.le_mul_of_pos_right N positive
    have word : (v.map A).prod = (w.map A).prod^N := by
      simp [v,List.map_flatten,List.prod_flatten]
    exact word ▸ hN v nv



end SpectralCertificates.SpectralWords
