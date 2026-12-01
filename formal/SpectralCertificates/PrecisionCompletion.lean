import SpectralCertificates.PrecisionCardinality
import SpectralCertificates.ContextualObservation
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Topology.Instances.AddCircle

/-! The full-context precision tower of the actual image lattice, and sharp observation boundaries. -/
namespace SpectralCertificates.PrecisionCompletion

open PrecisionQuotient PrecisionCardinality

variable {R k : Type*} [CommRing R]

abbrev Level (L : Submodule R (k → R)) (I : Ideal R) (n : ℕ) := L ⧸ cut L (I ^ n)

/-- Forget finer precision on the same attained image. -/
def bond (L : Submodule R (k → R)) (I : Ideal R) {m n : ℕ} (h : m ≤ n) :
    Level L I n →ₗ[R] Level L I m :=
  Submodule.factor (fun _ hx i => Ideal.pow_le_pow_right h (hx i))

/-- The inverse limit with its coordinatewise linear structure. -/
def tower (L : Submodule R (k → R)) (I : Ideal R) : Submodule R (∀ n, Level L I n) where
  carrier := {z | ∀ {m n} (h : m ≤ n), bond L I h (z n) = z m}
  zero_mem' := by intro m n h; exact map_zero _
  add_mem' := by
    intro x y hx hy m n h
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx h) (hy h))
  smul_mem' := by
    intro a x hx m n h
    exact (map_smul _ a _).trans (congrArg (a • ·) (hx h))

/-- The canonical comparison sends an image vector to its class at every precision. -/
def record (L : Submodule R (k → R)) (I : Ideal R) : L →ₗ[R] tower L I :=
  (LinearMap.pi (fun n => (cut L (I^n)).mkQ)).codRestrict (tower L I) (by intro x m n h; rfl)

theorem record_injective (L : Submodule R (k → R)) (I : Ideal R) [IsHausdorff I R] :
    Function.Injective (record L I) := by
  intro x y h
  apply Subtype.ext
  funext i
  apply IsHausdorff.eq_iff_smodEq (I := I) |>.mpr
  intro n
  have q : (cut L (I^n)).mkQ x = (cut L (I^n)).mkQ y :=
    congrArg (fun z : tower L I => z.val n) h
  have mem := ((Submodule.Quotient.eq _).mp q) i
  simpa only [SModEq.sub_mem, ← Ideal.one_eq_top, smul_eq_mul, mul_one] using mem

/-- Scalar adic completeness realizes each coordinate. The Smith divisibility condition for
row i is already closed at level s i, so the reconstructed vector belongs to L itself. -/
theorem reconstruct_chart (L : Submodule R (k → R)) (π : R) (s : k → ℕ)
    [Fintype k] (C : Chart L π s) [IsAdicComplete (Ideal.span {π}) R] :
    Function.Bijective (record L (Ideal.span {π})) := by
  let I : Ideal R := Ideal.span {π}
  refine ⟨record_injective L I, ?_⟩
  intro z
  choose v hv using fun n => (cut L (I^n)).mkQ_surjective (z.val n)
  have hz : ∀ {m n} (h : m ≤ n), bond L I h (z.val n) = z.val m := z.property
  have close {m n} (h : m ≤ n) (i : k) : (v m).val i - (v n).val i ∈ I^m := by
    have eq : (cut L (I^m)).mkQ (v m) = (cut L (I^m)).mkQ (v n) := by
      change _ = bond L I h ((cut L (I^n)).mkQ (v n))
      rw [hv m, hv n, hz h]
    exact ((Submodule.Quotient.eq _).mp eq) i
  have converges (i : k) : ∃ x : R, ∀ n, (v n).val i - x ∈ I^n := by
    have h := IsPrecomplete.prec (I := I) (M := R) inferInstance (f := fun n => (v n).val i)
      (fun {m n} hmn => by
        simpa only [SModEq.sub_mem, ← Ideal.one_eq_top, smul_eq_mul, mul_one] using close hmn i)
    simpa only [SModEq.sub_mem, ← Ideal.one_eq_top, smul_eq_mul, mul_one] using h
  choose x hx using converges
  have actual : x ∈ L := by
    apply (C.diagonal x).2
    intro i
    let n := s i
    have congr := (chart_preserves_precision C.ambient (I^n) ((v n).val - x)).mp (fun j => hx j n) i
    have diff : π^(s i) ∣ (C.ambient (v n).val i - C.ambient x i) := by
      simpa only [I, n, map_sub, Pi.sub_apply, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using congr
    exact (dvd_iff_dvd_of_dvd_sub diff).mp ((C.diagonal _).mp (v n).property i)
  refine ⟨⟨x, actual⟩, Subtype.ext (funext fun n => ?_)⟩
  change (cut L (I^n)).mkQ ⟨x, actual⟩ = z.val n
  rw [← hv n]
  symm
  exact (Submodule.Quotient.eq _).mpr (fun i => hx i n)

/-- Over a complete DVR the canonical map of the original all-word detector image is
a linear isomorphism onto its compatible quotient families. -/
theorem reconstruct_image [IsDomain R] [IsDiscreteValuationRing R] [Fintype k]
    {d m ι : Type*} [Fintype d] (A : ι → Matrix d d R) (B : Matrix d m R)
    (b : Basis k R (DetectorLattice.lattice A B)) (π : R) (hπ : Irreducible π)
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    Function.Bijective (record (LinearMap.range (coordinates A B b)) (Ideal.span {π})) := by
  letI : IsAdicComplete (Ideal.span {π}) R := by
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
    infer_instance
  obtain ⟨s, ⟨C⟩⟩ := chart_exists _ π hπ (coordinates_full_rank A B b)
  exact reconstruct_chart _ π s C

/-- Projecting to a coarser precision commutes with one step of every original action. -/
theorem bond_step [Fintype k] {d m ι : Type*} [Fintype d]
    (A : ι → Matrix d d R) (B : Matrix d m R) (b : Basis k R (DetectorLattice.lattice A B))
    (I : Ideal R) (a : ι) {n t : ℕ} (h : n ≤ t) (z : Carrier A B b (I^t)) :
    bond (LinearMap.range (coordinates A B b)) I h (step A B b a (I^t) z) =
      step A B b a (I^n) (bond (LinearMap.range (coordinates A B b)) I h z) := by
  obtain ⟨x, rfl⟩ := encode_surjective A B b (I^t) z
  rw [← encode_step]
  exact encode_step A B b a (I^n) x

/-- In the CO.04 two-adic example the tower recovers O × 4O. The ambient point (0,1)
does not become a state, even though its scalar coordinates belong to O. -/
theorem padic_unsaturated_reconstruction :
    let L := LinearMap.range (anisotropicMatrix (2 : ℤ_[2])).mulVecLin
    Function.Bijective (record L (Ideal.span {(2 : ℤ_[2])})) ∧ ![0, 1] ∉ L := by
  let L := LinearMap.range (anisotropicMatrix (2 : ℤ_[2])).mulVecLin
  have image (z : Fin 2 → ℤ_[2]) : z ∈ L ↔ (2 : ℤ_[2])^2 ∣ z 1 := by
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x 1, ?_⟩
      simp [anisotropicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · rintro ⟨w, hw⟩
      refine ⟨![z 0, w, 0, 0], ?_⟩
      ext i
      fin_cases i <;> simp [anisotropicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hw]
  have chart : Chart L (2 : ℤ_[2]) ![0,2] := by
    refine ⟨LinearEquiv.refl _ _, fun z => ?_⟩
    rw [image]
    constructor
    · intro h i
      fin_cases i
      · simp
      · exact h
    · intro h
      exact h 1
  letI : IsAdicComplete (Ideal.span {(2 : ℤ_[2])}) ℤ_[2] := by
    have p : IsLocalRing.maximalIdeal ℤ_[2] = Ideal.span {(2 : ℤ_[2])} := by
      simpa using (PadicInt.maximalIdeal_eq_span_p (p := 2))
    rw [← p]
    infer_instance
  refine ⟨reconstruct_chart _ _ _ chart, ?_⟩
  intro h
  have divides : (2 : ℤ_[2])^2 ∣ 1 := (image _).mp h
  exact (PadicInt.irreducible_p (p := 2)).not_isUnit
    (isUnit_of_dvd_one ((dvd_pow_self (2 : ℤ_[2]) (by decide : 2 ≠ 0)).trans divides))

/-- On a compact state space, compatibility and closed, attained observation fibers
give an actual state with the entire prescribed family of observations. -/
theorem compact_closed_fibers {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {Q : ℕ → Type*} (observe : ∀ n, X → Q n) (forget : ∀ n, Q (n+1) → Q n)
    (transfers : ∀ n x, forget n (observe (n+1) x) = observe n x)
    (onto : ∀ n, Function.Surjective (observe n))
    (closed : ∀ n q, IsClosed {x | observe n x = q})
    (z : ∀ n, Q n) (hz : ∀ n, forget n (z (n+1)) = z n) :
    ∃ x, ∀ n, observe n x = z n := by
  let fibers (n : ℕ) : Set X := {x | observe n x = z n}
  have nested (n : ℕ) : fibers (n+1) ⊆ fibers n := by
    intro x hx
    exact (transfers n x).symm.trans ((congrArg (forget n) hx).trans (hz n))
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed fibers
    nested (fun n => onto n (z n)) (closed 0 _).isCompact (fun n => closed n _)
  exact ⟨x, Set.mem_iInter.mp hx⟩

/-- The behavioral quotient forgets precisely the states with equal observations at all levels. -/
def behaviorMap {X : Type*} {Q : ℕ → Type*} (observe : ∀ n, X → Q n)
    (forget : ∀ n, Q (n+1) → Q n) (transfers : ∀ n x, forget n (observe (n+1) x) = observe n x) :
    Quotient (Setoid.ker (fun x n => observe n x)) → {z : ∀ n, Q n // ∀ n, forget n (z (n+1)) = z n} :=
  Quotient.lift (fun x => ⟨fun n => observe n x, fun n => transfers n x⟩)
    (fun _ _ h => Subtype.ext h)

/-- With the quotient and product-subspace topologies, continuous observations onto Hausdorff
levels of a compact source identify the exact behavioral quotient homeomorphically with its tower. -/
theorem compact_observation_quotient {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {Q : ℕ → Type*} [∀ n, TopologicalSpace (Q n)] [∀ n, T2Space (Q n)]
    (observe : ∀ n, X → Q n) (forget : ∀ n, Q (n+1) → Q n)
    (transfers : ∀ n x, forget n (observe (n+1) x) = observe n x)
    (onto : ∀ n, Function.Surjective (observe n)) (hc : ∀ n, Continuous (observe n)) :
    IsHomeomorph (behaviorMap observe forget transfers) := by
  apply isHomeomorph_iff_continuous_bijective.mpr
  constructor
  · apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact (continuous_pi hc).subtype_mk _
  · constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro a b h
      exact Quotient.sound (congrArg Subtype.val h)
    · intro z
      obtain ⟨x, hx⟩ := compact_closed_fibers observe forget transfers onto
        (fun n q => (isClosed_singleton (x := q)).preimage (hc n)) z.val z.property
      exact ⟨Quotient.mk _ x, Subtype.ext (funext hx)⟩

/-- Every binary stream is finitely approximable by streams eventually equal to zero.
It is representable at all horizons by a *single* such stream exactly when it too eventually vanishes. -/
theorem eventually_zero_boundary (target : ℕ → Bool) :
    (∀ n, ∃ u : {s : ℕ → Bool // ∃ N, ∀ i ≥ N, s i = false}, ∀ i < n, u.val i = target i) ∧
    ((∃ u : {s : ℕ → Bool // ∃ N, ∀ i ≥ N, s i = false}, ∀ n, ∀ i < n, u.val i = target i) ↔
      ∃ N, ∀ i ≥ N, target i = false) := by
  constructor
  · intro n
    refine ⟨⟨fun i => if i < n then target i else false, n, fun i hi => if_neg (not_lt.mpr hi)⟩, ?_⟩
    intro i hi
    exact if_pos hi
  · constructor
    · rintro ⟨u, hu⟩
      have eq : u.val = target := funext fun i => hu (i+1) i (Nat.lt_succ_self i)
      exact eq ▸ u.property
    · intro ht
      exact ⟨⟨target, ht⟩, fun _ _ _ => rfl⟩

example : ¬ ∃ u : {s : ℕ → Bool // ∃ N, ∀ i ≥ N, s i = false}, ∀ n, ∀ i < n, u.val i = true := by
  intro h
  obtain ⟨N, hN⟩ := (eventually_zero_boundary (fun _ => true)).2.mp h
  exact Bool.noConfusion (hN N le_rfl)

abbrev Circle := AddCircle (1 : ℝ)

/-- Half-open coordinate of a point on the genuine compact circle. -/
noncomputable def phase (z : Circle) : ℝ := ((AddCircle.equivIco (1 : ℝ) 0) z).val

private theorem phase_bounds (z : Circle) : 0 ≤ phase z ∧ phase z < 1 := by
  simpa only [phase, zero_add, Set.mem_Ico] using ((AddCircle.equivIco (1 : ℝ) 0) z).property

private theorem phase_of_real {r : ℝ} (h : 0 ≤ r ∧ r < 1) : phase (r : Circle) = r := by
  let y : Set.Ico (0:ℝ) (0+1) := ⟨r, by simpa using h⟩
  exact congrArg Subtype.val ((AddCircle.equivIco (1 : ℝ) 0).apply_symm_apply y)

private theorem phase_double (z : Circle) (h : 1/2 ≤ phase z) : phase (z+z) = 2*phase z-1 := by
  have mk : ((phase z : ℝ) : Circle) = z := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply z
  have lift : ((2*phase z-1 : ℝ) : Circle) = z+z := by
    calc
      ((2*phase z-1 : ℝ) : Circle) =
          ((phase z : ℝ) : Circle) + ((phase z : ℝ) : Circle) - ((1 : ℝ) : Circle) :=
        congrArg (fun r : ℝ => (r : Circle)) (show 2*phase z-1 = phase z + phase z - 1 by ring)
      _ = z+z := by rw [show ((1 : ℝ) : Circle) = 0 from AddCircle.coe_period _, sub_zero, mk]
  rw [← lift]
  apply phase_of_real
  have hi := (phase_bounds z).2
  constructor <;> linarith

/-- Points whose first n binary half-circle observations under doubling are all one. -/
def onesCell : ℕ → Set Circle
  | 0 => Set.univ
  | n+1 => {z | 1/2 ≤ phase z} ∩ (fun z => z+z) ⁻¹' onesCell n

theorem doubling_cell (n : ℕ) (z : Circle) : z ∈ onesCell n ↔ 1 - (1/2 : ℝ)^n ≤ phase z := by
  induction n generalizing z with
  | zero => simp [onesCell, (phase_bounds z).1]
  | succ n ih =>
    change (1/2 ≤ phase z ∧ z+z ∈ onesCell n) ↔ _
    rw [ih, pow_succ]
    have hsmall : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor
    · rintro ⟨hh, hn⟩
      rw [phase_double z hh] at hn
      linarith
    · intro h
      have hh : 1/2 ≤ phase z := by linarith
      refine ⟨hh, ?_⟩
      rw [phase_double z hh]
      linarith

/-- Doubling on the compact circle realizes every finite all-one prefix. The nested
half-open cells miss their common limit, and the high half-circle detector fiber is not closed. -/
theorem half_open_circle_boundary :
    (∀ n, (onesCell n).Nonempty) ∧ (⋂ n, onesCell n) = ∅ ∧ ¬ IsClosed {z : Circle | 1/2 ≤ phase z} := by
  have inhabited (n : ℕ) : (onesCell n).Nonempty := by
    let r := 1 - (1/2 : ℝ)^n
    have small : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have pos : 0 < (1/2 : ℝ)^n := pow_pos (by norm_num) n
    refine ⟨(r : Circle), (doubling_cell n _).2 ?_⟩
    rw [phase_of_real (r := r) ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩]
  have empty : (⋂ n, onesCell n) = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr (phase_bounds z).2) (by norm_num : (1/2 : ℝ) < 1)
    have bad := (doubling_cell n z).mp (Set.mem_iInter.mp hz n)
    linarith
  refine ⟨inhabited, empty, ?_⟩
  intro hc
  have closed : ∀ n, IsClosed (onesCell n) := by
    intro n
    induction n with
    | zero => exact isClosed_univ
    | succ n ih => exact hc.inter (ih.preimage (continuous_id.add continuous_id))
  have nested : ∀ n, onesCell (n+1) ⊆ onesCell n := by
    intro n z hz
    apply (doubling_cell n z).2
    have hh := (doubling_cell (n+1) z).1 hz
    rw [pow_succ] at hh
    have pos : 0 ≤ (1/2 : ℝ)^n := pow_nonneg (by norm_num) n
    linarith
  have somePoint := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed onesCell
    nested inhabited (closed 0).isCompact closed
  simp only [empty, Set.not_nonempty_empty] at somePoint

open scoped Topology
open Filter

/-- The semantic quotient maps injectively into the inverse limit even without
compactness. A compatible family is realized exactly when its fibers intersect. -/
theorem tower_image {X : Type*} {Q : ℕ → Type*} (observe : ∀ n, X → Q n)
    (forget : ∀ n, Q (n+1) → Q n) (transfers : ∀ n x, forget n (observe (n+1) x) = observe n x) :
    Function.Injective (behaviorMap observe forget transfers) ∧
      ∀ z, z ∈ Set.range (behaviorMap observe forget transfers) ↔
        (⋂ n, {x : X | observe n x = z.val n}).Nonempty := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    exact fun _ _ eq => Quotient.sound (congrArg Subtype.val eq)
  · intro z
    constructor
    · rintro ⟨a,rfl⟩
      induction a using Quotient.inductionOn with
      | _ x => exact ⟨x,Set.mem_iInter.mpr fun _ => rfl⟩
    · rintro ⟨x,hx⟩
      exact ⟨Quotient.mk _ x,Subtype.ext (funext (Set.mem_iInter.mp hx))⟩

/-- Every compatible sequence is a limit of *actual states*: a representative at
depth n agrees at all shallower levels. Density needs no compactness or continuity. -/
theorem tower_dense {X : Type*} {Q : ℕ → Type*} [∀ n, TopologicalSpace (Q n)]
    (observe : ∀ n, X → Q n) (forget : ∀ n, Q (n+1) → Q n)
    (transfers : ∀ n x, forget n (observe (n+1) x) = observe n x)
    (onto : ∀ n, Function.Surjective (observe n)) :
    DenseRange (behaviorMap observe forget transfers) := by
  intro z
  choose x hx using fun n => onto n (z.val n)
  have downward (s : X) (i n : ℕ) (h : i ≤ n) (eq : observe n s = z.val n) :
      observe i s = z.val i := by
    induction h with
    | refl => exact eq
    | step _ ih =>
      apply ih
      rw [← transfers _ s,eq,z.property]
  let point (n : ℕ) := behaviorMap observe forget transfers (Quotient.mk _ (x n))
  have cv : Tendsto point atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (downward (x n) i n hn (hx n)).symm
  exact mem_closure_of_tendsto cv (Eventually.of_forall fun n => ⟨Quotient.mk _ (x n),rfl⟩)


open Observation

def horizonRelation {A X Y : Type*} (T : A → X → X) (q : X → Y) (n : ℕ) : Setoid X where
  r := PrefixEq T q n
  iseqv := ⟨fun _ _ _ => rfl, fun h w hw => (h w hw).symm, fun h k w hw => (h w hw).trans (k w hw)⟩

private theorem factor_onto {X : Type*} {r s : Setoid X} (h : r ≤ s) :
    Function.Surjective (Setoid.map_of_le h) := by
  intro z
  induction z using Quotient.inductionOn with
  | _ x => exact ⟨Quotient.mk r x,rfl⟩

/-- N attained behaviors and r₀ present outputs imply exactness at depth N−r₀.
Neither the state space nor the action alphabet needs to be finite. -/
theorem finite_index_horizon {A X Y : Type*} (T : A → X → X) (q : X → Y)
    [Finite (Set.range (behavior T q))] :
    ∀ x y, PrefixEq T q (Nat.card (Set.range (behavior T q)) - Nat.card (Set.range q)) x y ↔
      Equivalent T q x y := by
  classical
  let E := Setoid.ker (behavior T q)
  let R := horizonRelation T q
  letI : Finite (Quotient E) := Finite.of_equiv _ (Setoid.quotientKerEquivRange _).symm
  have lefull (n : ℕ) : E ≤ R n := fun x y h w _ => congrFun h w
  letI (n : ℕ) : Finite (Quotient (R n)) := Finite.of_surjective _ (factor_onto (lefull n))
  let count (n : ℕ) := Nat.card (Quotient (R n))
  let N := Nat.card (Set.range (behavior T q))
  let r₀ := Nat.card (Set.range q)
  have upper (n : ℕ) : count n ≤ N := by
    have le := Nat.card_le_card_of_surjective _ (factor_onto (lefull n))
    exact le.trans_eq (Nat.card_congr (Setoid.quotientKerEquivRange _))
  have atZero : R 0 = Setoid.ker q := by
    ext x y
    constructor
    · intro h
      exact h [] (by simp)
    · intro h w hw
      have hw0 : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      exact hw0 ▸ h
  have start : count 0 = r₀ := by
    change Nat.card (Quotient (R 0)) = _
    rw [atZero]
    exact Nat.card_congr (Setoid.quotientKerEquivRange _)
  change ∀ x y, PrefixEq T q (N-r₀) x y ↔ Equivalent T q x y
  by_contra noExact
  have grow (n : ℕ) (hn : n ≤ N-r₀) : count n < count (n+1) := by
    apply lt_of_not_ge
    intro back
    have step : R (n+1) ≤ R n := fun _ _ => prefix_mono T q (Nat.le_succ n)
    have inj := ((factor_onto step).bijective_of_nat_card_le back).1
    have plateau : ∀ x y, PrefixEq T q n x y ↔ PrefixEq T q (n+1) x y := by
      intro x y
      refine ⟨fun h => ?_, prefix_mono T q (Nat.le_succ n)⟩
      exact Quotient.exact (inj (a₁ := Quotient.mk (R (n+1)) x)
        (a₂ := Quotient.mk (R (n+1)) y) (Quotient.sound (s := R n) h))
    apply noExact
    intro x y
    exact ⟨fun h => (plateau_exact T q n plateau x y).mp (prefix_mono T q hn h),fun h w _ => h w⟩
  have lower (n : ℕ) (hn : n ≤ N-r₀+1) : r₀+n ≤ count n := by
    induction n with
    | zero => omega
    | succ n ih =>
      have prev := ih (by omega)
      have inc := grow n (by omega)
      omega
  have lo := lower (N-r₀+1) le_rfl
  have hi := upper (N-r₀+1)
  have initial := upper 0
  omega

/-- For finite actions and outputs, a finite exact horizon is equivalent to a
finite attained behavior space. The input states may form an arbitrary type. -/
theorem finite_behavior_iff_horizon {A X Y : Type*} [Finite A] [Finite Y]
    (T : A → X → X) (q : X → Y) :
    Finite (Set.range (behavior T q)) ↔
      ∃ n, ∀ x y, PrefixEq T q n x y ↔ Equivalent T q x y := by
  constructor
  · intro h
    letI := h
    exact ⟨_,finite_index_horizon T q⟩
  · rintro ⟨n,exactAt⟩
    let W := {w : List A // w.length ≤ n}
    letI : Finite W := (List.finite_length_le A n).to_subtype
    let f (b : Set.range (behavior T q)) (w : W) := b.val w.val
    apply Finite.of_injective f
    rintro ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩ h
    apply Subtype.ext
    apply funext
    apply (exactAt x y).mp
    exact fun w hw => congrFun h ⟨w,hw⟩

/-- Horizon classes are finite for finite actions and outputs. Their compatible
equality at every depth is precisely full behavior; one letter consumes one level. -/
theorem horizon_classes {A X Y : Type*} [Finite A] [Finite Y]
    (T : A → X → X) (q : X → Y) :
    (∀ n, Finite (Quotient (horizonRelation T q n))) ∧
    (∀ x y, (∀ n, Quotient.mk (horizonRelation T q n) x = Quotient.mk (horizonRelation T q n) y) ↔
      Equivalent T q x y) ∧
    (∀ a n, ∃ step : Quotient (horizonRelation T q (n+1)) → Quotient (horizonRelation T q n),
      ∀ x, step (Quotient.mk _ x) = Quotient.mk _ (T a x)) := by
  constructor
  · intro n
    let W := {w : List A // w.length ≤ n}
    letI : Finite W := (List.finite_length_le A n).to_subtype
    let f : Quotient (horizonRelation T q n) → (W → Y) := Quotient.lift
      (fun x w => behavior T q x w.val) (fun _ _ h => funext fun w => h w.val w.property)
    apply Finite.of_injective f
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun _ _ eq => Quotient.sound (fun w hw => congrFun eq ⟨w,hw⟩)
  constructor
  · intro x y
    refine ⟨fun h w => (Quotient.exact (h w.length)) w le_rfl,
      fun h _ => Quotient.sound (fun w _ => h w)⟩
  · intro a n
    exact ⟨Quotient.map (T a) (fun {x y} h => ((prefix_succ T q n x y).mp h).2 a),
      fun _ => rfl⟩

/-- Forget the last step of observation while keeping the same actual state. -/
def horizonBond {A X Y : Type*} (T : A → X → X) (q : X → Y) (n : ℕ) :
    Quotient (horizonRelation T q (n+1)) → Quotient (horizonRelation T q n) :=
  Setoid.map_of_le (fun _ _ => prefix_mono T q (Nat.le_succ n))

/-- For the actual word-horizon partitions of a compact source, continuous
context outputs into a Hausdorff space realize every compatible family.
Closedness follows by intersecting the original word fibers. -/
theorem contextual_reconstruction {A X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (T : A → X → X) (q : X → Y)
    (continuousWords : ∀ w, Continuous (fun x => behavior T q x w))
    (z : ∀ n, Quotient (horizonRelation T q n))
    (compatible : ∀ n, horizonBond T q n (z (n+1)) = z n) :
    ∃ x, ∀ n, Quotient.mk (horizonRelation T q n) x = z n := by
  refine compact_closed_fibers (fun n => Quotient.mk (horizonRelation T q n))
    (horizonBond T q) (fun _ _ => rfl) (fun _ => Quotient.mk_surjective) ?_ z compatible
  intro n b
  induction b using Quotient.inductionOn with
  | _ y =>
    have eq : {x | Quotient.mk (horizonRelation T q n) x = Quotient.mk _ y} =
        ⋂ w : {w : List A // w.length ≤ n}, {x | behavior T q x w.val = behavior T q y w.val} := by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_iInter,Quotient.eq]
      exact ⟨fun h w => h w.val w.property,fun h w hw => h ⟨w,hw⟩⟩
    rw [eq]
    exact isClosed_iInter fun w => isClosed_eq (continuousWords w.val) continuous_const


open Observation Set Filter
open scoped Topology

section CompactCriterion

variable {S A Y : Type*} (T : A → S → S) (o : S → Y)

/-- A single positive observation margin, shared by every future word. -/
def UniformMargin [PseudoMetricSpace S] : Prop :=
  ∃ δ > (0 : ℝ), ∀ x y : S, dist x y < δ → Equivalent T o x y

theorem finite_behavior_of_margin [PseudoMetricSpace S] [CompactSpace S] (margin : UniformMargin T o) :
    (Set.range (behavior T o)).Finite := by
  obtain ⟨δ,hδ,h⟩ := margin
  obtain ⟨centers, _, finite, cover⟩ := finite_cover_balls_of_compact (isCompact_univ : IsCompact (Set.univ : Set S)) hδ
  apply (finite.image (behavior T o)).subset
  rintro f ⟨x,rfl⟩
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ x))
  obtain ⟨hc', near⟩ := Set.mem_iUnion.mp hc
  exact ⟨c, hc', ((equivalent_iff_behavior_eq T o x c).1 (h x c near)).symm⟩

/-- On a compact source, continuous individual context observations yield a
finite behavioral quotient exactly when one metric margin protects all words.
A T1 output space suffices, in particular a finite discrete output space. -/
theorem finite_behavior_iff_margin [PseudoMetricSpace S] [CompactSpace S]
    [TopologicalSpace Y] [T1Space Y] (hc : ∀ w, Continuous (fun x => behavior T o x w)) :
    (Set.range (behavior T o)).Finite ↔ UniformMargin T o := by
  refine ⟨?_, finite_behavior_of_margin T o⟩
  intro hf
  let B := Set.range (behavior T o)
  letI : Finite B := hf.to_subtype
  let encode : S → B := fun x => ⟨behavior T o x, x, rfl⟩
  have continuous : Continuous encode := (continuous_pi hc).subtype_mk _
  let cells := fun b : B => encode ⁻¹' {b}
  have opened (b : B) : IsOpen (cells b) := (isOpen_discrete ({b} : Set B)).preimage continuous
  have cover : (Set.univ : Set S) ⊆ ⋃ b, cells b := fun x _ => Set.mem_iUnion.mpr ⟨encode x,rfl⟩
  obtain ⟨δ,hδ,hδcells⟩ := lebesgue_number_lemma_of_metric isCompact_univ opened cover
  refine ⟨δ,hδ,?_⟩
  intro x y close
  obtain ⟨b,whole⟩ := hδcells x (Set.mem_univ _)
  have hx : encode x = b := whole (Metric.mem_ball_self hδ)
  have hy : encode y = b := whole (Metric.mem_ball.mpr ((dist_comm y x) ▸ close))
  exact (equivalent_iff_behavior_eq T o x y).2 (congrArg Subtype.val (hx.trans hy.symm))

end CompactCriterion

section BehaviorDistance

variable {S A Y : Type*}

/-- Coordinate n contains every observation at word length exactly n, including
the empty word at coordinate zero. -/
def observationsAtLength (f : List A → Y) (n : ℕ) (w : {w : List A // w.length = n}) : Y := f w.val

private theorem length_record_injective : Function.Injective (@observationsAtLength A Y) := by
  intro f g h
  funext w
  exact congrFun (congrFun h w.length) ⟨w,rfl⟩

noncomputable def behaviorDistance (T : A → S → S) (o : S → Y) (x y : S) : ℝ :=
  PiNat.dist.dist (observationsAtLength (behavior T o x)) (observationsAtLength (behavior T o y))

variable (T : A → S → S) (o : S → Y)

theorem behaviorDistance_zero_iff (x y : S) :
    behaviorDistance T o x y = 0 ↔ Equivalent T o x y := by
  rw [equivalent_iff_behavior_eq]
  constructor
  · intro h
    exact length_record_injective (PiNat.eq_of_dist_eq_zero _ _ h)
  · intro h
    unfold behaviorDistance
    rw [h, PiNat.dist_self]

theorem behaviorDistance_ultra (x y z : S) :
    behaviorDistance T o x z ≤ max (behaviorDistance T o x y) (behaviorDistance T o y z) :=
  PiNat.dist_triangle_nonarch _ _ _

/-- This pseudometric is defined independently of any metric initially specified
on source states. It measures distinctions made by the protected observer. -/
noncomputable def behavioralPseudoMetric : PseudoMetricSpace S where
  dist := behaviorDistance T o
  dist_self x := PiNat.dist_self _
  dist_comm x y := PiNat.dist_comm _ _
  dist_triangle x y z := PiNat.dist_triangle _ _ _

/-- The attained CO.01 behavior range carries the corresponding genuine metric. -/
noncomputable def behaviorRangeMetric : MetricSpace (Set.range (behavior T o)) where
  dist x y := PiNat.dist.dist (observationsAtLength x.val) (observationsAtLength y.val)
  dist_self x := PiNat.dist_self _
  dist_comm x y := PiNat.dist_comm _ _
  dist_triangle x y z := PiNat.dist_triangle _ _ _
  eq_of_dist_eq_zero h := Subtype.ext (length_record_injective (PiNat.eq_of_dist_eq_zero _ _ h))


theorem behavioral_ultrametric : @IsUltrametricDist S (behavioralPseudoMetric T o).toDist :=
  @IsUltrametricDist.mk S (behavioralPseudoMetric T o).toDist (behaviorDistance_ultra T o)

theorem range_ultrametric :
    @IsUltrametricDist (Set.range (behavior T o)) (behaviorRangeMetric T o).toPseudoMetricSpace.toDist :=
  @IsUltrametricDist.mk _ (behaviorRangeMetric T o).toPseudoMetricSpace.toDist
    (fun _ _ _ => PiNat.dist_triangle_nonarch _ _ _)

theorem range_distance (x y : S) :
    @dist _ (behaviorRangeMetric T o).toPseudoMetricSpace.toDist
      ⟨behavior T o x,x,rfl⟩ ⟨behavior T o y,y,rfl⟩ = behaviorDistance T o x y := rfl


theorem prefix_iff_distance_le (n : ℕ) (x y : S) :
    PrefixEq T o n x y ↔ behaviorDistance T o x y ≤ (1 / 2 : ℝ) ^ (n+1) := by
  change _ ↔ PiNat.dist.dist (observationsAtLength (behavior T o x)) (observationsAtLength (behavior T o y)) ≤ _
  rw [← PiNat.mem_cylinder_iff_dist_le]
  constructor
  · intro h i hi
    funext w
    exact h w.val (w.property.trans_le (by omega))
  · intro h w hw
    exact congrFun (h w.length (by omega)) ⟨w,rfl⟩

theorem prefix_iff_distance_lt (n : ℕ) (x y : S) :
    PrefixEq T o n x y ↔ behaviorDistance T o x y < (1 / 2 : ℝ) ^ n := by
  constructor
  · intro h
    apply ((prefix_iff_distance_le T o n x y).1 h).trans_lt
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  · intro h w hw
    exact congrFun (PiNat.apply_eq_of_dist_lt h hw) ⟨w,rfl⟩

/-- A positive distance has the exact weight of an attained shortest distinguishing
word. Every strictly shorter word produces equal observations. -/
theorem first_distinguishing_word {x y : S} (different : ¬ Equivalent T o x y) :
    ∃ w : List A, behavior T o x w ≠ behavior T o y w ∧
      (∀ u : List A, u.length < w.length → behavior T o x u = behavior T o y u) ∧
      behaviorDistance T o x y = (1/2 : ℝ) ^ w.length := by
  classical
  let fx := observationsAtLength (behavior T o x)
  let fy := observationsAtLength (behavior T o y)
  have ne : fx ≠ fy := fun h => different ((equivalent_iff_behavior_eq T o x y).2 (length_record_injective h))
  let m := PiNat.firstDiff fx fy
  have diff := PiNat.apply_firstDiff_ne ne
  obtain ⟨w,hw⟩ : ∃ w : {w : List A // w.length = m}, fx m w ≠ fy m w := by
    by_contra! same
    exact diff (funext same)
  refine ⟨w.val, hw, ?_, ?_⟩
  · intro u hu
    have before : u.length < m := hu.trans_eq w.property
    exact congrFun (PiNat.apply_eq_of_lt_firstDiff (x := fx) (y := fy) before) ⟨u,rfl⟩
  · rw [w.property]
    exact PiNat.dist_eq_of_ne ne

/-- Convergence of behavioral distance to zero is exactly eventual agreement at
every fixed observation horizon. The filter and the index set are arbitrary. -/
theorem behavior_convergence_iff {ι : Type*} (l : Filter ι) (u : ι → S) (x : S) :
    Tendsto (fun i => behaviorDistance T o (u i) x) l (𝓝 0) ↔
      ∀ n : ℕ, ∀ᶠ i in l, PrefixEq T o n (u i) x := by
  constructor
  · intro h n
    have eventually := (tendsto_order.mp h).2 ((1/2 : ℝ)^n) (by positivity)
    exact eventually.mono fun i h' => (prefix_iff_distance_lt T o n _ _).2 h'
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1/2 : ℝ) < 1 by norm_num)
    filter_upwards [h n] with i hi
    have nonneg : 0 ≤ behaviorDistance T o (u i) x := PiNat.dist_nonneg _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg nonneg]
    exact ((prefix_iff_distance_lt T o n _ _).1 hi).trans hn


/-- Equivalent states have infinite distinguishing depth. Depth zero belongs to
states distinguished by their current observation. -/
noncomputable def distinguishingDepth (x y : S) : WithTop ℕ := by
  classical
  exact if Equivalent T o x y then ⊤ else
    WithTop.some (PiNat.firstDiff (observationsAtLength (behavior T o x)) (observationsAtLength (behavior T o y)))

theorem depth_top_iff (x y : S) : distinguishingDepth T o x y = ⊤ ↔ Equivalent T o x y := by
  classical
  by_cases h : Equivalent T o x y <;> simp [distinguishingDepth,h]

theorem prefix_iff_lt_depth (n : ℕ) (x y : S) : PrefixEq T o n x y ↔ WithTop.some n < distinguishingDepth T o x y := by
  classical
  by_cases h : Equivalent T o x y
  · exact ⟨fun _ => by simp [distinguishingDepth,h], fun _ w _ => h w⟩
  let fx := observationsAtLength (behavior T o x)
  let fy := observationsAtLength (behavior T o y)
  have ne : fx ≠ fy := fun e => h ((equivalent_iff_behavior_eq T o x y).2 (length_record_injective e))
  simp only [distinguishingDepth,if_neg h]
  rw [show (WithTop.some n < WithTop.some (PiNat.firstDiff fx fy)) ↔ n < PiNat.firstDiff fx fy from WithTop.coe_lt_coe]
  change PrefixEq T o n x y ↔ n < PiNat.firstDiff fx fy
  constructor
  · intro pref
    by_contra! no
    apply PiNat.apply_firstDiff_ne ne
    funext w
    exact pref w.val (w.property.trans_le no)
  · intro deep w hw
    exact congrFun (PiNat.apply_eq_of_lt_firstDiff (x := fx) (y := fy) (hw.trans_lt deep)) ⟨w,rfl⟩

theorem stream_spike_distance (n : ℕ) :
    behaviorDistance (@streamStep Bool) streamHead (fun _ => false) (fun i => decide (i=n)) =
      (1/2 : ℝ)^n := by
  let x : ℕ → Bool := fun _ => false
  let y : ℕ → Bool := fun i => decide (i=n)
  have ne : ¬Equivalent streamStep streamHead x y := by
    intro h
    have eq := congrFun ((stream_equivalent_iff x y).1 h) n
    simp [x,y] at eq
  obtain ⟨w,diff,_,distance⟩ := first_distinguishing_word streamStep streamHead ne
  have len : w.length = n := by
    by_contra h
    simp [stream_behavior,x,y,h] at diff
  exact distance.trans (congrArg (fun k : ℕ => (1 / 2 : ℝ)^k) len)



/-- The one-bit stream observer is continuous on the compact product space in
every context, while its attained all-future behavior range is infinite. -/
theorem compact_stream_obstruction :
    CompactSpace (ℕ → Bool) ∧
    (∀ w : List Unit, Continuous (fun x : ℕ → Bool => behavior streamStep streamHead x w)) ∧
    (Set.range (behavior (@streamStep Bool) streamHead)).Infinite := by
  refine ⟨inferInstance, fun w => ?_, ?_⟩
  · simpa only [stream_behavior] using (continuous_apply w.length : Continuous (fun x : ℕ → Bool => x w.length))
  · let spike := fun (n k : ℕ) => decide (k=n)
    have inj : Function.Injective (fun n => behavior streamStep streamHead (spike n)) := by
      intro m n h
      have eq := congrFun h (List.replicate m ())
      by_contra ne
      simp [stream_behavior,spike,ne] at eq
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩
    exact ⟨spike n,rfl⟩


end BehaviorDistance

section Threshold

abbrev ClosedInterval := Set.Icc (0 : ℝ) 1

def identityAction (_ : Unit) (x : ClosedInterval) := x

noncomputable def halfThreshold (x : ClosedInterval) : Bool := decide ((1/2 : ℝ) ≤ x.val)

private theorem threshold_at_word (x : ClosedInterval) (w : List Unit) :
    behavior identityAction halfThreshold x w = halfThreshold x := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The compact interval with identity dynamics has exactly two threshold
behaviors. Arbitrarily close states on opposite sides of one half establish
both lack of a uniform protection radius and discontinuity of the detector. -/
theorem closed_interval_threshold :
    Nat.card (Set.range (behavior identityAction halfThreshold)) = 2 ∧
      ¬UniformMargin identityAction halfThreshold ∧ ¬Continuous halfThreshold := by
  classical
  let B := Set.range (behavior identityAction halfThreshold)
  let value : B → Bool := fun f => f.val []
  have inj : Function.Injective value := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
    apply Subtype.ext
    funext w
    simpa only [threshold_at_word] using (show halfThreshold x = halfThreshold y from h)
  have onto : Function.Surjective value := by
    intro b
    cases b with
    | false =>
      let x : ClosedInterval := ⟨0, by constructor <;> norm_num⟩
      refine ⟨⟨behavior identityAction halfThreshold x, x,rfl⟩, ?_⟩
      change halfThreshold x = false
      norm_num [halfThreshold,x]
    | true =>
      let x : ClosedInterval := ⟨1, by constructor <;> norm_num⟩
      refine ⟨⟨behavior identityAction halfThreshold x, x,rfl⟩, ?_⟩
      change halfThreshold x = true
      norm_num [halfThreshold,x]
  have card : Nat.card B = 2 := (Nat.card_congr (Equiv.ofBijective value ⟨inj,onto⟩)).trans (by simp)
  have noMargin : ¬UniformMargin identityAction halfThreshold := by
    rintro ⟨δ,hδ,same⟩
    let e := min (δ/2) (1/4)
    have ep : 0 < e := lt_min (by linarith) (by norm_num)
    have es : e ≤ 1/4 := min_le_right _ _
    have ed : e < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    let x : ClosedInterval := ⟨1/2-e, by constructor <;> linarith⟩
    let y : ClosedInterval := ⟨1/2, by constructor <;> norm_num⟩
    have close : dist x y < δ := by
      change |(1/2-e)-(1/2 : ℝ)| < δ
      rw [abs_of_nonpos (by linarith)]
      linarith
    have bad := same x y close []
    change halfThreshold x = halfThreshold y at bad
    have left : ¬ (1/2 : ℝ) ≤ x.val := by change ¬ _ ≤ 1/2-e; linarith
    have right : (1/2 : ℝ) ≤ y.val := le_rfl
    have nox : halfThreshold x = false := decide_eq_false left
    have yesy : halfThreshold y = true := decide_eq_true right
    rw [nox, yesy] at bad
    contradiction
  refine ⟨card,noMargin,?_⟩
  intro hc
  letI : Finite B := Finite.of_injective value inj
  apply noMargin
  apply (finite_behavior_iff_margin identityAction halfThreshold (fun w => by
    simpa only [threshold_at_word] using hc)).1
  exact Set.toFinite B

end Threshold

end SpectralCertificates.PrecisionCompletion
