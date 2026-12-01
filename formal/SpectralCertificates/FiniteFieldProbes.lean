import SpectralCertificates.ValuedSeparation

/-! Linearized interpolation for shared probes over a finite field. -/

namespace SpectralCertificates.FiniteFieldProbes

open Polynomial
open scoped BigOperators Polynomial
noncomputable section

variable (F : Type*) [Field F] [Fintype F]
variable {E : Type*} [Field E] [Algebra F E] {k : Nat}

/-- The linearized polynomial with the given k coefficient slots. -/
def polynomial (c : Fin k → E) : E[X] :=
  ∑ i, monomial (Fintype.card F ^ i.val) (c i)

/-- Its value is an F-linear function on the extension. -/
def evaluation (c : Fin k → E) : E →ₗ[F] E :=
  ∑ j, c j • ((FiniteField.frobeniusAlgHom F E) ^ j.val).toLinearMap

theorem evaluation_apply (c : Fin k → E) (x : E) :
    evaluation F c x = ∑ i, c i * x ^ (Fintype.card F ^ i.val) := by
  simp only [evaluation, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    AlgHom.toLinearMap_apply, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

private theorem polynomial_eval (c : Fin k → E) (x : E) :
    (polynomial F c).eval x = evaluation F c x := by
  simp [polynomial, eval_finset_sum, evaluation_apply]

omit [Algebra F E] in
private theorem coefficient (c : Fin k → E) (i : Fin k) :
    (polynomial F c).coeff (Fintype.card F ^ i.val) = c i := by
  classical
  unfold polynomial
  rw [finset_sum_coeff, Finset.sum_eq_single i]
  · exact coeff_monomial_same _ _
  · intro j _ hji
    exact coeff_monomial_of_ne _ (fun h => hji (Fin.ext
      (Nat.pow_right_injective (Fintype.one_lt_card (α := F)) h)))
  · simp

omit [Algebra F E] in
theorem natDegree_bound (c : Fin k → E) :
    (polynomial F c).natDegree ≤ Fintype.card F ^ (k - 1) := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_monomial_le _).trans (Nat.pow_le_pow_right Fintype.card_pos ?_)
  have := i.isLt
  omega

/-- Vanishing on k independent inputs forces all k extension coefficients to
be zero. Their span contains q^k distinct roots of a polynomial of degree at
most q^(k-1). The empty family is allowed. -/
theorem zero_of_vanish (v : Fin k → E) (hv : LinearIndependent F v) (c : Fin k → E)
    (hz : ∀ i, evaluation F c (v i) = 0) : c = 0 := by
  classical
  by_contra hc
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
  have hpoly : polynomial F c ≠ 0 := fun h =>
    hj (by simpa [h] using (coefficient F c j).symm)
  let comb : (Fin k → F) ↪ E :=
    ⟨Fintype.linearCombination F v, hv.fintypeLinearCombination_injective⟩
  let roots := Finset.univ.map comb
  have hRoots : roots.val ⊆ (polynomial F c).roots := by
    intro z h
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp (show z ∈ roots from h)
    apply (mem_roots hpoly).2
    rw [IsRoot.def, polynomial_eval]
    change evaluation F c (Fintype.linearCombination F v t) = 0
    simp [Fintype.linearCombination_apply, map_sum, hz]
  have upper := (card_le_degree_of_subset_roots hRoots).trans (natDegree_bound F c)
  have lower : Fintype.card F ^ k ≤ Fintype.card F ^ (k-1) := by
    simpa [roots, Fintype.card_fun] using upper
  have hjk := j.isLt
  exact (not_lt_of_ge lower) (Nat.pow_lt_pow_right Fintype.one_lt_card (by omega))

/-- The Moore linear transformation acts on the common coefficient vector. -/
def moore (v : Fin k → E) : (Fin k → E) →ₗ[E] (Fin k → E) where
  toFun c i := ∑ j, c j * (v i) ^ (Fintype.card F ^ j.val)
  map_add' c d := by ext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' e c := by ext i; simp [Finset.mul_sum, mul_assoc]

theorem moore_bijective (v : Fin k → E) (hv : LinearIndependent F v) :
    Function.Bijective (moore F v) := by
  have hi : Function.Injective (moore F v) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    apply zero_of_vanish F v hv c
    intro i
    rw [evaluation_apply]
    exact congrFun hc i
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- One common linearized map realizes arbitrary prescribed values on any
independent family of precisely k probes. -/
theorem interpolation (v : Fin k → E) (hv : LinearIndependent F v) (y : Fin k → E) :
    ∃! c : Fin k → E, ∀ i, evaluation F c (v i) = y i := by
  obtain ⟨c, hc⟩ := (moore_bijective F v hv).2 y
  refine ⟨c, fun i => (evaluation_apply F c _).trans (congrFun hc i), ?_⟩
  intro d hd
  apply (moore_bijective F v hv).1
  rw [hc]
  exact funext (fun i => (evaluation_apply F d _).symm.trans (hd i))

private theorem pad_coefficients {m n : Nat} (h : m ≤ n) (c : Fin m → E) :
    ∃ d : Fin n → E, evaluation F d = evaluation F c := by
  induction h with
  | refl => exact ⟨c, rfl⟩
  | step h ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨Fin.snoc d 0, ?_⟩
    rw [← hd]
    ext x
    simp [evaluation_apply, Fin.sum_univ_castSucc]

/-- Dependent probes also preserve their whole attainable tuple space:
one coefficient vector matches any one specified linear operator on all
probes simultaneously, including repeated and zero inputs. -/
theorem shared_interpolation (v : Fin k → E) (f : E →ₗ[F] E) :
    ∃ c : Fin k → E, ∀ i, evaluation F c (v i) = f (v i) := by
  classical
  let U := Submodule.span F (Set.range v)
  letI : Module.Finite F U := Module.Finite.span_of_finite F (Set.finite_range v)
  let b := Module.finBasis F U
  have hb : LinearIndependent F (fun i => (b i : E)) :=
    b.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨d, hd, _⟩ := interpolation F _ hb (fun i => f (b i))
  have agree : (evaluation F d).comp U.subtype = f.comp U.subtype :=
    b.ext (fun i => hd i)
  have bound : Module.finrank F U ≤ k := by
    simpa only [Fintype.card_fin] using finrank_range_le_card (R := F) v
  obtain ⟨c, hc⟩ := pad_coefficients F bound d
  refine ⟨c, fun i => ?_⟩
  rw [hc]
  exact DFunLike.congr_fun agree (⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩ : U)

/-- A genuine extension of an arbitrary finite base field, supplied by the
splitting field of the cardinality polynomial. -/
abbrev Extension (n : Nat) := SplittingField (X ^ (Fintype.card F ^ n) - X : F[X])

theorem extension_finrank {n : Nat} (hn : n ≠ 0) : Module.finrank F (Extension F n) = n := by
  classical
  let q := Fintype.card F
  let P := (X ^ (q ^ n) - X : F[X])
  let E := P.SplittingField
  change Module.finrank F E = n
  letI : Fintype E := Fintype.ofFinite E
  let φ := (FiniteField.frobeniusAlgHom F E) ^ n
  let S := AlgHom.equalizer φ (AlgHom.id F E)
  have hP : P ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero F hn Fintype.one_lt_card
  have fixed (x : E) : x ∈ P.rootSet E ↔ x ∈ S := by
    rw [mem_rootSet_of_ne hP, AlgHom.mem_equalizer]
    simp [P, φ, q, sub_eq_zero, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  have full : S = ⊤ := by
    apply top_unique
    rw [← SplittingField.adjoin_rootSet P]
    exact Algebra.adjoin_le (fun x hx => (fixed x).mp hx)
  have hall : P.rootSet E = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x => (fixed x).mpr (full ▸ trivial : x ∈ S)
  obtain ⟨d, _, hd⟩ := FiniteField.card F (ringChar F)
  have hdiv : ringChar F ∣ q := by
    change ringChar F ∣ Fintype.card F
    rw [hd]
    exact dvd_pow_self _ d.ne_zero
  have hsep : P.Separable :=
    galois_poly_separable (ringChar F) _ (hdiv.trans (dvd_pow_self q hn))
  have degree : P.natDegree = q ^ n :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq F hn Fintype.one_lt_card
  have hc := card_rootSet_eq_natDegree hsep (SplittingField.splits P)
  rw [degree] at hc
  change Fintype.card (P.rootSet E) = q ^ n at hc
  simp_rw [hall, ← Fintype.ofEquiv_card (Equiv.Set.univ _)] at hc
  rw [@Module.card_eq_pow_finrank F E _ _ _ _ (_)] at hc
  exact Nat.pow_right_injective Fintype.one_lt_card hc

variable {a b : Nat}

/-- The actual rectangular coefficient chart in row convention. -/
def parameters (g : Fin a → E) (chart : E →ₗ[F] (Fin b → F)) :
    (Fin k → E) →ₗ[F] Matrix (Fin a) (Fin b) F where
  toFun c i j := chart (evaluation F c (g i)) j
  map_add' c d := by
    ext i j
    have h : evaluation F (c+d) (g i) = evaluation F c (g i) + evaluation F d (g i) := by
      simp [evaluation_apply, add_mul, Finset.sum_add_distrib]
    simp [h]
  map_smul' t c := by
    ext i j
    have h : evaluation F (t • c) (g i) = t • evaluation F c (g i) := by
      simp [evaluation_apply, Algebra.smul_def, Finset.mul_sum, mul_assoc]
    simp [h]

private def coordinates (h : k ≤ a) : Matrix (Fin k) (Fin a) F :=
  fun i j => if j = i.castLE h then 1 else 0

omit [Fintype F] in
private theorem coordinates_mul (h : k ≤ a) (M : Matrix (Fin a) (Fin b) F) :
    coordinates F h * M = fun i j => M (i.castLE h) j := by
  ext i j
  simp [coordinates, Matrix.mul_apply, ite_mul]

omit [Fintype F] in
/-- Full coordinate probes force at least k*b generators. -/
theorem row_lower (h : k ≤ a) (S : Submodule F (Matrix (Fin a) (Fin b) F))
    (hs : Compression.ModuleProbeEquiv (Fin k) S ⊤) : k * b ≤ Module.finrank F S := by
  classical
  let f := (mulLeftLinearMap (Fin b) F (coordinates F h)).comp S.subtype
  have hsurj : Function.Surjective f := by
    intro Y
    let M : Matrix (Fin a) (Fin b) F := fun i j => if hi : i.val < k then Y ⟨i.val, hi⟩ j else 0
    have hp : coordinates F h * M = Y := by
      rw [coordinates_mul]
      ext i j
      simp [M]
    obtain ⟨B, hB, he⟩ := (hs (coordinates F h) Y).2 ⟨M, trivial, hp⟩
    exact ⟨⟨B, hB⟩, he⟩
  have bound := f.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at bound
  simpa [Module.finrank_matrix] using bound

private abbrev transMap :=
  (Matrix.transposeLinearEquiv (Fin a) (Fin b) F F).toLinearMap

omit [Fintype F] in
/-- Transposition preserves the shared-probe contract over the field. The
two factors in each FI.05 trace test transpose in reversed order. -/
theorem transpose_universal (S : Submodule F (Matrix (Fin a) (Fin b) F))
    (h : Compression.ModuleProbeEquiv (Fin k) S ⊤) :
    Compression.ModuleProbeEquiv (Fin k) (S.map (transMap F)) ⊤ := by
  classical
  apply (Separation.probeEquiv_iff_factored_trace_images _ _ (IsNoetherian.noetherian _)
    (IsNoetherian.noetherian _)).2
  have old := (Separation.probeEquiv_iff_factored_trace_images S ⊤ (IsNoetherian.noetherian _)
    (IsNoetherian.noetherian _)).1 h
  intro X Y z
  constructor
  · rintro ⟨M, _, hz⟩
    exact ⟨M, trivial, hz⟩
  · rintro ⟨M, _, hz⟩
    have flip (N : Matrix (Fin b) (Fin a) F) :
        Matrix.trace ((X.transpose * Y.transpose) * N.transpose) = Matrix.trace ((Y * X) * N) := by
      rw [← Matrix.transpose_mul, Matrix.trace_transpose_mul]
    obtain ⟨B, hB, he⟩ := (old Y.transpose X.transpose z).2
      ⟨M.transpose, trivial, (flip M).trans hz⟩
    refine ⟨B.transpose, ⟨B, hB, rfl⟩, (flip B.transpose).symm.trans ?_⟩
    simpa only [Matrix.transpose_transpose] using he

omit [Fintype F] in
/-- Every full shared-probe alphabet satisfies the rectangular Singleton bound. -/
theorem dimension_lower (hka : k ≤ a) (hkb : k ≤ b)
    (S : Submodule F (Matrix (Fin a) (Fin b) F))
    (hs : Compression.ModuleProbeEquiv (Fin k) S ⊤) : k * max a b ≤ Module.finrank F S := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact row_lower F hka S hs
  · rw [max_eq_left h]
    have bound := row_lower F hkb _ (transpose_universal F S hs)
    simpa [transMap, LinearEquiv.finrank_map_eq] using bound

/-- A supplied basis of the genuine extension gives the actual rectangular
coefficient chart. Every probe, including rank-deficient probes, has exactly
its original set of attainable outputs. -/
theorem basis_chart_universal (hab : a ≤ b) (basis : Basis (Fin b) F E) :
    Compression.ModuleProbeEquiv (Fin k)
      (LinearMap.range (parameters (k := k) F (fun i => basis (i.castLE hab))
        basis.equivFun.toLinearMap)) ⊤ := by
  classical
  let chart := basis.equivFun
  let g : Fin a → E := fun i => basis (i.castLE hab)
  intro X Y
  constructor
  · rintro ⟨M, _, he⟩
    exact ⟨M, trivial, he⟩
  · rintro ⟨M, _, rfl⟩
    let values (i : Fin b) : E :=
      if h : i.val < a then chart.symm (M ⟨i.val, h⟩) else 0
    let f := basis.constr F values
    have hf (i : Fin a) : chart (f (g i)) = M i := by
      change chart ((basis.constr F values) (basis (i.castLE hab))) = M i
      rw [Basis.constr_basis]
      simp [values]
    let rows (i : Fin k) := ∑ t, X i t • g t
    obtain ⟨c, hc⟩ := shared_interpolation F rows f
    refine ⟨parameters F g chart.toLinearMap c, ⟨c, rfl⟩, ?_⟩
    ext i j
    have he := congrArg (fun z => chart z j) (hc i)
    simpa [parameters, Matrix.mul_apply, rows, map_sum, map_smul, hf, smul_eq_mul] using he

omit [Fintype F] in
/-- These are the generator matrices used by the finite-field constructor:
one coefficient equal to one extension basis vector, all other slots zero. -/
theorem generator_span {d : Nat} (basis : Basis (Fin d) F E)
    (H : (Fin k → E) →ₗ[F] Matrix (Fin a) (Fin b) F) :
    LinearMap.range H = Submodule.span F (Set.range (fun t : Fin k × Fin d =>
      H (Pi.single t.1 (basis t.2)))) := by
  classical
  let B := Pi.basis (fun _ : Fin k => basis)
  rw [← Submodule.map_top, ← B.span_eq, Submodule.map_span, ← Set.range_comp']
  congr 1
  ext x
  constructor
  · rintro ⟨⟨i,j⟩, rfl⟩
    exact ⟨⟨i,j⟩, by simp [B]⟩
  · rintro ⟨⟨i,j⟩, rfl⟩
    exact ⟨⟨i,j⟩, by simp [B]⟩

private theorem wide_chart (hab : a ≤ b) (hb : b ≠ 0) :
    ∃ H : (Fin k → Extension F b) →ₗ[F] Matrix (Fin a) (Fin b) F,
        Compression.ModuleProbeEquiv (Fin k) (LinearMap.range H) ⊤ :=
  ⟨_, basis_chart_universal F hab (Module.finBasisOfFinrankEq F _ (extension_finrank F hb))⟩

/-- For 1≤k≤min(a,b) the rectangular alphabet has a faithful coefficient
parametrization of dimension k*max(a,b) and all of the ambient attainable
shared-probe outputs. The bound applies to every other competing subspace. -/
theorem optimal_alphabet (hk : 0 < k) (hka : k ≤ a) (hkb : k ≤ b) :
    ∃ H : (Fin k → Extension F (max a b)) →ₗ[F] Matrix (Fin a) (Fin b) F,
      Function.Injective H ∧
      Compression.ModuleProbeEquiv (Fin k) (LinearMap.range H) ⊤ ∧
      Module.finrank F (LinearMap.range H) = k * max a b := by
  classical
  have chooseH : ∃ H : (Fin k → Extension F (max a b)) →ₗ[F] Matrix (Fin a) (Fin b) F,
      Compression.ModuleProbeEquiv (Fin k) (LinearMap.range H) ⊤ := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact wide_chart F h (by omega)
    · rw [max_eq_left h]
      obtain ⟨H, hH⟩ := wide_chart (k := k) F h (by omega)
      refine ⟨(transMap F).comp H, ?_⟩
      rw [LinearMap.range_comp]
      exact transpose_universal F _ hH
  obtain ⟨H, hH⟩ := chooseH
  have pos : max a b ≠ 0 := by omega
  have size : Module.finrank F (Fin k → Extension F (max a b)) = k * max a b := by
    simp [Module.finrank_pi_fintype, extension_finrank F pos]
  have dim := dimension_lower F hka hkb _ hH
  have eq := le_antisymm (H.finrank_range_le.trans_eq size) dim
  have ker := H.finrank_range_add_finrank_ker
  rw [size, eq] at ker
  exact ⟨H, LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)), hH, eq⟩

end
end SpectralCertificates.FiniteFieldProbes
