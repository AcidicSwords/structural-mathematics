import SpectralCertificates.DetectorLattice
import SpectralCertificates.ContextualObservation

/-! The actual image quotient of an integral observation system. -/
namespace SpectralCertificates.PrecisionQuotient

open DetectorLattice
open scoped Matrix

variable {R d m ι k : Type*} [CommRing R] [Fintype d] [Fintype k]
variable (A : ι → Matrix d d R) (B : Matrix d m R) (b : Basis k R (lattice A B))

/-- Row-state coordinates on a basis of the actual integral detector lattice. -/
noncomputable def coordinates : (d → R) →ₗ[R] (k → R) := LinearMap.pi fun i => interpret A B (b i)

def Future (I : Ideal R) (x y : d → R) : Prop :=
  ∀ (j : m) (w : List ι), ((run (fun a => (A a).vecMulLinear) x w) ᵥ* B) j -
    ((run (fun a => (A a).vecMulLinear) y w) ᵥ* B) j ∈ I

omit [Fintype k] in
theorem coordinates_iff_future (I : Ideal R) (x y : d → R) :
    (∀ i, coordinates A B b x i - coordinates A B b y i ∈ I) ↔ Future A B I x y := by
  let J := interpret A B
  let F := J '' Set.range b
  let G := ObservableSpan.detectorWords (action A B) (Set.range (seed A B)) J (fun _ => True)
  have same : Submodule.span R F = Submodule.span R G := by
    dsimp only [F, G, ObservableSpan.detectorWords]
    rw [← Submodule.map_span, ← Submodule.map_span, b.span_eq, generated]
  have h := (ObservableSpan.uniform_ideal_transfer F G same I x y).trans
    (ObservableSpan.agrees_detectorWords_iff_future (fun a => (A a).vecMulLinear) (action A B)
      (Set.range (seed A B)) J (equivariant A B) (fun _ => True) (fun _ => Iff.rfl) I x y)
  simpa only [F, ObservableSpan.AgreesModulo, Set.forall_mem_image, Set.forall_mem_range,
    map_sub, forall_const] using h

/-- Coordinatewise ideal precision in the ambient chart. -/
def precision (I : Ideal R) : Submodule R (k → R) where
  carrier := {z | ∀ i, z i ∈ I}
  zero_mem' := fun _ => I.zero_mem
  add_mem' hx hy i := I.add_mem (hx i) (hy i)
  smul_mem' a _ hx i := I.smul_mem a (hx i)

/-- Restrict precision to the attained coordinate image. -/
noncomputable def overlap (I : Ideal R) : Submodule R (LinearMap.range (coordinates A B b)) :=
  (precision I).comap (LinearMap.range (coordinates A B b)).subtype

abbrev Carrier (I : Ideal R) := (LinearMap.range (coordinates A B b)) ⧸ overlap A B b I

noncomputable def encode (I : Ideal R) : (d → R) →ₗ[R] Carrier A B b I :=
  (overlap A B b I).mkQ.comp (coordinates A B b).rangeRestrict

omit [Fintype k] in
theorem encode_surjective (I : Ideal R) : Function.Surjective (encode A B b I) := by
  apply (Submodule.mkQ_surjective _).comp
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

theorem quotient_eq_iff_future (I : Ideal R) (x y : d → R) :
    encode A B b I x = encode A B b I y ↔ Future A B I x y := by
  change Submodule.Quotient.mk ((coordinates A B b).rangeRestrict x) =
    Submodule.Quotient.mk ((coordinates A B b).rangeRestrict y) ↔ _
  rw [Submodule.Quotient.eq]
  exact coordinates_iff_future A B b I x y

/-- Matrix of an integral source action in the detector basis. -/
noncomputable def reducedMatrix (a : ι) : Matrix k k R :=
  fun i j => b.repr (action A B a (b i)) j

theorem coordinates_step (a : ι) (x : d → R) :
    coordinates A B b ((A a).vecMulLinear x) =
      (reducedMatrix A B b a).mulVecLin (coordinates A B b x) := by
  classical
  funext i
  let f : lattice A B →ₗ[R] R := (ObservableSpan.detectorEval x).comp (interpret A B)
  have h := congrArg f (b.sum_repr (action A B a (b i)))
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  change interpret A B (b i) ((A a).vecMulLinear x) = _
  rw [← LinearMap.comp_apply, ← equivariant A B a (b i)]
  exact h.symm

noncomputable def imageAction (a : ι) :
    LinearMap.range (coordinates A B b) →ₗ[R] LinearMap.range (coordinates A B b) :=
  (reducedMatrix A B b a).mulVecLin.restrict fun _ ⟨x, hx⟩ =>
    ⟨(A a).vecMulLinear x, hx ▸ coordinates_step A B b a x⟩

theorem preserves_overlap (a : ι) (I : Ideal R) :
    overlap A B b I ≤ (overlap A B b I).comap (imageAction A B b a) := by
  intro z hz i
  change (∑ j, reducedMatrix A B b a i j * z.val j) ∈ I
  exact I.sum_mem fun j _ => I.mul_mem_left _ (hz j)

noncomputable def step (a : ι) (I : Ideal R) : Carrier A B b I →ₗ[R] Carrier A B b I :=
  (overlap A B b I).mapQ _ (imageAction A B b a) (preserves_overlap A B b a I)

theorem encode_step (a : ι) (I : Ideal R) (x : d → R) :
    encode A B b I ((A a).vecMulLinear x) = step A B b a I (encode A B b I x) := by
  apply congrArg (overlap A B b I).mkQ
  apply Subtype.ext
  exact coordinates_step A B b a x

/-- Output on the quotient is independent of the chosen source representative. -/
noncomputable def output (I : Ideal R) (z : Carrier A B b I) (j : m) : R ⧸ I :=
  Ideal.Quotient.mk I (((encode_surjective A B b I z).choose ᵥ* B) j)

theorem output_encode (I : Ideal R) (x : d → R) (j : m) :
    output A B b I (encode A B b I x) j = Ideal.Quotient.mk I ((x ᵥ* B) j) := by
  apply Ideal.Quotient.eq.mpr
  exact (quotient_eq_iff_future A B b I _ _).1
    (encode_surjective A B b I (encode A B b I x)).choose_spec j []

/-- Every sufficient encoding on all admitted initial states has a unique surjection
from its attained range onto the precision quotient. -/
theorem minimal (I : Ideal R) {M : Type*} (e : (d → R) → M)
    (sound : ∀ x y, e x = e y → Future A B I x y) :
    ∃! f : Set.range e → Carrier A B b I,
      Function.Surjective f ∧ ∀ x, f ⟨e x, x, rfl⟩ = encode A B b I x := by
  classical
  let f : Set.range e → Carrier A B b I := fun z => encode A B b I z.property.choose
  have atInput (x : d → R) : f ⟨e x, x, rfl⟩ = encode A B b I x :=
    (quotient_eq_iff_future A B b I _ _).2 (sound _ _ (Set.mem_range_self x).choose_spec)
  refine ⟨f, ⟨?_, atInput⟩, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := encode_surjective A B b I y
    exact ⟨_, atInput x⟩
  · intro g hg
    funext z
    obtain ⟨_, x, rfl⟩ := z
    exact (hg.2 x).trans (atInput x).symm

theorem zero_precision (π : R) : Subsingleton (Carrier A B b (Ideal.span {π} ^ 0)) := by
  constructor
  intro q t
  obtain ⟨x,rfl⟩ := encode_surjective A B b _ q
  obtain ⟨y,rfl⟩ := encode_surjective A B b _ t
  apply (quotient_eq_iff_future A B b _ x y).2
  intro j w
  simp

theorem empty_detector_basis [IsEmpty k] (I : Ideal R) : Subsingleton (Carrier A B b I) := by
  constructor
  intro q t
  obtain ⟨x,rfl⟩ := encode_surjective A B b _ q
  obtain ⟨y,rfl⟩ := encode_surjective A B b _ t
  exact (quotient_eq_iff_future A B b I x y).2 ((coordinates_iff_future A B b I x y).1
    (fun i => isEmptyElim i))

end SpectralCertificates.PrecisionQuotient
