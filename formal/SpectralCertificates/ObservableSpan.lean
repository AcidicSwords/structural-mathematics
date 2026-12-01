import SpectralCertificates.Horizon

/-! Uniform observation certificates over ideals.

Equality of detector spans preserves observations modulo every ideal at once.
The finite-horizon result is conditional on a supplied finite free generated
detector module; constructing that module from an ambient valuation bound is
a separate obligation. No finite-cardinality or Smith-form theorem is asserted.
-/

namespace SpectralCertificates.ObservableSpan

section Detectors

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Evaluate a linear detector at the supplied vector. -/
def detectorEval (x : V) : (V →ₗ[R] R) →ₗ[R] R where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- All named observations agree modulo the same ideal. -/
def AgreesModulo (I : Ideal R) (F : Set (V →ₗ[R] R)) (x y : V) : Prop :=
  ∀ f ∈ F, f (x - y) ∈ I

/-- The detectors that cannot distinguish the two inputs modulo an ideal. -/
def agreementModule (I : Ideal R) (x y : V) : Submodule R (V →ₗ[R] R) :=
  Submodule.comap (detectorEval (x - y)) (I : Submodule R R)

theorem agreesModulo_iff_span_le (I : Ideal R) (F : Set (V →ₗ[R] R)) (x y : V) :
    AgreesModulo I F x y ↔ Submodule.span R F ≤ agreementModule I x y := by
  rw [Submodule.span_le]
  rfl

/-- Source-span equality is one certificate valid for every ideal and input pair. -/
theorem uniform_ideal_transfer (F G : Set (V →ₗ[R] R))
    (h : Submodule.span R F = Submodule.span R G) :
    ∀ (I : Ideal R) (x y : V), AgreesModulo I F x y ↔ AgreesModulo I G x y := by
  intro I x y
  rw [agreesModulo_iff_span_le, agreesModulo_iff_span_le, h]

/-- The zero ideal specializes modular agreement to exact observation equality. -/
theorem agreesModulo_zero (F : Set (V →ₗ[R] R)) (x y : V) :
    AgreesModulo (⊥ : Ideal R) F x y ↔ ∀ f ∈ F, f x = f y := by
  simp only [AgreesModulo, Submodule.mem_bot, map_sub, sub_eq_zero]

/-- Pulling a detector back through one actual transition is linear. -/
def pullback (T : V →ₗ[R] V) : (V →ₗ[R] R) →ₗ[R] (V →ₗ[R] R) where
  toFun f := f.comp T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem run_sub {A : Type*} (T : A → V →ₗ[R] V) (w : List A) (x y : V) :
    SpectralCertificates.run T (x - y) w =
      SpectralCertificates.run T x w - SpectralCertificates.run T y w := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih => simpa only [SpectralCertificates.run, map_sub] using ih (T a x) (T a y)

end Detectors

section Horizon

variable {R V D A : Type*} [CommRing R]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup D] [Module R D]

/-- Interpret actual detector words, with an explicit predicate on their tags. -/
def detectorWords (U : A → D →ₗ[R] D) (seeds : Set D)
    (interpret : D →ₗ[R] (V →ₗ[R] R)) (P : List A → Prop) : Set (V →ₗ[R] R) :=
  interpret '' SpectralCertificates.Horizon.wordValues U seeds P

/-- Detector pullback reverses the chronological state word. -/
theorem interpreted_run (T : A → V →ₗ[R] V) (U : A → D →ₗ[R] D)
    (interpret : D →ₗ[R] (V →ₗ[R] R))
    (hPull : ∀ a f, interpret (U a f) = (interpret f).comp (T a))
    (f : D) (w : List A) (x : V) :
    interpret (SpectralCertificates.run U f w) x =
      interpret f (SpectralCertificates.run T x w.reverse) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
      rw [SpectralCertificates.run, ih, hPull]
      simp only [LinearMap.comp_apply, List.reverse_cons,
        SpectralCertificates.Horizon.run_append, SpectralCertificates.run]

/-- Turn the detector-word condition into actual future observations. -/
theorem agrees_detectorWords_iff_future (T : A → V →ₗ[R] V) (U : A → D →ₗ[R] D)
    (seeds : Set D) (interpret : D →ₗ[R] (V →ₗ[R] R))
    (hPull : ∀ a f, interpret (U a f) = (interpret f).comp (T a))
    (P : List A → Prop) (hP : ∀ w, P w.reverse ↔ P w)
    (I : Ideal R) (x y : V) :
    AgreesModulo I (detectorWords U seeds interpret P) x y ↔
      ∀ f ∈ seeds, ∀ w, P w →
        interpret f (SpectralCertificates.run T x w) -
          interpret f (SpectralCertificates.run T y w) ∈ I := by
  constructor
  · intro h f hf w hw
    have hWord := h (interpret (SpectralCertificates.run U f w.reverse))
      ⟨_, ⟨f, hf, w.reverse, (hP w).2 hw, rfl⟩, rfl⟩
    simpa only [interpreted_run T U interpret hPull, List.reverse_reverse,
      run_sub, map_sub] using hWord
  · intro h
    rintro _ ⟨_, ⟨f, hf, w, hw, rfl⟩, rfl⟩
    change interpret (SpectralCertificates.run U f w) (x - y) ∈ I
    rw [interpreted_run T U interpret hPull, run_sub, map_sub]
    exact h f hf w.reverse ((hP w).2 hw)

variable [IsLocalRing R] [Module.Finite R D] [Module.Free R D]

/-- A generated finite free detector module has an ideal-independent word horizon. -/
theorem short_detector_span (U : A → D →ₗ[R] D) (seeds : Set D)
    (interpret : D →ₗ[R] (V →ₗ[R] R))
    (hGen : Submodule.span R
      (SpectralCertificates.Horizon.wordValues U seeds (fun _ => True)) = ⊤) :
    Submodule.span R (detectorWords U seeds interpret
      (fun w => w.length < Module.finrank R D)) =
    Submodule.span R (detectorWords U seeds interpret (fun _ => True)) := by
  have hShort := SpectralCertificates.Horizon.local_horizon U seeds hGen
  change Submodule.span R
    (SpectralCertificates.Horizon.wordValues U seeds
      (fun w => w.length < Module.finrank R D)) = ⊤ at hShort
  simp only [detectorWords, ← Submodule.map_span, hShort, hGen]

/-- The same strict rank horizon works modulo EVERY ideal, including zero.
The theorem needs a generated finite free detector module, not a finite state set. -/
theorem uniform_horizon (U : A → D →ₗ[R] D) (seeds : Set D)
    (interpret : D →ₗ[R] (V →ₗ[R] R))
    (hGen : Submodule.span R
      (SpectralCertificates.Horizon.wordValues U seeds (fun _ => True)) = ⊤) :
    ∀ (I : Ideal R) (x y : V),
      AgreesModulo I (detectorWords U seeds interpret
        (fun w => w.length < Module.finrank R D)) x y ↔
      AgreesModulo I (detectorWords U seeds interpret (fun _ => True)) x y :=
  uniform_ideal_transfer _ _ (short_detector_span U seeds interpret hGen)

/-- An actual transition system realized on a finite free detector module has
one horizon, strictly below the detector rank, valid at every ideal precision.
The conclusion concerns all chronological future words and includes rank zero. -/
theorem uniform_future_horizon (T : A → V →ₗ[R] V) (U : A → D →ₗ[R] D)
    (seeds : Set D) (interpret : D →ₗ[R] (V →ₗ[R] R))
    (hPull : ∀ a f, interpret (U a f) = (interpret f).comp (T a))
    (hGen : Submodule.span R
      (SpectralCertificates.Horizon.wordValues U seeds (fun _ => True)) = ⊤) :
    ∀ (I : Ideal R) (x y : V),
      (∀ f ∈ seeds, ∀ w : List A, w.length < Module.finrank R D →
        interpret f (SpectralCertificates.run T x w) -
          interpret f (SpectralCertificates.run T y w) ∈ I) ↔
      (∀ f ∈ seeds, ∀ w : List A,
        interpret f (SpectralCertificates.run T x w) -
          interpret f (SpectralCertificates.run T y w) ∈ I) := by
  intro I x y
  have h := uniform_horizon U seeds interpret hGen I x y
  rw [agrees_detectorWords_iff_future T U seeds interpret hPull _
    (fun w => by simp),
    agrees_detectorWords_iff_future T U seeds interpret hPull _ (fun _ => Iff.rfl)] at h
  simpa only [forall_const] using h

end Horizon

end SpectralCertificates.ObservableSpan
