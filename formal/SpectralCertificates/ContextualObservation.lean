import Mathlib

/-! Contextual equality for deterministic systems, its canonical realization,
finite-horizon closure, and the binary-stream obstruction. These are classical
behavioral-quotient principles stated independently of the operator carrier. -/

namespace SpectralCertificates.Observation

universe u v w z
variable {X : Type u} {A : Type v} {Y : Type w} {M : Type z}

/-- Execute a finite sequence in chronological order. -/
def run (T : A → X → X) (x : X) : List A → X
  | [] => x
  | a :: w => run T (T a x) w

/-- The entire observable future, including the current observation. -/
def behavior (T : A → X → X) (q : X → Y) (x : X) : List A → Y :=
  fun w => q (run T x w)

def Equivalent (T : A → X → X) (q : X → Y) (x y : X) : Prop :=
  ∀ w, behavior T q x w = behavior T q y w

theorem equivalent_iff_behavior_eq (T : A → X → X) (q : X → Y) (x y : X) :
    Equivalent T q x y ↔ behavior T q x = behavior T q y := by
  exact ⟨funext, fun h w => congrFun h w⟩

theorem run_append (T : A → X → X) (x : X) (u v : List A) :
    run T x (u ++ v) = run T (run T x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (T a x)

theorem equivalent_step (T : A → X → X) (q : X → Y) {x y : X}
    (h : Equivalent T q x y) (a : A) : Equivalent T q (T a x) (T a y) := by
  intro w
  exact h (a :: w)

/-- Every observation-preserving transition-stable relation is behaviorally sound. -/
theorem stable_relation_sound (T : A → X → X) (q : X → Y) (R : X → X → Prop)
    (hObs : ∀ x y, R x y → q x = q y)
    (hStep : ∀ a x y, R x y → R (T a x) (T a y))
    {x y : X} (h : R x y) : Equivalent T q x y := by
  intro w
  induction w generalizing x y with
  | nil => exact hObs x y h
  | cons a w ih => exact ih (hStep a x y h)

theorem equivalent_unfold (T : A → X → X) (q : X → Y) (x y : X) :
    Equivalent T q x y ↔ q x = q y ∧ ∀ a, Equivalent T q (T a x) (T a y) := by
  constructor
  · intro h
    exact ⟨h [], fun a => equivalent_step T q h a⟩
  · rintro ⟨h, hs⟩ w
    cases w with
    | nil => exact h
    | cons a w => exact hs a w

/-- An exact state representation has an output and a deterministic update law. -/
structure Realization (T : A → X → X) (q : X → Y) (M : Type*) where
  encode : X → M
  step : A → M → M
  output : M → Y
  encode_step : ∀ a x, encode (T a x) = step a (encode x)
  output_encode : ∀ x, output (encode x) = q x

theorem realization_run (T : A → X → X) (q : X → Y)
    (r : Realization T q M) (x : X) (w : List A) :
    r.encode (run T x w) = run r.step (r.encode x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simpa only [run, r.encode_step] using ih (T a x)

/-- Any exact representation must distinguish behaviorally different states. -/
theorem realization_kernel_sound (T : A → X → X) (q : X → Y)
    (r : Realization T q M) {x y : X} (h : r.encode x = r.encode y) :
    Equivalent T q x y := by
  apply stable_relation_sound T q (fun x y => r.encode x = r.encode y)
  · intro s t hst
    rw [← r.output_encode s, ← r.output_encode t, hst]
  · intro a s t hst
    rw [r.encode_step, r.encode_step, hst]
  · exact h

/-- The complete future of an encoded state is the same behavior function. -/
theorem realization_behavior (T : A → X → X) (q : X → Y)
    (r : Realization T q M) (x : X) :
    behavior T q x = behavior r.step r.output (r.encode x) := by
  funext w
  change q (run T x w) = r.output (run r.step (r.encode x) w)
  rw [← realization_run T q r x w, r.output_encode]

/-- Every attained exact representation maps to the canonical behavior space. -/
def canonicalFactor (T : A → X → X) (q : X → Y) (r : Realization T q M) :
    Set.range r.encode → Set.range (behavior T q) := fun z =>
  ⟨behavior r.step r.output z.val, by
    obtain ⟨x, hx⟩ := z.property
    exact ⟨x, (realization_behavior T q r x).trans (congrArg _ hx)⟩⟩

theorem canonicalFactor_surjective (T : A → X → X) (q : X → Y)
    (r : Realization T q M) : Function.Surjective (canonicalFactor T q r) := by
  rintro ⟨_, x, rfl⟩
  refine ⟨⟨r.encode x, ⟨x, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  exact (realization_behavior T q r x).symm

/-- Minimality is a unique factorization property even for infinite state sets. -/
theorem canonicalFactor_unique (T : A → X → X) (q : X → Y)
    (r : Realization T q M) (g : Set.range r.encode → Set.range (behavior T q))
    (hg : ∀ x, g ⟨r.encode x, ⟨x, rfl⟩⟩ = ⟨behavior T q x, ⟨x, rfl⟩⟩) :
    g = canonicalFactor T q r := by
  funext z
  obtain ⟨x, hx⟩ := z.property
  have hz : z = ⟨r.encode x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
  rw [hz, hg]
  apply Subtype.ext
  exact realization_behavior T q r x

/-- The canonical realization has no more states than any exact finite encoding. -/
theorem canonical_card_le [Finite M] (T : A → X → X) (q : X → Y)
    (r : Realization T q M) :
    Nat.card (Set.range (behavior T q)) ≤ Nat.card (Set.range r.encode) := by
  exact Finite.card_le_of_surjective _ (canonicalFactor_surjective T q r)

/-- The actually attained behavior functions form the canonical realization. -/
def behaviorRealization (T : A → X → X) (q : X → Y) :
    Realization T q (Set.range (behavior T q)) where
  encode x := ⟨behavior T q x, ⟨x, rfl⟩⟩
  step a f := ⟨fun w => f.val (a :: w), by
    obtain ⟨x, hx⟩ := f.property
    refine ⟨T a x, ?_⟩
    funext w
    exact congrFun hx (a :: w)⟩
  output f := f.val []
  encode_step _ _ := rfl
  output_encode _ := rfl

/-- An exact finite realization exists precisely when there are finitely many
attained observable futures. No algorithm for acquiring that range is asserted. -/
theorem finite_realization_iff (T : A → X → X) (q : X → Y) :
    (∃ (M : Type (max v w)) (_ : Finite M), Nonempty (Realization T q M)) ↔
      (Set.range (behavior T q)).Finite := by
  constructor
  · rintro ⟨M, hM, ⟨r⟩⟩
    let g : M → List A → Y := fun z w => r.output (run r.step z w)
    apply (Set.finite_range g).subset
    rintro _ ⟨x, rfl⟩
    refine ⟨r.encode x, ?_⟩
    funext w
    change r.output (run r.step (r.encode x) w) = q (run T x w)
    rw [← realization_run T q r x w, r.output_encode]
  · intro h
    letI := h.to_subtype
    exact ⟨↥(Set.range (behavior T q)), inferInstance, ⟨behaviorRealization T q⟩⟩

/-- Agreement through the first n transitions, including length zero. -/
def PrefixEq (T : A → X → X) (q : X → Y) (n : ℕ) (x y : X) : Prop :=
  ∀ w, w.length ≤ n → behavior T q x w = behavior T q y w

theorem prefix_mono (T : A → X → X) (q : X → Y) {m n : ℕ} (hmn : m ≤ n)
    {x y : X} (h : PrefixEq T q n x y) : PrefixEq T q m x y := by
  intro w hw
  exact h w (hw.trans hmn)

theorem prefix_succ (T : A → X → X) (q : X → Y) (n : ℕ) (x y : X) :
    PrefixEq T q (n + 1) x y ↔
      q x = q y ∧ ∀ a, PrefixEq T q n (T a x) (T a y) := by
  constructor
  · intro h
    refine ⟨h [] (by simp), ?_⟩
    intro a w hw
    exact h (a :: w) (by simpa using Nat.succ_le_succ hw)
  · rintro ⟨h, hs⟩ w hw
    cases w with
    | nil => exact h
    | cons a w => exact hs a w (by simpa using hw)

/-- Equality of consecutive horizon relations is an exact closure certificate. -/
theorem plateau_exact (T : A → X → X) (q : X → Y) (n : ℕ)
    (hPlateau : ∀ x y, PrefixEq T q n x y ↔ PrefixEq T q (n + 1) x y) :
    ∀ x y, PrefixEq T q n x y ↔ Equivalent T q x y := by
  intro x y
  constructor
  · intro h
    apply stable_relation_sound T q (PrefixEq T q n)
    · intro s t hst
      exact hst [] (by simp)
    · intro a s t hst
      exact ((prefix_succ T q n s t).1 ((hPlateau s t).1 hst)).2 a
    · exact h
  · intro h w _
    exact h w

/-- Future observations are just shifted coordinates for a stream. -/
def streamStep (_ : Unit) (s : ℕ → Y) : ℕ → Y := fun n => s (n + 1)

def streamHead (s : ℕ → Y) : Y := s 0

theorem stream_behavior (s : ℕ → Y) (w : List Unit) :
    behavior streamStep streamHead s w = s w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    change behavior streamStep streamHead (streamStep a s) w = s (w.length + 1)
    rw [ih]
    rfl

/-- A one-coordinate detector can distinguish every stream through future shifts. -/
theorem stream_equivalent_iff (s t : ℕ → Y) :
    Equivalent streamStep streamHead s t ↔ s = t := by
  constructor
  · intro h
    funext n
    have hn := h (List.replicate n ())
    simpa only [stream_behavior, List.length_replicate] using hn
  · rintro rfl w
    rfl

theorem stream_prefix_iff (s t : ℕ → Y) (n : ℕ) :
    PrefixEq streamStep streamHead n s t ↔ ∀ i ≤ n, s i = t i := by
  constructor
  · intro h i hi
    simpa only [stream_behavior, List.length_replicate] using
      h (List.replicate i ()) (by simpa using hi)
  · intro h w hw
    simpa only [stream_behavior] using h w.length hw

/-- Every finite horizon misses a concrete later binary distinction. -/
theorem no_uniform_stream_horizon (n : ℕ) :
    ∃ s t : ℕ → Bool, PrefixEq streamStep streamHead n s t ∧
      ¬Equivalent streamStep streamHead s t := by
  let s : ℕ → Bool := fun _ => false
  let t : ℕ → Bool := fun i => decide (i = n + 1)
  refine ⟨s, t, (stream_prefix_iff s t n).2 ?_, ?_⟩
  · intro i hi
    have hn : i ≠ n + 1 := by omega
    simp [s, t, hn]
  · intro h
    have heq := congrFun ((stream_equivalent_iff s t).1 h) (n + 1)
    simp [s, t] at heq

end SpectralCertificates.Observation
