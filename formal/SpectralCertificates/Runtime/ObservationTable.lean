import SpectralCertificates.ExecutorCoordinates

/-! Finite, source-bound tables on the attained observation quotient.

The arithmetic checks use the existing certificate's reduced matrices.  One
checked transition per state and action then licenses every chronological word.
No table entry, source digest, or external execution is a proof premise by itself.
-/

namespace SpectralCertificates.ObservationTable

open CompilerCertificate ExecutorCoordinates Matrix
open scoped Matrix BigOperators

/-- Chronological execution of a deterministic transition table. -/
def runState {State Action : Type*} (next : State → Action → State) (q : State) :
    List Action → State
  | [] => q
  | a :: w => runState next (next q a) w

/-- A transition equation and closure of the admitted states imply the equation
for every word.  The state set need not contain every ambient vector. -/
theorem run_image {R State Action : Type*} [CommRing R] {r : Nat}
    (T : Action → Matrix (Fin r) (Fin r) R)
    (next : State → Action → State) (image : State → Fin r → R)
    (valid : State → Prop)
    (closed : ∀ q, valid q → ∀ a, valid (next q a))
    (step : ∀ q, valid q → ∀ a, image (next q a) = image q ᵥ* T a)
    (q : State) (hq : valid q) (w : List Action) :
    valid (runState next q w) ∧ image (runState next q w) = image q ᵥ* product T w := by
  induction w generalizing q with
  | nil => exact ⟨hq, by simp [runState, product]⟩
  | cons a w ih =>
    obtain ⟨hv, he⟩ := ih (next q a) (closed q hq a)
    refine ⟨hv, ?_⟩
    change image (runState next (next q a) w) = _
    rw [he, step q hq a, Matrix.vecMul_vecMul]
    rfl

/-- The serialized table contains only natural-number arrays.  A code retains
one bounded digit for every Smith coordinate, including singleton coordinates. -/
structure RawTable where
  codes : List (List Nat)
  transitions : List (List Nat)
  outputs : List (List Nat)
  deriving Lean.ToExpr

def digits (c : Certificate) (t : RawTable) (q : Nat) (i : Fin c.rank) : Nat :=
  (t.codes.getD q []).getD i.val 0

def next (s : Source) (t : RawTable) (q : Nat) (a : Fin s.actions.length) : Nat :=
  (t.transitions.getD q []).getD a.val 0

def output (s : Source) (t : RawTable) (q : Nat) : Fin s.outputs → ZMod s.modulus :=
  fun j => ((t.outputs.getD q []).getD j.val 0 : ZMod s.modulus)

/-- Decode directly into the reduced observation image, without reconstructing
an ambient state.  `Accepted` relates this image to the original source. -/
def image (s : Source) (c : Certificate) (t : RawTable) (q : Nat) :
    Fin c.rank → ZMod s.modulus :=
  (fun i => (digits c t q i : ZMod s.modulus) * scales _ s c i) ᵥ*
    (interpret (Entry.residue s.modulus) s c).Vi

/-- Dimensions, complete finite carrier, distinct codes, bounded digits and
indices, and canonical output residues are checked before any default lookup. -/
def Shape (s : Source) (c : Certificate) (t : RawTable) : Prop :=
  t.codes.length = ∏ i : Fin c.rank, s.prime ^ (s.precision - exponent c i) ∧
  (∀ q : Fin t.codes.length, (t.codes.getD q.val []).length = c.rank) ∧
  (∀ q : Fin t.codes.length, ∀ i : Fin c.rank,
    digits c t q.val i < s.prime ^ (s.precision - exponent c i)) ∧
  (∀ q v : Fin t.codes.length,
    (∀ i : Fin c.rank, digits c t q.val i = digits c t v.val i) → q = v) ∧
  t.transitions.length = t.codes.length ∧
  (∀ q : Fin t.codes.length, (t.transitions.getD q.val []).length = s.actions.length) ∧
  (∀ q : Fin t.codes.length, ∀ a : Fin s.actions.length, next s t q.val a < t.codes.length) ∧
  t.outputs.length = t.codes.length ∧
  (∀ q : Fin t.codes.length, (t.outputs.getD q.val []).length = s.outputs) ∧
  (∀ q : Fin t.codes.length, ∀ j : Fin s.outputs,
    (t.outputs.getD q.val []).getD j.val 0 < s.modulus)

instance (s c t) : Decidable (Shape s c t) := by unfold Shape; infer_instance

/-- Every edge and terminal output commutes with the retained reduced model. -/
def TableOK (s : Source) (c : Certificate) (t : RawTable) : Prop :=
  Shape s c t ∧
  (∀ q : Fin t.codes.length, ∀ a : Fin s.actions.length,
    image s c t (next s t q.val a) =
      image s c t q.val ᵥ* (interpret (Entry.residue s.modulus) s c).T a) ∧
  (∀ q : Fin t.codes.length,
    output s t q.val = image s c t q.val ᵥ*
      (interpret (Entry.residue s.modulus) s c).C)

instance (s c t) : Decidable (TableOK s c t) := by unfold TableOK; infer_instance

def check (s : Source) (c : Certificate) (t : RawTable) : Bool := decide (TableOK s c t)

theorem checked_iff (s : Source) (c : Certificate) (t : RawTable) :
    check s c t = true ↔ TableOK s c t := by simp [check]

theorem digit_bounds (s : Source) (c : Certificate) (t : RawTable) (h : TableOK s c t)
    (q : Fin t.codes.length) (i : Fin c.rank) :
    digits c t q.val i < s.prime ^ (s.precision - exponent c i) := h.1.2.2.1 q i

/-- The checked list contains every bounded Smith tuple, exactly once.  This is
finite-carrier coverage, separate from the transition equations. -/
theorem carrier_complete (s : Source) (c : Certificate) (t : RawTable) (h : TableOK s c t)
    (d : Fin c.rank → Nat) (hd : ∀ i, d i < s.prime ^ (s.precision - exponent c i)) :
    ∃! q : Fin t.codes.length, ∀ i, digits c t q.val i = d i := by
  let Code := (i : Fin c.rank) → Fin (s.prime ^ (s.precision - exponent c i))
  let encode (q : Fin t.codes.length) : Code := fun i => ⟨digits c t q.val i, digit_bounds s c t h q i⟩
  have inj : Function.Injective encode := by
    intro q v hv
    exact h.1.2.2.2.1 q v (fun i => congrArg Fin.val (congrFun hv i))
  have cards : Fintype.card (Fin t.codes.length) = Fintype.card Code := by
    simpa only [Code, Fintype.card_fin, Fintype.card_pi] using h.1.1
  have onto : Function.Surjective encode := by
    by_contra hn
    have bad := Fintype.card_lt_of_injective_not_surjective encode inj hn
    omega
  obtain ⟨q, hq⟩ := onto (fun i => ⟨d i, hd i⟩)
  refine ⟨q, fun i => congrArg Fin.val (congrFun hq i), ?_⟩
  intro v hv
  exact h.1.2.2.2.1 v q (fun i => (hv i).trans (congrArg Fin.val (congrFun hq i)).symm)

/-- A table row is the reduced image of the existing explicit Smith representative. -/
theorem image_representative (s : Source) (c : Certificate) (t : RawTable)
    (hc : Accepted s c) (ht : TableOK s c t) (q : Fin t.codes.length) :
    image s c t q.val =
      compactRepresentative s c (digits c t q.val) ᵥ*
        (interpret (Entry.fraction s.modulus) s c).P := by
  let M := interpret (Entry.fraction s.modulus) s c
  let rep := compactRepresentative s c (digits c t q.val)
  have bounds := digit_bounds s c t ht q
  have hr := (compact_representative_correct s c hc (digits c t q.val) bounds).1
  have rotated : (rep ᵥ* M.P) ᵥ* M.V =
      (fun i => (digits c t q.val i : ZMod s.modulus) * scales _ s c i) :=
    funext fun i => (hr i).2
  have eq := hc.2.2.2.2.2.2
  rw [interpret_residue_eq s c hc.2.2.2.1] at eq
  obtain ⟨_, _, _, _, _, hV, _, _⟩ := eq
  change M.V * M.Vi = 1 at hV
  unfold image
  rw [interpret_residue_eq s c hc.2.2.2.1]
  change _ ᵥ* M.Vi = rep ᵥ* M.P
  rw [← rotated, Matrix.vecMul_vecMul _ M.V, hV, Matrix.vecMul_one]

/-- The result promises both the terminal observation and the whole protected
future of the final table code, for every chronological word of the actual source. -/
def Conclusion (s : Source) (c : Certificate) (t : RawTable) : Prop :=
  let M := interpret (Entry.fraction s.modulus) s c
  ∀ q : Fin t.codes.length, ∀ w : List (Fin s.actions.length),
    let final := runState (next s t) q.val w
    let initial := compactRepresentative s c (digits c t q.val)
    final < t.codes.length ∧
    output s t final = initial ᵥ* (product M.A w * M.B) ∧
    sourceObservations s (compactRepresentative s c (digits c t final)) =
      sourceObservations s (initial ᵥ* product M.A w)

/-- A finite exact table check, together with the independent source certificate,
licenses all words.  This does not rely on sampling trajectories or timing tests. -/
theorem table_sound (s : Source) (c : Certificate) (t : RawTable)
    (hc : Accepted s c) (ht : TableOK s c t) : Conclusion s c t := by
  let R := interpret (Entry.residue s.modulus) s c
  let M := interpret (Entry.fraction s.modulus) s c
  have model : R = M := interpret_residue_eq s c hc.2.2.2.1
  have closed (q : Nat) (hq : q < t.codes.length) (a : Fin s.actions.length) :
      next s t q a < t.codes.length := ht.1.2.2.2.2.2.2.1 ⟨q,hq⟩ a
  have step (q : Nat) (hq : q < t.codes.length) (a : Fin s.actions.length) :
      image s c t (next s t q a) = image s c t q ᵥ* M.T a := by
    rw [← model]
    exact ht.2.1 ⟨q,hq⟩ a
  intro q w
  obtain ⟨valid, sim⟩ := run_image M.T (next s t) (image s c t)
    (fun i => i < t.codes.length) closed step q.val q.isLt w
  let final : Fin t.codes.length := ⟨runState (next s t) q.val w, valid⟩
  let initial := compactRepresentative s c (digits c t q.val)
  have first := image_representative s c t hc ht q
  have last := image_representative s c t hc ht final
  have words := (accepted_canonical s c hc).1 w
  have out := ht.2.2 final
  change output s t final.val = image s c t final.val ᵥ* R.C at out
  rw [model] at out
  refine ⟨valid, ?_, ?_⟩
  · change output s t final.val = initial ᵥ* (product M.A w * M.B)
    rw [out, sim, first, words]
    simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc]
    rfl
  · have eq := hc.2.2.2.2.2.2
    rw [interpret_residue_eq s c hc.2.2.2.1] at eq
    have commute : product M.A w * M.P = M.P * product M.T w := by
      simpa only [Matrix.mul_one] using
        future_outputs M.A M.P M.P M.T 1 (Matrix.mul_one M.P) eq.2.1 w
    have coord : compactRepresentative s c (digits c t final.val) ᵥ* M.P =
        (initial ᵥ* product M.A w) ᵥ* M.P := by
      rw [← last, sim, first, Matrix.vecMul_vecMul initial (product M.A w) M.P,
        commute, ← Matrix.vecMul_vecMul initial M.P (product M.T w)]
    apply funext
    exact ((accepted_canonical s c hc).2.1 _ _).mpr coord

theorem check_sound (s : Source) (c : Certificate) (t : RawTable)
    (hc : Accepted s c) (h : check s c t = true) : Conclusion s c t :=
  table_sound s c t hc ((checked_iff s c t).mp h)

end SpectralCertificates.ObservationTable
