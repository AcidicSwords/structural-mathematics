import SATFormal

/-!
# Exact physical simulation under a finite letter map

A source alphabet is stored as tagged raw symbols. A transition reads a raw
symbol through the supplied letter map, or reads an already written work
symbol directly. It writes one work symbol and makes exactly the simulated
head move. This permits arbitrary, including noninjective, letter maps without
violating the machine's injective input-alphabet requirement.

This is an original construction from the imported Cook machine/tape APIs.
It supplies an exact finite-alphabet target for the binary CNFSAT language.
It does not define or identify a separate full NP class over every alphabet.
-/

namespace NextResolution.AlphabetProjection

open PvsNP Turing

variable {α β : Type} [Finite α]

def read (M : Machine β) (f : α → β) : α ⊕ M.Symbol → M.Symbol
  | .inl a => M.input (f a)
  | .inr s => s

@[reducible] def lift (M : Machine β) (f : α → β) : Machine α := by
  letI : Finite M.Symbol := M.symbolFinite
  exact {
    State := M.State
    Symbol := α ⊕ M.Symbol
    stateFinite := M.stateFinite
    symbolFinite := inferInstance
    initial := M.initial
    blank := .inr M.blank
    input := ⟨Sum.inl, Sum.inl_injective⟩
    input_ne_blank := by intro a; exact Sum.inl_ne_inr
    transition := fun q s =>
      let out := M.transition q (read M f s)
      (out.1, .inr out.2.1, out.2.2) }

def readPointed (M : Machine β) (f : α → β) :
    @PointedMap (lift M f).Symbol M.Symbol (lift M f).tapeInhabited M.tapeInhabited :=
  @PointedMap.mk _ _ (lift M f).tapeInhabited M.tapeInhabited (read M f) rfl

def project (M : Machine β) (f : α → β) (c : (lift M f).Config) : M.Config :=
  ⟨c.state, @Tape.map _ _ (lift M f).tapeInhabited M.tapeInhabited (readPointed M f) c.tape⟩

theorem project_tick (M : Machine β) (f : α → β) (c : (lift M f).Config) :
    project M f ((lift M f).tick c) = M.tick (project M f c) := by
  cases c with
  | mk state tape =>
    cases state with
    | inr b => rfl
    | inl q =>
      let _ := (lift M f).tapeInhabited
      let _ := M.tapeInhabited
      simp only [project, Machine.tick, lift]
      rw [Tape.map_move, Tape.map_write]
      rfl

theorem project_run (M : Machine β) (f : α → β) (t : Nat) (c : (lift M f).Config) :
    project M f ((lift M f).run t c) = M.run t (project M f c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => rw [Machine.run_succ, ih, project_tick, Machine.run_succ]

theorem project_start (M : Machine β) (f : α → β) (w : List α) :
    project M f ((lift M f).start w) = M.start (w.map f) := by
  simp only [project, Machine.start, Tape.map_mk₁, List.map_map]
  rfl

/-- The answer state is preserved at every exact physical tick. -/
theorem run_state (M : Machine β) (f : α → β) (w : List α) (t : Nat) :
    ((lift M f).run t ((lift M f).start w)).state =
      (M.run t (M.start (w.map f))).state := by
  have h := congrArg Machine.Config.state (project_run M f t ((lift M f).start w))
  rw [project_start] at h
  exact h

theorem accepts (M : Machine β) (f : α → β) (w : List α) :
    (lift M f).Accepts w ↔ M.Accepts (w.map f) := by
  simp only [Machine.Accepts, run_state]

theorem haltsWithin (M : Machine β) (f : α → β) (w : List α) (t : Nat) :
    (lift M f).HaltsWithin w t ↔ M.HaltsWithin (w.map f) t := by
  simp only [Machine.HaltsWithin, run_state]

theorem polyTime (M : Machine β) (f : α → β) (h : M.PolyTime) :
    (lift M f).PolyTime := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun w => ?_⟩
  rw [haltsWithin]
  simpa only [List.length_map] using hd (w.map f)

/-- Letterwise inverse images preserve P, with no increase in physical ticks. -/
theorem preimage_mem_POver (f : α → β) (L : Set (List β))
    (h : L ∈ POver β) : {w : List α | w.map f ∈ L} ∈ POver α := by
  obtain ⟨M, htime, hdec⟩ := h
  exact ⟨lift M f, polyTime M f htime, fun w => (hdec (w.map f)).trans (accepts M f w).symm⟩

/-- A section gives the reverse physical simulation as well. -/
theorem retract_mem_POver_iff [Finite β] (f : α → β) (e : β → α)
    (he : Function.LeftInverse f e) (L : Set (List β)) :
    {w : List α | w.map f ∈ L} ∈ POver α ↔ L ∈ POver β := by
  constructor
  · intro h
    have back := preimage_mem_POver e _ h
    have eq : {w : List β | (w.map e).map f ∈ L} = L := by
      ext w
      have he' : f ∘ e = id := funext he
      simp only [List.map_map, he', List.map_id, Set.mem_ofPred_eq]
    exact eq ▸ back
  · exact preimage_mem_POver f L

/-- Fix two different letters: all other source letters map to the first bit. -/
def bitProjection (_a₀ a₁ : α) [DecidableEq α] : α → Bool :=
  fun a => decide (a = a₁)

def bitSection (a₀ a₁ : α) : Bool → α := fun b => if b then a₁ else a₀

omit [Finite α] in
theorem bit_retraction [DecidableEq α] (a₀ a₁ : α) (hne : a₀ ≠ a₁) :
    Function.LeftInverse (bitProjection a₀ a₁) (bitSection a₀ a₁) := by
  intro b
  cases b <;> simp [bitProjection, bitSection, hne]

def projectedCNFSAT (a₀ a₁ : α) [DecidableEq α] : Set (List α) :=
  {w | w.map (bitProjection a₀ a₁) ∈ PvsNP.CNFSAT}

/-- A finite alphabet with two different letters has an exact physical SAT
representative equivalent to the binary P-versus-NP target. -/
theorem projectedCNFSAT_mem_P_iff [DecidableEq α] (a₀ a₁ : α) (hne : a₀ ≠ a₁) :
    projectedCNFSAT a₀ a₁ ∈ POver α ↔ PvsNP.P = PvsNP.NP := by
  rw [projectedCNFSAT, retract_mem_POver_iff (bitProjection a₀ a₁)
    (bitSection a₀ a₁) (bit_retraction a₀ a₁ hne)]
  exact PvsNP.SATAssignment.p_eq_np_iff_CNFSAT_mem_P_verified.symm


/-- The actual signed scalar, read on projected source words. -/
noncomputable def signedValue [DecidableEq α] (a₀ a₁ : α) (w : List α) : ℚ :=
  SignedSourceAdapter.wordNetwork (w.map (bitProjection a₀ a₁))

omit [Finite α] in
theorem signedValue_nonzero_iff [DecidableEq α] (a₀ a₁ : α) (w : List α) :
    signedValue a₀ a₁ w ≠ 0 ↔ w ∈ projectedCNFSAT a₀ a₁ :=
  SignedSourceAdapter.word_nonzero_iff_CNFSAT _

omit [Finite α] in
/-- The structural description budgets survive this length-preserving change
of finite input alphabet. This is not a partition-evaluation runtime bound. -/
theorem signed_description_bounds [DecidableEq α] (a₀ a₁ : α) (w : List α) :
    SignedSourceAdapter.wordCells (w.map (bitProjection a₀ a₁)) ≤ 31 * w.length + 1 ∧
    SignedSourceAdapter.wordLocalVertices (w.map (bitProjection a₀ a₁)) ≤ 122 * w.length + 2 := by
  constructor
  · simpa only [List.length_map] using
      SignedSourceAdapter.word_cell_bound (w.map (bitProjection a₀ a₁))
  · simpa only [List.length_map] using
      SignedSourceAdapter.word_local_vertex_bound (w.map (bitProjection a₀ a₁))

/-- This is a necessary and sufficient physical-machine criterion over the
chosen finite alphabet. The machine and exponent precede every input word. -/
theorem equality_iff_signed_clock [DecidableEq α] (a₀ a₁ : α) (hne : a₀ ≠ a₁) :
    PvsNP.P = PvsNP.NP ↔
      ∃ (M : Machine α) (d : Nat), ∀ w : List α, ∃ b : Bool,
        (M.run (w.length ^ d + d) (M.start w)).state = .inr b ∧
        (b = true ↔ signedValue a₀ a₁ w ≠ 0) := by
  rw [← projectedCNFSAT_mem_P_iff a₀ a₁ hne,
    Resolution.MachineQuantifiers.mem_POver_iff_exactClock]
  simp only [Resolution.MachineQuantifiers.ExactClock, signedValue_nonzero_iff]

/-- The exact negation defeats every physical machine and every polynomial
clock; a lower bound for one tensor contraction scheme does not fill it. -/
theorem separation_iff_signed_obstruction [DecidableEq α]
    (a₀ a₁ : α) (hne : a₀ ≠ a₁) :
    PvsNP.P ≠ PvsNP.NP ↔
      ∀ (M : Machine α) (d : Nat), ∃ w : List α,
        ¬ ∃ b : Bool,
          (M.run (w.length ^ d + d) (M.start w)).state = .inr b ∧
          (b = true ↔ signedValue a₀ a₁ w ≠ 0) := by
  classical
  simpa only [not_exists, not_forall] using
    not_congr (equality_iff_signed_clock a₀ a₁ hne)

/-- Every finite alphabet of the stated minimum size admits the target. -/
theorem every_finite_alphabet_target [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) :
    ∃ a₀ a₁ : α, a₀ ≠ a₁ ∧
      (PvsNP.P = PvsNP.NP ↔
        ∃ (M : Machine α) (d : Nat), ∀ w : List α, ∃ b : Bool,
          (M.run (w.length ^ d + d) (M.start w)).state = .inr b ∧
          (b = true ↔ signedValue a₀ a₁ w ≠ 0)) := by
  obtain ⟨a₀, a₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
  exact ⟨a₀, a₁, hne, equality_iff_signed_clock a₀ a₁ hne⟩

end NextResolution.AlphabetProjection

