import SpectralCertificates.ObservableSpan
import SpectralCertificates.ResearchCalculus

/-! Source-bound admission of the rank-two observation rule CO.03 into RC.05.

A source supplies the actual state transitions and protected observer. A witness
supplies a detector chart for these data over the residue ring modulo eight.
All matrix equations below are computable on their supplied entries. -/

namespace SpectralCertificates.CorpusAdmission

open Matrix
open scoped Matrix
open ResearchCalculus

abbrev R := ZMod 8
abbrev State := Fin 4 → R
abbrev Detector := Fin 2 → R

structure Source where
  step0 : Matrix (Fin 4) (Fin 4) R
  step1 : Matrix (Fin 4) (Fin 4) R
  observer : State
  deriving DecidableEq

structure Witness where
  step0 : Matrix (Fin 2) (Fin 2) R
  step1 : Matrix (Fin 2) (Fin 2) R
  interpret : Matrix (Fin 2) (Fin 4) R
  seed : Detector
  deriving DecidableEq

def Source.matrix (s : Source) : Bool → Matrix (Fin 4) (Fin 4) R
  | false => s.step0
  | true => s.step1

def Witness.matrix (w : Witness) : Bool → Matrix (Fin 2) (Fin 2) R
  | false => w.step0
  | true => w.step1

def Source.action (s : Source) (a : Bool) : State →ₗ[R] State :=
  (s.matrix a).mulVecLin

def Witness.action (w : Witness) (a : Bool) : Detector →ₗ[R] Detector :=
  (w.matrix a).mulVecLin

/-- The actual seed detector must be the requested observation row. -/
abbrev ProtectedEquation (s : Source) (w : Witness) : Prop :=
  w.seed ᵥ* w.interpret = s.observer

/-- The same interpretation must commute with each actual transition. -/
abbrev PullbackEquations (s : Source) (w : Witness) : Prop :=
  w.step0ᵀ * w.interpret = w.interpret * s.step0 ∧
  w.step1ᵀ * w.interpret = w.interpret * s.step1

/-- A sufficient generation certificate: the empty detector word and [false]
give the two vectors (1,0) and (1,1), a basis over the residue ring. -/
abbrev GenerationEquations (w : Witness) : Prop :=
  w.seed = ![1, 0] ∧ w.step0 *ᵥ w.seed = ![1, 1]

def Short (s : Source) (x y : State) : Prop :=
  ∀ u : List Bool, u.length < 2 →
    s.observer ⬝ᵥ run s.action x u = s.observer ⬝ᵥ run s.action y u

def AllWords (s : Source) (x y : State) : Prop :=
  ∀ u : List Bool, s.observer ⬝ᵥ run s.action x u = s.observer ⬝ᵥ run s.action y u

private instance : Nontrivial R := ⟨⟨0, 1, by decide⟩⟩

private instance : IsLocalRing R := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  have squares : ∀ b : R, b * b = 1 ∨ (1 - b) * (1 - b) = 1 := by decide
  rcases squares a with h | h
  · exact Or.inl ⟨⟨a, a, h, h⟩, rfl⟩
  · exact Or.inr ⟨⟨1-a, 1-a, h, h⟩, rfl⟩

private def rowMap (d : Detector) : Detector →ₗ[R] R where
  toFun z := d ⬝ᵥ z
  map_add' x y := dotProduct_add d x y
  map_smul' r x := dotProduct_smul r d x

/-- A detector is evaluated through the actual supplied chart. -/
def interpretation (w : Witness) : Detector →ₗ[R] (State →ₗ[R] R) where
  toFun d := (rowMap d).comp w.interpret.mulVecLin
  map_add' d e := LinearMap.ext fun z => add_dotProduct d e (w.interpret *ᵥ z)
  map_smul' r d := LinearMap.ext fun z => smul_dotProduct r d (w.interpret *ᵥ z)

private theorem protected_eval (s : Source) (w : Witness) (h : ProtectedEquation s w)
    (z : State) : interpretation w w.seed z = s.observer ⬝ᵥ z := by
  change w.seed ⬝ᵥ w.interpret *ᵥ z = _
  rw [dotProduct_mulVec, h]

private theorem intertwines (s : Source) (w : Witness) (h : PullbackEquations s w)
    (a : Bool) (d : Detector) :
    interpretation w (w.action a d) = (interpretation w d).comp (s.action a) := by
  have heq : (w.matrix a)ᵀ * w.interpret = w.interpret * s.matrix a := by
    cases a
    · exact h.1
    · exact h.2
  apply LinearMap.ext
  intro z
  change ((w.matrix a) *ᵥ d) ⬝ᵥ w.interpret *ᵥ z =
    d ⬝ᵥ w.interpret *ᵥ ((s.matrix a) *ᵥ z)
  simp only [dotProduct_mulVec, vecMul_mulVec, vecMul_vecMul, heq]

private theorem generated (w : Witness) (h : GenerationEquations w) :
    Submodule.span R (Horizon.wordValues w.action {w.seed} (fun _ => True)) = ⊤ := by
  let P := Submodule.span R (Horizon.wordValues w.action {w.seed} (fun _ => True))
  have h₀ : w.seed ∈ P :=
    Submodule.subset_span ⟨w.seed, rfl, [], trivial, rfl⟩
  have h₁ : w.step0 *ᵥ w.seed ∈ P :=
    Submodule.subset_span ⟨w.seed, rfl, [false], trivial, rfl⟩
  apply top_unique
  intro d _
  have hd : d = (d 0 - d 1) • w.seed + d 1 • (w.step0 *ᵥ w.seed) := by
    rw [h.2, h.1]
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
  rw [hd]
  exact P.add_mem (P.smul_mem _ h₀) (P.smul_mem _ h₁)

/-- The source's protected observations at lengths zero and one determine
observations on all chronological words, at exact residue equality. -/
theorem short_iff_all (s : Source) (w : Witness) (hProtected : ProtectedEquation s w)
    (hPull : PullbackEquations s w) (hGen : GenerationEquations w) (x y : State) :
    Short s x y ↔ AllWords s x y := by
  have h := ObservableSpan.uniform_future_horizon s.action w.action {w.seed}
    (interpretation w) (intertwines s w hPull) (generated w hGen) (⊥ : Ideal R) x y
  simpa [Short, AllWords, Module.finrank_fin_fun, protected_eval s w hProtected,
    sub_eq_zero] using h

private theorem code_short (s : Source) (w : Witness) (x y : State)
    (hProtected : ProtectedEquation s w) (hPull : PullbackEquations s w)
    (hCode : w.interpret *ᵥ x = w.interpret *ᵥ y) : Short s x y := by
  have eqDetector (d : Detector) : interpretation w d x = interpretation w d y :=
    congrArg (dotProduct d) hCode
  have atStep (a : Bool) : interpretation w w.seed (s.action a x) =
      interpretation w w.seed (s.action a y) := by
    have hd := eqDetector (w.action a w.seed)
    rwa [intertwines s w hPull a w.seed] at hd
  intro u hu
  rw [← protected_eval s w hProtected, ← protected_eval s w hProtected]
  match u with
  | [] => exact eqDetector w.seed
  | [a] => exact atStep a
  | _ :: _ :: rest =>
    simp only [List.length_cons] at hu
    omega

inductive Fact where
  | coordinates | «protected» | pullback | generated | short | future
  deriving DecidableEq, Fintype

/-- All facts live in one interpretation indexed by the very same source,
witness and two states. No rule accepts a theorem-name or JSON flag as evidence. -/
def Meaning (s : Source) (w : Witness) (x y : State) : Fact → Prop
  | .coordinates => w.interpret *ᵥ x = w.interpret *ᵥ y
  | .protected => ProtectedEquation s w
  | .pullback => PullbackEquations s w
  | .generated => GenerationEquations w
  | .short => Short s x y
  | .future => AllWords s x y

def prefixRule : Rule Fact := ⟨{.coordinates, .protected, .pullback}, .short⟩
def horizonRule : Rule Fact := ⟨{.protected, .pullback, .generated, .short}, .future⟩
def primitiveRules : Finset (Rule Fact) := {prefixRule, horizonRule}
def premiseSeeds : Finset Fact := {.coordinates, .protected, .pullback, .generated}

/-- Both conditional rules have checked mathematical interpretations. -/
theorem primitive_sound (s : Source) (w : Witness) (x y : State) :
    Sound (Meaning s w x y) (↑primitiveRules : Set (Rule Fact)) := by
  intro r hr hp
  rcases (show r = prefixRule ∨ r = horizonRule by simpa [primitiveRules] using hr) with rfl | rfl
  · exact code_short s w x y (hp .protected (by decide)) (hp .pullback (by decide))
      (hp .coordinates (by decide))
  · exact (short_iff_all s w (hp .protected (by decide)) (hp .pullback (by decide))
      (hp .generated (by decide)) x y).1 (hp .short (by decide))

/-- The supported conclusion has a two-node primitive proof tree. -/
theorem primitive_derivation :
    Derives (↑primitiveRules : Set (Rule Fact)) (↑premiseSeeds : Set Fact) .future := by
  have hShort : Derives (↑primitiveRules : Set (Rule Fact)) (↑premiseSeeds : Set Fact) .short := by
    apply Derives.rule (r := prefixRule) (by decide : prefixRule ∈ primitiveRules)
    intro p hp
    exact Derives.seed ((by decide : prefixRule.premises ⊆ premiseSeeds) hp)
  apply Derives.rule (r := horizonRule) (by decide : horizonRule ∈ primitiveRules)
  intro p hp
  by_cases heq : p = .short
  · exact heq ▸ hShort
  · apply Derives.seed
    change p ∈ premiseSeeds
    have included : horizonRule.premises ⊆ insert .short premiseSeeds := by decide
    exact (Finset.mem_insert.mp (included hp)).resolve_left heq

/-- Executable CO.03 admission through RC.05. Each initial fact is proved
for the actual supplied matrices and the specified state pair. -/
theorem checked_replay (s : Source) (w : Witness) (x y : State)
    (hProtected : ProtectedEquation s w) (hPull : PullbackEquations s w)
    (hGen : GenerationEquations w) (hCode : w.interpret.mulVec x = w.interpret.mulVec y) :
    AllWords s x y := by
  apply semantic_soundness (meaning := Meaning s w x y) (primitive_sound s w x y) _ primitive_derivation
  intro p hp
  cases p <;> first | exact hCode | exact hProtected | exact hPull | exact hGen |
    simp [premiseSeeds] at hp

/-- The observer at the empty word and after the first action recovers the
two chart coordinates. Together with checked CO.03 admission this yields a
kernel characterization of the protected behavior on all words. -/
theorem checked_characterization (s : Source) (w : Witness) (hProtected : ProtectedEquation s w)
    (hPull : PullbackEquations s w) (hGen : GenerationEquations w) (x y : State) :
    AllWords s x y ↔ w.interpret.mulVec x = w.interpret.mulVec y := by
  refine ⟨?_, checked_replay s w x y hProtected hPull hGen⟩
  intro he
  have h₀ : interpretation w w.seed x = interpretation w w.seed y := by
    simpa only [protected_eval s w hProtected] using he []
  have h₁ : interpretation w (w.action false w.seed) x =
      interpretation w (w.action false w.seed) y := by
    rw [intertwines s w hPull false w.seed]
    simpa only [LinearMap.comp_apply, protected_eval s w hProtected] using he [false]
  change w.seed ⬝ᵥ w.interpret *ᵥ x = w.seed ⬝ᵥ w.interpret *ᵥ y at h₀
  change (w.step0 *ᵥ w.seed) ⬝ᵥ w.interpret *ᵥ x =
    (w.step0 *ᵥ w.seed) ⬝ᵥ w.interpret *ᵥ y at h₁
  rw [hGen.1] at h₀
  rw [hGen.2] at h₁
  simp [dotProduct, Fin.sum_univ_two] at h₀ h₁
  funext i
  fin_cases i
  · exact h₀
  · simpa only [h₀, add_right_inj] using h₁

/-- Read the reviewed example's code directly from the supplied chart rows. -/
theorem coordinate_rows_iff (w : Witness)
    (hRows : w.interpret = ![![1,0,0,0], ![0,4,0,0]]) (x y : State) :
    w.interpret.mulVec x = w.interpret.mulVec y ↔ x 0 = y 0 ∧ 4 * x 1 = 4 * y 1 := by
  rw [hRows, funext_iff, Fin.forall_fin_two]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The first transition distinguishes a pair missed by the empty word.
Another pair agrees for the protected observer forever, while the observer
reading the second coordinate distinguishes it immediately. -/
theorem coordinate_counterexamples (s : Source) (w : Witness) (hProtected : ProtectedEquation s w)
    (hPull : PullbackEquations s w) (hGen : GenerationEquations w)
    (hRows : w.interpret = ![![1,0,0,0], ![0,4,0,0]]) :
    let zero : State := ![0,0,0,0]
    let oneY : State := ![0,1,0,0]
    let twoY : State := ![0,2,0,0]
    (s.observer ⬝ᵥ zero = s.observer ⬝ᵥ oneY ∧
      s.observer ⬝ᵥ run s.action zero [false] ≠ s.observer ⬝ᵥ run s.action oneY [false]) ∧
    (AllWords s zero twoY ∧ ¬ AllWords {s with observer := ![0,1,0,0]} zero twoY) := by
  have atEmpty (z : State) : s.observer ⬝ᵥ z = z 0 := by
    rw [← protected_eval s w hProtected]
    change w.seed ⬝ᵥ w.interpret *ᵥ z = _
    rw [hGen.1, hRows]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have atStep (z : State) : s.observer ⬝ᵥ s.action false z = z 0 + 4 * z 1 := by
    rw [← protected_eval s w hProtected]
    change ((interpretation w w.seed).comp (s.action false)) z = _
    rw [← intertwines s w hPull false]
    change (w.step0 *ᵥ w.seed) ⬝ᵥ w.interpret *ᵥ z = _
    rw [hGen.2, hRows]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  dsimp only
  constructor
  · constructor
    · rw [atEmpty, atEmpty]
      decide
    · simp only [run, atStep]
      decide
  · constructor
    · apply checked_replay s w _ _ hProtected hPull hGen
      exact (coordinate_rows_iff w hRows _ _).2 (by decide)
    · intro he
      exact (by decide : dotProduct (![0,1,0,0] : State) (![0,0,0,0] : State) ≠
        dotProduct (![0,1,0,0] : State) (![0,2,0,0] : State)) (he [])

end SpectralCertificates.CorpusAdmission

