import Std

/-!
# A small logical kernel for relational wave-lens normalization

This file formalizes only dependent lens composition, preservation of a declared
consequence, natural-number ranking, and uniqueness of normal forms under an
explicit confluence hypothesis. It does not formalize differential calculus,
Northcott's theorem, number-theoretic conjectures, wave optics, or quantum fields.
The missing analytic/arithmetic hypotheses cannot be supplied by these logical
theorems. Every theorem below has an explicit kernel axiom audit in the companion
receipt. No imported mathematical statement is admitted as an axiom here.
-/

namespace RWLCNormalization

universe u v w p q s

/-- A dependent forward/backward interface. The backward fibre is based at the
    actual forward value; this is not an assertion that forward is invertible. -/
structure DependentLens (X : Type u) (Y : Type v)
    (PX : X → Type p) (PY : Y → Type q) where
  forward : X → Y
  backward : (x : X) → PY (forward x) → PX x

def identityLens {X : Type u} (PX : X → Type p) :
    DependentLens X X PX PX :=
  ⟨id, fun _ p => p⟩

def composeLens {X : Type u} {Y : Type v} {Z : Type w}
    {PX : X → Type p} {PY : Y → Type q} {PZ : Z → Type s}
    (f : DependentLens X Y PX PY) (g : DependentLens Y Z PY PZ) :
    DependentLens X Z PX PZ :=
  ⟨fun x => g.forward (f.forward x),
   fun x pz => f.backward x (g.backward (f.forward x) pz)⟩

theorem backward_compose {X : Type u} {Y : Type v} {Z : Type w}
    {PX : X → Type p} {PY : Y → Type q} {PZ : Z → Type s}
    (f : DependentLens X Y PX PY) (g : DependentLens Y Z PY PZ)
    (x : X) (pz : PZ (g.forward (f.forward x))) :
    (composeLens f g).backward x pz =
      f.backward x (g.backward (f.forward x) pz) := rfl

theorem lens_left_identity {X : Type u} {Y : Type v}
    {PX : X → Type p} {PY : Y → Type q}
    (f : DependentLens X Y PX PY) :
    composeLens (identityLens PX) f = f := rfl

theorem lens_right_identity {X : Type u} {Y : Type v}
    {PX : X → Type p} {PY : Y → Type q}
    (f : DependentLens X Y PX PY) :
    composeLens f (identityLens PY) = f := rfl

theorem lens_associative {X Y Z W : Type u}
    {PX : X → Type p} {PY : Y → Type p} {PZ : Z → Type p} {PW : W → Type p}
    (f : DependentLens X Y PX PY) (g : DependentLens Y Z PY PZ)
    (h : DependentLens Z W PZ PW) :
    composeLens (composeLens f g) h = composeLens f (composeLens g h) := rfl

/-- Finite forward reduction paths. -/
inductive Reach {X : Type u} (r : X → X → Prop) : X → X → Prop where
  | refl (x : X) : Reach r x x
  | step {x y z : X} : r x y → Reach r y z → Reach r x z

def Normal {X : Type u} (r : X → X → Prop) (x : X) : Prop :=
  ∀ y, ¬ r x y

def Confluent {X : Type u} (r : X → X → Prop) : Prop :=
  ∀ x y z, Reach r x y → Reach r x z →
    ∃ w, Reach r y w ∧ Reach r z w

theorem reach_trans {X : Type u} {r : X → X → Prop} {x y z : X}
    (hxy : Reach r x y) (hyz : Reach r y z) : Reach r x z := by
  induction hxy with
  | refl => exact hyz
  | step hxy _ ih => exact .step hxy (ih hyz)

theorem consequence_preserved {X : Type u} {C : Type v}
    {r : X → X → Prop} (consequence : X → C)
    (safe : ∀ x y, r x y → consequence x = consequence y)
    {x y : X} (hxy : Reach r x y) : consequence x = consequence y := by
  induction hxy with
  | refl => rfl
  | step h _ ih => exact (safe _ _ h).trans ih

theorem normal_reaches_only_self {X : Type u} {r : X → X → Prop}
    {x y : X} (hn : Normal r x) (hxy : Reach r x y) : x = y := by
  cases hxy with
  | refl => rfl
  | step h _ => exact False.elim (hn _ h)

theorem confluence_unique_normal_form {X : Type u} {r : X → X → Prop}
    (hc : Confluent r) {x a b : X}
    (ha : Reach r x a) (hb : Reach r x b)
    (hna : Normal r a) (hnb : Normal r b) : a = b := by
  obtain ⟨w, haw, hbw⟩ := hc x a b ha hb
  exact (normal_reaches_only_self hna haw).trans
    (normal_reaches_only_self hnb hbw).symm

/-- The relation is reversed for accessibility: successors have smaller rank. -/
theorem rank_wellFounded {X : Type u} {r : X → X → Prop}
    (rank : X → Nat) (decreases : ∀ x y, r x y → rank y < rank x) :
    WellFounded (fun y x => r x y) :=
  Subrelation.wf (fun h => decreases _ _ h) (measure rank).wf

theorem rank_has_normal_form {X : Type u} {r : X → X → Prop}
    (rank : X → Nat) (decreases : ∀ x y, r x y → rank y < rank x)
    (x : X) : ∃ y, Reach r x y ∧ Normal r y := by
  apply (rank_wellFounded rank decreases).induction x
  intro x ih
  classical
  by_cases h : ∃ y, r x y
  · obtain ⟨y, hxy⟩ := h
    obtain ⟨z, hyz, hnz⟩ := ih y hxy
    exact ⟨z, .step hxy hyz, hnz⟩
  · exact ⟨x, .refl x, fun y hxy => h ⟨y, hxy⟩⟩

theorem rank_confluence_has_unique_normal_form {X : Type u} {r : X → X → Prop}
    (rank : X → Nat) (decreases : ∀ x y, r x y → rank y < rank x)
    (hc : Confluent r) (x : X) :
    ∃ y, (Reach r x y ∧ Normal r y) ∧
      ∀ z, Reach r x z → Normal r z → z = y := by
  obtain ⟨y, hxy, hny⟩ := rank_has_normal_form rank decreases x
  exact ⟨y, ⟨hxy, hny⟩, fun z hxz hnz =>
    confluence_unique_normal_form hc hxz hxy hnz hny⟩

theorem rank_forbids_two_way_steps {X : Type u} {r : X → X → Prop}
    (rank : X → Nat) (decreases : ∀ x y, r x y → rank y < rank x)
    {x y : X} (hxy : r x y) : ¬ r y x := by
  intro hyx
  exact Nat.lt_asymm (decreases _ _ hxy) (decreases _ _ hyx)

theorem rank_no_infinite_path {X : Type u} {r : X → X → Prop}
    (rank : X → Nat) (decreases : ∀ x y, r x y → rank y < rank x) :
    ¬ ∃ path : Nat → X, ∀ n, r (path n) (path (n + 1)) := by
  rintro ⟨path, hp⟩
  have bound : ∀ n, rank (path n) + n ≤ rank (path 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hd := decreases _ _ (hp n)
      omega
  have := bound (rank (path 0) + 1)
  omega

/-- A normal form is a complete invariant of consequences only if equal
    consequences can be joined. Mere preservation does not give completeness. -/
theorem normal_forms_classify_consequences {X : Type u} {C : Type v}
    {r : X → X → Prop} (consequence : X → C) (nf : X → X)
    (safe : ∀ x y, r x y → consequence x = consequence y)
    (reaches : ∀ x, Reach r x (nf x))
    (normal : ∀ x, Normal r (nf x))
    (complete : ∀ x y, consequence x = consequence y →
      ∃ z, Reach r x z ∧ Reach r y z) (x y : X) :
    nf x = nf y ↔ consequence x = consequence y := by
  have hx := consequence_preserved consequence safe (reaches x)
  have hy := consequence_preserved consequence safe (reaches y)
  constructor
  · intro h
    exact hx.trans ((congrArg consequence h).trans hy.symm)
  · intro h
    have hnf : consequence (nf x) = consequence (nf y) := hx.symm.trans (h.trans hy)
    obtain ⟨z, hxz, hyz⟩ := complete (nf x) (nf y) hnf
    exact (normal_reaches_only_self (normal x) hxz).trans
      (normal_reaches_only_self (normal y) hyz).symm

/-- Termination alone does not force confluence: a source has two distinct sinks. -/
inductive Fork where
  | source | left | right
  deriving DecidableEq

def forkStep : Fork → Fork → Prop
  | .source, .left => True
  | .source, .right => True
  | _, _ => False

def forkRank : Fork → Nat
  | .source => 1
  | _ => 0

theorem fork_terminates : ∀ x y, forkStep x y → forkRank y < forkRank x := by
  intro x y h
  cases x <;> cases y <;> simp_all [forkStep, forkRank]

theorem fork_two_normal_forms :
    Reach forkStep .source .left ∧ Normal forkStep .left ∧
    Reach forkStep .source .right ∧ Normal forkStep .right ∧
    Fork.left ≠ Fork.right := by
  refine ⟨.step (y := Fork.left) True.intro (.refl _), ?_,
    .step (y := Fork.right) True.intro (.refl _), ?_, ?_⟩
  · intro y
    cases y <;> simp [forkStep]
  · intro y
    cases y <;> simp [forkStep]
  · intro h
    cases h

end RWLCNormalization
