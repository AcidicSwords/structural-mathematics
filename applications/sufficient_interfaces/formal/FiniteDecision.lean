import Std

namespace FiniteDecision

variable {S A : Type} (done : S → Prop) (next : S → A → Bool → S)

def Win : Nat → S → Prop
  | 0, s => done s
  | m+1, s => done s ∨ ∃ a, ∀ b, Win m (next s a b)

def Live (s : S) := ∀ m, ¬ Win done next m s

def Phi (T : S → Prop) (s : S) :=
  ¬done s ∧ ∀ a, ∃ b, T (next s a b)

theorem extend {m : Nat} {s : S} (h : Win done next m s) :
    Win done next (m+1) s := by
  induction m generalizing s with
  | zero => exact Or.inl h
  | succ m ih =>
    rcases h with hd | ⟨a, ha⟩
    · exact Or.inl hd
    · exact Or.inr ⟨a, fun b => ih (ha b)⟩

theorem mono {m n : Nat} {s : S} (le : m ≤ n) (h : Win done next m s) :
    Win done next n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact extend done next ih

theorem live_fixed (s : S) :
    Live done next s ↔ Phi done next (Live done next) s := by
  classical
  constructor
  · intro h
    refine ⟨h 0, ?_⟩
    intro a
    by_cases f : Live done next (next s a false)
    · exact ⟨false, f⟩
    by_cases t : Live done next (next s a true)
    · exact ⟨true, t⟩
    unfold Live at f t
    obtain ⟨i, hi⟩ := Classical.not_forall.mp f
    obtain ⟨j, hj⟩ := Classical.not_forall.mp t
    apply False.elim
    apply h (max i j + 1)
    refine Or.inr ⟨a, ?_⟩
    intro b
    cases b
    · exact mono done next (Nat.le_max_left i j) (Classical.byContradiction hi)
    · exact mono done next (Nat.le_max_right i j) (Classical.byContradiction hj)
  · rintro ⟨hd, hh⟩ (_ | m) w
    · exact hd w
    rcases w with d | ⟨a, ha⟩
    · exact hd d
    · obtain ⟨b, hb⟩ := hh a
      exact hb m (ha b)

theorem coinduct (T : S → Prop) (inv : ∀ x, T x → Phi done next T x)
    {s : S} (h : T s) : Live done next s := by
  intro m
  induction m generalizing s with
  | zero => exact (inv s h).1
  | succ m ih =>
    rintro (hd | ⟨a, ha⟩)
    · exact (inv s h).1 hd
    · obtain ⟨b, hb⟩ := (inv s h).2 a
      exact ih hb (ha b)

theorem finite_or_trap (s : S) :
    (¬ ∃ m, Win done next m s) ↔
      ∃ T : S → Prop, T s ∧ ∀ x, T x → Phi done next T x := by
  constructor
  · intro h
    exact ⟨Live done next, fun m w => h ⟨m,w⟩, fun x => (live_fixed done next x).mp⟩
  · rintro ⟨T, h, inv⟩ ⟨m,w⟩
    exact coinduct done next T inv h m w

theorem ranked (D : S → Prop) (r : S → Nat)
    (cert : ∀ s, D s → ¬done s → ∃ a, ∀ b, D (next s a b) ∧ r (next s a b) < r s)
    (m : Nat) (s : S) (ds : D s) (le : r s ≤ m) : Win done next m s := by
  induction m generalizing s with
  | zero =>
    change done s
    apply Classical.byContradiction
    intro h
    obtain ⟨a, ha⟩ := cert s ds h
    have := (ha false).2
    omega
  | succ m ih =>
    by_cases d : done s
    · exact Or.inl d
    obtain ⟨a, ha⟩ := cert s ds d
    refine Or.inr ⟨a, fun b => ih _ (ha b).1 ?_⟩
    have := (ha b).2
    omega

theorem transport {U : Type} (ready : U → Prop) (step : U → A → Bool → U)
    (c : S → U) (terminal : ∀ x, done x ↔ ready (c x))
    (commute : ∀ x a b, c (next x a b) = step (c x) a b) (m : Nat) (s : S) :
    Win done next m s ↔ Win ready step m (c s) := by
  induction m generalizing s with
  | zero => exact terminal s
  | succ m ih =>
    simp only [Win, terminal, ih, commute]

end FiniteDecision
