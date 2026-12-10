import Std

/-! Exact path cost, residual witnesses and the tight-path exclusion.

The state and step relation may encode partial arithmetic, historical
target credit, registers and clean return boundaries. This generic theorem
does not by itself establish a particular parser, heuristic or circuit model.
-/
namespace PricedReceiver

universe u v

inductive Path {State : Type u} (Step : State → State → Nat → Prop) :
    State → State → Nat → Prop where
  | done (x : State) : Path Step x x 0
  | next {x y z : State} {c n : Nat} :
      Step x y c → Path Step y z n → Path Step x z (c + n)

variable {State : Type u} {Step : State → State → Nat → Prop}

def Consistent (Step : State → State → Nat → Prop) (h : State → Nat) : Prop :=
  ∀ ⦃x y c⦄, Step x y c → h x ≤ c + h y

def Tight (Step : State → State → Nat → Prop) (h : State → Nat) :
    State → State → Nat → Prop :=
  fun x y c => Step x y c ∧ h x = c + h y

def Residual (Step : State → State → Nat → Prop) (h : State → Nat) :
    State → State → Nat → Prop :=
  fun x y r => ∃ c, Step x y c ∧ c + h y = h x + r

theorem cost_lower {h : State → Nat} (ok : Consistent Step h)
    {x z : State} {n : Nat} (p : Path Step x z n) : h x ≤ n + h z := by
  induction p with
  | done => omega
  | next e _ ih =>
    have loc := ok e
    omega

theorem path_residual {h : State → Nat} (ok : Consistent Step h)
    {x z : State} {n : Nat} (p : Path Step x z n) :
    ∃ r, Path (Residual Step h) x z r ∧ n + h z = h x + r := by
  induction p with
  | done x => exact ⟨0, Path.done x, by omega⟩
  | @next x y z c n e _ ih =>
    obtain ⟨r, rp, eq⟩ := ih
    have loc := ok e
    refine ⟨(c + h y - h x) + r, Path.next ?_ rp, by omega⟩
    exact ⟨c, e, by omega⟩

theorem equality_forces_tight {h : State → Nat} (ok : Consistent Step h)
    {x z : State} {n : Nat} (p : Path Step x z n)
    (eq : h x = n + h z) : Path (Tight Step h) x z n := by
  induction p with
  | done x => exact Path.done x
  | @next x y z c n e tail ih =>
    have loc := ok e
    have rem := cost_lower ok tail
    exact Path.next ⟨e, by omega⟩ (ih (by omega))

theorem closed_transfer {P : State → Prop}
    (closed : ∀ ⦃x y c⦄, Step x y c → P x → P y)
    {x z : State} {n : Nat} (p : Path Step x z n) (hx : P x) : P z := by
  induction p with
  | done => exact hx
  | next e _ ih => exact ih (closed e hx)

theorem no_tight_increment {h : State → Nat} {P : State → Prop}
    (ok : Consistent Step h)
    (closed : ∀ ⦃x y c⦄, Tight Step h x y c → P x → P y)
    {x z : State} {n : Nat} (p : Path Step x z n)
    (hx : P x) (hz : ¬ P z) (terminal : h z = 0) : h x + 1 ≤ n := by
  have bound := cost_lower ok p
  by_cases exactCost : h x = n + h z
  · exact False.elim (hz (closed_transfer closed
      (equality_forces_tight ok p exactCost) hx))
  · omega

theorem acquisition_lift {Physical : Type v}
    {Concrete : Physical → Physical → Nat → Prop}
    {R : Physical → State → Prop}
    (lift : ∀ ⦃a x y c⦄, R a x → Step x y c →
      ∃ b, Concrete a b c ∧ R b y)
    {x z : State} {n : Nat} (p : Path Step x z n)
    {a : Physical} (ha : R a x) :
    ∃ b, Path Concrete a b n ∧ R b z := by
  induction p generalizing a with
  | done => exact ⟨a, Path.done a, ha⟩
  | next e _ ih =>
    obtain ⟨b, eb, hb⟩ := lift ha e
    obtain ⟨d, ed, hd⟩ := ih hb
    exact ⟨d, Path.next eb ed, hd⟩


end PricedReceiver
