import PureParameters

/-!
# Actual CNF substitution and compositional pure-literal elimination

Satisfied clauses are removed and falsified occurrences are deleted.  The
residual is an actual CNF, and every residual witness has an explicit source
lift.  A pure-polarity certificate is needed only for the converse existence
direction.  Pure traces can include goals as unit clauses before acquisition.
-/

namespace HallPush.PureRestriction

open PvsNP.CNF HallPush.PureParameters

variable {n : Nat}

def atom : Literal (Fin n) → Fin n
  | .pos z => z
  | .neg z => z

def Hit (v : Fin n) (value : Bool) (c : Clause (Fin n)) : Prop :=
  ∃ l ∈ c, atom l = v ∧ l.Sat (fun _ => value)

instance (value : Bool) (l : Literal (Fin n)) :
    Decidable (l.Sat (fun _ : Fin n => value)) := by
  cases l <;> unfold Literal.Sat <;> infer_instance

instance (v : Fin n) (value : Bool) (c : Clause (Fin n)) :
    Decidable (Hit v value c) :=
  inferInstanceAs (Decidable (∃ l ∈ c, atom l = v ∧ l.Sat (fun _ => value)))

def erase (v : Fin n) (c : Clause (Fin n)) : Clause (Fin n) :=
  c.filter (fun l => decide (atom l ≠ v))

def restrict (F : Formula (Fin n)) (v : Fin n) (value : Bool) : Formula (Fin n) :=
  (F.filter (fun c => decide (¬ Hit v value c))).map (erase v)

theorem literal_pin_at (v : Fin n) (value : Bool) (w : Fin n → Bool)
    (l : Literal (Fin n)) (h : atom l = v) :
    l.Sat (pin v value w) ↔ l.Sat (fun _ => value) := by
  cases l with
  | pos z => change z = v at h; subst z; simp [Literal.Sat, pin]
  | neg z => change z = v at h; subst z; simp [Literal.Sat, pin]

theorem literal_pin_other (v : Fin n) (value : Bool) (w : Fin n → Bool)
    (l : Literal (Fin n)) (h : atom l ≠ v) :
    l.Sat (pin v value w) ↔ l.Sat w := by
  cases l with
  | pos z => change z ≠ v at h; simp [Literal.Sat, pin, h]
  | neg z => change z ≠ v at h; simp [Literal.Sat, pin, h]

theorem restriction_exact (F : Formula (Fin n)) (v : Fin n) (value : Bool)
    (w : Fin n → Bool) :
    Sat w (restrict F v value) ↔ Sat (pin v value w) F := by
  constructor
  · intro hw c hc
    by_cases hh : Hit v value c
    · obtain ⟨l, hl, hav, hls⟩ := hh
      exact ⟨l, hl, (literal_pin_at v value w l hav).mpr hls⟩
    · have hcr : erase v c ∈ restrict F v value :=
        List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simpa using hh⟩, rfl⟩
      obtain ⟨l, hl, hs⟩ := hw _ hcr
      obtain ⟨hlc, hav⟩ := List.mem_filter.mp hl
      exact ⟨l, hlc, (literal_pin_other v value w l (of_decide_eq_true hav)).mpr hs⟩
  · intro hw c hc
    obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hin, hhit⟩ := List.mem_filter.mp horig
    have hh : ¬ Hit v value orig := of_decide_eq_true hhit
    obtain ⟨l, hl, hs⟩ := hw orig hin
    have hav : atom l ≠ v := by
      intro hav
      exact hh ⟨l, hl, hav, (literal_pin_at v value w l hav).mp hs⟩
    exact ⟨l, List.mem_filter.mpr ⟨hl, by simpa using hav⟩,
      (literal_pin_other v value w l hav).mp hs⟩

theorem pure_restriction_exact (F : Formula (Fin n)) (v : Fin n) (value : Bool)
    (h : PureAt F v value) : Satisfiable F ↔ Satisfiable (restrict F v value) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, (restriction_exact F v value w).mpr
      (pure_pin_preserves F v value h w hw)⟩
  · rintro ⟨w, hw⟩
    exact ⟨pin v value w, (restriction_exact F v value w).mp hw⟩

def reduceTrace : List (Fin n × Bool) → Formula (Fin n) → Formula (Fin n)
  | [], F => F
  | (v, value) :: steps, F => reduceTrace steps (restrict F v value)

def LawfulTrace : List (Fin n × Bool) → Formula (Fin n) → Prop
  | [], _ => True
  | (v, value) :: steps, F => PureAt F v value ∧ LawfulTrace steps (restrict F v value)

def liftTrace : List (Fin n × Bool) → (Fin n → Bool) → (Fin n → Bool)
  | [], w => w
  | (v, value) :: steps, w => pin v value (liftTrace steps w)

theorem trace_lift_sound (steps : List (Fin n × Bool)) (F : Formula (Fin n))
    (w : Fin n → Bool) (hw : Sat w (reduceTrace steps F)) :
    Sat (liftTrace steps w) F := by
  induction steps generalizing F with
  | nil => exact hw
  | cons p ps ih =>
    exact (restriction_exact F p.1 p.2 (liftTrace ps w)).mp
      (ih (restrict F p.1 p.2) hw)

theorem lawful_trace_exact (steps : List (Fin n × Bool)) (F : Formula (Fin n))
    (h : LawfulTrace steps F) : Satisfiable F ↔ Satisfiable (reduceTrace steps F) := by
  induction steps generalizing F with
  | nil => rfl
  | cons p ps ih =>
    exact (pure_restriction_exact F p.1 p.2 h.1).trans (ih _ h.2)

def literalSize (F : Formula (Fin n)) : Nat :=
  (F.map List.length).sum

theorem erase_length_le (v : Fin n) (c : Clause (Fin n)) :
    (erase v c).length ≤ c.length := List.length_filter_le _ _

theorem restrict_length_le (F : Formula (Fin n)) (v : Fin n) (value : Bool) :
    (restrict F v value).length ≤ F.length := by
  simpa only [restrict, List.length_map] using
    List.length_filter_le (fun c => decide (¬ Hit v value c)) F

theorem restrict_literalSize_le (F : Formula (Fin n)) (v : Fin n) (value : Bool) :
    literalSize (restrict F v value) ≤ literalSize F := by
  induction F with
  | nil => simp [literalSize, restrict]
  | cons c F ih =>
    by_cases hh : Hit v value c
    · simpa [literalSize, restrict, hh] using
        (Nat.le_trans ih (Nat.le_add_left (literalSize F) c.length))
    · have he := erase_length_le v c
      simpa [literalSize, restrict, hh] using Nat.add_le_add he ih

/-- Full scans may be repeated at each certified substitution.  The expression
counts one visit per current clause and literal per pass, independently of
short-circuit evaluation.  Implementations may multiply this by their stated
fixed number of scans. -/
def scanSize (F : Formula (Fin n)) : Nat := F.length + literalSize F

theorem restrict_scanSize_le (F : Formula (Fin n)) (v : Fin n) (value : Bool) :
    scanSize (restrict F v value) ≤ scanSize F :=
  Nat.add_le_add (restrict_length_le F v value) (restrict_literalSize_le F v value)

def traceScanCost : List (Fin n × Bool) → Formula (Fin n) → Nat
  | [], _ => 0
  | (v, value) :: steps, F => scanSize F + traceScanCost steps (restrict F v value)

theorem trace_scan_polynomial_bound (steps : List (Fin n × Bool))
    (F : Formula (Fin n)) : traceScanCost steps F ≤ steps.length * scanSize F := by
  induction steps generalizing F with
  | nil => simp [traceScanCost]
  | cons p ps ih =>
    have hcost := ih (restrict F p.1 p.2)
    have hsize := restrict_scanSize_le F p.1 p.2
    have hmul := Nat.mul_le_mul_left ps.length hsize
    change scanSize F + traceScanCost ps (restrict F p.1 p.2) ≤
      (ps.length + 1) * scanSize F
    simp only [Nat.add_mul, Nat.one_mul]
    omega

end HallPush.PureRestriction
