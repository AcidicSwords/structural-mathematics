import Greedy
import Marginal

/-!
From a three-bin weighted marginal to a satisfying assignment. The
conditional result uses no suffix enumeration in its selector. The
separate reference implementation supplies certified estimates by
exhaustive summation and is exponential in the remaining horizon.
-/
namespace Joint.Exec

def suffixes : Nat → List Picks
  | 0 => [[]]
  | n+1 =>
    let ys := suffixes n
    ys.map (List.cons 0) ++ ys.map (List.cons 1) ++ ys.map (List.cons 2)

theorem suffixes_length (n : Nat) : (suffixes n).length = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [suffixes,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem suffixes_mem (xs : Picks) (n : Nat) : xs ∈ suffixes n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => simp [suffixes]
  | succ n ih =>
    cases xs with
    | nil => simp [suffixes]
    | cons a xs =>
      have three : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
      rcases three a with rfl | rfl | rfl <;> simp [suffixes,ih]

theorem suffixes_nodup (n : Nat) : (suffixes n).Nodup := by
  induction n with
  | zero => simp [suffixes]
  | succ n ih =>
    have part (a : Fin 3) : ((suffixes n).map (List.cons a)).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun x e => x (List.cons.inj e).2) ih
    have distinct (a b : Fin 3) (ne : a ≠ b) :
        ∀ x ∈ (suffixes n).map (List.cons a), ∀ y ∈ (suffixes n).map (List.cons b), x ≠ y := by
      intro x hx y hy
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
      exact fun e => ne (List.cons.inj e).1
    rw [suffixes]
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨part _,part _,distinct _ _ (by decide)⟩,part _,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with left | right
    · exact distinct 0 2 (by decide) x left
    · exact distinct 1 2 (by decide) x right

def argmax3 (e : Fin 3 → Nat) : Fin 3 :=
  if e 1 ≤ e 0 ∧ e 2 ≤ e 0 then 0 else if e 2 ≤ e 1 then 1 else 2

theorem argmax3_best (e : Fin 3 → Nat) (k : Fin 3) : e k ≤ e (argmax3 e) := by
  have three : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
  unfold argmax3
  split
  · rcases three k with rfl | rfl | rfl <;> omega
  · split <;> rcases three k with rfl | rfl | rfl <;> omega

def signalStep (est : Picks → Fin 3 → Nat) (xs : Picks) := argmax3 (est xs)

variable {I : Type} [DecidableEq I] {m : Nat}

def signalWeight (F : LitForm I m) (xs a : Picks) : Nat :=
  if GoodPlan F (xs ++ a) then 8 * 3^(m-xs.length) else 1

def SignalAccurate (F : LitForm I m) (est : Picks → Fin 3 → Nat) : Prop :=
  ∀ xs, Viable (GoodPlan F) xs → xs.length < m →
    MarginalClose (suffixes (m-xs.length)) (signalWeight F xs) List.head? (est xs)

theorem entry_mass {A : Type} {a : A} {ys : List A} (w : A → Nat)
    (ha : a ∈ ys) : w a ≤ mass ys w := by
  induction ys with
  | nil => contradiction
  | cons b bs ih =>
    rw [mass]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h
      omega

theorem signal_rare (F : LitForm I m) {xs : Picks} (v : Viable (GoodPlan F) xs) :
    0 < mass (suffixes (m-xs.length)) (signalWeight F xs) ∧
    8 * badMass (suffixes (m-xs.length)) (signalWeight F xs)
        (fun a => GoodPlan F (xs ++ a)) ≤ mass (suffixes (m-xs.length)) (signalWeight F xs) := by
  obtain ⟨a,ha⟩ := v
  have len := ha.1
  rw [List.length_append] at len
  have mem := (suffixes_mem a (m-xs.length)).mpr (by omega)
  have lower := entry_mass (signalWeight F xs) mem
  rw [show signalWeight F xs a = 8 * 3^(m-xs.length) from if_pos ha] at lower
  have bad (ys : List Picks) :
      badMass ys (signalWeight F xs) (fun a => GoodPlan F (xs ++ a)) ≤ ys.length := by
    unfold badMass
    induction ys with
    | nil => exact Nat.le_refl _
    | cons b bs ih =>
      rw [mass,List.length_cons]
      by_cases h : GoodPlan F (xs ++ b)
      · rw [if_pos h]
        omega
      · rw [if_neg h,show signalWeight F xs b = 1 from if_neg h]
        omega
  have bound := bad (suffixes (m-xs.length))
  rw [suffixes_length] at bound
  have pos : 0 < 3^(m-xs.length) := Nat.pow_pos (by decide)
  omega

omit [DecidableEq I] in
theorem signal_pick (F : LitForm I m) {xs : Picks} (short : xs.length < m) :
    ∀ a ∈ suffixes (m-xs.length), GoodPlan F (xs ++ a) → ∃ j, a.head? = some j := by
  intro a ha _
  have len := (suffixes_mem a _).mp ha
  cases a with
  | nil => simp only [List.length_nil] at len; omega
  | cons j _ => exact ⟨j,rfl⟩

variable {est : Picks → Fin 3 → Nat}

theorem signal_preserves (F : LitForm I m) (h : SignalAccurate F est) :
    Preserves (GoodPlan F) m (signalStep est) := by
  intro xs v short
  obtain ⟨pos,rare⟩ := signal_rare F v
  obtain ⟨a,_,ok,head⟩ := marginal_max (signal_pick F short) pos rare (h xs v short)
    (argmax3_best (est xs))
  cases a with
  | nil => contradiction
  | cons j l =>
    have e : j = signalStep est xs := Option.some.inj head
    subst j
    exact ⟨l,by simpa using ok⟩

theorem signal_decision (F : LitForm I m) (h : SignalAccurate F est) :
    greedyCheck F (signalStep est) = true ↔ Sat F :=
  greedyCheck_iff F (signal_preserves F h)

theorem signal_witness (F : LitForm I m) (h : SignalAccurate F est) (sat : Sat F) :
    ∀ i, ∃ j, planAssignment F (greedy (signalStep est) m) (F i j).1 = (F i j).2 :=
  greedy_witness F (signal_preserves F h) sat

/-- The winning bin carries at least one sixth of the original total
weight in successful completions, before renormalizing the next step. -/
theorem signal_floor (F : LitForm I m) (h : SignalAccurate F est)
    {xs : Picks} (v : Viable (GoodPlan F) xs) (short : xs.length < m) :
    mass (suffixes (m-xs.length)) (signalWeight F xs) ≤
      6 * goodNumerator (suffixes (m-xs.length)) (signalWeight F xs)
        (fun a => GoodPlan F (xs ++ a)) List.head? (signalStep est xs) :=
  marginal_max_floor (signal_pick F short) (signal_rare F v).2 (h xs v short)
    (argmax3_best (est xs))

/-- Exhaustive calibration by integer division, with an explicit list of
3^r suffixes for r remaining rows. -/
def referenceEstimate (F : LitForm I m) (xs : Picks) (j : Fin 3) : Nat :=
  let ys := suffixes (m-xs.length)
  let w := signalWeight F xs
  24 * numerator ys w List.head? j / mass ys w

theorem reference_accurate (F : LitForm I m) : SignalAccurate F (referenceEstimate F) := by
  intro xs v _ j
  let ys := suffixes (m-xs.length)
  let w := signalWeight F xs
  let a := 24 * numerator ys w List.head? j
  let b := mass ys w
  have pos : 0 < b := (signal_rare F v).1
  change b * (a / b) ≤ a + b ∧ a ≤ b * (a / b) + b
  have h := Nat.div_add_mod a b
  have r := Nat.mod_lt a pos
  omega

theorem reference_decision (F : LitForm I m) :
    greedyCheck F (signalStep (referenceEstimate F)) = true ↔ Sat F :=
  signal_decision F (reference_accurate F)

end Joint.Exec
