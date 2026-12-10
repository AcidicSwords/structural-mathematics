import SatGraph

/-!
A deterministic selection theorem from three approximate marginals.
The estimates are integer units of 1/24 of total weight. Their computation
is a separate hypothesis. Repetition and zero-weight entries are allowed.
-/
namespace Joint.Exec

variable {A : Type}

def mass : List A → (A → Nat) → Nat
  | [], _ => 0
  | a::xs, w => w a + mass xs w

def numerator (xs : List A) (w : A → Nat) (pick : A → Option (Fin 3)) (j : Fin 3) :=
  mass xs (fun a => if pick a = some j then w a else 0)

def badMass (xs : List A) (w : A → Nat) (good : A → Prop) [DecidablePred good] :=
  mass xs (fun a => if good a then 0 else w a)

def goodNumerator (xs : List A) (w : A → Nat) (good : A → Prop) [DecidablePred good]
    (pick : A → Option (Fin 3)) (j : Fin 3) :=
  mass xs (fun a => if good a ∧ pick a = some j then w a else 0)

def MarginalClose (xs : List A) (w : A → Nat) (pick : A → Option (Fin 3))
    (e : Fin 3 → Nat) : Prop :=
  ∀ j, mass xs w * e j ≤ 24 * numerator xs w pick j + mass xs w ∧
    24 * numerator xs w pick j ≤ mass xs w * e j + mass xs w

variable {xs : List A} {w : A → Nat} {pick : A → Option (Fin 3)}
  {good : A → Prop} [DecidablePred good] {e : Fin 3 → Nat}

theorem marginal_split (ok : ∀ a ∈ xs, good a → ∃ j, pick a = some j) :
    mass xs w ≤ badMass xs w good + numerator xs w pick 0 +
      numerator xs w pick 1 + numerator xs w pick 2 := by
  unfold badMass numerator
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have tail := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))
    by_cases ga : good a
    · obtain ⟨j,hj⟩ := ok a (by simp) ga
      have three : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
      rcases three j with rfl | rfl | rfl <;> simp [mass,ga,hj] <;> omega
    · simp only [mass,if_neg ga]
      omega

theorem marginal_contamination (j : Fin 3) :
    numerator xs w pick j ≤ goodNumerator xs w good pick j + badMass xs w good := by
  unfold numerator goodNumerator badMass
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    by_cases ga : good a <;> by_cases p : pick a = some j <;>
      simp [mass,ga,p] <;> omega

theorem marginal_large (ok : ∀ a ∈ xs, good a → ∃ j, pick a = some j)
    (pos : 0 < mass xs w) (rare : 8 * badMass xs w good ≤ mass xs w)
    (close : MarginalClose xs w pick e) : ∃ j, 6 ≤ e j := by
  apply Classical.byContradiction
  intro no
  have small (j : Fin 3) : 24 * numerator xs w pick j ≤ mass xs w * 6 := by
    have lt : e j ≤ 5 := by
      have n : ¬6 ≤ e j := fun h => no ⟨j,h⟩
      omega
    have u := Nat.mul_le_mul_left (mass xs w) lt
    have v := (close j).2
    omega
  have h := marginal_split (w := w) ok
  have a := small 0
  have b := small 1
  have c := small 2
  omega

theorem marginal_floor (rare : 8 * badMass xs w good ≤ mass xs w)
    (close : MarginalClose xs w pick e) {j : Fin 3} (large : 6 ≤ e j) :
    mass xs w ≤ 12 * goodNumerator xs w good pick j := by
  have u := Nat.mul_le_mul_left (mass xs w) large
  have v := (close j).1
  have t := marginal_contamination (xs := xs) (w := w) (good := good) (pick := pick) j
  omega

theorem marginal_witness (pos : 0 < mass xs w) (rare : 8 * badMass xs w good ≤ mass xs w)
    (close : MarginalClose xs w pick e) {j : Fin 3} (large : 5 ≤ e j) :
    ∃ a ∈ xs, good a ∧ pick a = some j := by
  have u := Nat.mul_le_mul_left (mass xs w) large
  have v := (close j).1
  have t := marginal_contamination (xs := xs) (w := w) (good := good) (pick := pick) j
  have nz : 0 < goodNumerator xs w good pick j := by omega
  clear pos rare close u v t
  unfold goodNumerator at nz
  induction xs with
  | nil => simp [mass] at nz
  | cons a xs ih =>
    by_cases h : good a ∧ pick a = some j
    · exact ⟨a,by simp,h⟩
    · simp only [mass,if_neg h,Nat.zero_add] at nz
      obtain ⟨b,hb,gb⟩ := ih nz
      exact ⟨b,List.mem_cons_of_mem _ hb,gb⟩

theorem marginal_max (ok : ∀ a ∈ xs, good a → ∃ j, pick a = some j)
    (pos : 0 < mass xs w) (rare : 8 * badMass xs w good ≤ mass xs w)
    (close : MarginalClose xs w pick e) {j : Fin 3} (best : ∀ k, e k ≤ e j) :
    ∃ a ∈ xs, good a ∧ pick a = some j := by
  obtain ⟨k,hk⟩ := marginal_large ok pos rare close
  exact marginal_witness pos rare close (j := j) (by have := best k; omega)


theorem marginal_good_split (ok : ∀ a ∈ xs, good a → ∃ j, pick a = some j) :
    mass xs w = badMass xs w good + goodNumerator xs w good pick 0 +
      goodNumerator xs w good pick 1 + goodNumerator xs w good pick 2 := by
  unfold badMass goodNumerator
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have tail := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))
    by_cases ga : good a
    · obtain ⟨j,hj⟩ := ok a (by simp) ga
      have three : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
      rcases three j with rfl | rfl | rfl <;> simp [mass,ga,hj] <;> omega
    · simp [mass,ga]
      omega

theorem marginal_good_le (j : Fin 3) :
    goodNumerator xs w good pick j ≤ numerator xs w pick j := by
  unfold goodNumerator numerator
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    by_cases ga : good a <;> by_cases p : pick a = some j <;>
      simp [mass,ga,p] <;> omega

/-- A maximizing bin retains at least one sixth of the original mass
in good witnesses. If the best score is at least eight use its lower
estimate. Otherwise each other bin holds at most one third of the mass. -/
theorem marginal_max_floor (ok : ∀ a ∈ xs, good a → ∃ j, pick a = some j)
    (rare : 8 * badMass xs w good ≤ mass xs w)
    (close : MarginalClose xs w pick e) {j : Fin 3} (best : ∀ k, e k ≤ e j) :
    mass xs w ≤ 6 * goodNumerator xs w good pick j := by
  by_cases large : 8 ≤ e j
  · have u := Nat.mul_le_mul_left (mass xs w) large
    have v := (close j).1
    have t := marginal_contamination (xs := xs) (w := w) (good := good) (pick := pick) j
    omega
  · have small (k : Fin 3) : 3 * goodNumerator xs w good pick k ≤ mass xs w := by
      have u := Nat.mul_le_mul_left (mass xs w) (show e k ≤ 7 by have := best k; omega)
      have v := (close k).2
      have t := marginal_good_le (xs := xs) (w := w) (good := good) (pick := pick) k
      omega
    have h := marginal_good_split (w := w) ok
    have a := small 0
    have b := small 1
    have c := small 2
    have three : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
    rcases three j with rfl | rfl | rfl <;> omega

/-- Witnesses of sharpness. The entries are weight, bin and goodness. -/
def maxBoundary : List (Nat × Fin 3 × Bool) :=
  [(3,0,false),(4,0,true),(8,1,true),(9,2,true)]

theorem marginal_max_sharp :
    let xs := maxBoundary
    let w := fun a : Nat × Fin 3 × Bool => a.1
    let good := fun a : Nat × Fin 3 × Bool => a.2.2 = true
    let pick := fun a : Nat × Fin 3 × Bool => some a.2.1
    let e := fun _ : Fin 3 => 8
    (∀ a ∈ xs, good a → ∃ j, pick a = some j) ∧
    8 * badMass xs w good = mass xs w ∧
    MarginalClose xs w pick e ∧ (∀ k, e k ≤ e 0) ∧
    mass xs w = 24 ∧ goodNumerator xs w good pick 0 = 4 := by
  refine ⟨fun a _ _ => ⟨a.2.1,rfl⟩,?_,?_,?_,?_,?_⟩
  · decide
  · unfold MarginalClose; decide
  · decide
  · decide
  · decide

end Joint.Exec
