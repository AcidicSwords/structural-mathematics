import BoundaryComposition

/-!
Universal exact finite composition with an executable decoder. Every prior
coupling and hidden-coordinate goal remains in the carried joint weight.
The direct table budget is displayed explicitly; small tables are not assumed.
-/

namespace CompatibilityPush.BoundarySequence

open CompatibilityPush.BoundaryComposition

def Config : List Nat → Type
  | [] => PUnit
  | d :: ds => Fin d × Config ds

instance configFintype (ds : List Nat) : Fintype (Config ds) := by
  induction ds with
  | nil => exact inferInstanceAs (Fintype PUnit)
  | cons d ds ih =>
    letI : Fintype (Config ds) := ih
    exact inferInstanceAs (Fintype (Fin d × Config ds))

instance configDecidableEq (ds : List Nat) : DecidableEq (Config ds) := by
  induction ds with
  | nil => exact inferInstanceAs (DecidableEq PUnit)
  | cons d ds ih =>
    letI : DecidableEq (Config ds) := ih
    exact inferInstanceAs (DecidableEq (Fin d × Config ds))

theorem config_card (ds : List Nat) : Fintype.card (Config ds) = ds.prod := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change Fintype.card (Fin d × Config ds) = d * ds.prod
    rw [Fintype.card_prod, Fintype.card_fin, ih]

def eliminateAll : (ds : List Nat) → (Config ds → Nat) → Nat
  | [], weight => weight PUnit.unit
  | d :: ds, weight => eliminateAll ds (fun rest => ∑ a : Fin d, weight (a, rest))

theorem eliminateAll_eq_sum (ds : List Nat) (weight : Config ds → Nat) :
    eliminateAll ds weight = ∑ config, weight config := by
  induction ds with
  | nil => exact (Fintype.sum_unique (fun config : PUnit => weight config)).symm
  | cons d ds ih =>
    rw [eliminateAll, ih]
    change (∑ rest : Config ds, ∑ a : Fin d, weight (a, rest)) =
      ∑ config : Fin d × Config ds, weight config
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type weight).symm

theorem eliminateAll_positive (ds : List Nat) (weight : Config ds → Nat) :
    0 < eliminateAll ds weight ↔ ∃ config, 0 < weight config := by
  rw [eliminateAll_eq_sum, finite_sum_positive]
  simp

theorem eliminateAll_count (ds : List Nat) (P : Config ds → Prop) [DecidablePred P] :
    eliminateAll ds (fun config => if P config then 1 else 0) =
      (Finset.univ.filter P).card := by
  rw [eliminateAll_eq_sum]
  simp

theorem eliminateAll_goal (ds : List Nat) (P G : Config ds → Prop)
    [DecidablePred P] [DecidablePred G] :
    0 < eliminateAll ds (fun config => if P config ∧ G config then 1 else 0) ↔
      ∃ config, P config ∧ G config := by
  rw [eliminateAll_positive]
  simp

def reconstruct : (ds : List Nat) → (Config ds → Nat) → Option (Config ds)
  | [], weight => if 0 < weight PUnit.unit then some PUnit.unit else none
  | d :: ds, weight =>
      match reconstruct ds (fun rest => ∑ a : Fin d, weight (a, rest)) with
      | none => none
      | some rest =>
          match firstPositive d (fun a => weight (a, rest)) with
          | none => none
          | some a => some (a, rest)

theorem reconstruct_sound (ds : List Nat) (weight : Config ds → Nat) (config : Config ds)
    (h : reconstruct ds weight = some config) : 0 < weight config := by
  induction ds with
  | nil =>
    cases config
    by_cases hp : 0 < weight PUnit.unit
    · exact hp
    · simp [reconstruct, hp] at h
  | cons d ds ih =>
    obtain ⟨a, rest⟩ := config
    cases hr : reconstruct ds (fun rest => ∑ a : Fin d, weight (a, rest)) with
    | none => simp [reconstruct, hr] at h
    | some r =>
      cases ha : firstPositive d (fun a => weight (a, r)) with
      | none => simp [reconstruct, hr, ha] at h
      | some b =>
        simp only [reconstruct, hr, ha] at h
        have he := Option.some.inj h
        have hp := firstPositive_sound d (fun b => weight (b, r)) b ha
        exact (congrArg (fun config => 0 < weight config) he).mp hp

theorem reconstruct_complete (ds : List Nat) (weight : Config ds → Nat) :
    (∃ config, reconstruct ds weight = some config) ↔ 0 < eliminateAll ds weight := by
  constructor
  · rintro ⟨config, h⟩
    exact (eliminateAll_positive ds weight).mpr ⟨config, reconstruct_sound ds weight config h⟩
  · intro h
    induction ds with
    | nil =>
      refine ⟨PUnit.unit, ?_⟩
      exact ite_eq_left h
    | cons d ds ih =>
      obtain ⟨rest, hr⟩ := ih (fun rest => ∑ a : Fin d, weight (a, rest)) h
      have hp := reconstruct_sound ds (fun rest => ∑ a : Fin d, weight (a, rest)) rest hr
      obtain ⟨a, ha⟩ := (firstPositive_exists d (fun a => weight (a, rest))).mpr hp
      exact ⟨(a, rest), by simp [reconstruct, hr, ha]⟩

theorem reconstruct_with_goal (ds : List Nat) (P G : Config ds → Prop)
    [DecidablePred P] [DecidablePred G] (config : Config ds)
    (h : reconstruct ds (fun x => if P x ∧ G x then 1 else 0) = some config) :
    P config ∧ G config := by
  have hp := reconstruct_sound ds (fun x => if P x ∧ G x then 1 else 0) config h
  simpa using hp

/-- One direct elimination tabulates every assignment of the current scope. -/
def tableCosts : List Nat → List Nat
  | [] => []
  | d :: ds => d * ds.prod :: tableCosts ds

theorem tableCosts_length (ds : List Nat) : (tableCosts ds).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [tableCosts, ih]

theorem first_table_cost (d : Nat) (ds : List Nat) :
    (tableCosts (d :: ds)).head! = Fintype.card (Config (d :: ds)) := by
  simp [tableCosts, config_card]

theorem bounded_composed_tables (ds : List Nat) (N exponent : Nat)
    (steps : ds.length ≤ N)
    (everyTable : ∀ c ∈ tableCosts ds, c ≤ N ^ exponent) :
    compositionCost (tableCosts ds) ≤ N ^ (exponent + 1) := by
  apply polynomial_composition_budget
  · simpa [tableCosts_length] using steps
  · exact everyTable

/-- Coupling cannot be replaced by independently nonempty marginals. -/
theorem independently_possible_but_incompatible :
    (∃ b : Bool, b = false) ∧ (∃ b : Bool, b = true) ∧
      ¬ (∃ b : Bool, b = false ∧ b = true) := by decide

end CompatibilityPush.BoundarySequence
