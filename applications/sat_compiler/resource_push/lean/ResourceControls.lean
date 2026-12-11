import ResourceRemapping

namespace ResourcePush.Controls

open Remapping

def always : Guards.Family 1 := {∅}
def futureBlocked : Guards.Family 1 := {{0}}

theorem always_available (S : Finset (Fin 1)) : Guards.Available always S := by
  exact ⟨∅, by simp [always], by simp⟩

theorem futureBlocked_available_now : Guards.Available futureBlocked ∅ := by
  exact ⟨{0}, by simp [futureBlocked], by simp⟩

theorem futureBlocked_unavailable_later : ¬ Guards.Available futureBlocked {0} := by
  simp [Guards.Available, futureBlocked]

/-- Two distinct resources support a source matching. -/
def unrestrictedMatching : Matching (fun _ : Bool => True) (fun _ _ : Bool => True) where
  pick := fun b => b.val
  injective := Subtype.val_injective
  valid := fun _ => trivial

/-- Collapsing both target rows onto one resource destroys matching existence. -/
theorem two_rows_one_resource_impossible :
    ¬ HasMatching (fun _ : Bool => True) (fun (_ : Bool) (r : Bool) => r = false) := by
  rintro ⟨m⟩
  have hp : m.pick ⟨false, trivial⟩ = m.pick ⟨true, trivial⟩ :=
    (m.valid ⟨false, trivial⟩).trans (m.valid ⟨true, trivial⟩).symm
  have hb : false = true := congrArg Subtype.val (m.injective hp)
  cases hb

/-- Every individual edge transfers under this collapsing map, but injectivity
fails and the target matching does not exist. -/
theorem resource_injectivity_is_necessary :
    (∃ f : Bool → Bool, (∀ q, f q = false) ∧ ¬ Function.Injective f) ∧
      HasMatching (fun _ : Bool => True) (fun _ _ : Bool => True) ∧
      ¬ HasMatching (fun _ : Bool => True) (fun (_ : Bool) (r : Bool) => r = false) := by
  refine ⟨⟨fun _ => false, fun _ => rfl, ?_⟩, ⟨unrestrictedMatching⟩,
    two_rows_one_resource_impossible⟩
  intro h
  have hbad : false = true := h (show (false : Bool) = false from rfl)
  cases hbad

/-- Each tag has one member, so separate injectivity conditions say nothing
about a collision between remapped resources and lost-row reservations. -/
theorem cross_tag_separation_is_necessary :
    (∃ (remap : Unit → Bool) (reserve : Unit → Bool),
      Function.Injective remap ∧ Function.Injective reserve ∧
      remap () = false ∧ reserve () = false ∧ remap () = reserve ()) ∧
      ¬ HasMatching (fun _ : Bool => True) (fun (_ : Bool) (r : Bool) => r = false) := by
  refine ⟨⟨fun _ => false, fun _ => false, ?_, ?_, rfl, rfl, rfl⟩,
    two_rows_one_resource_impossible⟩
  · intro x y _
    cases x
    cases y
    rfl
  · intro x y _
    cases x
    cases y
    rfl

/-- A currently available reservation need not survive all future suffixes. -/
theorem reservation_future_immunity_is_necessary :
    Guards.Available futureBlocked ∅ ∧
      ¬ Guards.Available futureBlocked {0} ∧
      ∅ ∉ futureBlocked := by
  exact ⟨futureBlocked_available_now, futureBlocked_unavailable_later,
    by simp [futureBlocked]⟩

/-- A nontrivial positive example both changes the common row's resource and
reserves the other resource for a row whose prefix coverage is lost. -/
def remapA : State Bool Bool 1 where
  covered := fun b => b = true
  blocked := ∅
  guards := fun b q => if b = false ∧ q = false then always else ∅

def remapB : State Bool Bool 1 where
  covered := fun _ => False
  blocked := ∅
  guards := fun b r => if r = !b then always else ∅

theorem remapA_useful (q : Bool) :
    Useful remapA.covered remapB.covered remapA.guards q ↔ q = false := by
  cases q <;> simp [Useful, Common, remapA, remapB, always]

theorem remap_lost (b : Bool) : Lost remapA.covered remapB.covered b ↔ b = true := by
  simp [Lost, remapA, remapB]

def remapCertificate : Certificate remapA remapB where
  blocked_subset := by simp [remapA, remapB]
  allocation := {
    allocate := fun x => match x with
      | Sum.inl _ => true
      | Sum.inr _ => false
    injective := by
      intro x y h
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          apply congrArg Sum.inl
          apply Subtype.ext
          exact ((remapA_useful x.val).mp x.property).trans
            ((remapA_useful y.val).mp y.property).symm
        | inr y => cases h
      | inr x =>
        cases y with
        | inl y => cases h
        | inr y =>
          apply congrArg Sum.inr
          apply Subtype.ext
          exact ((remap_lost x.val).mp x.property).trans
            ((remap_lost y.val).mp y.property).symm
    compatible := by
      intro q b hb g _
      have hbfalse : b = false := by
        cases b <;> simp_all [Common, remapA, remapB]
      refine ⟨∅, ?_, Finset.empty_subset _⟩
      simp [remapB, hbfalse, always]
    reserved := by
      intro b
      have hb := (remap_lost b.val).mp b.property
      simp [GuardReserved, remapB, hb, always]
  }

def remapA_matching (S : Finset (Fin 1)) :
    Matching (Demand remapA.covered (fun _ => False))
      (fun b q => Guards.Available (remapA.guards b q) S) where
  pick := fun _ => false
  injective := by
    intro x y _
    apply Subtype.ext
    have hx : x.val = false := by
      have hxprop := x.property
      cases hx : x.val <;> simp_all [Demand, remapA]
    have hy : y.val = false := by
      have hyprop := y.property
      cases hy : y.val <;> simp_all [Demand, remapA]
    exact hx.trans hy.symm
  valid := by
    intro b
    have hb : b.val = false := by
      have hbprop := b.property
      cases hb : b.val <;> simp_all [Demand, remapA]
    simpa [remapA, hb] using always_available S

theorem remap_reservation_positive_all_suffixes (S : Finset (Fin 1)) :
    Successful remapA (fun _ _ => False) (fun _ => True) S ∧
      Successful remapB (fun _ _ => False) (fun _ => True) S := by
  have hA : Successful remapA (fun _ _ => False) (fun _ => True) S :=
    ⟨trivial, by simp [remapA], ⟨remapA_matching S⟩⟩
  exact ⟨hA, certificate_simulates remapCertificate _ _ S hA⟩

theorem positive_skip_and_take (p : Fin 1) (selected : Bool)
    (hit : Bool → Prop) (newBlocked : Finset (Fin 1)) :
    Nonempty (Certificate (advanceState p selected hit newBlocked remapA)
      (advanceState p selected hit newBlocked remapB)) :=
  ⟨advance_certificate remapCertificate p selected hit newBlocked⟩

end ResourcePush.Controls
