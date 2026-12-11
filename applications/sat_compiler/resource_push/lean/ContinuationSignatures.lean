import SATFormal

/-!
# A precise lower bound for preserving the same future choices

This is a representation-specific theorem. Distinct complementary future-pin
signatures cannot be merged by any complete-row replacement whose future
forbidden set must be a subset. It says nothing about all SAT algorithms.
-/

namespace ResourcePush.ContinuationSignatures

variable {m : Nat}

def signature (bits : Fin m → Bool) : Finset (Fin m × Bool) :=
  Finset.univ.image (fun i => (i, bits i))

theorem mem_signature (bits : Fin m → Bool) (i : Fin m) (value : Bool) :
    (i, value) ∈ signature bits ↔ value = bits i := by
  simp [signature, Prod.mk.injEq, eq_comm]

theorem signature_subset_iff (first second : Fin m → Bool) :
    signature first ⊆ signature second ↔ first = second := by
  constructor
  · intro h
    funext i
    apply (mem_signature second i (first i)).mp
    exact h ((mem_signature first i (first i)).mpr rfl)
  · rintro rfl
    exact Finset.Subset.refl _

theorem signature_injective : Function.Injective (@signature m) := by
  intro first second eq
  exact (signature_subset_iff first second).mp (eq ▸ Finset.Subset.refl _)

/-- A replacement that must retain at least one future literal from every pair
cannot fit below two distinct signatures. -/
theorem complete_subset_two_signatures
    (future : Finset (Fin m × Bool)) (first second : Fin m → Bool)
    (complete : ∀ i : Fin m, ∃ value, (i, value) ∈ future)
    (left : future ⊆ signature first) (right : future ⊆ signature second) :
    first = second := by
  funext i
  obtain ⟨value, member⟩ := complete i
  exact ((mem_signature first i value).mp (left member)).symm.trans
    ((mem_signature second i value).mp (right member))

/-- Any finite retained family covering all these signatures has at least 2^m
states. Completeness and the direction of future inclusion are explicit. -/
theorem retained_card_lower_bound {State : Type*} [DecidableEq State]
    (kept : Finset State) (future : State → Finset (Fin m × Bool))
    (complete : ∀ state ∈ kept, ∀ i : Fin m, ∃ value, (i, value) ∈ future state)
    (covers : ∀ bits : Fin m → Bool, ∃ state ∈ kept, future state ⊆ signature bits) :
    2 ^ m ≤ kept.card := by
  classical
  choose pick membership subset using covers
  let into : (Fin m → Bool) → {state // state ∈ kept} :=
    fun bits => ⟨pick bits, membership bits⟩
  have injective : Function.Injective into := by
    intro first second eq
    have same : pick first = pick second := congrArg Subtype.val eq
    apply complete_subset_two_signatures (future (pick first)) first second
      (complete _ (membership first)) (subset first)
    rw [same]
    exact subset second
  have bound := Fintype.card_le_of_injective into injective
  simpa using bound

/-- Exact continuation languages can already have 2^m incomparable members
while the underlying equality relation has a linear description. -/
def accepts (earlier suffix : Fin m → Bool) : Prop := suffix = earlier

theorem same_suffix_simulation_iff (first second : Fin m → Bool) :
    (∀ suffix, accepts first suffix → accepts second suffix) ↔ first = second := by
  constructor
  · intro h
    exact h first rfl
  · rintro rfl
    exact fun _ h => h

theorem equality_relation_has_explicit_witness (earlier : Fin m → Bool) :
    accepts earlier earlier := rfl

/-- Swapping to a different continuation is a distinct, strictly broader
contract; a same-suffix lower bound does not rule it out. -/
theorem transported_suffix_always_exists (first second : Fin m → Bool) :
    ∀ suffix, accepts first suffix → ∃ other, accepts second other := by
  intro _ _
  exact ⟨second, rfl⟩

theorem one_bit_signatures_are_incomparable :
    ¬ signature (fun _ : Fin 1 => false) ⊆ signature (fun _ : Fin 1 => true) := by
  decide

end ResourcePush.ContinuationSignatures
