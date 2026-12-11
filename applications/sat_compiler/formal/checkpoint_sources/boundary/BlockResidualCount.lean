import BlockResidual

/-! Exact multiplicity and a factored arithmetic readout for the acquired block.
The semantic count enumerates assignments only in its specification; the
computed count uses the acquired allowed set and a power of two. -/

namespace CompatibilityPush.BlockResidual

open PvsNP.CNF PreservationPush.SourceHornClosure

variable {n : Nat} {V : Type}

def support (inside : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun a => inside a = true)

def fromSupport (s : Finset (Fin n)) : Fin n → Bool := fun a => decide (a ∈ s)

theorem mem_support (inside : Fin n → Bool) (a : Fin n) :
    a ∈ support inside ↔ inside a = true := by simp [support]

theorem support_fromSupport (s : Finset (Fin n)) : support (fromSupport s) = s := by
  ext a
  simp [support, fromSupport]

theorem fromSupport_support (inside : Fin n → Bool) : fromSupport (support inside) = inside := by
  funext a
  cases ha : inside a <;> simp [fromSupport, support, ha]

theorem support_injective : Function.Injective (support (n := n)) := by
  intro a b h
  have hh := congrArg fromSupport h
  simpa only [fromSupport_support] using hh

def liftAssignments (edges : List (Fin n × V)) (outside : V → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun inside => formulaValue (join inside outside) (fragment edges) = true)

def liftSupports (edges : List (Fin n × V)) (outside : V → Bool) : Finset (Finset (Fin n)) :=
  (allowed edges outside).powerset.erase ∅

theorem mem_liftAssignments (edges : List (Fin n × V)) (outside : V → Bool)
    (inside : Fin n → Bool) :
    inside ∈ liftAssignments edges outside ↔ Sat (join inside outside) (fragment edges) := by
  simp only [liftAssignments, Finset.mem_filter, Finset.mem_univ, true_and, formulaValue_correct]

theorem mem_liftSupports (edges : List (Fin n × V)) (outside : V → Bool) (s : Finset (Fin n)) :
    s ∈ liftSupports edges outside ↔ s.Nonempty ∧ s ⊆ allowed edges outside := by
  simp only [liftSupports, Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]

theorem fragment_support_iff (edges : List (Fin n × V)) (outside : V → Bool)
    (inside : Fin n → Bool) :
    Sat (join inside outside) (fragment edges) ↔
      support inside ∈ liftSupports edges outside := by
  rw [fragment_sat, mem_liftSupports]
  constructor
  · rintro ⟨⟨a, ha⟩, hb⟩
    exact ⟨⟨a, (mem_support inside a).mpr ha⟩,
      fun a ha => hb a ((mem_support inside a).mp ha)⟩
  · rintro ⟨⟨a, ha⟩, hb⟩
    exact ⟨⟨a, (mem_support inside a).mp ha⟩,
      fun a ha => hb ((mem_support inside a).mpr ha)⟩

theorem lift_card_eq_support_card (edges : List (Fin n × V)) (outside : V → Bool) :
    (liftAssignments edges outside).card = (liftSupports edges outside).card := by
  apply Finset.card_bij (fun inside _ => support inside)
  · intro inside hi
    exact (fragment_support_iff edges outside inside).mp
      ((mem_liftAssignments edges outside inside).mp hi)
  · intro a _ b _ h
    exact support_injective h
  · intro s hs
    refine ⟨fromSupport s, ?_, support_fromSupport s⟩
    apply (mem_liftAssignments edges outside _).mpr
    apply (fragment_support_iff edges outside _).mpr
    simpa only [support_fromSupport] using hs

theorem lift_count_exact (edges : List (Fin n × V)) (outside : V → Bool) :
    (liftAssignments edges outside).card = 2 ^ (allowed edges outside).card - 1 := by
  rw [lift_card_eq_support_card, liftSupports, Finset.card_erase_of_mem (by simp),
    Finset.card_powerset]

def residualCount (edges : List (Fin n × V)) (outside : V → Bool) : Nat :=
  2 ^ (allowed edges outside).card - 1

theorem residualCount_correct (edges : List (Fin n × V)) (outside : V → Bool) :
    residualCount edges outside = (liftAssignments edges outside).card :=
  (lift_count_exact edges outside).symm

theorem residualCount_positive (edges : List (Fin n × V)) (outside : V → Bool) :
    0 < residualCount edges outside ↔ (allowed edges outside).Nonempty := by
  rw [residualCount_correct, Finset.card_pos]
  constructor
  · rintro ⟨inside, hi⟩
    have hs := (fragment_sat edges inside outside).mp
      ((mem_liftAssignments edges outside inside).mp hi)
    obtain ⟨a, ha⟩ := hs.1
    exact ⟨a, hs.2 a ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨singleton a, (mem_liftAssignments edges outside _).mpr
      (singleton_fragment edges outside a ha)⟩

theorem source_exists_iff_positive (F : Formula V) (edges : List (Fin n × V)) (outside : V → Bool) :
    (∃ inside, Sat (join inside outside) (source F edges)) ↔
      Sat outside F ∧ 0 < residualCount edges outside := by
  rw [eliminate_block, residualCount_positive]

def arithmeticFactor (edges : List (Fin n × V)) (outside : V → Bool) : Nat :=
  (∏ a : Fin n, (if allowedCheck edges outside a then 2 else 1)) - 1

theorem indicator_product (s : Finset (Fin n)) :
    (∏ a : Fin n, (if a ∈ s then 2 else 1 : Nat)) = 2 ^ s.card := by
  rw [Finset.prod_ite_mem_eq]
  simp

theorem arithmeticFactor_correct (edges : List (Fin n × V)) (outside : V → Bool) :
    arithmeticFactor edges outside = residualCount edges outside := by
  have h : (fun a : Fin n => if allowedCheck edges outside a then 2 else 1 : Fin n → Nat) =
      (fun a => if a ∈ allowed edges outside then 2 else 1) := by
    funext a
    simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold arithmeticFactor residualCount
  rw [h, indicator_product]

theorem all_available_count (outside : V → Bool) :
    residualCount ([] : List (Fin n × V)) outside = 2 ^ n - 1 := by
  have ha : allowed ([] : List (Fin n × V)) outside = Finset.univ := by
    ext a
    simp [allowed, allowedCheck]
  simp [residualCount, ha]

theorem two_options_have_three_lifts :
    residualCount ([] : List (Fin 2 × Unit)) (fun _ => false) = 3 := by decide

end CompatibilityPush.BlockResidual
