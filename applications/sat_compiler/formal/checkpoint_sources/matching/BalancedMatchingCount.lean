import TransversalBlocking
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
An actual balanced CNF source separates two receivers: existence of a matching
and its exact number. No arithmetic-circuit lower bound is transferred to the
Boolean existence receiver by this result.
-/

namespace CompatibilityPush.BalancedMatchingCount

open PvsNP.CNF

variable {n : Nat}

abbrev Assignment (n : Nat) := (Fin n × Fin n) → Bool

def rows : Formula (Fin n × Fin n) :=
  (List.finRange n).map (fun i => (List.finRange n).map (fun j => Literal.pos (i,j)))

def forbidden (A : Fin n → Fin n → Bool) : Formula (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
    if A i j then [] else [[Literal.neg (i,j)]]))

def exclusions : Formula (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun k =>
    (List.finRange n).flatMap (fun j =>
      if i = k then [] else [[Literal.neg (i,j), Literal.neg (k,j)]])))

def source (A : Fin n → Fin n → Bool) : Formula (Fin n × Fin n) :=
  rows ++ forbidden A ++ exclusions

def Balanced (A : Fin n → Fin n → Bool) (w : Assignment n) : Prop :=
  (∀ i, ∃ j, w (i,j) = true) ∧
  (∀ i j, w (i,j) = true → A i j = true) ∧
  (∀ i k j, w (i,j) = true → w (k,j) = true → i = k)

instance (A : Fin n → Fin n → Bool) (w : Assignment n) : Decidable (Balanced A w) :=
  inferInstanceAs (Decidable ((∀ i, ∃ j, w (i,j) = true) ∧
    (∀ i j, w (i,j) = true → A i j = true) ∧
    (∀ i k j, w (i,j) = true → w (k,j) = true → i = k)))

theorem rows_sat (w : Assignment n) : Sat w rows ↔ ∀ i, ∃ j, w (i,j) = true := by
  simp [rows, Sat, Clause.Sat, Literal.Sat]

theorem forbidden_sat (A : Fin n → Fin n → Bool) (w : Assignment n) :
    Sat w (forbidden A) ↔ ∀ i j, w (i,j) = true → A i j = true := by
  simp only [forbidden, sat_flatMap, List.mem_finRange, forall_const]
  constructor
  · intro h i j hw
    have hij := h i j
    cases ha : A i j <;> simp_all [Literal.Sat]
  · intro h i j
    cases ha : A i j
    · have hw : w (i,j) = false := by
        cases hw : w (i,j)
        · rfl
        · have := h i j hw
          simp_all
      simp [Literal.Sat, hw]
    · simp

theorem exclusions_sat (w : Assignment n) :
    Sat w exclusions ↔ ∀ i k j, w (i,j) = true → w (k,j) = true → i = k := by
  simp only [exclusions, sat_flatMap, List.mem_finRange, forall_const]
  constructor
  · intro h i k j hi hk
    by_contra hne
    have hh := h i k j
    simp [hne, Literal.Sat, hi, hk] at hh
  · intro h i k j
    by_cases hik : i = k
    · simp [hik]
    · have hh : w (i,j) = false ∨ w (k,j) = false := by
        cases hi : w (i,j) <;> cases hk : w (k,j) <;> simp_all
        exact hik (h i k j hi hk)
      simpa [hik, Literal.Sat] using hh

theorem source_sat (A : Fin n → Fin n → Bool) (w : Assignment n) :
    Sat w (source A) ↔ Balanced A w := by
  simp only [source, sat_append, rows_sat, forbidden_sat, exclusions_sat, Balanced, and_assoc]

def graph (p : Equiv.Perm (Fin n)) : Assignment n := fun v => decide (p v.1 = v.2)

def Allowed (A : Fin n → Fin n → Bool) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, A i (p i) = true

instance (A : Fin n → Fin n → Bool) (p : Equiv.Perm (Fin n)) : Decidable (Allowed A p) :=
  inferInstanceAs (Decidable (∀ i, A i (p i) = true))

theorem graph_balanced (A : Fin n → Fin n → Bool) (p : Equiv.Perm (Fin n))
    (hp : Allowed A p) : Balanced A (graph p) := by
  refine ⟨fun i => ⟨p i, by simp [graph]⟩, ?_, ?_⟩
  · intro i j hij
    have hh : p i = j := of_decide_eq_true hij
    simpa only [← hh] using hp i
  · intro i k j hi hk
    exact p.injective ((of_decide_eq_true hi).trans (of_decide_eq_true hk).symm)

/-- With equally many rows and columns, a nonempty selection in each row and
at most one selected row per column forces exactly a permutation graph. -/
theorem balanced_has_permutation (A : Fin n → Fin n → Bool) (w : Assignment n)
    (hw : Balanced A w) : ∃ p : Equiv.Perm (Fin n), Allowed A p ∧ graph p = w := by
  classical
  choose f hf using hw.1
  have hinj : Function.Injective f := by
    intro i k h
    exact hw.2.2 i k (f i) (hf i) (h ▸ hf k)
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨p, fun i => hw.2.1 i (f i) (hf i), ?_⟩
  funext v
  rcases v with ⟨i,j⟩
  by_cases hij : f i = j
  · have hwj : w (i,j) = true := hij ▸ hf i
    change decide (f i = j) = w (i,j)
    simp [hij, hwj]
  · have hwj : w (i,j) = false := by
      cases hval : w (i,j)
      · rfl
      · obtain ⟨k,hk⟩ := Finite.surjective_of_injective hinj j
        have hik : i = k := hw.2.2 i k j hval (hk ▸ hf k)
        exact False.elim (hij (hik ▸ hk))
    change decide (f i = j) = w (i,j)
    simp [hij, hwj]

theorem graph_injective : Function.Injective (graph (n := n)) := by
  intro p q h
  apply Equiv.ext
  intro i
  have hh := congrFun h (i,p i)
  have : graph q (i,p i) = true := by rw [← hh]; simp [graph]
  exact (of_decide_eq_true this).symm

theorem source_satisfiable_iff_matching (A : Fin n → Fin n → Bool) :
    Satisfiable (source A) ↔ ∃ p : Equiv.Perm (Fin n), Allowed A p := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨p,hp,_⟩ := balanced_has_permutation A w ((source_sat A w).mp hw)
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨graph p, (source_sat A (graph p)).mpr (graph_balanced A p hp)⟩

def models (A : Fin n → Fin n → Bool) : Finset (Assignment n) :=
  Finset.univ.filter (Balanced A)

def allowedPermutations (A : Fin n → Fin n → Bool) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (Allowed A)

theorem models_are_graphs (A : Fin n → Fin n → Bool) :
    models A = (allowedPermutations A).image graph := by
  ext w
  simp only [models, allowedPermutations, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · exact balanced_has_permutation A w
  · rintro ⟨p,hp,rfl⟩
    exact graph_balanced A p hp

theorem model_count_eq_matching_count (A : Fin n → Fin n → Bool) :
    (models A).card = (allowedPermutations A).card := by
  rw [models_are_graphs, Finset.card_image_of_injective _ graph_injective]

/-- The ordinary 0/1 permanent, written as its defining sum over permutations.
It is a specification of the exact count, not a proposed fast evaluator. -/
def permanent01 (A : Fin n → Fin n → Bool) : Nat :=
  ∑ p : Equiv.Perm (Fin n), ∏ i : Fin n, if A i (p i) then 1 else 0

theorem permutation_weight (A : Fin n → Fin n → Bool) (p : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, if A i (p i) then 1 else 0 : Nat) = if Allowed A p then 1 else 0 := by
  classical
  by_cases hp : Allowed A p
  · simp only [ite_eq_left hp]
    apply Finset.prod_eq_one
    intro i _
    rw [ite_eq_left (hp i)]
  · obtain ⟨i,hi⟩ := not_forall.mp hp
    have hai : A i (p i) = false := by cases h : A i (p i) <;> simp_all
    rw [ite_eq_right hp]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hai])

theorem permanent01_eq_matching_count (A : Fin n → Fin n → Bool) :
    permanent01 A = (allowedPermutations A).card := by
  simp only [permanent01, permutation_weight, allowedPermutations]
  simp

theorem exact_count_is_permanent (A : Fin n → Fin n → Bool) :
    (models A).card = permanent01 A := by
  rw [model_count_eq_matching_count, permanent01_eq_matching_count]

theorem boolean_receiver_is_positivity (A : Fin n → Fin n → Bool) :
    Satisfiable (source A) ↔ 0 < permanent01 A := by
  rw [source_satisfiable_iff_matching, permanent01_eq_matching_count, Finset.card_pos]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, by simp [allowedPermutations, hp]⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, (Finset.mem_filter.mp hp).2⟩

end CompatibilityPush.BalancedMatchingCount
