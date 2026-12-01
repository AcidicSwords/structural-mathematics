import SpectralCertificates.OperatorProduct

/-! FI.01. Split actual words by tagged errors before taking an operator span.
Ambient words are chronological matrix products. There is no commutativity
assumption on those products and all rows of each error remain coupled. -/

namespace SpectralCertificates.Returns

open Submodule
open SpectralCertificates.Compression
open scoped Pointwise

variable {α J : Type*}

/-- The tag distinguishes a nominal occurrence even if it has the same value as an error. -/
def marks : List (Sum α J) → ℕ
  | [] => 0
  | .inl _ :: w => marks w
  | .inr _ :: w => marks w + 1

theorem marks_prefix (u : List α) (w : List (Sum α J)) :
    marks (u.map Sum.inl ++ w) = marks w := by
  induction u with
  | nil => rfl
  | cons a u ih => exact ih

theorem no_mark_split (w : List (Sum α J)) (h : marks w = 0) :
    ∃ u : List α, w = u.map Sum.inl := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x w ih =>
    cases x with
    | inl a =>
      obtain ⟨u, rfl⟩ := ih h
      exact ⟨a :: u, rfl⟩
    | inr j => simp [marks] at h

theorem first_mark_split (w : List (Sum α J)) (n : ℕ) (h : marks w = n + 1) :
    ∃ (u : List α) (j : J) (v : List (Sum α J)),
      w = u.map Sum.inl ++ Sum.inr j :: v ∧ marks v = n := by
  induction w with
  | nil => simp [marks] at h
  | cons x w ih =>
    cases x with
    | inl a =>
      obtain ⟨u, j, v, rfl, hv⟩ := ih h
      exact ⟨a :: u, j, v, rfl, hv⟩
    | inr j => exact ⟨[], j, w, rfl, Nat.succ.inj h⟩

def wordValue {M : Type*} [Monoid M] (letters : α → M) (w : List α) : M :=
  (w.map letters).prod

section Operators

variable {K d r : Type*} [CommRing K] [Fintype d] [DecidableEq d] [Fintype r]
variable (T : α → Matrix d d K) (B : Matrix d r K) (C : J → Matrix r d K)

def letter : Sum α J → Matrix d d K := Sum.elim T (fun j => B * C j)

omit [Fintype d] [DecidableEq d] in
theorem scaled_factor (s : K) (j : J) : s • (B * C j) = B * (s • C j) :=
  (Matrix.mul_smul B s (C j)).symm

def nominalSet : Set (Matrix d d K) := Set.range (wordValue T)

def exactSet (n : ℕ) : Set (Matrix d d K) :=
  {Z | ∃ w, marks w = n ∧ wordValue (letter T B C) w = Z}

theorem value_prefix (u : List α) (w : List (Sum α J)) :
    wordValue (letter T B C) (u.map Sum.inl ++ w) = wordValue T u * wordValue (letter T B C) w := by
  simp [wordValue, letter, List.map_map, Function.comp_def, List.prod_append]

theorem exactSet_zero : exactSet T B C 0 = nominalSet T := by
  ext Z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, rfl⟩ := no_mark_split w hw
    exact ⟨u, by simp [wordValue, letter, List.map_map, Function.comp_def]⟩
  · rintro ⟨u, rfl⟩
    refine ⟨u.map Sum.inl, ?_, ?_⟩
    · simpa using marks_prefix u ([] : List (Sum α J))
    · simp [wordValue, letter, List.map_map, Function.comp_def]

/-- An actual positive-count word splits at its first error. The converse
concatenates precisely the two nominal contexts and that tagged occurrence. -/
theorem exactSet_succ (n : ℕ) :
    exactSet T B C (n + 1) =
      rawProd (rawProd (nominalSet T) {B}) (rawProd (Set.range C) (exactSet T B C n)) := by
  ext Z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, j, v, rfl, hv⟩ := first_mark_split w n hw
    refine ⟨_, ⟨_, ⟨u, rfl⟩, B, rfl, rfl⟩, _,
      ⟨C j, ⟨j, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
    rw [value_prefix]
    simp [wordValue, letter, Matrix.mul_assoc]
  · rintro ⟨_, ⟨_, ⟨u, rfl⟩, _, hB, rfl⟩, _, ⟨_, ⟨j, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp hB
    refine ⟨u.map Sum.inl ++ Sum.inr j :: v, ?_, ?_⟩
    · rw [marks_prefix]
      simp [marks, hv]
    · rw [value_prefix]
      simp [wordValue, letter, Matrix.mul_assoc]

variable (O : Type*) [CommRing O] [Algebra O K]

def nominal : Submodule O (Matrix d d K) := span O (nominalSet T)
def errors : Submodule O (Matrix r d K) := span O (Set.range C)
def prefixModule : Submodule O (Matrix d r K) := spanProduct (nominal T O) (span O {B})
def returnModule : Submodule O (Matrix r r K) := spanProduct (errors C O) (prefixModule T B O)
def suffixModule : Submodule O (Matrix r d K) := spanProduct (errors C O) (nominal T O)
def exactModule (n : ℕ) : Submodule O (Matrix d d K) := span O (exactSet T B C n)
def tailModule (n : ℕ) : Submodule O (Matrix r d K) := spanProduct (errors C O) (exactModule T B C O n)

theorem exactModule_zero : exactModule T B C O 0 = nominal T O := by
  simp only [exactModule, nominal, exactSet_zero]

theorem exactModule_succ (n : ℕ) :
    exactModule T B C O (n + 1) = spanProduct (prefixModule T B O) (tailModule T B C O n) := by
  simp only [exactModule, prefixModule, tailModule, errors, nominal, exactSet_succ, spanProduct_span]

variable [DecidableEq r]

theorem tailModule_power (n : ℕ) :
    tailModule T B C O n = spanProduct ((returnModule T B C O) ^ n) (suffixModule T C O) := by
  induction n with
  | zero =>
    simp only [tailModule, exactModule_zero, suffixModule, pow_zero, spanProduct_one_left]
  | succ n ih =>
    calc
      tailModule T B C O (n + 1) = spanProduct (errors C O)
          (spanProduct (prefixModule T B O) (tailModule T B C O n)) := by
            change spanProduct _ (exactModule T B C O (n + 1)) = _
            rw [exactModule_succ]
      _ = spanProduct (returnModule T B C O) (tailModule T B C O n) :=
        (spanProduct_assoc _ _ _).symm
      _ = _ := by rw [ih, ← spanProduct_assoc, spanProduct_square, pow_succ']

/-- FI.01 equation (1). Exactly n+1 marked occurrences give P H^n Q. -/
theorem marked_word_module (n : ℕ) :
    exactModule T B C O (n + 1) =
      spanProduct (spanProduct (prefixModule T B O) ((returnModule T B C O) ^ n)) (suffixModule T C O) := by
  rw [exactModule_succ, tailModule_power, spanProduct_assoc]

/-- FI.01 equation (2). The algebraic star is the sum of the finite powers.
The left-hand side spans actual words of all lengths including the empty one. -/
theorem all_word_module :
    span O (Set.range (wordValue (letter T B C))) =
      nominal T O ⊔ spanProduct (spanProduct (prefixModule T B O) (⨆ n : ℕ, (returnModule T B C O) ^ n))
        (suffixModule T C O) := by
  calc
    span O (Set.range (wordValue (letter T B C))) = ⨆ n, exactModule T B C O n := by
      apply le_antisymm
      · apply span_le.mpr
        rintro _ ⟨w, rfl⟩
        exact (le_iSup (exactModule T B C O) (marks w)) (subset_span ⟨w, rfl, rfl⟩)
      · apply iSup_le
        intro n
        apply span_mono
        rintro _ ⟨w, _, rfl⟩
        exact ⟨w, rfl⟩
    _ = _ := by
      rw [← sup_iSup_nat_succ (exactModule T B C O), exactModule_zero,
        spanProduct_iSup_right, spanProduct_iSup_left]
      exact congrArg (fun W => nominal T O ⊔ W) (iSup_congr (marked_word_module T B C O))

end Operators

end SpectralCertificates.Returns
