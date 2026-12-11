import SparseContinuation

/-! A source-derived breaker for dropping multiplicity under signed gluing.
Two actual one-clause Boolean programs have open profiles (1,1) and (1,2).
Their supports agree, and all nonnegative continuations preserve zero equally.
An explicit four-vertex signed matching path distinguishes them.
-/
namespace ResolutionNext.SourceProfileDistinction

open SignedTensorAssembly
open SignedFactorNetwork
open SignedCNFTensorNetwork
open ResolutionNext.ContextualZero
open ResolutionNext.SparseContinuation
open scoped BigOperators

def fixedHidden : Program 2 1 := ![.one ⟨1,true⟩]
def disjunction : Program 2 1 := ![.two ⟨0,false⟩ ⟨1,false⟩]

/-- x stays on the boundary; the hidden y and every internal physical port
of the existing concrete-matching dictionary are contracted. -/
noncomputable def profile (p : Program 2 1) (x : Bool) : ℚ :=
  ∑ y : Bool, openProgram p (fun i => ((![x,y]) i, (![x,y]) i))

theorem fixedHidden_profile (x : Bool) : profile fixedHidden x = 1 := by
  simp only [profile, openProgram_paired, Fintype.sum_bool]
  cases x <;> norm_num [programEval, fixedHidden, Cell.eval, evalLiteral,
    literalValue, List.ofFn_succ]

theorem disjunction_profile (x : Bool) : profile disjunction x = if x then 2 else 1 := by
  simp only [profile, openProgram_paired, Fintype.sum_bool]
  cases x <;> norm_num [programEval, disjunction, Cell.eval, evalLiteral,
    literalValue, List.ofFn_succ]

theorem source_profiles_same_support : SameSupport (profile fixedHidden) (profile disjunction) := by
  intro x
  cases x <;> norm_num [fixedHidden_profile, disjunction_profile]

theorem source_profiles_nonnegative :
    (∀ x, 0 ≤ profile fixedHidden x) ∧ (∀ x, 0 ≤ profile disjunction x) := by
  constructor <;> intro x <;> cases x <;>
    norm_num [fixedHidden_profile, disjunction_profile]

/-- This is the lawful zero-only quotient when all permitted completions
are nonnegative. It deliberately does not demand equality of model counts. -/
theorem all_nonnegative_completions_agree :
    NonnegativeZeroEquivalent (profile fixedHidden) (profile disjunction) :=
  (nonnegative_zero_iff_support _ _ source_profiles_nonnegative.1
    source_profiles_nonnegative.2).mpr source_profiles_same_support

/-- A concrete matching continuation, on two physical ports. -/
def signedCompletion (x : Bool) : ℚ := unarySignature 2 (-1) x x

theorem actual_signed_completion_separates :
    pairing (profile fixedHidden) signedCompletion = 1 ∧
    pairing (profile disjunction) signedCompletion = 0 := by
  norm_num [pairing, Fintype.sum_bool, fixedHidden_profile, disjunction_profile,
    signedCompletion, unary_signature_exact]

theorem source_profiles_not_projective :
    ¬ ProjectivelyEqual (profile fixedHidden) (profile disjunction) := by
  intro h
  have hs := projective_preserves_signed_zero h signedCompletion
  rw [actual_signed_completion_separates.1, actual_signed_completion_separates.2] at hs
  norm_num at hs

theorem source_profiles_not_signed_equivalent :
    ¬ SignedZeroEquivalent (profile fixedHidden) (profile disjunction) := by
  rw [signed_zero_iff_projective]
  exact source_profiles_not_projective

/-- Closed decision gives the same answer, while exact counts differ. -/
theorem closed_source_counts :
    (∑ x : Bool, profile fixedHidden x) = 2 ∧
    (∑ x : Bool, profile disjunction x) = 3 := by
  norm_num [Fintype.sum_bool, fixedHidden_profile, disjunction_profile]

end ResolutionNext.SourceProfileDistinction
