import Plan
import ProbeRows

namespace Joint

variable {I B J K L : Type} {g : I → B} [Nonempty B]
variable {is : List I} {P : Vec I → Prop} {h : Nat}

/-- The general quantitative theorem. The budget on the blind directions
is a hypothesis on the source, not on descendant ranks. -/
theorem structured_count (R : GeneralRows g J) (cov : Covers is)
    (bud : DefectAtMost is R h) (flat : Flat P) :
    ∃ t k n, Run is R h P t ∧
      leaves t ≤ cost is g h P + 1 ∧
      nodes t + 1 ≤ 2 * (is.length ^ 3 + 1) ∧
      k ≤ leaves t * 2^(2*h) ∧
      Tally is (meet P (valid R)) k n ∧
      HasCount (meet P (valid R)) n ∧
      (n = 0 ↔ ¬ ∃ x, P x ∧ valid R x) ∧
      (0 < n ↔ ∃ x, P x ∧ valid R x) ∧
      n.log2 + 1 ≤ is.length + 1 := by
  obtain ⟨t,run⟩ := run_exists cov bud flat
  have b := run_bound cov bud flat run
  obtain ⟨k,c,b'⟩ := run_cover cov flat run
  obtain ⟨n,z⟩ := cover_tally (is := is) c
  have ans := tally_sound cov z
  have hbound := cost_le is g h P
  exact ⟨t,k,n,run,b,by rw [tree_size]; omega,b',z,ans,
    hasCount_zero ans,hasCount_positive ans,tally_bits cov z⟩

/-- Complete cross-block specialization with arbitrary affine tails and
any flat side constraints, including inconsistent constraints.
The antecedent has no dimension hypotheses on the solution set. -/
theorem complete_count (R : Rows g) (cov : Covers is) (flat : Flat P) :
    ∃ t k n, Run is (fullRows R) 0 P t ∧
      leaves t ≤ cost is g 0 P + 1 ∧
      k ≤ is.length ^ 3 + 1 ∧
      Tally is (meet P (good R)) k n ∧ HasCount (meet P (good R)) n ∧
      (0 < n ↔ ∃ x, P x ∧ good R x) := by
  obtain ⟨t,k,n,run,b,_,c,z,ans,_,pos,_⟩ :=
    structured_count (fullRows R) cov (full_defect is R) flat
  rw [full_valid] at z ans pos
  have := cost_le is g 0 P
  simp only [Nat.mul_zero,Nat.pow_zero,Nat.mul_one] at c
  exact ⟨t,k,n,run,b,by omega,z,ans,pos⟩

/-- Source-level theorem. Origins are checked at zero and weight one and two.
No equality on all Boolean assignments is an assumption about the lifts. -/
theorem source_count [DecidableEq I] (Q : K → CrossPoly g) (D : PivotData g J K)
    (cov : Covers is) (flat : Flat P) (tested : Probed Q D)
    (bud : DefectAtMost is (rows_of_combinations Q D) h) :
    ∃ t k n, Run is (rows_of_combinations Q D) h P t ∧
      leaves t ≤ is.length ^ 3 + 1 ∧
      k ≤ (is.length ^ 3 + 1) * 2^(2*h) ∧
      Tally is (meet P (crossSystem Q)) k n ∧
      HasCount (meet P (crossSystem Q)) n ∧
      (n = 0 ↔ ¬ ∃ x, P x ∧ crossSystem Q x) ∧
      (0 < n ↔ ∃ x, P x ∧ crossSystem Q x) ∧
      n.log2 + 1 ≤ is.length + 1 := by
  have e := combination_valid Q D ((probed_iff cov Q D).mp tested)
  obtain ⟨t,k,n,run,b,_,c,z,ans,no,yes,bits⟩ :=
    structured_count _ cov bud flat
  rw [e] at z ans no yes
  have b' := Nat.le_trans b (Nat.add_le_add_right (cost_le is g h P) 1)
  exact ⟨t,k,n,run,b',Nat.le_trans c (Nat.mul_le_mul_right _ b'),z,ans,no,yes,bits⟩

/-- Preservation under a supplied coordinate identification. Both the
count and each possible output witness are transferred to the input. -/
theorem on_original [DecidableEq I] (Q : K → CrossPoly g) (D : PivotData g J K)
    (cov : Covers is) (flat : Flat P) (tested : Probed Q D)
    (bud : DefectAtMost is (rows_of_combinations Q D) h)
    (raw : Vec L → Prop) (toBlocks : Vec L → Vec I) (restore : Vec I → Vec L)
    (left : ∀ x, restore (toBlocks x) = x) (right : ∀ y, toBlocks (restore y) = y)
    (bind : ∀ x, raw x ↔ P (toBlocks x) ∧ crossSystem Q (toBlocks x)) :
    ∃ k n, k ≤ (is.length ^ 3 + 1) * 2^(2*h) ∧
      Tally is (meet P (crossSystem Q)) k n ∧ HasCount raw n ∧
      (0 < n ↔ ∃ x, raw x) ∧
      (∀ y, P y → crossSystem Q y → raw (restore y)) := by
  obtain ⟨_,k,n,_,_,b,z,_,_,_,_⟩ := source_count Q D cov flat tested bud
  have hc := tally_frame (P := raw) toBlocks restore left right bind cov z
  exact ⟨k,n,b,z,hc,hasCount_positive hc,
    fun y hy hq => (bind _).mpr (by rw [right]; exact ⟨hy,hq⟩)⟩

end Joint
