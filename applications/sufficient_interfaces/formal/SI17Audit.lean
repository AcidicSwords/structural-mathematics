import InfiniteRows
import DualSize
import AcqDemo
import MixedDemo
import Matching
import PairBarrier
import Product
import NoTrap

namespace Joint
variable {I K B : Type} [DecidableEq I] [DecidableEq K] [DecidableEq B]
variable [Nonempty B] {g : I → B} {is : List I} {ks : List K} {P : Vec I → Prop}

/-- The decision concerns the specified frame. The second answer excludes
a lift, and is deliberately silent about satisfiability. -/
theorem count_or_obstruction (ci : Covers is) (ck : Covers ks)
    (Q : K → CrossPoly g) (flat : Flat P) :
    (completeTest is ks Q = true ∧ ∃ k n, k ≤ is.length ^ 3 + 1 ∧
      Tally is (meet P (crossSystem Q)) k n ∧ HasCount (meet P (crossSystem Q)) n ∧
      (n = 0 ↔ ¬ ∃ x, P x ∧ crossSystem Q x) ∧
      (0 < n ↔ ∃ x, P x ∧ crossSystem Q x)) ∨
    (completeTest is ks Q = false ∧
      ∃ i j, g i ≠ g j ∧ ∃ ds : List (I × I), ds.length ≤ is.length^2 ∧
        (∀ k, Acquire.test ds (table Q k) = false) ∧
        Acquire.test ds (polar (target i [j])) = true ∧
        ¬ ∃ w, AffBit (remainder Q i [j] w)) := by
  cases h : completeTest is ks Q with
  | true => exact .inl ⟨rfl,recognized_count Q ci ck flat h⟩
  | false => exact .inr ⟨rfl,rejected_witness ci ck Q h⟩

theorem demo_optimal {js : List Bit24} (cj : Covers js) :
    Tally js mixed24 16 766 ∧
    ∀ k n, Tally js mixed24 k n → 16 ≤ k ∧ n = 766 :=
  ⟨mixed_tally cj,fun k _ t =>
    ⟨mixed_optimum.2 k (tally_cover t),hasCount_unique (tally_sound cj t) mixed_766⟩⟩

end Joint
