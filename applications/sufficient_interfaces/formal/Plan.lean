import JointBound
import Slicing
import TallyTests

namespace Joint

variable {I B J : Type} {g : I → B} {P : Vec I → Prop}
variable {is : List I} {h : Nat} [Nonempty B]

/-- The experiment records one actual pivot at each junction. -/
inductive Tree (I : Type) where
  | stop
  | fork (pivot : I) (lo hi : Tree I)

def leaves : Tree I → Nat
  | .stop => 1
  | .fork _ l r => leaves l + leaves r

def nodes : Tree I → Nat
  | .stop => 1
  | .fork _ l r => (nodes l + nodes r) + 1

theorem tree_size (t : Tree I) : nodes t + 1 = 2 * leaves t := by
  induction t with
  | stop => rfl
  | fork _ _ _ l r => rw [nodes,leaves]; omega

/-- Operational legality, independent of any asserted leaf or answer count.
A fork must use a genuinely varying pivot outside a maximizing block.
Only the affine side conditions are propagated. -/
inductive Run (is : List I) (R : GeneralRows g J) (h : Nat) :
    (Vec I → Prop) → Tree I → Prop
  | empty {P} (none : ¬ ∃ x, P x) : Run is R h P .stop
  | narrow {P} (small : width is g (dir P) ≤ 2*h) : Run is R h P .stop
  | fork {P i l r} (ne : ∃ x, P x) (dp : 2*h < dim is (dir P))
      (wp : h < width is g (dir P)) (dif : g i ≠ best is g (dir P))
      (live : ∃ v, dir P v ∧ v i = true)
      (lo : Run is R h (branch R P i false) l)
      (hi : Run is R h (branch R P i true) r) :
      Run is R h P (.fork i l r)

noncomputable def cost (is : List I) (g : I → B) (h : Nat) (P : Vec I → Prop) :=
  potential is g h (activeDir P)

theorem cost_le (is : List I) (g : I → B) (h : Nat) (P : Vec I → Prop) :
    cost is g h P ≤ is.length ^ 3 := by
  have a := dim_le is (activeDir P)
  have b := width_dim is g (activeDir P)
  unfold cost potential
  rw [Nat.pow_succ, Nat.pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

variable {R : GeneralRows g J} {t : Tree I}

/-- The total work on both continuations is strictly below the parent cost. -/
theorem fork_decrease (R : GeneralRows g J) (cov : Covers is)
    (bud : DefectAtMost is R h) (flat : Flat P) (ne : ∃ x, P x)
    {i : I} (dp : 2*h < dim is (dir P)) (wp : h < width is g (dir P))
    (dif : g i ≠ best is g (dir P)) (live : ∃ v, dir P v ∧ v i = true) :
    cost is g h (branch R P i false) + cost is g h (branch R P i true) <
      cost is g h P := by
  have a : activeDir P = dir P := if_pos ne
  unfold cost
  rw [a]
  exact branches_decrease R cov bud flat dif live dp wp

/-- Every legal choice sequence satisfies the same global budget. -/
theorem run_bound (cov : Covers is) (bud : DefectAtMost is R h)
    (flat : Flat P) (run : Run is R h P t) :
    leaves t ≤ cost is g h P + 1 := by
  induction run with
  | empty => exact Nat.le_add_left _ _
  | narrow => exact Nat.le_add_left _ _
  | @fork P i l r ne dp wp dif live lo hi ih0 ih1 =>
    have drop := fork_decrease R cov bud flat ne dp wp dif live
    have a := ih0 (branch_flat R flat i false)
    have b := ih1 (branch_flat R flat i true)
    rw [leaves]
    omega

/-- There is a legal tree on every flat initial slice. No tree, directions,
dimension estimates or counts are supplied as inputs. -/
theorem run_exists (cov : Covers is) (bud : DefectAtMost is R h)
    (flat : Flat P) : ∃ t, Run is R h P t := by
  classical
  suffices ∀ n : Nat, ∀ Q : Vec I → Prop, Flat Q → cost is g h Q ≤ n →
      ∃ t, Run is R h Q t from this _ P flat (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Q fq bn
    by_cases ne : ∃ x, Q x
    · by_cases wp : h < width is g (dir Q)
      · by_cases dp : 2*h < dim is (dir Q)
        · obtain ⟨i,dif,live⟩ := pivot_exists (show 0 < width is g (dir Q) by omega)
          have drop := fork_decrease R cov bud fq ne dp wp dif live
          obtain ⟨l,hl⟩ := ih (cost is g h (branch R Q i false)) (by omega)
            _ (branch_flat R fq i false) (Nat.le_refl _)
          obtain ⟨r,hr⟩ := ih (cost is g h (branch R Q i true)) (by omega)
            _ (branch_flat R fq i true) (Nat.le_refl _)
          exact ⟨_,.fork ne dp wp dif live hl hr⟩
        · have := width_dim is g (dir Q)
          exact ⟨_,.narrow (by omega)⟩
      · exact ⟨_,.narrow (by omega)⟩
    · exact ⟨_,.empty ne⟩

theorem run_cover (cov : Covers is) (flat : Flat P) (run : Run is R h P t) :
    ∃ k, Cover (meet P (valid R)) k ∧ k ≤ leaves t * 2^(2*h) := by
  induction run with
  | empty no =>
    refine ⟨1,.leaf (fun x _ _ hx _ _ => False.elim (no ⟨x,hx.1⟩)),?_⟩
    rw [leaves,Nat.one_mul]
    exact Nat.pow_pos (by decide)
  | @narrow P small =>
    obtain ⟨k,hk,b⟩ := slice_cover (g := g) (a := best is g (dir P))
      (H := valid R) cov flat (fun _ _ f s => branch_leaf_flat R f _ s)
    refine ⟨k,hk,?_⟩
    rw [leaves,Nat.one_mul]
    exact Nat.le_trans b (Nat.pow_le_pow_right (by decide) small)
  | @fork P i l r ne dp wp dif live lo hi ih0 ih1 =>
    obtain ⟨a,L,ba⟩ := ih0 (branch_flat R flat i false)
    obtain ⟨b,H,bb⟩ := ih1 (branch_flat R flat i true)
    refine ⟨a+b,.join L H ?_ ?_,?_⟩
    · intro x hx hy
      exact Bool.false_ne_true (hx.1.2.1.symm.trans hy.1.2.1)
    · intro x
      rw [branch_exact,branch_exact]
      cases x i <;> simp
    · rw [leaves,Nat.add_mul]
      exact Nat.add_le_add ba bb

end Joint
