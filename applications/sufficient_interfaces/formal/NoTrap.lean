import FiniteDecision
import SI17
namespace Joint
variable {I B J : Type} [Nonempty B] {g : I → B}
variable {is : List I} {h : Nat} {P : Vec I → Prop}

noncomputable def ready (is : List I) (g : I → B) (h : Nat) (P : Vec I → Prop) :=
  (¬ ∃ x, P x) ∨ width is g (dir P) ≤ 2*h

theorem finite_horizon (R : GeneralRows g J) (ci : Covers is)
    (bud : DefectAtMost is R h) (flat : Flat P) :
    FiniteDecision.Win (ready is g h) (branch R) (is.length ^ 3) P := by
  apply FiniteDecision.ranked _ _ Flat (cost is g h) _ _ _ flat (cost_le _ _ _ _)
  intro S fs unfinished
  have ne : ∃ x, S x := Classical.byContradiction (fun z => unfinished (.inl z))
  have small : ¬ width is g (dir S) ≤ 2*h := fun e => unfinished (.inr e)
  have wd := width_dim is g (dir S)
  obtain ⟨i,dif,live⟩ := pivot_exists (is:=is) (g:=g) (S:=dir S) (by omega)
  have decr := fork_decrease R ci bud fs ne (by omega) (by omega) dif live
  refine ⟨i,fun b => ⟨branch_flat R fs i b,?_⟩⟩
  cases b <;> omega

/-- No invariant obstruction, even one presented by an arbitrary predicate
on the collection of slices, can contain the initial state. -/
theorem no_infinite_trap (R : GeneralRows g J) (ci : Covers is)
    (bud : DefectAtMost is R h) (flat : Flat P) :
    ¬ ∃ T, T P ∧ ∀ S, T S → FiniteDecision.Phi (ready is g h) (branch R) T S := by
  intro trap
  exact (FiniteDecision.finite_or_trap _ _ _).mpr trap ⟨_,finite_horizon R ci bud flat⟩

theorem polynomial_budget {m c k : Nat}
    (bound : k ≤ (m^3+1)*2^(2*h)) (scale : 2^h ≤ (m+1)^c) :
    k ≤ (m^3+1)*(m+1)^(c*2) := by
  rw [Nat.mul_comm 2 h,Nat.pow_mul] at bound
  rw [Nat.pow_mul]
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 2))

end Joint
