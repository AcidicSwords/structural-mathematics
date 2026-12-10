import BinaryRank
import Cover

/-!
Partition an affine domain by its projection away from one block.
Each pivot outside the block preserves its internal directions.
The leaf condition only asks for flatness of the requested intersection.
-/

namespace Joint

variable {I B : Type} {P H : Vec I → Prop} {g : I → B} {a : B} {is : List I}

private def fiber (P : Vec I → Prop) (i : I) (b : Bool) : Vec I → Prop :=
  fun x => P x ∧ x i = b

private theorem fiber_flat (hp : Flat P) (i : I) (b : Bool) :
    Flat (fiber P i b) := by
  intro x y z hx hy hz
  exact ⟨hp x y z hx.1 hy.1 hz.1,by simp [add,hx.2,hy.2,hz.2]⟩

/-- The direction space on a nonempty fiber is exactly a probe kernel. -/
private theorem fiber_dir (hp : Flat P) (i : I) (b : Bool)
    (inh : ∃ x, fiber P i b x) :
    dir (fiber P i b) = kill (dir P) i := by
  funext v
  apply propext
  constructor
  · intro h
    obtain ⟨x,hx⟩ := inh
    have hvx := h x hx
    constructor
    · have diff := diff_dir hp hx.1 hvx.1
      rw [←add_assoc, add_self, zero_add] at diff
      exact diff
    · have e := hvx.2.trans hx.2.symm
      exact Bool.xor_right_inj.mp (e.trans (Bool.xor_false (x i)).symm)
  · intro h x hx
    exact ⟨h.1 _ hx.1,by simp [add,h.2,hx.2]⟩

private theorem fiber_debit (cov : Covers is) (hp : Flat P)
    (i : I) (outside : g i ≠ a) (live : ∃ v, dir P v ∧ v i = true)
    (b : Bool) (inh : ∃ x, fiber P i b x) :
    dim is (dir (fiber P i b)) +
      dim is (meet (dir P) (block g a)) <
    dim is (dir P) +
      dim is (meet (dir (fiber P i b)) (block g a)) := by
  rw [fiber_dir hp i b inh]
  have eq : meet (kill (dir P) i) (block g a) = meet (dir P) (block g a) := by
    funext v
    apply propext
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 i outside⟩,h.2⟩⟩
  rw [eq]
  apply Nat.add_lt_add_right
  apply strict cov (space_kill (dir_space P) i) (dir_space P) (fun _ h => h.1)
  obtain ⟨v,hv,hvi⟩ := live
  exact ⟨v,hv, fun f => Bool.noConfusion (f.2.symm.trans hvi)⟩

private theorem slice_bound (cov : Covers is) (r : Nat) (hp : Flat P)
    (leaf : ∀ Q : Vec I → Prop, Sub Q P → Flat Q →
      Sub (dir Q) (block g a) → Flat (meet Q H))
    (bound : dim is (dir P) ≤ dim is (meet (dir P) (block g a)) + r) :
    ∃ k, Cover (meet P H) k ∧ k ≤ 2 ^ r := by
  classical
  induction r generalizing P with
  | zero =>
    have only : Sub (dir P) (block g a) := by
      intro v hv
      apply Classical.byContradiction
      intro bad
      have ex : ∃ w, dir P w ∧ ¬meet (dir P) (block g a) w :=
        ⟨v,hv, fun h => bad h.2⟩
      have gap := strict cov (space_meet (dir_space P) (space_block g a))
        (dir_space P) (fun _ h => h.1) ex
      omega
    exact ⟨1, .leaf (leaf P (fun _ h => h) hp only), Nat.le_refl _⟩
  | succ r ih =>
    by_cases only : Sub (dir P) (block g a)
    · exact ⟨1,.leaf (leaf P (fun _ h => h) hp only),Nat.pow_pos (by decide)⟩
    have exists_probe : ∃ i, g i ≠ a ∧ ∃ v, dir P v ∧ v i = true := by
      apply Classical.byContradiction
      intro bad
      apply only
      intro v h i hi
      cases e : v i
      · rfl
      · exact False.elim (bad ⟨i,hi,v,h,e⟩)
    obtain ⟨i,hi,live⟩ := exists_probe
    have side (b : Bool) : ∃ k, Cover (meet (fiber P i b) H) k ∧ k ≤ 2 ^ r := by
      by_cases inh : ∃ x, fiber P i b x
      · have debit := fiber_debit cov hp i hi live b inh
        apply ih (fiber_flat hp i b)
        · exact fun Q hq => leaf Q (fun x h => (hq x h).1)
        · omega
      · have vac : Flat (meet (fiber P i b) H) :=
          fun x _ _ hx _ _ => False.elim (inh ⟨x,hx.1⟩)
        exact ⟨1,.leaf vac,Nat.pow_pos (by decide)⟩
    obtain ⟨m,l,ml⟩ := side false
    obtain ⟨n,h,nl⟩ := side true
    refine ⟨m+n,.join l h ?_ ?_,?_⟩
    · intro x f t
      exact Bool.noConfusion (f.1.2.symm.trans t.1.2)
    · intro x
      constructor
      · intro hx
        cases e : x i
        · exact Or.inl ⟨⟨hx.1,e⟩,hx.2⟩
        · exact Or.inr ⟨⟨hx.1,e⟩,hx.2⟩
      · rintro (hx | hx) <;> exact ⟨hx.1.1,hx.2⟩
    · rw [Nat.pow_succ]
      omega

theorem slice_cover {I B : Type} {is : List I} {g : I → B} {a : B}
    {P H : Vec I → Prop} (cov : Covers is) (hp : Flat P)
    (leaf : ∀ Q : Vec I → Prop, Sub Q P → Flat Q →
      Sub (dir Q) (block g a) → Flat (meet Q H)) :
    ∃ k, Cover (meet P H) k ∧ k ≤ 2 ^ (dim is (dir P) -
      dim is (meet (dir P) (block g a))) := by
  apply slice_bound cov _ hp leaf
  omega

end Joint
