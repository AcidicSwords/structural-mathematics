import Tally

/-!
Numerical size bounds and necessity of the hypotheses used by Tally.
All counts refer to assignments and include the possibility of zero.
-/
namespace Joint

variable {I : Type}

/-- The rank of a subspace is independent of every choice of covering
coordinate list. This includes reordering and multiplicities. -/
theorem dim_canonical {is js : List I} {S : Vec I → Prop}
    (ci : Covers is) (cj : Covers js) (sp : Space S) : dim is S = dim js S := by
  have hi : HasCount S (2 ^ dim is S) :=
    space_count sp (fun v _ hv => funext fun i => hv i (ci i))
  have hj : HasCount S (2 ^ dim js S) :=
    space_count sp (fun v _ hv => funext fun i => hv i (cj i))
  have eq := hasCount_unique hi hj
  exact Nat.le_antisymm
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq))
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq.symm))

/-- A counted predicate is contained in the full Boolean cube. -/
theorem hasCount_upper {is : List I} {P : Vec I → Prop} {n : Nat}
    (cov : Covers is) (h : HasCount P n) : n ≤ 2 ^ is.length := by
  let U : Vec I → Prop := fun _ => True
  have hs : Space U := ⟨trivial, fun _ _ _ _ => trivial⟩
  have full : HasCount U (2 ^ dim is U) :=
    space_count hs (fun v _ hv => funext fun i => hv i (cov i))
  obtain ⟨xs,dx,_,rfl⟩ := h
  obtain ⟨ys,_,hy,len⟩ := full
  have bound : xs.length ≤ ys.length :=
    list_count_bound dx (fun x _ => (hy x).mpr trivial)
  rw [len] at bound
  exact Nat.le_trans bound (Nat.pow_le_pow_right (by decide) (dim_le is U))

/-- The unsigned payload fits into at most one bit beyond the input
coordinate count, including the all-satisfying case. -/
theorem tally_bits {is : List I} {P : Vec I → Prop} {k n : Nat}
    (cov : Covers is) (t : Tally is P k n) : n.log2 + 1 ≤ is.length + 1 := by
  by_cases h : n = 0
  · subst n
    simp
  · have b := hasCount_upper cov (tally_sound cov t)
    have lt : n < 2 ^ (is.length+1) :=
      Nat.lt_of_le_of_lt b (Nat.pow_lt_pow_of_lt (by decide) (Nat.lt_succ_self _))
    exact (Nat.log2_lt h).mpr lt

/-- A single free bit has two assignments, but probing no coordinates
would make the tally rule assign one. -/
theorem missing_coordinate_breaker :
    let U : Vec Unit → Prop := fun _ => True
    ¬ Covers ([] : List Unit) ∧ Tally [] U 1 1 ∧ HasCount U 2 ∧ ¬ HasCount U 1 := by
  intro U
  have hu : Flat U := fun _ _ _ _ _ _ => trivial
  have ne : ∃ x, U x := ⟨zero Unit,trivial⟩
  have live : ∃ v, dir U v ∧ v () = true :=
    ⟨fun _ => true,fun _ _ => trivial,rfl⟩
  have cov : Covers [()] := by intro i; cases i; simp
  have two := flat_count cov hu ne
  rw [dim, if_pos live, dim] at two
  change HasCount U 2 at two
  have empty : Tally [] U 1 (2 ^ dim [] (dir U)) := .flat hu ne
  exact ⟨fun h => List.not_mem_nil (h ()), empty, two,
    fun one => (by decide : (2 : Nat) ≠ 1) (hasCount_unique two one)⟩

/-- Adjacent or nested descriptions may cover the same assignments twice.
Their disjunction is still exact while adding their counts is false. -/
theorem duplicate_leaf_breaker :
    let U : Vec Unit → Prop := fun _ => True
    Covers [()] ∧ Tally [()] U 1 2 ∧ (∀ x, U x ↔ U x ∨ U x) ∧
      ¬ HasCount U (2+2) := by
  intro U
  have cov : Covers [()] := by intro i; cases i; simp
  have hu : Flat U := fun _ _ _ _ _ _ => trivial
  obtain ⟨n,t⟩ := cover_tally (is := [()]) (Cover.leaf hu)
  have two : HasCount U 2 := missing_coordinate_breaker.2.2.1
  have eq := hasCount_unique (tally_sound cov t) two
  subst n
  exact ⟨cov,t,fun _ => ⟨Or.inl,fun h => h.elim id id⟩,
    fun four => (by decide : (2 : Nat) ≠ 2+2) (hasCount_unique two four)⟩

end Joint
