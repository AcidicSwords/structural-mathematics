import BinaryRank

/-!
Exact counting means an exhaustive list of distinct witnesses. The counting
certificate is existential, so evaluating the formula for the count does
not require constructing such a list.
-/
namespace Joint
variable {I : Type}

def HasCount (P : Vec I → Prop) (n : Nat) :=
  ∃ xs : List (Vec I), xs.Nodup ∧ (∀ x, x ∈ xs ↔ P x) ∧ xs.length = n

theorem list_count_bound {α : Type} {xs ys : List α} (nd : xs.Nodup)
    (inc : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨na,tail⟩ := List.nodup_cons.mp nd
    have hm : a ∈ ys := inc a (by simp)
    have rest : ∀ x, x ∈ xs → x ∈ ys.erase a := by
      intro x hx
      have neq : x ≠ a := by rintro rfl; exact na hx
      exact (List.mem_erase_of_ne neq).mpr (inc x (List.mem_cons_of_mem _ hx))
    have bound := ih tail rest
    rw [List.length_erase_of_mem hm] at bound
    have := List.length_pos_of_mem hm
    rw [List.length_cons]
    omega

theorem hasCount_unique {P : Vec I → Prop} {m n : Nat}
    (h : HasCount P m) (k : HasCount P n) : m = n := by
  obtain ⟨xs,dx,hx,rfl⟩ := h
  obtain ⟨ys,dy,hy,rfl⟩ := k
  exact Nat.le_antisymm
    (list_count_bound dx (fun x xh => (hy x).mpr ((hx x).mp xh)))
    (list_count_bound dy (fun x yh => (hx x).mpr ((hy x).mp yh)))

theorem hasCount_empty {P : Vec I → Prop} (h : ¬ ∃ x, P x) : HasCount P 0 := by
  refine ⟨[],by simp,?_,rfl⟩
  intro x
  simp only [List.not_mem_nil, false_iff]
  exact fun hx => h ⟨x,hx⟩

theorem hasCount_join {P Q R : Vec I → Prop} {m n : Nat}
    (h : HasCount P m) (k : HasCount Q n)
    (disj : ∀ x, P x → Q x → False)
    (join : ∀ x, R x ↔ P x ∨ Q x) : HasCount R (m + n) := by
  obtain ⟨xs,dx,hx,rfl⟩ := h
  obtain ⟨ys,dy,hy,rfl⟩ := k
  refine ⟨xs ++ ys,?_,?_,List.length_append⟩
  · apply List.pairwise_append.mpr
    refine ⟨dx,dy,?_⟩
    intro x h₁ y h₂ e
    subst y
    exact disj x ((hx x).mp h₁) ((hy x).mp h₂)
  · intro x
    rw [List.mem_append,hx,hy,join]

theorem hasCount_translate {P Q : Vec I → Prop} {m : Nat}
    (h : HasCount P m) (v : Vec I) (shift : ∀ x, Q x ↔ P (add v x)) :
    HasCount Q m := by
  obtain ⟨xs,dx,hx,rfl⟩ := h
  have invol : ∀ x, add v (add v x) = x := by
    intro x
    rw [← add_assoc,add_self,zero_add]
  refine ⟨xs.map (add v),?_,?_,List.length_map _⟩
  · apply List.Pairwise.map (add v) _ dx
    intro a b ne he
    apply ne
    simpa only [invol] using congrArg (add v) he
  · intro x
    rw [List.mem_map,shift]
    constructor
    · rintro ⟨a,ha,rfl⟩
      rw [invol]
      exact (hx a).mp ha
    · intro hx'
      exact ⟨add v x, (hx _).mpr hx', invol x⟩

/-- A coordinate list that separates a space also separates its first
kernel after removing that coordinate. Translation pairs the two fibers. -/
theorem space_count {is : List I} {S : Vec I → Prop} (ss : Space S)
    (sep : ∀ x, S x → (∀ i, i ∈ is → x i = false) → x = zero I) :
    HasCount S (2 ^ dim is S) := by
  classical
  induction is generalizing S with
  | nil =>
    refine ⟨[zero I],by simp,?_,rfl⟩
    intro x
    rw [List.mem_singleton]
    exact ⟨fun e => e.symm ▸ ss.1, fun hx => sep x hx (by simp)⟩
  | cons i is ih =>
    have sk := space_kill ss i
    have ck : HasCount (kill S i) (2 ^ dim is (kill S i)) := by
      apply ih sk
      intro x hx hx'
      apply sep x hx.1
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hx.2
      · exact hx' j hj'
    rw [dim]
    split
    · rename_i hv
      obtain ⟨v,hv,vi⟩ := hv
      let T : Vec I → Prop := fun x => S x ∧ x i = true
      have ct : HasCount T (2 ^ dim is (kill S i)) := by
        apply hasCount_translate ck v
        intro x
        constructor
        · intro hx
          exact ⟨ss.2 v x hv hx.1, by simp [add,vi,hx.2]⟩
        · intro hx
          have h := ss.2 v _ hv hx.1
          rw [← add_assoc,add_self,zero_add] at h
          exact ⟨h, by simpa [add,vi] using hx.2⟩
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_two]
      apply hasCount_join ck ct
      · intro x hk ht
        exact Bool.false_ne_true (hk.2.symm.trans ht.2)
      · intro x
        exact ⟨fun hx => by
          cases h : x i
          · exact Or.inl ⟨hx,h⟩
          · exact Or.inr ⟨hx,h⟩,
          fun h => h.elim (fun hk => hk.1) (fun ht => ht.1)⟩
    · rename_i dead
      have eq : kill S i = S := by
        funext x
        apply propext
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, by
          cases h : x i
          · rfl
          · exact False.elim (dead ⟨x,hx,h⟩)⟩⟩
      rw [eq] at ck ⊢
      exact ck

theorem flat_count {is : List I} {P : Vec I → Prop}
    (cov : Covers is) (hp : Flat P) (ne : ∃ x, P x) :
    HasCount P (2 ^ dim is (dir P)) := by
  obtain ⟨x,hx⟩ := ne
  have d : HasCount (dir P) (2 ^ dim is (dir P)) :=
    space_count (dir_space P) (fun v _ hv => funext fun i => hv i (cov i))
  apply hasCount_translate d x
  intro y
  refine ⟨fun hy => diff_dir hp hx hy, ?_⟩
  intro h
  have hy := h x hx
  rwa [← add_assoc,add_self,zero_add] at hy


theorem hasCount_zero {P : Vec I → Prop} {n : Nat}
    (h : HasCount P n) : n = 0 ↔ ¬ ∃ x, P x := by
  constructor
  · rintro hn ⟨x,hx⟩
    obtain ⟨xs,_,hs,hlen⟩ := h
    have := List.length_pos_of_mem ((hs x).mpr hx)
    omega
  · intro he
    exact hasCount_unique h (hasCount_empty he)

theorem hasCount_positive {P : Vec I → Prop} {n : Nat}
    (h : HasCount P n) : 0 < n ↔ ∃ x, P x := by
  classical
  rw [Nat.pos_iff_ne_zero,ne_eq,hasCount_zero h,Classical.not_not]

/-- Re-encode witnesses along any bijection on solution sets. The global
map need not be injective away from the support of P. -/
theorem hasCount_transport {J : Type} {P : Vec I → Prop} {Q : Vec J → Prop} {n : Nat}
    (h : HasCount P n) (f : Vec I → Vec J)
    (inj : ∀ x y, P x → P y → f x = f y → x = y)
    (image : ∀ y, Q y ↔ ∃ x, P x ∧ f x = y) : HasCount Q n := by
  obtain ⟨xs,dx,hx,rfl⟩ := h
  refine ⟨xs.map f,?_,?_,List.length_map _⟩
  · have lift (ys : List (Vec I)) (dy : ys.Nodup) (ok : ∀ x, x ∈ ys → P x) :
        (ys.map f).Nodup := by
      induction ys with
      | nil => simp
      | cons a ys ih =>
        obtain ⟨na,tail⟩ := List.nodup_cons.mp dy
        have rest : ∀ x, x ∈ ys → P x :=
          fun x h => ok x (List.mem_cons_of_mem _ h)
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih tail rest⟩
        intro hm
        obtain ⟨x,hxs,eq⟩ := List.mem_map.mp hm
        have he := inj x a (rest x hxs) (ok a (by simp)) eq
        exact na (he ▸ hxs)
    exact lift xs dx (fun x => (hx x).mp)
  · intro y
    simp only [List.mem_map, image, hx]
end Joint
