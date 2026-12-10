import Space

/-!
Rank of binary subspaces from a list of Boolean probes.
No independence of the coordinate list is required. The stronger
statement about separating lists supports induction on a kernel.
-/
namespace Joint

open Classical

variable {I : Type}

/-- A live coordinate contributes one unit and the remaining dimension
is measured in its kernel. A repeated coordinate cannot contribute twice. -/
noncomputable def dim : List I → (Vec I → Prop) → Nat
  | [], _ => 0
  | i :: is, S =>
    if ∃ x, S x ∧ x i = true then 1 + dim is (kill S i)
    else dim is (kill S i)

theorem dim_le (is : List I) (S : Vec I → Prop) : dim is S ≤ is.length := by
  induction is generalizing S with
  | nil => simp [dim]
  | cons i is ih =>
    have := ih (kill S i)
    rw [dim, List.length_cons]
    split <;> omega

theorem mono {is : List I} {S T : Vec I → Prop} (h : Sub S T) :
    dim is S ≤ dim is T := by
  induction is generalizing S T with
  | nil => simp [dim]
  | cons i is ih =>
    have hk : Sub (kill S i) (kill T i) := fun x hx => ⟨h x hx.1, hx.2⟩
    have tail := ih hk
    have hl : (∃ x, S x ∧ x i = true) → ∃ x, T x ∧ x i = true := by
      rintro ⟨x,hx,e⟩
      exact ⟨x,h x hx,e⟩
    rw [dim, dim]
    split <;> split <;> first | omega | contradiction | solve_by_elim

private def separates (is : List I) (U : Vec I → Prop) :=
  ∀ x, U x → (∀ i, i ∈ is → x i = false) → x = zero I

private theorem cover_sep {is : List I} (cov : Covers is) (U : Vec I → Prop) :
    separates is U := by
  intro x _ h
  funext i
  exact h i (cov i)

private theorem tail_sep {is : List I} {i : I} {U : Vec I → Prop}
    (sep : separates (i::is) U) : separates is (kill U i) := by
  intro x hx hh
  apply sep x hx.1
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact hx.2
  · exact hh j hj

private theorem plus_twice (x y : Vec I) : add (add x y) y = x := by
  funext i
  simp [add]

private theorem strict_sep {is : List I} {S T : Vec I → Prop}
    (sep : separates is T) (s : Space S) (t : Space T)
    (h : Sub S T) (e : ∃ x, T x ∧ ¬S x) : dim is S < dim is T := by
  induction is generalizing S T with
  | nil =>
    obtain ⟨x,hx,hx'⟩ := e
    have eq := sep x hx (by simp)
    exact False.elim (hx' (eq.symm ▸ s.1))
  | cons i is ih =>
    have ks := space_kill s i
    have kt := space_kill t i
    have hk : Sub (kill S i) (kill T i) := fun x hx => ⟨h x hx.1,hx.2⟩
    have step := ih (tail_sep sep) ks kt hk
    obtain ⟨x,hx,hx'⟩ := e
    rw [dim,dim]
    by_cases live : ∃ y, S y ∧ y i = true
    · obtain ⟨y,hy,eyi⟩ := live
      rw [if_pos (show ∃ z, S z ∧ z i = true from ⟨y,hy,eyi⟩),
          if_pos (show ∃ z, T z ∧ z i = true from ⟨y,h y hy,eyi⟩)]
      apply Nat.add_lt_add_left
      apply step
      cases exi : x i with
      | false => exact ⟨x,⟨hx,exi⟩,fun p => hx' p.1⟩
      | true =>
        refine ⟨add x y,⟨t.2 x y hx (h y hy),by simp [add,exi,eyi]⟩,?_⟩
        intro p
        have g := s.2 (add x y) y p.1 hy
        rw [plus_twice] at g
        exact hx' g
    · rw [if_neg live]
      split
      · have tail := mono (is := is) hk
        omega
      · rename_i off
        have exi : x i = false := by
          cases eq : x i
          · rfl
          · exact False.elim (off ⟨x,hx,eq⟩)
        exact step ⟨x,⟨hx,exi⟩,fun p => hx' p.1⟩

theorem strict {is : List I} {S T : Vec I → Prop}
    (cov : Covers is) (s : Space S) (t : Space T)
    (h : Sub S T) (e : ∃ x, T x ∧ ¬S x) : dim is S < dim is T :=
  strict_sep (cover_sep cov T) s t h e

private def sumSpace (S T : Vec I → Prop) (z : Vec I) : Prop :=
  ∃ x y, S x ∧ T y ∧ z = add x y

private theorem mergeSpace {S T : Vec I → Prop} (s : Space S) (t : Space T) :
    Space (sumSpace S T) := by
  refine ⟨⟨zero I,zero I,s.1,t.1,rfl⟩, ?_⟩
  rintro _ _ ⟨x,y,hx,hy,rfl⟩ ⟨a,b,ha,hb,rfl⟩
  refine ⟨add x a,add y b,s.2 x a hx ha,t.2 y b hy hb,?_⟩
  funext j
  simp only [add]
  cases x j <;> cases y j <;> cases a j <;> cases b j <;> rfl

/-- If both sides move at the probe but the intersection is fixed, the
sum of the two probe kernels is a proper subspace of the ambient kernel. -/
private theorem extra_direction {S T U : Vec I → Prop}
    (s : Space S) (t : Space T) (u : Space U) (hs : Sub S U) (ht : Sub T U)
    (i : I) (ls : ∃ x, S x ∧ x i = true) (lt : ∃ y, T y ∧ y i = true)
    (off : ¬∃ z, meet S T z ∧ z i = true) :
    ∃ v, kill U i v ∧ ¬sumSpace (kill S i) (kill T i) v := by
  obtain ⟨x,hx,ex⟩ := ls
  obtain ⟨y,hy,ey⟩ := lt
  refine ⟨add x y,⟨u.2 x y (hs x hx) (ht y hy),by simp [add,ex,ey]⟩,?_⟩
  rintro ⟨a,b,ha,hb,eq⟩
  have ident : add x a = add y b := by
    funext j
    have e := congrFun eq j
    simp only [add] at e ⊢
    revert e
    cases x j <;> cases y j <;> cases a j <;> cases b j <;> decide
  refine off ⟨add x a,⟨s.2 x a hx ha.1,?_⟩,by simp [add,ex,ha.2]⟩
  rw [ident]
  exact t.2 y b hy hb.1

private theorem diamond_sep {is : List I} {S T U : Vec I → Prop}
    (sep : separates is U) (s : Space S) (t : Space T) (u : Space U)
    (hs : Sub S U) (ht : Sub T U) :
    dim is S + dim is T ≤ dim is U + dim is (meet S T) := by
  induction is generalizing S T U with
  | nil => simp [dim]
  | cons i is ih =>
    have ks := space_kill s i
    have kt := space_kill t i
    have ku := space_kill u i
    have hs' : Sub (kill S i) (kill U i) := fun x h => ⟨hs x h.1,h.2⟩
    have ht' : Sub (kill T i) (kill U i) := fun x h => ⟨ht x h.1,h.2⟩
    have hsep := tail_sep sep
    have tail := ih hsep ks kt ku hs' ht'
    have e : kill (meet S T) i = meet (kill S i) (kill T i) := by
      funext x
      apply propext
      exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩,
             fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩⟩
    rw [dim,dim,dim,dim,e]
    by_cases ls : ∃ x, S x ∧ x i = true
    · have lu : ∃ x, U x ∧ x i = true := by
        obtain ⟨x,hx,h⟩ := ls
        exact ⟨x,hs x hx,h⟩
      rw [if_pos ls,if_pos lu]
      by_cases lt : ∃ x, T x ∧ x i = true
      · rw [if_pos lt]
        split
        · omega
        · rename_i off
          let V := sumSpace (kill S i) (kill T i)
          have v : Space V := mergeSpace ks kt
          have hv : Sub V (kill U i) := by
            rintro _ ⟨x,y,hx,hy,rfl⟩
            exact ku.2 x y (hs' x hx) (ht' y hy)
          have sv : Sub (kill S i) V :=
            fun x hx => ⟨x,zero I,hx,kt.1,(add_zero x).symm⟩
          have tv : Sub (kill T i) V :=
            fun x hx => ⟨zero I,x,ks.1,hx,(zero_add x).symm⟩
          have sp : separates is V := fun x hx => hsep x (hv x hx)
          have small := ih sp ks kt v sv tv
          have gap := strict_sep hsep v ku hv (extra_direction s t u hs ht i ls lt off)
          omega
      · rw [if_neg lt]
        split <;> omega
    · rw [if_neg ls]
      by_cases lt : ∃ x, T x ∧ x i = true
      · have lu : ∃ x, U x ∧ x i = true := by
          obtain ⟨x,hx,h⟩ := lt
          exact ⟨x,ht x hx,h⟩
        rw [if_pos lt,if_pos lu]
        split <;> omega
      · rw [if_neg lt]
        split <;> split <;> omega

/-- Dimension formula in inequality form inside an arbitrary ambient subspace. -/
theorem diamond {is : List I} {S T U : Vec I → Prop}
    (cov : Covers is) (s : Space S) (t : Space T) (u : Space U)
    (hs : Sub S U) (ht : Sub T U) :
    dim is S + dim is T ≤ dim is U + dim is (meet S T) :=
  diamond_sep (cover_sep cov U) s t u hs ht

end Joint
