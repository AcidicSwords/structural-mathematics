import TallyTests

/-!
A family counted exactly by independent products can force exponentially
many affine leaves. Neither a runtime nor a decision lower bound follows.
-/
namespace Joint
variable {I : Type}

def PairOK (x : Vec (I × Bool)) :=
  ∀ i, x (i,false) = true ∨ x (i,true) = true

def pairSlice (P : Vec (I × Bool) → Prop) (i : I) (a b : Bool)
    (x : Vec (I × Bool)) : Prop := P x ∧ x (i,false) = a ∧ x (i,true) = b

theorem pair_sum {P : Vec (I × Bool) → Prop} {i : I} {p q r : Nat}
    (ok : Sub P PairOK) (h₁ : HasCount (pairSlice P i true false) p)
    (h₂ : HasCount (pairSlice P i false true) q)
    (h₃ : HasCount (pairSlice P i true true) r) : HasCount P (p + q + r) := by
  let U := fun x => pairSlice P i true false x ∨ pairSlice P i false true x
  have h : HasCount U (p+q) :=
    hasCount_join h₁ h₂ (fun _ a b => Bool.noConfusion (a.2.1.symm.trans b.2.1))
      (fun _ => Iff.rfl)
  apply hasCount_join h h₃
  · rintro x (a | b) c
    · exact Bool.noConfusion (a.2.2.symm.trans c.2.2)
    · exact Bool.noConfusion (b.2.1.symm.trans c.2.1)
  · intro x
    constructor
    · intro hx
      cases a : x (i,false) <;> cases b : x (i,true)
      · have hh := ok x hx i
        simp [a,b] at hh
      · exact Or.inl (Or.inr ⟨hx,a,b⟩)
      · exact Or.inl (Or.inl ⟨hx,a,b⟩)
      · exact Or.inr ⟨hx,a,b⟩
    · rintro ((h₁ | h₂) | h₃)
      · exact h₁.1
      · exact h₂.1
      · exact h₃.1

/-- Unvisited pairs are pinned to 11. -/
def activePairs (js : List I) (x : Vec (I × Bool)) :=
  PairOK x ∧ ∀ j, j ∉ js → x (j,false) = true ∧ x (j,true) = true

theorem active_pair_count (js : List I) (nd : js.Nodup) :
    HasCount (activePairs js) (3 ^ js.length) := by
  classical
  induction js with
  | nil =>
    let t : Vec (I × Bool) := fun _ => true
    refine ⟨[t],by simp,?_,rfl⟩
    intro x
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun _ => Or.inl rfl,fun _ _ => ⟨rfl,rfl⟩⟩
    · intro hx
      funext ⟨j,b⟩
      have h := hx.2 j (by simp)
      cases b
      · exact h.1
      · exact h.2
  | cons i js ih =>
    obtain ⟨ni,tail⟩ := List.nodup_cons.mp nd
    have child (a b : Bool) (valid : a = true ∨ b = true) :
        HasCount (pairSlice (activePairs (i::js)) i a b) (3^js.length) := by
      let v : Vec (I × Bool) := fun p =>
        if p.1 = i then (if p.2 then !b else !a) else false
      apply hasCount_translate (ih tail) v
      intro x
      have off (j : I) (hj : j ≠ i) (c : Bool) :
          add v x (j,c) = x (j,c) := by simp [add,v,hj]
      constructor
      · rintro ⟨⟨ok,rest⟩,hi,hi'⟩
        constructor
        · intro j
          by_cases h : j = i
          · subst j
            exact Or.inl (by simp [add,v,hi])
          · rw [off j h,off j h]
            exact ok j
        · intro j nj
          by_cases h : j = i
          · subst j
            simp [add,v,hi,hi']
          · rw [off j h,off j h]
            exact rest j (by simp [nj,h])
      · intro hx
        have he := hx.2 i ni
        have ha : x (i,false) = a := by
          cases ae : a <;> simpa [add,v,ae] using he.1
        have hb : x (i,true) = b := by
          cases be : b <;> simpa [add,v,be] using he.2
        refine ⟨⟨?_,?_⟩,ha,hb⟩
        · intro j
          by_cases h : j = i
          · subst j
            rw [ha,hb]
            exact valid
          · rw [← off j h, ← off j h]
            exact hx.1 j
        · intro j nj
          have h : j ≠ i := by rintro rfl; exact nj (by simp)
          rw [← off j h, ← off j h]
          exact hx.2 j (fun hm => nj (List.mem_cons_of_mem _ hm))
    have h := pair_sum (fun _ h => h.1) (child true false (.inl rfl))
      (child false true (.inr rfl)) (child true true (.inl rfl))
    rw [List.length_cons,Nat.pow_succ]
    simpa only [show ∀ n : Nat, n*3 = n+n+n by intro n; omega] using h

theorem cartesian_count {is : List I} (cov : Covers is) (nd : is.Nodup) :
    HasCount (PairOK (I:=I)) (3^is.length) := by
  have e : PairOK (I:=I) = activePairs is := by
    funext x
    apply propext
    exact ⟨fun hx => ⟨hx, fun i h => False.elim (h (cov i))⟩,fun hx => hx.1⟩
  rw [e]
  exact active_pair_count is nd

/-- On three permitted points 10, 01, 11 the ternary XOR is 00. -/
theorem pair_obstruction {P : Vec (I × Bool) → Prop} (hp : Flat P)
    (ok : Sub P PairOK) (i : I) :
    ¬ ((∃ x, pairSlice P i true false x) ∧ (∃ y, pairSlice P i false true y) ∧
        (∃ z, pairSlice P i true true z)) := by
  rintro ⟨⟨x,hx,xf,xt⟩,⟨y,hy,yf,yt⟩,⟨z,hz,zf,zt⟩⟩
  have h := ok _ (hp x y z hx hy hz) i
  simp [add,xf,xt,yf,yt,zf,zt] at h

/-- A leaf can realize at most two patterns per varying pair. -/
theorem pair_leaf {P : Vec (I × Bool) → Prop} (is : List I)
    (hp : Flat P) (ok : Sub P PairOK)
    (fixed : ∀ x y, P x → P y → ∀ j, j ∉ is → ∀ b, x (j,b) = y (j,b)) :
    ∃ n, HasCount P n ∧ n ≤ 2^is.length := by
  classical
  induction is generalizing P with
  | nil =>
    by_cases ne : ∃ x, P x
    · obtain ⟨x,hx⟩ := ne
      refine ⟨1,⟨[x],by simp,?_,rfl⟩,Nat.le_refl _⟩
      intro y
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        exact hx
      · intro hy
        funext ⟨j,b⟩
        exact fixed y x hy hx j (by simp) b
    · exact ⟨0,hasCount_empty ne,Nat.zero_le _⟩
  | cons i js ih =>
    have child (a b : Bool) :
        ∃ n, HasCount (pairSlice P i a b) n ∧ n ≤ 2^js.length := by
      apply ih
      · intro x y z hx hy hz
        exact ⟨hp _ _ _ hx.1 hy.1 hz.1,
          by simp [add,hx.2.1,hy.2.1,hz.2.1],
          by simp [add,hx.2.2,hy.2.2,hz.2.2]⟩
      · exact fun x hx => ok x hx.1
      · intro x y hx hy j nj c
        by_cases h : j = i
        · subst j
          cases c
          · exact hx.2.1.trans hy.2.1.symm
          · exact hx.2.2.trans hy.2.2.symm
        exact fixed _ _ hx.1 hy.1 j (by simp [nj,h]) c
    obtain ⟨a,ha,ba⟩ := child true false
    obtain ⟨b,hb,bb⟩ := child false true
    obtain ⟨c,hc,bc⟩ := child true true
    refine ⟨a+b+c,pair_sum ok ha hb hc,?_⟩
    have bad := pair_obstruction hp ok i
    rw [← hasCount_positive ha, ← hasCount_positive hb, ← hasCount_positive hc] at bad
    rw [List.length_cons,Nat.pow_succ]
    omega

theorem pair_cover_upper {P : Vec (I × Bool) → Prop} {is : List I} {k : Nat}
    (cov : Covers is) (c : Cover P k) (ok : Sub P PairOK) :
    ∃ n, HasCount P n ∧ n ≤ k * 2^is.length := by
  induction c with
  | leaf h =>
    rw [Nat.one_mul]
    exact pair_leaf is h ok (fun _ _ _ _ j nj => False.elim (nj (cov j)))
  | join _ _ disj union l r =>
    obtain ⟨a,ha,ba⟩ := l (fun x hx => ok x ((union x).mpr (Or.inl hx)))
    obtain ⟨b,hb,bb⟩ := r (fun x hx => ok x ((union x).mpr (Or.inr hx)))
    exact ⟨a+b,hasCount_join ha hb disj union,by rw [Nat.add_mul]; exact Nat.add_le_add ba bb⟩

/-- Every disjoint affine decomposition pays an exponential factor even
though the exact answer has a multiplicative description. -/
theorem pair_barrier {is : List I} {k : Nat}
    (cov : Covers is) (nd : is.Nodup) (c : Cover (PairOK (I:=I)) k) :
    3 ^ is.length ≤ k * 2 ^ is.length := by
  obtain ⟨n,h,b⟩ := pair_cover_upper cov c (fun _ hx => hx)
  rw [hasCount_unique (cartesian_count cov nd) h]
  exact b

theorem hasCount_union_le {P Q : Vec I → Prop} {m n : Nat}
    (h : HasCount P m) (k : HasCount Q n) :
    ∃ a, HasCount (fun x => P x ∨ Q x) a ∧ a ≤ m+n := by
  classical
  obtain ⟨ys,dy,hy,rfl⟩ := k
  let test := fun y => decide (¬ P y)
  have extra : HasCount (fun x => Q x ∧ ¬ P x) (ys.filter test).length := by
    refine ⟨ys.filter test, List.Pairwise.filter test dy,?_,rfl⟩
    intro x
    rw [List.mem_filter,hy]
    exact and_congr_right (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩)
  refine ⟨_,hasCount_join h extra (fun _ px hx => hx.2 px) ?_,
    Nat.add_le_add_left (List.length_filter_le test ys) m⟩
  intro x
  by_cases p : P x <;> simp [p]

/-- Overlap cannot evade the same lower bound. Every leaf must itself
be sound because its union equals exactly the solution predicate. -/
theorem pair_overlap_barrier {is : List I}
    (cov : Covers is) (nd : is.Nodup) (leaves : List (Vec (I × Bool) → Prop))
    (flat : ∀ P, P ∈ leaves → Flat P)
    (exactly : ∀ x, PairOK x ↔ ∃ P, P ∈ leaves ∧ P x) :
    3 ^ is.length ≤ leaves.length * 2 ^ is.length := by
  let union : List (Vec (I × Bool) → Prop) → Vec (I × Bool) → Prop :=
    fun L x => ∃ P, P ∈ L ∧ P x
  have bound (L : List (Vec (I × Bool) → Prop)) (sub : ∀ P, P ∈ L → P ∈ leaves) :
      ∃ n, HasCount (union L) n ∧ n ≤ L.length * 2 ^ is.length := by
    induction L with
    | nil =>
      exact ⟨0,hasCount_empty (by rintro ⟨_,_,hm,_⟩; cases hm),Nat.zero_le _⟩
    | cons P L ih =>
      have pm := sub P (by simp)
      have good : Sub P PairOK :=
        fun x hx => (exactly x).mpr ⟨P,pm,hx⟩
      obtain ⟨a,ha,ba⟩ := pair_leaf is (flat P pm) good
        (fun _ _ _ _ j nj => False.elim (nj (cov j)))
      obtain ⟨b,hb,bb⟩ := ih (fun Q hm => sub Q (List.mem_cons_of_mem _ hm))
      obtain ⟨c,hc,bc⟩ := hasCount_union_le ha hb
      have eq : union (P::L) = (fun x => P x ∨ union L x) := by
        funext x
        apply propext
        constructor
        · rintro ⟨Q,hm,hx⟩
          rcases List.mem_cons.mp hm with rfl | hs
          · exact Or.inl hx
          · exact Or.inr ⟨Q,hs,hx⟩
        · rintro (h | ⟨Q,hm,h⟩)
          · exact ⟨P,by simp,h⟩
          · exact ⟨Q,List.mem_cons_of_mem _ hm,h⟩
      rw [eq,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact ⟨c,hc,by omega⟩
  obtain ⟨n,h,b⟩ := bound leaves (fun _ h => h)
  have eq : PairOK (I:=I) = union leaves := funext fun x => propext (exactly x)
  rw [← eq] at h
  rw [hasCount_unique (cartesian_count cov nd) h]
  exact b

end Joint
