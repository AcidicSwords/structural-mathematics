import Std

/-!
Exact deterministic query cost for choosing a feasible first symbol from
membership probes on complete ternary words. The answer on an empty
oracle is unrestricted. The algorithm sees no clauses or other structure.
-/

namespace Joint.Exec

abbrev BlindWord (m : Nat) := Fin m → Fin 3

inductive BlindTree (m : Nat) where
  | out (j : Fin 3)
  | ask (w : BlindWord m) (lo hi : BlindTree m)

variable {m : Nat}

def blindAnswer (o : BlindWord m → Bool) : BlindTree m → Fin 3
  | .out j => j
  | .ask w lo hi => if o w then blindAnswer o hi else blindAnswer o lo

def blindTrace (o : BlindWord m → Bool) : BlindTree m → List (BlindWord m)
  | .out _ => []
  | .ask w lo hi => w :: (if o w then blindTrace o hi else blindTrace o lo)

def blindEmpty : BlindWord m → Bool := fun _ => false

noncomputable def blindOne (x : BlindWord m) : BlindWord m → Bool := by
  classical
  exact fun y => decide (y = x)

theorem blindOne_iff (x y : BlindWord m) : blindOne x y = true ↔ y = x := by
  classical
  simp [blindOne]

def BlindCorrect (t : BlindTree (m+1)) :=
  ∀ x : BlindWord (m+1), blindAnswer (blindOne x) t = x 0

/-- The evidence for distinct probes is a duplicate-free subcollection
of the transcript. Repeated queries never increase its cardinality. -/
def BlindAtLeast (t : BlindTree m) (o : BlindWord m → Bool) (k : Nat) :=
  ∃ xs : List (BlindWord m), xs.Nodup ∧ xs.length = k ∧ ∀ x ∈ xs, x ∈ blindTrace o t

theorem blind_unseen (t : BlindTree m) (x : BlindWord m)
    (h : x ∉ blindTrace blindEmpty t) :
    blindAnswer (blindOne x) t = blindAnswer blindEmpty t := by
  induction t with
  | out => rfl
  | ask w lo hi ih _ =>
    change x ∉ w :: blindTrace blindEmpty lo at h
    have neg : blindOne x w ≠ true := fun e =>
      h (List.mem_cons.mpr (.inl ((blindOne_iff x w).mp e).symm))
    rw [blindAnswer,if_neg neg]
    exact ih (fun e => h (List.mem_cons_of_mem _ e))

/-- Every nonempty collection probed along the empty transcript is
also probed in full on some singleton from that collection. -/
theorem blind_last (t : BlindTree m) (S : BlindWord m → Prop)
    (ne : ∃ x, S x) (all : ∀ x, S x → x ∈ blindTrace blindEmpty t) :
    ∃ x, S x ∧ ∀ y, S y → y ∈ blindTrace (blindOne x) t := by
  classical
  induction t generalizing S with
  | out =>
    obtain ⟨x,hx⟩ := ne
    exact False.elim (List.not_mem_nil (all x hx))
  | ask w lo hi ih _ =>
    by_cases more : ∃ x, S x ∧ x ≠ w
    · obtain ⟨x,⟨hx,d⟩,r⟩ := ih (fun x => S x ∧ x ≠ w) more
        (fun y hy => (List.mem_cons.mp (all y hy.1)).resolve_left hy.2)
      refine ⟨x,hx,?_⟩
      intro y hy
      have neg : blindOne x w ≠ true := fun e => d ((blindOne_iff x w).mp e).symm
      rw [blindTrace,if_neg neg,List.mem_cons]
      by_cases eq : y = w
      · exact .inl eq
      · exact .inr (r y ⟨hy,eq⟩)
    · obtain ⟨x,hx⟩ := ne
      refine ⟨x,hx,?_⟩
      intro y hy
      have eq : y = w := Classical.byContradiction (fun h => more ⟨y,hy,h⟩)
      rw [blindTrace]
      exact List.mem_cons.mpr (.inl eq)

private def prepend3 (j : Fin 3) (x : BlindWord m) : BlindWord (m+1) :=
  Fin.cases j x

private def words3 : (n : Nat) → List (BlindWord n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (words3 n).map (prepend3 0) ++
    ((words3 n).map (prepend3 1) ++ (words3 n).map (prepend3 2))

private def bin3 (n : Nat) (j : Fin 3) := (words3 n).map (prepend3 j)

private theorem words3_length (n : Nat) : (words3 n).length = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words3,Nat.pow_succ]
    simp only [List.length_append,List.length_map,ih]
    omega

private theorem bin3_head (j : Fin 3) {x : BlindWord (m+1)} (h : x ∈ bin3 m j) : x 0 = j := by
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  rfl

private theorem separate3 {a b : Fin 3} (n : Nat) (diff : a ≠ b)
    (x : BlindWord (n+1)) (hx : x ∈ bin3 n a)
    (y : BlindWord (n+1)) (hy : y ∈ bin3 n b) : x ≠ y := by
  rintro rfl
  exact diff ((bin3_head a hx).symm.trans (bin3_head b hy))

private theorem prepend3_nodup (nd : (words3 m).Nodup) (j : Fin 3) : (bin3 m j).Nodup := by
  apply List.Pairwise.map (prepend3 j) _ nd
  intro x y ne eq
  apply ne
  funext i
  simpa only [prepend3,Fin.cases_succ] using congrFun eq i.succ

private theorem words3_nodup (n : Nat) : (words3 n).Nodup := by
  induction n with
  | zero => simp [words3]
  | succ n ih =>
    change (bin3 n 0 ++ (bin3 n 1 ++ bin3 n 2)).Nodup
    apply List.pairwise_append.mpr
    refine ⟨prepend3_nodup ih _, List.pairwise_append.mpr
      ⟨prepend3_nodup ih _,prepend3_nodup ih _,separate3 n (by decide)⟩,?_⟩
    intro x hx y hy
    rcases List.mem_append.mp hy with h | h
    · exact separate3 n (by decide) x hx y h
    · exact separate3 n (by decide) x hx y h

/-- A tree correct on every singleton must probe two complete head classes
on the empty path and also on an actual feasible input. -/
theorem blind_lower {t : BlindTree (m+1)} (ok : BlindCorrect t) :
    BlindAtLeast t blindEmpty (2 * 3^m) ∧
      ∃ x, BlindAtLeast t (blindOne x) (2 * 3^m) := by
  let j := blindAnswer blindEmpty t
  have others : ∀ k : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ a ≠ k ∧ b ≠ k := by
    intro k
    have three : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
    rcases three k with rfl | rfl | rfl
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  obtain ⟨a,b,d,da,db⟩ := others j
  let xs := bin3 m a ++ bin3 m b
  have nd : xs.Nodup := List.pairwise_append.mpr
    ⟨prepend3_nodup (words3_nodup m) a,prepend3_nodup (words3_nodup m) b,separate3 m d⟩
  have len : xs.length = 2 * 3^m := by
    simp [xs,bin3,words3_length,Nat.two_mul]
  have seen (x : BlindWord (m+1)) (hx : x ∈ xs) : x ∈ blindTrace blindEmpty t := by
    apply Classical.byContradiction
    intro no
    have eq : x 0 = j := (ok x).symm.trans (blind_unseen t x no)
    rcases List.mem_append.mp hx with l | r
    · exact da ((bin3_head a l).symm.trans eq)
    · exact db ((bin3_head b r).symm.trans eq)
  have ne : ∃ x, x ∈ xs := by
    have pos : 0 < xs.length := by rw [len]; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    exact ⟨xs[0],List.getElem_mem _⟩
  obtain ⟨x,_,all⟩ := blind_last t (fun x => x ∈ xs) ne seen
  exact ⟨⟨xs,nd,len,seen⟩,x,xs,nd,len,all⟩

private theorem tail_to_bin (x : BlindWord (m+1))
    (h : (fun i : Fin m => x i.succ) ∈ words3 m) : x ∈ bin3 m (x 0) := by
  refine List.mem_map.mpr ⟨_,h,?_⟩
  funext i
  cases i using Fin.cases <;> rfl

private theorem words3_cover (n : Nat) (x : BlindWord n) : x ∈ words3 n := by
  induction n with
  | zero =>
    rw [words3,List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have h := tail_to_bin x (ih _)
    have three : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
    change x ∈ bin3 n 0 ++ (bin3 n 1 ++ bin3 n 2)
    rw [List.mem_append,List.mem_append]
    rcases three (x 0) with e | e | e <;> rw [e] at h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

private def scan3 : List (BlindWord (m+1)) → BlindTree (m+1)
  | [] => .out 0
  | w::ws => .ask w (scan3 ws) (.out (w 0))

private theorem scan3_success (o : BlindWord (m+1) → Bool) (ws : List (BlindWord (m+1)))
    (feas : ∃ x, o x = true) (else0 : ∀ x, o x = true → x ∉ ws → x 0 = 0) :
    ∃ x, o x = true ∧ blindAnswer o (scan3 ws) = x 0 := by
  induction ws with
  | nil =>
    obtain ⟨x,hx⟩ := feas
    exact ⟨x,hx,(else0 x hx (by simp)).symm⟩
  | cons w ws ih =>
    rw [scan3, blindAnswer]
    by_cases h : o w = true
    · rw [if_pos h]
      exact ⟨w,h,rfl⟩
    · rw [if_neg h]
      refine ih ?_
      intro x hx no
      apply else0 _ hx
      intro mem
      have eq := (List.mem_cons.mp mem).resolve_right no
      exact h (eq ▸ hx)

private theorem scan3_length (o : BlindWord (m+1) → Bool) (ws : List (BlindWord (m+1))) :
    (blindTrace o (scan3 ws)).length ≤ ws.length := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    rw [scan3,blindTrace,List.length_cons,List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ ih

/-- The budget is attained by testing heads 1 and 2, falling back to 0.
This procedure even works when multiple words are feasible. -/
theorem blind_upper (m : Nat) :
    ∃ t : BlindTree (m+1), BlindCorrect t ∧
      (∀ o, (blindTrace o t).length ≤ 2 * 3^m) ∧
      ∀ o, (∃ x, o x = true) → ∃ x, o x = true ∧ blindAnswer o t = x 0 := by
  let ws := bin3 m 1 ++ bin3 m 2
  have len : ws.length = 2 * 3^m := by simp [ws,bin3,words3_length,Nat.two_mul]
  have works (o : BlindWord (m+1) → Bool) (feas : ∃ x, o x = true) :
      ∃ x, o x = true ∧ blindAnswer o (scan3 ws) = x 0 := by
    refine scan3_success o ws feas ?_
    intro x _ no
    have h := words3_cover (m+1) x
    change x ∈ bin3 m 0 ++ ws at h
    exact bin3_head _ ((List.mem_append.mp h).resolve_right no)
  refine ⟨scan3 ws,?_,fun o => Nat.le_trans (scan3_length o ws) (Nat.le_of_eq len),works⟩
  intro x
  obtain ⟨y,h,e⟩ := works (blindOne x) ⟨x,(blindOne_iff x x).mpr rfl⟩
  rwa [(blindOne_iff x y).mp h] at e

end Joint.Exec
