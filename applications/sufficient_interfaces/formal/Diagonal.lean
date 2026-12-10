import Std

/-!
An exact Boolean factorization of equality requires one port for each
binary word. The same obstruction occurs at the cut between two copies
of tautological clauses when all compatible literal plans must be kept.
-/
namespace Joint.Exec

abbrev DiagWord (m : Nat) := Fin m → Bool
variable {m : Nat} {P : Type}

private def bitPrefix (b : Bool) (x : DiagWord m) : DiagWord (m+1) :=
  Fin.cases b x

def diagWords : (n : Nat) → List (DiagWord n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (diagWords n).map (bitPrefix false) ++ (diagWords n).map (bitPrefix true)

theorem diagWords_length (n : Nat) : (diagWords n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [diagWords,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ,Nat.mul_two]

theorem diagWords_all (x : DiagWord m) : x ∈ diagWords m := by
  induction m with
  | zero =>
    rw [diagWords,List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have h : x ∈ (diagWords n).map (bitPrefix (x 0)) := by
      refine List.mem_map.mpr ⟨fun i => x i.succ,ih _,?_⟩
      funext i
      cases i using Fin.cases <;> rfl
    rw [diagWords,List.mem_append]
    cases e : x 0 with
    | false => exact .inl (by rwa [e] at h)
    | true => exact .inr (by rwa [e] at h)

theorem diagWords_nodup (n : Nat) : (diagWords n).Nodup := by
  induction n with
  | zero => simp [diagWords]
  | succ n ih =>
    have side (b : Bool) : ((diagWords n).map (bitPrefix b)).Nodup := by
      apply List.Pairwise.map (bitPrefix b) _ ih
      intro x y ne eq
      apply ne
      funext i
      simpa only [bitPrefix,Fin.cases_succ] using congrFun eq i.succ
    rw [diagWords]
    refine List.pairwise_append.mpr ⟨side _,side _,?_⟩
    intro x hx y hy eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact Bool.false_ne_true (congrFun eq 0)

private theorem diag_length {xs ys : List P} (nd : xs.Nodup) (inc : ∀ a ∈ xs, a ∈ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨na,tail⟩ := List.nodup_cons.mp nd
    have ha := inc a List.mem_cons_self
    have rest : ∀ x ∈ xs, x ∈ ys.erase a := by
      intro x hx
      have ne : x ≠ a := by rintro rfl; exact na hx
      exact (List.mem_erase_of_ne ne).mpr (inc x (List.mem_cons_of_mem _ hx))
    have bound := ih tail rest
    rw [List.length_erase_of_mem ha] at bound
    have := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

/-- Repetition is permitted in the advertised port list. The conclusion
exhibits distinct actual ports, each used by at least one diagonal pair. -/
theorem diagonal_ports (ports : List P) (L : DiagWord m → P → Prop)
    (R : P → DiagWord m → Prop)
    (exactly : ∀ x y, x = y ↔ ∃ p ∈ ports, L x p ∧ R p y) :
    2^m ≤ ports.length ∧
    ∃ used : List P, used.Nodup ∧ used.length = 2^m ∧
      ∀ p ∈ used, p ∈ ports ∧ ∃ x, L x p ∧ R p x := by
  have self (x : DiagWord m) := (exactly x x).mp rfl
  let f := fun x => Classical.choose (self x)
  have valid (x) : f x ∈ ports ∧ L x (f x) ∧ R (f x) x := Classical.choose_spec (self x)
  have nd : ((diagWords m).map f).Nodup := by
    apply List.Pairwise.map f _ (diagWords_nodup m)
    intro x y ne eq
    apply ne
    exact (exactly x y).mpr ⟨f x,(valid x).1,(valid x).2.1,by rw [eq]; exact (valid y).2.2⟩
  have used (p) (hp : p ∈ (diagWords m).map f) : p ∈ ports ∧ ∃ x, L x p ∧ R p x := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨(valid x).1,x,(valid x).2⟩
  have len : ((diagWords m).map f).length = 2^m := by rw [List.length_map,diagWords_length]
  refine ⟨?_,_,nd,len,used⟩
  exact len ▸ diag_length nd (fun p h => (used p h).1)

theorem diagonal_exhaustive (ports : List P) (all : ∀ p, p ∈ ports)
    (L : DiagWord m → P → Prop) (R : P → DiagWord m → Prop)
    (exactly : ∀ x y, x = y ↔ ∃ p, L x p ∧ R p y) : 2^m ≤ ports.length :=
  (diagonal_ports ports L R (fun x y => by simp only [all,true_and]; exact exactly x y)).1

/-- Clause (side,i) is the three-literal clause aᵢ ∨ ¬aᵢ ∨ ¬aᵢ.
The cut places all false-side clauses before all true-side clauses. -/
def repeatedClause (c : Bool × Fin m) (j : Fin 3) : Fin m × Bool :=
  (c.2,decide (j = 0))

abbrev DiagPlan (m : Nat) := Fin m → Fin 3

def realizes (x : DiagWord m) (side : Bool) (p : DiagPlan m) : Prop :=
  ∀ i, x (repeatedClause (side,i) (p i)).1 = (repeatedClause (side,i) (p i)).2

def planCompletion (p q : DiagPlan m) : Prop :=
  ∃ x : DiagWord m, realizes x false p ∧ realizes x true q

def signPlan (x : DiagWord m) : DiagPlan m := fun i => if x i then 0 else 1

theorem sign_at (x : DiagWord m) (side : Bool) (i : Fin m) :
    (repeatedClause (side,i) (signPlan x i)).2 = x i := by
  cases e : x i <;> simp [signPlan,repeatedClause,e]

/-- Every assignment satisfies every clause. -/
theorem repeated_tautology (x : DiagWord m) (c : Bool × Fin m) :
    ∃ j, x (repeatedClause c j).1 = (repeatedClause c j).2 :=
  ⟨signPlan x c.2,(sign_at x c.1 c.2).symm⟩

theorem sign_iff (x y : DiagWord m) (side : Bool) :
    realizes x side (signPlan y) ↔ x = y := by
  constructor
  · intro h
    exact funext fun i => (h i).trans (sign_at y side i)
  · rintro rfl
    exact fun i => (sign_at x side i).symm

theorem repeated_diagonal (x y : DiagWord m) :
    planCompletion (signPlan x) (signPlan y) ↔ x = y := by
  simp only [planCompletion,sign_iff,exists_eq_left]

theorem repeated_ports (ports : List P) (L : DiagPlan m → P → Prop)
    (R : P → DiagPlan m → Prop)
    (exactly : ∀ p q, planCompletion p q ↔ ∃ a ∈ ports, L p a ∧ R a q) :
    2^m ≤ ports.length :=
  (diagonal_ports ports (fun x => L (signPlan x)) (fun a y => R a (signPlan y))
    (fun x y => (repeated_diagonal x y).symm.trans (exactly _ _))).1

theorem repeated_tight (n : Nat) :
    (diagWords n).Nodup ∧ (diagWords n).length = 2^n ∧
    ∀ p q, planCompletion p q ↔ ∃ x ∈ diagWords n, realizes x false p ∧ realizes x true q := by
  refine ⟨diagWords_nodup n,diagWords_length n,?_⟩
  intro p q
  simp only [planCompletion,diagWords_all,true_and]

end Joint.Exec
