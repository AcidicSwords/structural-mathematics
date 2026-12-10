import Std

namespace Joint.Exec
variable {A : Type}

def insertMax (r : A → A → Bool) (x : A) (ys : List A) :=
  if ys.any (fun y => r y x) then ys else x :: ys.filter (fun y => !(r x y))

def prune (r : A → A → Bool) (xs : List A) := xs.foldr (insertMax r) []

theorem prune_mem (r : A → A → Bool) {a : A} {xs : List A} (mem : a ∈ prune r xs) : a ∈ xs := by
  induction xs with
  | nil => exact mem
  | cons x xs ih =>
    change a ∈ insertMax r x (prune r xs) at mem
    unfold insertMax at mem
    split at mem
    · exact List.mem_cons_of_mem x (ih mem)
    · rcases List.mem_cons.mp mem with e|m
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons_of_mem x (ih (List.mem_filter.mp m).1)

theorem prune_dominates {r : A → A → Bool} (refl : ∀ x, r x x = true)
    (trans : ∀ x y z, r x y = true → r y z = true → r x z = true)
    {a : A} {xs : List A} (mem : a ∈ xs) : ∃ b ∈ prune r xs, r b a = true := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change ∃ b ∈ insertMax r x (prune r xs), r b a = true
    unfold insertMax
    split
    · rename_i h
      rcases List.mem_cons.mp mem with e|m
      · rw [e]
        exact List.any_eq_true.mp h
      · exact ih m
    · rcases List.mem_cons.mp mem with e|m
      · exact ⟨x,by simp,e.symm ▸ refl x⟩
      · obtain ⟨b,mb,ok⟩ := ih m
        cases t : r x b with
        | true => exact ⟨x,by simp,trans x b a t ok⟩
        | false => exact ⟨b,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mb,by simp [t]⟩),ok⟩

theorem prune_antichain (r : A → A → Bool) (xs : List A) :
    (prune r xs).Pairwise (fun a b => r a b = false ∧ r b a = false) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    change (insertMax r x (prune r xs)).Pairwise _
    unfold insertMax
    split
    · exact ih
    · rename_i none
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih.filter _⟩
      intro b mb
      obtain ⟨inb,t⟩ := List.mem_filter.mp mb
      exact ⟨by simpa using t,Bool.eq_false_iff.mpr fun e => none (List.any_eq_true.mpr ⟨b,inb,e⟩)⟩

end Joint.Exec
