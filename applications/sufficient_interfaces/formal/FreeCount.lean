import Logic

/-!
The support list is the full set of freely assigned coordinates. Every
other coordinate has the distinguished value false, even if the ambient
index type is infinite.
-/
namespace Joint.Exec

variable {I : Type}

theorem free_flat (is : List I) : Flat (Free is) := by
  intro x y z hx hy hz j hj
  simp [add,hx j hj,hy j hj,hz j hj]

theorem free_count [DecidableEq I] {is : List I} (nd : is.Nodup) :
    HasCount (Free is) (2^is.length) := by
  induction is with
  | nil =>
    refine ⟨[zero I],by simp,?_,rfl⟩
    intro x
    rw [List.mem_singleton]
    exact ⟨fun e => e.symm ▸ (show Free [] (zero I) from fun _ _ => rfl),
      fun h => funext fun i => h i (by simp)⟩
  | cons i is ih =>
    obtain ⟨ni,tail⟩ := List.nodup_cons.mp nd
    have left := ih tail
    have right : HasCount (fun x => Free is (add (unitBit i) x)) (2^is.length) :=
      hasCount_translate left (unitBit i) (fun _ => Iff.rfl)
    rw [List.length_cons,Nat.pow_succ,Nat.mul_two]
    apply hasCount_join left right
    · intro x hx hy
      have e := hy i ni
      simp [add,unitBit,hx i ni] at e
    · intro x
      constructor
      · intro h
        cases e : x i with
        | false =>
          left
          intro j hj
          by_cases ji : j = i
          · exact ji.symm ▸ e
          · exact h j (by simp [ji,hj])
        | true =>
          right
          intro j hj
          by_cases ji : j = i
          · subst j
            simp [add,unitBit,e]
          · simp [add,unitBit,ji,h j (by simp [ji,hj])]
      · intro h j hj
        have ji : j ≠ i := fun e => hj (List.mem_cons.mpr (.inl e))
        have jt : j ∉ is := fun m => hj (List.mem_cons_of_mem _ m)
        rcases h with hx | hx
        · exact hx j jt
        · simpa [add,unitBit,ji] using hx j jt

theorem solved_count [DecidableEq I] {is : List I} {qs : List (Bit I)}
    (nd : is.Nodup) (allzero : ∀ f ∈ qs, ∀ x, Free is x → f x = false) :
    HasCount (Sol is qs) (2^is.length) := by
  have eq : Sol is qs = Free is := by
    funext x
    apply propext
    exact ⟨fun h => h.1,fun hx => ⟨hx,fun f hf => allzero f hf x hx⟩⟩
  rw [eq]
  exact free_count nd

end Joint.Exec
