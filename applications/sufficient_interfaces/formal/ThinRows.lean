import BinaryRank

/-!
A finite separating family of coordinates forces a finite spanning family
of actual rows, even when the source index type is infinite. This is an
existence theorem. Finding a row outside a proposed span can require an
additional search oracle.
-/
namespace Joint

variable {A K : Type}

def foldRows (F : K → Vec A) : List K → Vec A
  | [] => zero A
  | k :: ks => add (F k) (foldRows F ks)

theorem foldRows_append (F : K → Vec A) (l r : List K) :
    foldRows F (l ++ r) = add (foldRows F l) (foldRows F r) := by
  induction l with
  | nil => simp [foldRows,zero_add]
  | cons a l ih => rw [List.cons_append,foldRows,foldRows,ih,add_assoc]

private def generated (F : K → Vec A) (ks : List K) (x : Vec A) :=
  ∃ w : List K, (∀ j ∈ w, j ∈ ks) ∧ foldRows F w = x

private theorem generated_space (F : K → Vec A) (ks : List K) : Space (generated F ks) := by
  constructor
  · exact ⟨[],by simp,rfl⟩
  · rintro _ _ ⟨l,hl,rfl⟩ ⟨r,hr,rfl⟩
    refine ⟨l ++ r,?_,foldRows_append F l r⟩
    intro k hk
    exact (List.mem_append.mp hk).elim (hl k) (hr k)

private theorem generated_row (F : K → Vec A) {ks : List K} {k : K} (h : k ∈ ks) :
    generated F ks (F k) :=
  ⟨[k],fun _ hj => (List.mem_singleton.mp hj).symm ▸ h,add_zero _⟩

private theorem generated_cons (F : K → Vec A) (k : K) (ks : List K) :
    Sub (generated F ks) (generated F (k::ks)) := by
  rintro x ⟨w,hw,rfl⟩
  exact ⟨w,fun j hj => List.mem_cons_of_mem _ (hw j hj),rfl⟩

theorem thin_nodup {as : List A} (cov : Covers as) (F : K → Vec A) :
    ∃ ks : List K, ks.Nodup ∧ ks.length ≤ as.length ∧
      ∀ k, ∃ w : List K, (∀ j ∈ w, j ∈ ks) ∧ foldRows F w = F k := by
  classical
  have build (fuel : Nat) (l : List K) (nd : l.Nodup)
      (indep : l.length ≤ dim as (generated F l))
      (budget : as.length < dim as (generated F l) + fuel) :
      ∃ ks : List K, ks.Nodup ∧ ks.length ≤ as.length ∧
        ∀ k, generated F ks (F k) := by
    induction fuel generalizing l with
    | zero =>
      have := dim_le as (generated F l)
      omega
    | succ fuel ih =>
      by_cases outside : ∃ k, ¬generated F l (F k)
      · obtain ⟨k,hk⟩ := outside
        have fresh : k ∉ l := fun h => hk (generated_row F h)
        have grow := strict cov (generated_space F l) (generated_space F (k::l))
          (generated_cons F k l) ⟨F k,generated_row F (by simp),hk⟩
        apply ih (k::l) (List.nodup_cons.mpr ⟨fresh,nd⟩)
        · rw [List.length_cons]
          omega
        · omega
      · exact ⟨l,nd,Nat.le_trans indep (dim_le _ _),fun k =>
           Classical.byContradiction (fun h => outside ⟨k,h⟩)⟩
  exact build (as.length+1) [] (by simp) (Nat.zero_le _) (by omega)

theorem thin {as : List A} (cov : Covers as) (F : K → Vec A) :
    ∃ ks : List K, ks.length ≤ as.length ∧
      ∀ k, ∃ w : List K, (∀ j ∈ w, j ∈ ks) ∧ foldRows F w = F k := by
  obtain ⟨ks,_,bound,span⟩ := thin_nodup cov F
  exact ⟨ks,bound,span⟩

end Joint
