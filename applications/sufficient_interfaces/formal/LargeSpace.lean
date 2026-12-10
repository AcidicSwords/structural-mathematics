import AffineCount

/-! A strictly larger binary subspace is obtained as the disjoint union
of a subspace and any one of its distinct translates. -/
namespace Joint.Exec

theorem enlarge {I : Type} {is : List I} {S : Vec I → Prop}
    (cov : Covers is) (s : Space S) {v : Vec I} (nv : ¬ S v) :
    Space (fun x => S x ∨ S (add v x)) ∧
    dim is S + 1 ≤ dim is (fun x => S x ∨ S (add v x)) ∧
    ∀ x, S x → S (add v x) → False := by
  have switch (x y : Vec I) : add x (add v y) = add v (add x y) := by
    rw [← add_assoc,add_comm x v,add_assoc]
  have big : Space (fun x => S x ∨ S (add v x)) := by
    refine ⟨.inl s.1,?_⟩
    rintro x y (hx | hx) (hy | hy)
    · exact .inl (s.2 x y hx hy)
    · exact .inr (switch x y ▸ s.2 _ _ hx hy)
    · exact .inr (add_assoc v x y ▸ s.2 _ _ hx hy)
    · left
      have h := s.2 _ _ hx hy
      rw [add_assoc,switch,← add_assoc,add_self,zero_add] at h
      exact h
  refine ⟨big,?_,?_⟩
  · exact strict cov s big (fun _ h => .inl h)
      ⟨v,.inr (by rw [add_self]; exact s.1),nv⟩
  · intro x hx hv
    have h := s.2 _ _ hv hx
    rw [add_assoc,add_self,add_zero] at h
    exact nv h

end Joint.Exec
