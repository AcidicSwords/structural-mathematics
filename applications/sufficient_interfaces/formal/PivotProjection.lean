import AffineCount

/-!
Actual input coordinates can serve as independent pivots. Full projection
onto them follows by adjusting one live direction at a time. Even a partial
list of coordinates gives a projection of size equal to its measured rank.
-/
namespace Joint.Exec

variable {I : Type}

theorem space_projection_basis (is : List I) {S : Vec I → Prop} (s : Space S) :
    ∃ l : List I, l.Nodup ∧ l.length = dim is S ∧
      ∀ x : Vec I, ∃ y, S y ∧ ∀ i ∈ l, y i = x i := by
  classical
  induction is generalizing S with
  | nil =>
    exact ⟨[],by simp,by simp [dim],fun _ => ⟨_,s.1,by simp⟩⟩
  | cons i is ih =>
    obtain ⟨l,nd,len,onto⟩ := ih (space_kill s i)
    rw [dim]
    split
    · rename_i live
      obtain ⟨v,hv,vi⟩ := live
      have fresh : i ∉ l := by
        intro mem
        obtain ⟨y,hy,e⟩ := onto v
        exact Bool.false_ne_true (hy.2.symm.trans ((e i mem).trans vi))
      refine ⟨i::l,List.nodup_cons.mpr ⟨fresh,nd⟩,?_,?_⟩
      · rw [List.length_cons,len,Nat.add_comm]
      intro x
      cases e : x i with
      | false =>
        obtain ⟨y,hy,agree⟩ := onto x
        refine ⟨y,hy.1,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | mem
        · exact hy.2.trans e.symm
        · exact agree _ mem
      | true =>
        obtain ⟨y,hy,agree⟩ := onto (add x v)
        refine ⟨add y v,s.2 _ _ hy.1 hv,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | mem
        · simp [add,hy.2,vi,e]
        · simp [add,agree j mem]
    · exact ⟨l,nd,len,fun x => by
        obtain ⟨y,hy,h⟩ := onto x
        exact ⟨y,hy.1,h⟩⟩

theorem projection_basis_any {P : Vec I → Prop} (is : List I) (ne : ∃ x, P x) :
    ∃ l : List I, l.Nodup ∧ l.length = dim is (dir P) ∧
      ∀ x : Vec I, ∃ y, P y ∧ ∀ i ∈ l, y i = x i := by
  obtain ⟨p,hp⟩ := ne
  obtain ⟨l,nd,len,onto⟩ := space_projection_basis is (dir_space P)
  refine ⟨l,nd,len,?_⟩
  intro x
  obtain ⟨v,hv,agree⟩ := onto (add p x)
  refine ⟨add p v,hv p hp,?_⟩
  intro i mem
  simp [add,agree i mem]

theorem projection_basis {P : Vec I → Prop} (is : List I) (_cov : Covers is)
    (_hp : Flat P) (ne : ∃ x, P x) :
    ∃ l : List I, l.Nodup ∧ l.length = dim is (dir P) ∧
      ∀ x : Vec I, ∃ y, P y ∧ ∀ i ∈ l, y i = x i := by
  exact projection_basis_any is ne

end Joint.Exec
