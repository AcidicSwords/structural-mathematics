import BinaryRank

namespace Joint

open Classical

variable {I B : Type} {is : List I} {g : I → B} {S T : Vec I → Prop}

/-- A family of natural numbers attains a minimum, even for labels
with no coordinates. -/
theorem attain [Nonempty B] (f : B → Nat) : ∃ b, ∀ a, f b ≤ f a := by
  suffices ∀ n, ∀ b, f b = n → ∃ m, ∀ a, f m ≤ f a by
    obtain ⟨b⟩ := ‹Nonempty B›
    exact this (f b) b rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b eb
    by_cases h : ∃ a, f a < n
    · obtain ⟨a,ha⟩ := h
      exact ih _ ha _ rfl
    · exact ⟨b, fun a => by rw [eb]; exact Nat.le_of_not_lt (fun hl => h ⟨a,hl⟩)⟩

variable [Nonempty B]

noncomputable def loss (is : List I) (g : I → B) (S : Vec I → Prop) (a : B) :=
  dim is S - dim is (meet S (block g a))

noncomputable def best (is : List I) (g : I → B) (S : Vec I → Prop) : B :=
  Classical.choose (attain (loss is g S))

noncomputable def width (is : List I) (g : I → B) (S : Vec I → Prop) :=
  loss is g S (best is g S)

theorem width_le (is : List I) (g : I → B) (S : Vec I → Prop) (a : B) :
    width is g S ≤ dim is S - dim is (meet S (block g a)) :=
  Classical.choose_spec (attain (loss is g S)) a

theorem width_dim (is : List I) (g : I → B) (S : Vec I → Prop) :
    width is g S ≤ dim is S := Nat.sub_le _ _

theorem width_mono (cov : Covers is) (s : Space S) (t : Space T) (st : Sub S T) :
    width is g S ≤ width is g T := by
  let a := best is g T
  have l := width_le is g S a
  have d := diamond cov s (space_meet t (space_block g a)) t st (fun _ h => h.1)
  have h : Sub (meet S (meet T (block g a))) (meet S (block g a)) :=
    fun _ hx => ⟨hx.1,hx.2.2⟩
  have e := mono (is := is) h
  change width is g S ≤ dim is T - dim is (meet T (block g a))
  omega

theorem only_zero_dim (is : List I) {S : Vec I → Prop} (h : ∀ v, S v → v = zero I) :
    dim is S = 0 := by
  induction is generalizing S with
  | nil => rfl
  | cons i is ih =>
    have dead : ¬ ∃ v, S v ∧ v i = true := by
      rintro ⟨v,hv,e⟩
      rw [h v hv] at e
      contradiction
    rw [dim, if_neg dead]
    exact ih (fun v hv => h v hv.1)

theorem other_block (cov : Covers is) (s : Space S) {b : B} (diff : b ≠ best is g S) :
    dim is (meet S (block g b)) ≤ width is g S := by
  let a := best is g S
  have d := diamond cov (space_meet s (space_block g b)) (space_meet s (space_block g a))
    s (fun _ h => h.1) (fun _ h => h.1)
  have e : dim is (meet (meet S (block g b)) (meet S (block g a))) = 0 := by
    apply only_zero_dim
    intro v hv
    funext i
    by_cases hi : g i = b
    · exact hv.2.2 i (fun he => diff (hi.symm.trans he))
    · exact hv.1.2 i hi
  change dim is (meet S (block g b)) ≤ dim is S - dim is (meet S (block g a))
  omega

/-- A positive width supplies an actual coordinate with a live bit outside
a maximizing block. -/
theorem pivot_exists (w : 0 < width is g S) :
    ∃ i, g i ≠ best is g S ∧ ∃ x, S x ∧ x i = true := by
  apply Classical.byContradiction
  intro no
  have sub : Sub S (meet S (block g (best is g S))) := by
    intro v hv
    refine ⟨hv, fun i hi => ?_⟩
    cases eq : v i with
    | false => rfl
    | true => exact False.elim (no ⟨i,hi,v,hv,eq⟩)
  have := mono (is := is) sub
  unfold width loss at w
  omega

theorem live_kill (cov : Covers is) (s : Space S) {i : I} (live : ∃ x, S x ∧ x i = true) :
    dim is (kill S i) < dim is S := by
  obtain ⟨v,hv,e⟩ := live
  exact strict cov (space_kill s i) s (fun _ h => h.1)
    ⟨v,hv, fun h => Bool.false_ne_true (h.2.symm.trans e)⟩

end Joint
