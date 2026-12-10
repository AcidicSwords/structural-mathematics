import Logic
import ProjectionCost

/-!
For coordinatewise quadratic maps, affinity on an affine set is
independent of its base point. Neither coordinate type must be finite.
-/

namespace Joint.Exec
variable {I J : Type}


variable {f : Vec I → Vec J} {P : Vec I → Prop}

/-- The translation step itself needs no closure assumption on P. -/
theorem translate_affine_any (q : ∀ j, QuadBit (fun x => f x j))
    (af : AffineOn f P) (v : Vec I) : AffineOn f (fun x => P (add v x)) := by
  intro x y z hx hy hz
  have t : add (add (add v x) (add v y)) (add v z) = add (add (add x y) z) v := by
    funext i
    have cancel : ∀ a b c d : Bool,
      (((a ^^ b) ^^ (a ^^ c)) ^^ (a ^^ d)) = (((b ^^ c) ^^ d) ^^ a) := by decide
    exact cancel _ _ _ _
  have h := af _ _ _ hx hy hz
  rw [t,add_comm v x,add_comm v y,add_comm v z] at h
  funext j
  have a := q j v x y z
  dsimp only at a
  rw [h] at a
  have cancel : ∀ b c d e s t r : Bool,
      ((((b ^^ c) ^^ d) ^^ e) = (((b ^^ s) ^^ (c ^^ t)) ^^ (d ^^ r))) →
      e = ((s ^^ t) ^^ r) := by decide
  exact cancel _ _ _ _ _ _ _ a

theorem translate_flat_affine (q : ∀ j, QuadBit (fun x => f x j))
    (flat : Flat P) (af : AffineOn f P) (v : Vec I) :
    Flat (fun x => P (add v x)) ∧ AffineOn f (fun x => P (add v x)) := by
  refine ⟨?_,translate_affine_any q af v⟩
  intro x y z hx hy hz
  have t : add (add (add v x) (add v y)) (add v z) = add v (add (add x y) z) := by
    funext i
    have cancel : ∀ a b c d : Bool,
      (((a ^^ b) ^^ (a ^^ c)) ^^ (a ^^ d)) = (a ^^ ((b ^^ c) ^^ d)) := by decide
    exact cancel _ _ _ _
  rw [←t]
  exact flat _ _ _ hx hy hz

theorem translate_affine (q : ∀ j, QuadBit (fun x => f x j))
    (flat : Flat P) (af : AffineOn f P) (v : Vec I) : AffineOn f (fun x => P (add v x)) :=
  (translate_flat_affine q flat af v).2

theorem dir_affine (q : ∀ j, QuadBit (fun x => f x j))
    (flat : Flat P) (ne : ∃ x, P x) (af : AffineOn f P) : AffineOn f (dir P) := by
  obtain ⟨v,hv⟩ := ne
  have eq : dir P = (fun x => P (add v x)) := by
    funext x
    refine propext ⟨fun hx => hx v hv,?_⟩
    intro hx
    have d := diff_dir flat hv hx
    rwa [←add_assoc,add_self,zero_add] at d
  rw [eq]
  exact translate_affine q flat af v

end Joint.Exec
