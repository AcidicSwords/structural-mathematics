import Logic
import MixedDemo

/-!
The forward image of a disjoint affine partition is a disjoint affine
partition when the map is injective on its support. In particular the map
may forget arbitrary directions off the solution set.
-/
namespace Joint.Exec

theorem image_cover {I J : Type} {P : Vec I → Prop} {Q : Vec J → Prop} {k : Nat}
    (c : Cover P k) (f : Vec I → Vec J) (aff : TernaryAffine f)
    (inj : ∀ x y, P x → P y → f x = f y → x = y)
    (image : ∀ y, Q y ↔ ∃ x, P x ∧ f x = y) : Cover Q k := by
  induction c generalizing Q with
  | leaf flat =>
    apply Cover.leaf
    intro x y z hx hy hz
    obtain ⟨u,hu,rfl⟩ := (image x).mp hx
    obtain ⟨v,hv,rfl⟩ := (image y).mp hy
    obtain ⟨w,hw,rfl⟩ := (image z).mp hz
    exact (image _).mpr ⟨_,flat u v w hu hv hw,aff u v w⟩
  | @join L R S m n _ _ disj union left right =>
    have li : Sub L S := fun x hx => (union x).mpr (.inl hx)
    have ri : Sub R S := fun x hx => (union x).mpr (.inr hx)
    let part := fun (T : Vec I → Prop) (y : Vec J) => ∃ x, T x ∧ f x = y
    have l : Cover (part L) m :=
      left (fun x y hx hy => inj x y (li x hx) (li y hy)) (fun _ => Iff.rfl)
    have r : Cover (part R) n :=
      right (fun x y hx hy => inj x y (ri x hx) (ri y hy)) (fun _ => Iff.rfl)
    apply Cover.join l r
    · rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
      have e := inj y x (ri y hy) (li x hx) eq
      exact disj x hx (e ▸ hy)
    · intro y
      rw [image]
      constructor
      · rintro ⟨x,hx,rfl⟩
        rcases (union x).mp hx with h | h
        · exact .inl ⟨x,h,rfl⟩
        · exact .inr ⟨x,h,rfl⟩
      · rintro (⟨x,hx,eq⟩ | ⟨x,hx,eq⟩)
        · exact ⟨x,li x hx,eq⟩
        · exact ⟨x,ri x hx,eq⟩

theorem plug_affine {I : Type} [DecidableEq I] (i : I) {g : Bit I}
    (hg : AffBit g) : TernaryAffine (plug i g) := by
  intro x y z
  funext j
  by_cases e : j = i
  · subst j
    simp only [plug, if_true, add]
    exact hg x y z
  · simp [plug, add, e]

end Joint.Exec
