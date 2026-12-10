import FlatImage
import PlugCount

/-!
A counted substitution is also an exact transformation of disjoint
affine covers whenever its recovered bit is affine.
-/
namespace Joint.Exec

variable {I : Type} [DecidableEq I] {is : List I} {qs : List (Bit I)}
variable {i : I} {g : Bit I} {m n : Nat}

theorem plug_cover (hi : i ∈ is) (aff : AffBit g)
    (hc : Cover (Sol (is.filter (fun j => j != i)) (plugRows qs i g)) n) :
    Cover (fun y => Sol is qs y ∧ y i = g (plug i (fun _ => false) y)) n := by
  apply image_cover hc (plug i g) (plug_affine i aff) _ (plug_iff hi g)
  intro x y hx hy e
  rw [←clear_restore x hx.1 g,e,clear_restore y hy.1 g]

theorem forced_cover (fr : Forced is qs i g)
    (hc : Cover (Sol (is.filter (fun j => j != i)) (plugRows qs i g)) n) :
    Cover (Sol is qs) n := by
  have e : (fun y => Sol is qs y ∧ y i = g (plug i (fun _ => false) y)) = Sol is qs := by
    funext y
    exact propext ⟨fun h => h.1, fun h => ⟨h,forced_value fr h⟩⟩
  exact e ▸ plug_cover fr.1 fr.2.2.1 hc

theorem split_cover (hi : i ∈ is)
    (lo : Cover (Sol (is.filter (fun j => j != i)) (plugRows qs i (fun _ => false))) m)
    (up : Cover (Sol (is.filter (fun j => j != i)) (plugRows qs i (fun _ => true))) n) :
    Cover (Sol is qs) (m+n) := by
  apply Cover.join (plug_cover hi (aff_bit_const false) lo) (plug_cover hi (aff_bit_const true) up)
  · intro _ h k
    exact Bool.false_ne_true (h.2.symm.trans k.2)
  · intro y
    constructor
    · intro hy
      cases y i
      · exact Or.inl ⟨hy,rfl⟩
      · exact Or.inr ⟨hy,rfl⟩
    · rintro (h | h) <;> exact h.1

/-- Every attainable cover size survives in both directions. Thus
eliminating a forced bit cannot hide any increase in the minimum size. -/
theorem forced_cover_iff (fr : Forced is qs i g) :
    Cover (Sol (is.filter (fun j => j != i)) (plugRows qs i g)) n ↔
    Cover (Sol is qs) n := by
  refine ⟨forced_cover fr,?_⟩
  intro hc
  let clear := plug i (fun _ => false)
  have lift (y : Vec I) (hy : Sol is qs y) :
      Sol (is.filter (fun j => j != i)) (plugRows qs i g) (clear y) ∧
      plug i g (clear y) = y := by
    obtain ⟨x,hx,rfl⟩ := (plug_iff (qs := qs) fr.1 g y).mp ⟨hy,forced_value fr hy⟩
    have e : clear (plug i g x) = x := clear_restore x hx.1 g
    rw [e]
    exact ⟨hx,rfl⟩
  apply image_cover hc clear (plug_affine i (aff_bit_const false))
  · intro y z hy hz e
    rw [←(lift y hy).2,e,(lift z hz).2]
  · intro x
    constructor
    · intro hx
      have hy := (plug_iff (qs := qs) fr.1 g (plug i g x)).mpr ⟨x,hx,rfl⟩
      exact ⟨_,hy.1,clear_restore x hx.1 g⟩
    · rintro ⟨y,hy,rfl⟩
      exact (lift y hy).1

end Joint.Exec
