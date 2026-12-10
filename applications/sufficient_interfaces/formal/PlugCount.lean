import Logic

/-!
Deleting a coordinate means it is fixed to false on the reduced support.
Writing back a bit computed on that support is reversible. For a pivot
row with derivative one, every solution is in the image of this map.
-/
namespace Joint.Exec

variable {I : Type} [DecidableEq I] {is : List I} {qs : List (Bit I)}
variable {i : I} {g : Bit I} {m n : Nat}

theorem clear_restore (x : Vec I) (hx : Free (is.filter (fun j => j != i)) x)
    (g : Bit I) : plug i (fun _ => false) (plug i g x) = x := by
  have h := hx i (by simp)
  funext j
  by_cases e : j = i
  · subst j
    simp [plug,h]
  · simp [plug,e]

theorem plug_iff (hi : i ∈ is) (g : Bit I) (y : Vec I) :
    (Sol is qs y ∧ y i = g (plug i (fun _ => false) y)) ↔
      ∃ x, Sol (is.filter (fun j => j != i)) (plugRows qs i g) x ∧ plug i g x = y := by
  constructor
  · rintro ⟨⟨free,sol⟩,eq⟩
    let x := plug i (fun _ => false) y
    have restore : plug i g x = y := by
      funext j
      by_cases e : j = i
      · subst j
        simpa only [plug,if_pos rfl] using eq.symm
      · simp [plug,e,x]
    refine ⟨x,⟨?_,?_⟩,restore⟩
    · intro j h
      by_cases e : j = i
      · simp [x,plug,e]
      · have out : j ∉ is := fun hj => h (List.mem_filter.mpr ⟨hj,bne_iff_ne.mpr e⟩)
        simp [x,plug,e,free j out]
    · intro f hf
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
      change q (plug i g x) = false
      rw [restore]
      exact sol q hq
  · rintro ⟨x,⟨free,sol⟩,rfl⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro j h
      have e : j ≠ i := fun he => h (he.symm ▸ hi)
      have out : j ∉ is.filter (fun j => j != i) :=
        fun hj => h (List.mem_filter.mp hj).1
      simp [plug,e,free j out]
    · intro f hf
      exact sol (fun z => f (plug i g z)) (List.mem_map.mpr ⟨f,hf,rfl⟩)
    · rw [clear_restore x free g]
      simp [plug]

theorem plug_count (hi : i ∈ is)
    (hc : HasCount (Sol (is.filter (fun j => j != i)) (plugRows qs i g)) n) :
    HasCount (fun y => Sol is qs y ∧ y i = g (plug i (fun _ => false) y)) n := by
  apply hasCount_transport hc (plug i g) _ (plug_iff hi g)
  intro x y hx hy e
  rw [←clear_restore x hx.1 g,e,clear_restore y hy.1 g]

theorem forced_value (fr : Forced is qs i g) {y : Vec I} (hy : Sol is qs y) :
    y i = g (plug i (fun _ => false) y) := by
  obtain ⟨_,mem,aff,live⟩ := fr
  have zero_at := hy.2 g mem
  cases e : y i with
  | false =>
    have eq : plug i (fun _ => false) y = y := by
      funext j
      by_cases h : j = i
      · simp [plug,h,e]
      · simp [plug,h]
    rw [eq,zero_at]
  | true =>
    have eq : plug i (fun _ => false) y = add y (unitBit i) := by
      funext j
      by_cases h : j = i
      · simp [plug,h,e,add,unitBit]
      · simp [plug,h,add,unitBit]
    rw [eq,aff_bit_deriv aff,live,zero_at]
    rfl

theorem forced_count (fr : Forced is qs i g)
    (hc : HasCount (Sol (is.filter (fun j => j != i)) (plugRows qs i g)) n) :
    HasCount (Sol is qs) n := by
  have e : (fun y => Sol is qs y ∧ y i = g (plug i (fun _ => false) y)) = Sol is qs := by
    funext y
    exact propext ⟨fun h => h.1, fun h => ⟨h,forced_value fr h⟩⟩
  exact e ▸ plug_count fr.1 hc

theorem split_count (hi : i ∈ is)
    (lo : HasCount (Sol (is.filter (fun j => j != i)) (plugRows qs i (fun _ => false))) m)
    (up : HasCount (Sol (is.filter (fun j => j != i)) (plugRows qs i (fun _ => true))) n) :
    HasCount (Sol is qs) (m+n) := by
  apply hasCount_join (plug_count hi lo) (plug_count hi up)
  · intro _ h k
    exact Bool.false_ne_true (h.2.symm.trans k.2)
  · intro y
    constructor
    · intro hy
      cases y i
      · exact Or.inl ⟨hy,rfl⟩
      · exact Or.inr ⟨hy,rfl⟩
    · rintro (h | h) <;> exact h.1

end Joint.Exec
