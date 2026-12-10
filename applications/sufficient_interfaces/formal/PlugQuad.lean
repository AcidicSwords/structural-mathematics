import Logic

/-!
Affine substitution preserves quadratic Boolean degree. A vanishing
certificate on the samples for a coordinate list concerns precisely
the subcube supported on those coordinates, even in an infinite ambient space.
-/

namespace Joint.Exec
variable {I : Type} [DecidableEq I] {is : List I}

theorem plug_quad {qs : List (Bit I)} {g : Bit I}
    (hq : Quadratic qs) (hg : AffBit g) (i : I) :
    Quadratic (plugRows qs i g) := by
  have aff (x y z : Vec I) : plug i g (add (add x y) z) =
      add (add (plug i g x) (plug i g y)) (plug i g z) := by
    funext j
    by_cases h : j = i <;> simp [add,plug,h,hg x y z]
  have step (x u : Vec I) : plug i g (add x u) =
      add (plug i g x) (add (plug i g u) (plug i g (zero I))) := by
    rw [←add_assoc, ←aff, add_zero]
  intro F hF
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hF
  intro u x y z
  dsimp only
  simp only [step (add (add x y) z) u,step x u,step y u,step z u,aff x y z]
  exact hq f hf (add (plug i g u) (plug i g (zero I)))
    (plug i g x) (plug i g y) (plug i g z)

private theorem free_generate (P : Vec I → Prop) (z : P (zero I))
    (step : ∀ x, P x → ∀ i ∈ is, P (add x (unitBit i))) (x : Vec I)
    (hx : Free is x) : P x := by
  induction is generalizing x with
  | nil =>
    have e : x = zero I := funext fun i => hx i (by simp)
    exact e.symm ▸ z
  | cons i js ih =>
    have tail := ih (fun y hy j hj => step y hy j (List.mem_cons_of_mem _ hj))
    cases h : x i with
    | false =>
      apply tail
      intro j hj
      by_cases he : j = i
      · rw [he,h]
      · exact hx _ (by simp [he,hj])
    | true =>
      have hy : P (add x (unitBit i)) := by
        apply tail
        intro j hj
        by_cases he : j = i
        · simp [he,unitBit,add,h]
        · have h₀ := hx j (by simp [he,hj])
          simp [add,unitBit,he,h₀]
      have fin := step _ hy i (by simp)
      rwa [add_assoc, add_self, add_zero] at fin

private theorem free_affine_zero {f : Bit I} (a : AffBit f) (z : f (zero I) = false)
    (s : ∀ i ∈ is, f (unitBit i) = false) (x : Vec I) (hx : Free is x) : f x = false := by
  refine free_generate (fun u => f u = false) z ?_ x hx
  intro t ht i hi
  rw [aff_bit_deriv a, ht, s i hi, z]
  rfl

theorem vanished {f : Bit I} (q : QuadBit f)
    (h : ∀ x ∈ sample is, f x = false) : ∀ x, Free is x → f x = false := by
  have hz := h _ (sample_zero _)
  intro x hx
  refine free_generate (fun u => Free is u → f u = false) (fun _ => hz) ?_ x hx hx
  intro t ht i hi hti
  have ft : Free is t := by
    intro j hj
    have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
    simpa [add,unitBit,ne] using hti j hj
  have e := free_affine_zero (q (unitBit i))
    (by rw [zero_add, h _ (sample_single hi), hz]; rfl)
    (fun j hj => by rw [h _ (sample_pair hj hi),h _ (sample_single hj)]; rfl) t ft
  rw [ht ft, Bool.xor_false] at e
  exact e

end Joint.Exec
