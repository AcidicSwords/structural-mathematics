import Mathlib

/-! Abstract separator identities for AG.09–10. These are algebraic
lemmas, not formalizations of the full algorithm, its complexity,
the circuit-SAT reduction, or Witt extension. -/

namespace SpectralCertificates.PortSeparator

section Boundary

variable {R V W : Type*} [Ring R]
  [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The two child interfaces intersect in precisely the shared interior. -/
theorem child_boundary_inter (A B O : Submodule R V) :
    (A ⊓ (B ⊔ O)) ⊓ (B ⊓ (A ⊔ O)) = A ⊓ B := by
  apply le_antisymm
  · intro x hx
    change (x ∈ A ∧ x ∈ B ⊔ O) ∧
      (x ∈ B ∧ x ∈ A ⊔ O) at hx
    exact ⟨hx.1.1, hx.2.1⟩
  · intro x hx
    change x ∈ A ∧ x ∈ B at hx
    exact ⟨⟨hx.1, (le_sup_left : B ≤ B ⊔ O) hx.2⟩,
      ⟨hx.2, (le_sup_left : A ≤ A ⊔ O) hx.1⟩⟩

/-- The parent interface is spanned by the two child interfaces. -/
theorem parent_boundary_le (A B O : Submodule R V) :
    (A ⊔ B) ⊓ O ≤ (A ⊓ (B ⊔ O)) ⊔ (B ⊓ (A ⊔ O)) := by
  intro x hx
  change x ∈ A ⊔ B ∧ x ∈ O at hx
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx.1
  have ha' : a ∈ B ⊔ O := by
    have hs : x - b ∈ B ⊔ O :=
      (B ⊔ O).sub_mem ((le_sup_right : O ≤ B ⊔ O) hx.2)
        ((le_sup_left : B ≤ B ⊔ O) hb)
    have he : x - b = a := by rw [← hab]; abel
    simpa only [he] using hs
  have hb' : b ∈ A ⊔ O := by
    have hs : x - a ∈ A ⊔ O :=
      (A ⊔ O).sub_mem ((le_sup_right : O ≤ A ⊔ O) hx.2)
        ((le_sup_left : A ≤ A ⊔ O) ha)
    have he : x - a = b := by rw [← hab]; abel
    simpa only [he] using hs
  exact Submodule.mem_sup.mpr ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, hab⟩

/-- Agreement on the child interfaces entails agreement on the parent. -/
theorem parent_agreement (A B O : Submodule R V)
    (f g : V →ₗ[R] W)
    (hA : ∀ a ∈ A ⊓ (B ⊔ O), f a = g a)
    (hB : ∀ b ∈ B ⊓ (A ⊔ O), f b = g b)
    (x : V) (hx : x ∈ (A ⊔ B) ⊓ O) : f x = g x := by
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Submodule.mem_sup.mp (parent_boundary_le A B O hx)
  rw [← hab, map_add, map_add, hA a ha, hB b hb]

/-- If two linear evaluations agree on the shared interior, evaluation
of a glued sum does not depend on its decomposition. -/
theorem compatible_decompositions (A B : Submodule R V)
    (f g : V →ₗ[R] W)
    (h : ∀ x ∈ A ⊓ B, f x = g x)
    (a a' b b' : V) (ha : a ∈ A) (ha' : a' ∈ A)
    (hb : b ∈ B) (hb' : b' ∈ B) (he : a + b = a' + b') :
    f a + g b = f a' + g b' := by
  have hd : a - a' = b' - b := by
    calc
      a - a' = (a + b) - (a' + b) := by abel
      _ = (a' + b') - (a' + b) := by rw [he]
      _ = b' - b := by abel
  have hm : a - a' ∈ A ⊓ B :=
    ⟨A.sub_mem ha ha', by rw [hd]; exact B.sub_mem hb' hb⟩
  have hrel : f a - f a' = g b' - g b := by
    calc
      f a - f a' = f (a - a') := (map_sub f a a').symm
      _ = g (a - a') := h _ hm
      _ = g (b' - b) := congrArg g hd
      _ = g b' - g b := map_sub g b' b
  calc
    f a + g b = (f a - f a') + f a' + g b := by abel
    _ = (g b' - g b) + f a' + g b := by rw [hrel]
    _ = f a' + g b' := by abel

end Boundary

section Masked

variable {X Y : Type*}

/-- Abstract collision lemma behind the masked residual SAT construction. -/
def maskedCode (base : X) (r : Bool → X → Y) (s : Bool) (x : X) : X × Y :=
  (if s then base else x, r s x)

theorem masked_collision_iff (base : X) (r : Bool → X → Y) :
    (∃ x y, maskedCode base r false x = maskedCode base r true y) ↔
      ∃ y, r true y = r false base := by
  constructor
  · rintro ⟨x, y, he⟩
    have hx : x = base := by
      simpa [maskedCode] using congrArg Prod.fst he
    have hr : r false x = r true y := congrArg Prod.snd he
    exact ⟨y, by simpa [hx] using hr.symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨base, y, by simp [maskedCode, hy]⟩

end Masked

#print axioms child_boundary_inter
#print axioms parent_boundary_le
#print axioms parent_agreement
#print axioms compatible_decompositions
#print axioms masked_collision_iff

end SpectralCertificates.PortSeparator
