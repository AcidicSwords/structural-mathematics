import SATFormal

namespace ResourcePush.Guards

abbrev Family (n : Nat) := Finset (Finset (Fin n))

variable {n : Nat}

def normalize (G : Family n) : Family n :=
  G.filter (fun g => ∀ h ∈ G, h ⊆ g → g ⊆ h)

def Available (G : Family n) (S : Finset (Fin n)) : Prop :=
  ∃ g ∈ G, Disjoint g S

def Refines (B A : Family n) : Prop :=
  ∀ g ∈ A, ∃ h ∈ B, h ⊆ g

instance (G : Family n) (S : Finset (Fin n)) : Decidable (Available G S) :=
  inferInstanceAs (Decidable (∃ g ∈ G, Disjoint g S))

instance (B A : Family n) : Decidable (Refines B A) :=
  inferInstanceAs (Decidable (∀ g ∈ A, ∃ h ∈ B, h ⊆ g))

def skip (G : Family n) (p : Fin n) : Family n :=
  G.image (fun g => g.erase p)

def take (G : Family n) (p : Fin n) : Family n :=
  (G.filter (fun g => p ∉ g)).image (fun g => g.erase p)

theorem mem_normalize (G : Family n) (g : Finset (Fin n)) :
    g ∈ normalize G ↔ g ∈ G ∧ ∀ h ∈ G, h ⊆ g → g ⊆ h := by
  simp [normalize]

theorem normalize_subset (G : Family n) : normalize G ⊆ G :=
  Finset.filter_subset _ _

/-- Every original guard has a retained source guard contained in it. -/
theorem normalize_covers (G : Family n) :
    ∀ g ∈ G, ∃ h ∈ normalize G, h ⊆ g := by
  intro g
  refine Finset.strongInductionOn g ?_
  intro g ih hg
  by_cases hm : ∀ h ∈ G, h ⊆ g → g ⊆ h
  · exact ⟨g, (mem_normalize G g).mpr ⟨hg, hm⟩, Finset.Subset.refl _⟩
  · push Not at hm
    obtain ⟨h, hh, hsub, hnot⟩ := hm
    have hstrict : h ⊂ g := Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun he => hnot (he ▸ Finset.Subset.refl _)⟩
    obtain ⟨k, hk, hkh⟩ := ih h hstrict hh
    exact ⟨k, hk, hkh.trans hsub⟩

theorem normalize_antichain (G : Family n) (g h : Finset (Fin n))
    (hg : g ∈ normalize G) (hh : h ∈ normalize G) (hsub : g ⊆ h) : g = h :=
  Finset.Subset.antisymm hsub (((mem_normalize G h).mp hh).2 g
    (normalize_subset G hg) hsub)

theorem refines_refl (G : Family n) : Refines G G := by
  intro g hg
  exact ⟨g, hg, Finset.Subset.refl _⟩

theorem refines_trans (C B A : Family n) (hCB : Refines C B) (hBA : Refines B A) :
    Refines C A := by
  intro g hg
  obtain ⟨h, hh, hhg⟩ := hBA g hg
  obtain ⟨k, hk, hkh⟩ := hCB h hh
  exact ⟨k, hk, hkh.trans hhg⟩

theorem normalize_refines (G : Family n) : Refines (normalize G) G :=
  normalize_covers G

theorem refines_normalize (G : Family n) : Refines G (normalize G) := by
  intro g hg
  exact ⟨g, normalize_subset G hg, Finset.Subset.refl _⟩

theorem refines_available (B A : Family n) (h : Refines B A) (S : Finset (Fin n)) :
    Available A S → Available B S := by
  rintro ⟨g, hg, hdis⟩
  obtain ⟨k, hk, hkg⟩ := h g hg
  exact ⟨k, hk, Finset.disjoint_left.mpr (fun _ hv hs =>
    (Finset.disjoint_left.mp hdis) (hkg hv) hs)⟩

theorem available_normalize (G : Family n) (S : Finset (Fin n)) :
    Available (normalize G) S ↔ Available G S :=
  ⟨refines_available G (normalize G) (refines_normalize G) S,
    refines_available (normalize G) G (normalize_refines G) S⟩

/-- The containment test is the exact local simulation for every suffix. -/
theorem refines_iff_available (B A : Family n) :
    Refines B A ↔ ∀ S, Available A S → Available B S := by
  constructor
  · exact fun h S => refines_available B A h S
  · intro h g hg
    let S := Finset.univ \ g
    have hdis : Disjoint g S := Finset.disjoint_left.mpr (by
      intro x hx hs
      exact (Finset.mem_sdiff.mp hs).2 hx)
    obtain ⟨k, hk, hkd⟩ := h S ⟨g, hg, hdis⟩
    refine ⟨k, hk, ?_⟩
    intro x hx
    by_contra hxg
    exact (Finset.disjoint_left.mp hkd) hx
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxg⟩)

theorem refines_iff_available_within (B A : Family n) (remaining : Finset (Fin n))
    (hB : ∀ h ∈ B, h ⊆ remaining) :
    Refines B A ↔ ∀ S ⊆ remaining, Available A S → Available B S := by
  constructor
  · intro h S _
    exact refines_available B A h S
  · intro h g hg
    let S := remaining \ g
    have hdis : Disjoint g S := Finset.disjoint_left.mpr (by
      intro x hx hs
      exact (Finset.mem_sdiff.mp hs).2 hx)
    obtain ⟨k, hk, hkd⟩ := h S Finset.sdiff_subset ⟨g, hg, hdis⟩
    refine ⟨k, hk, ?_⟩
    intro x hx
    by_contra hxg
    exact (Finset.disjoint_left.mp hkd) hx
      (Finset.mem_sdiff.mpr ⟨hB k hk hx, hxg⟩)

theorem normalize_subset_of_mutual_refines (A B : Family n)
    (hAB : Refines A B) (hBA : Refines B A) : normalize A ⊆ normalize B := by
  intro g hg
  obtain ⟨hgA, hmin⟩ := (mem_normalize A g).mp hg
  obtain ⟨h, hh, hhg⟩ := hBA g hgA
  obtain ⟨k, hk, hkh⟩ := hAB h hh
  have hgh : g ⊆ h := (hmin k hk (hkh.trans hhg)).trans hkh
  have heq : g = h := Finset.Subset.antisymm hgh hhg
  apply (mem_normalize B g).mpr
  refine ⟨heq.symm ▸ hh, ?_⟩
  intro l hl hlg
  obtain ⟨m, hm, hml⟩ := hAB l hl
  exact (hmin m hm (hml.trans hlg)).trans hml

theorem normalize_eq_of_mutual_refines (A B : Family n)
    (hAB : Refines A B) (hBA : Refines B A) : normalize A = normalize B :=
  Finset.Subset.antisymm (normalize_subset_of_mutual_refines A B hAB hBA)
    (normalize_subset_of_mutual_refines B A hBA hAB)

theorem normalize_idempotent (G : Family n) : normalize (normalize G) = normalize G :=
  normalize_eq_of_mutual_refines (normalize G) G (normalize_refines G) (refines_normalize G)

theorem normalize_eq_iff_available (A B : Family n) :
    normalize A = normalize B ↔ ∀ S, Available A S ↔ Available B S := by
  constructor
  · intro h S
    rw [← available_normalize A S, ← available_normalize B S, h]
  · intro h
    exact normalize_eq_of_mutual_refines A B
      ((refines_iff_available A B).mpr (fun S => (h S).mpr))
      ((refines_iff_available B A).mpr (fun S => (h S).mp))

theorem refines_skip (B A : Family n) (h : Refines B A) (p : Fin n) :
    Refines (skip B p) (skip A p) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨k, hk, hkg⟩ := h g₀ hg₀
  exact ⟨k.erase p, Finset.mem_image.mpr ⟨k, hk, rfl⟩,
    Finset.erase_subset_erase p hkg⟩

theorem refines_take (B A : Family n) (h : Refines B A) (p : Fin n) :
    Refines (take B p) (take A p) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨hgA, hpg⟩ := Finset.mem_filter.mp hg₀
  obtain ⟨k, hk, hkg⟩ := h g₀ hgA
  refine ⟨k.erase p, Finset.mem_image.mpr ⟨k, ?_, rfl⟩,
    Finset.erase_subset_erase p hkg⟩
  exact Finset.mem_filter.mpr ⟨hk, fun hp => hpg (hkg hp)⟩

theorem normalize_skip (G : Family n) (p : Fin n) :
    normalize (skip (normalize G) p) = normalize (skip G p) :=
  normalize_eq_of_mutual_refines _ _
    (refines_skip _ _ (normalize_refines G) p)
    (refines_skip _ _ (refines_normalize G) p)

theorem normalize_take (G : Family n) (p : Fin n) :
    normalize (take (normalize G) p) = normalize (take G p) :=
  normalize_eq_of_mutual_refines _ _
    (refines_take _ _ (normalize_refines G) p)
    (refines_take _ _ (refines_normalize G) p)

def advance (G : Family n) (p : Fin n) (selected : Bool) : Family n :=
  normalize (if selected then take G p else skip G p)

theorem refines_normalized (B A : Family n) (h : Refines B A) :
    Refines (normalize B) (normalize A) :=
  refines_trans _ _ _ (normalize_refines B)
    (refines_trans _ _ _ h (refines_normalize A))

theorem refines_advance (B A : Family n) (h : Refines B A) (p : Fin n) (selected : Bool) :
    Refines (advance B p selected) (advance A p selected) := by
  cases selected
  · exact refines_normalized _ _ (refines_skip B A h p)
  · exact refines_normalized _ _ (refines_take B A h p)

def run : List (Fin n × Bool) → Family n → Family n
  | [], G => G
  | (p, selected) :: rest, G => run rest (advance G p selected)

theorem refines_run (actions : List (Fin n × Bool)) (B A : Family n) (h : Refines B A) :
    Refines (run actions B) (run actions A) := by
  induction actions generalizing A B with
  | nil => exact h
  | cons action rest ih => exact ih _ _ (refines_advance B A h action.1 action.2)

theorem run_available (actions : List (Fin n × Bool)) (B A : Family n) (h : Refines B A)
    (S : Finset (Fin n)) : Available (run actions A) S → Available (run actions B) S :=
  refines_available _ _ (refines_run actions B A h) S

namespace Controls

theorem current_availability_loses_future_guard :
    Available ({({0} : Finset (Fin 2))} : Family 2) ∅ ∧
    Available ({({1} : Finset (Fin 2))} : Family 2) ∅ ∧
    ¬ Available ({({0} : Finset (Fin 2))} : Family 2) {0} ∧
    Available ({({1} : Finset (Fin 2))} : Family 2) {0} := by decide

theorem containment_direction_is_strict :
    Refines ({({0} : Finset (Fin 2))} : Family 2) {({0, 1} : Finset (Fin 2))} ∧
    ¬ Refines ({({0, 1} : Finset (Fin 2))} : Family 2) {({0} : Finset (Fin 2))} := by decide

theorem omitted_candidate_loses_continuation :
    Available ({({0} : Finset (Fin 2)), {1}} : Family 2) {0} ∧
    ¬ Available ({({0} : Finset (Fin 2))} : Family 2) {0} := by decide

theorem normalization_strictly_compresses :
    normalize ({(∅ : Finset (Fin 2)), {0}, {0, 1}} : Family 2) = {∅} := by decide

end Controls

end ResourcePush.Guards
