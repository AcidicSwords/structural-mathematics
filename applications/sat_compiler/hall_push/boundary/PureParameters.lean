import SourceDominance

/-!
# Signed pure parameters

A finite scan of actual literal occurrences proves which value can only help.
The opposite setting can still contribute models, so this is not a counting
identity.  Receiver clauses and protected goals can be included in the same
polarity scan.
-/

namespace HallPush.PureParameters

open PvsNP.CNF UniversalPush.TransversalBlocking
open CompatibilityPush.ClusterMatching

variable {n b : Nat}

def pin (v : Fin n) (value : Bool) (w : Fin n → Bool) (z : Fin n) : Bool :=
  if z = v then value else w z

def CompatibleLiteral (v : Fin n) (value : Bool) : Literal (Fin n) → Prop
  | .pos z => z = v → value = true
  | .neg z => z = v → value = false

def PureAt (F : Formula (Fin n)) (v : Fin n) (value : Bool) : Prop :=
  ∀ c ∈ F, ∀ l ∈ c, CompatibleLiteral v value l

instance (v : Fin n) (value : Bool) (l : Literal (Fin n)) :
    Decidable (CompatibleLiteral v value l) := by
  cases l <;> unfold CompatibleLiteral <;> infer_instance

instance (F : Formula (Fin n)) (v : Fin n) (value : Bool) :
    Decidable (PureAt F v value) :=
  inferInstanceAs (Decidable (∀ c ∈ F, ∀ l ∈ c, CompatibleLiteral v value l))

def pureCheck (F : Formula (Fin n)) (v : Fin n) (value : Bool) : Bool :=
  F.all (fun c => c.all (fun l => decide (CompatibleLiteral v value l)))

theorem pureCheck_exact (F : Formula (Fin n)) (v : Fin n) (value : Bool) :
    pureCheck F v value = true ↔ PureAt F v value := by
  simp [pureCheck, PureAt, List.all_eq_true]

theorem pin_at (v : Fin n) (value : Bool) (w : Fin n → Bool) :
    pin v value w v = value := by simp [pin]

theorem pin_outside (v z : Fin n) (value : Bool) (w : Fin n → Bool)
    (h : z ≠ v) : pin v value w z = w z := by simp [pin, h]

theorem pin_fixed (v : Fin n) (value : Bool) (w : Fin n → Bool)
    (h : w v = value) : pin v value w = w := by
  funext z
  by_cases hz : z = v
  · subst z; simp [pin, h]
  · simp [pin, hz]

theorem pin_overwrite (v : Fin n) (a c : Bool) (w : Fin n → Bool) :
    pin v a (pin v c w) = pin v a w := by
  funext z
  by_cases hz : z = v <;> simp [pin, hz]

theorem compatible_literal_preserved (v : Fin n) (value : Bool)
    (w : Fin n → Bool) (l : Literal (Fin n))
    (hc : CompatibleLiteral v value l) (hw : l.Sat w) :
    l.Sat (pin v value w) := by
  cases l with
  | pos z =>
    change pin v value w z = true
    by_cases hz : z = v
    · subst z; exact (pin_at v value w).trans (hc rfl)
    · exact (pin_outside v z value w hz).trans hw
  | neg z =>
    change pin v value w z = false
    by_cases hz : z = v
    · subst z; exact (pin_at v value w).trans (hc rfl)
    · exact (pin_outside v z value w hz).trans hw

theorem pure_pin_preserves (F : Formula (Fin n)) (v : Fin n) (value : Bool)
    (h : PureAt F v value) (w : Fin n → Bool) (hw : Sat w F) :
    Sat (pin v value w) F := by
  intro c hc
  obtain ⟨l, hl, hs⟩ := hw c hc
  exact ⟨l, hl, compatible_literal_preserved v value w l (h c hc l hl) hs⟩

theorem pure_elimination_exact (F : Formula (Fin n)) (v : Fin n) (value : Bool)
    (h : PureAt F v value) :
    Satisfiable F ↔ ∃ w, Sat w F ∧ w v = value := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨pin v value w, pure_pin_preserves F v value h w hw, pin_at v value w⟩
  · rintro ⟨w, hw, _⟩
    exact ⟨w, hw⟩

theorem pure_projection_exact (F : Formula (Fin n)) (v : Fin n) (value : Bool)
    (h : PureAt F v value) (boundary : Fin n → Bool) :
    (∃ w, Sat w F ∧ ∀ z, z ≠ v → w z = boundary z) ↔
      Sat (pin v value boundary) F := by
  constructor
  · rintro ⟨w, hw, hboundary⟩
    have heq : pin v value w = pin v value boundary := by
      funext z
      by_cases hz : z = v
      · subst z; simp only [pin_at]
      · simp only [pin_outside v z value _ hz]
        exact hboundary z hz
    rw [← heq]
    exact pure_pin_preserves F v value h w hw
  · intro hw
    exact ⟨pin v value boundary, hw, fun z hz => pin_outside v z value boundary hz⟩

theorem pure_append_iff (F G : Formula (Fin n)) (v : Fin n) (value : Bool) :
    PureAt (F ++ G) v value ↔ PureAt F v value ∧ PureAt G v value := by
  simp [PureAt, List.mem_append, or_imp, forall_and]

/-- If only positive block clauses mention the atom, true is dominant. -/
theorem no_exclusions_pure_true (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (v : Fin n)
    (h : ∀ e ∈ edges, e.1 ≠ v ∧ e.2 ≠ v) :
    PureAt (source blocks edges) v true := by
  intro c hc l hl
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨block, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hl
    exact fun _ => rfl
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    simp only [edgeClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact fun hv => False.elim ((h e he).1 hv)
    · exact fun hv => False.elim ((h e he).2 hv)

/-- If the atom is absent from all positive demands, false is dominant. -/
theorem no_demands_pure_false (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (v : Fin n)
    (h : ∀ i, v ∉ blocks i) :
    PureAt (source blocks edges) v false := by
  intro c hc l hl
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨block, hb, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
    intro hv
    subst z
    exact False.elim (h i hz)
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
    simp only [edgeClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact fun _ => rfl

end HallPush.PureParameters
