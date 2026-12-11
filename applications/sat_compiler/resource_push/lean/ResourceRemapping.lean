import GuardAlgebra

/-!
# Injective resource remapping with disjoint demand reservations

The generic construction below works for arbitrary row and resource types.  A
finite certificate is a matching on the *tagged disjoint union* of every useful
source resource and every row whose old coverage is lost.  Restricting a source
matching, composing its resources with that matching, and inserting reservations
constructs the target matching.  No target matching is a premise.
-/

namespace ResourcePush.Remapping

universe u v w

variable {Row : Type u} {Resource : Type v}

/-- A row-to-resource matching, with a domain containing exactly the demanded rows. -/
structure Matching (demanded : Row → Prop) (incidence : Row → Resource → Prop) where
  pick : {b // demanded b} → Resource
  injective : Function.Injective pick
  valid : ∀ b, incidence b.val (pick b)

def HasMatching (demanded : Row → Prop) (incidence : Row → Resource → Prop) : Prop :=
  Nonempty (Matching demanded incidence)

/-- Prefix coverage and future coverage can independently remove a row. -/
def Demand (covered future : Row → Prop) (b : Row) : Prop :=
  ¬ covered b ∧ ¬ future b

def Common (coveredA coveredB : Row → Prop) (b : Row) : Prop :=
  ¬ coveredA b ∧ ¬ coveredB b

def Lost (coveredA coveredB : Row → Prop) (b : Row) : Prop :=
  coveredA b ∧ ¬ coveredB b

/-- The two tags share one injective allocation: reservation/remapping collisions
are excluded by the same condition as resource/resource collisions. -/
structure AllocationCertificate (useful : Resource → Prop) (lost : Row → Prop)
    (compatible : Resource → Resource → Prop) (reserved : Row → Resource → Prop) where
  allocate : Sum {q // useful q} {b // lost b} → Resource
  injective : Function.Injective allocate
  compatible : ∀ q, compatible q.val (allocate (Sum.inl q))
  reserved : ∀ b, reserved b.val (allocate (Sum.inr b))

/-- Generic incidence-level matching transfer.  The common rows use source
resources; lost-coverage rows use the other, disjoint tag of the allocation. -/
noncomputable def remapMatching
    (coveredA coveredB future : Row → Prop)
    (incidenceA incidenceB : Row → Resource → Prop)
    (useful : Resource → Prop)
    (compatible : Resource → Resource → Prop)
    (reserved : Row → Resource → Prop)
    (certificate : AllocationCertificate useful (Lost coveredA coveredB) compatible reserved)
    (used_is_useful : ∀ b, Common coveredA coveredB b → ∀ q,
      incidenceA b q → useful q)
    (edge_transport : ∀ b, Common coveredA coveredB b → ∀ q r,
      compatible q r → incidenceA b q → incidenceB b r)
    (reservation_valid : ∀ b, Lost coveredA coveredB b → ∀ r,
      reserved b r → incidenceB b r)
    (source : Matching (Demand coveredA future) incidenceA) :
    Matching (Demand coveredB future) incidenceB := by
  classical
  let tag : {b // Demand coveredB future b} →
      Sum {q // useful q} {b // Lost coveredA coveredB b} := fun b =>
    if ha : coveredA b.val then
      Sum.inr ⟨b.val, ha, b.property.1⟩
    else
      let old : {b // Demand coveredA future b} := ⟨b.val, ha, b.property.2⟩
      Sum.inl ⟨source.pick old,
        used_is_useful b.val ⟨ha, b.property.1⟩ _ (source.valid old)⟩
  have tag_injective : Function.Injective tag := by
    intro x y h
    by_cases hx : coveredA x.val <;> by_cases hy : coveredA y.val
    · simp only [tag, dite_eq_left hx, dite_eq_left hy] at h
      have hxy := Sum.inr.inj h
      exact Subtype.ext (congrArg (fun z : {b // Lost coveredA coveredB b} => z.val) hxy)
    · simp only [tag, dite_eq_left hx, dite_eq_right hy] at h
      cases h
    · simp only [tag, dite_eq_right hx, dite_eq_left hy] at h
      cases h
    · simp only [tag, dite_eq_right hx, dite_eq_right hy] at h
      have hp := congrArg Subtype.val (Sum.inl.inj h)
      exact Subtype.ext (congrArg
        (fun z : {b // Demand coveredA future b} => z.val) (source.injective hp))
  refine ⟨fun b => certificate.allocate (tag b),
    certificate.injective.comp tag_injective, ?_⟩
  intro b
  by_cases ha : coveredA b.val
  · simp only [tag, dite_eq_left ha]
    exact reservation_valid b.val ⟨ha, b.property.1⟩ _
      (certificate.reserved ⟨b.val, ha, b.property.1⟩)
  · simp only [tag, dite_eq_right ha]
    exact edge_transport b.val ⟨ha, b.property.1⟩ _ _
      (certificate.compatible _) (source.valid ⟨b.val, ha, b.property.2⟩)

theorem remap_hasMatching
    (coveredA coveredB future : Row → Prop)
    (incidenceA incidenceB : Row → Resource → Prop)
    (useful : Resource → Prop)
    (compatible : Resource → Resource → Prop)
    (reserved : Row → Resource → Prop)
    (certificate : AllocationCertificate useful (Lost coveredA coveredB) compatible reserved)
    (used_is_useful : ∀ b, Common coveredA coveredB b → ∀ q,
      incidenceA b q → useful q)
    (edge_transport : ∀ b, Common coveredA coveredB b → ∀ q r,
      compatible q r → incidenceA b q → incidenceB b r)
    (reservation_valid : ∀ b, Lost coveredA coveredB b → ∀ r,
      reserved b r → incidenceB b r) :
    HasMatching (Demand coveredA future) incidenceA →
      HasMatching (Demand coveredB future) incidenceB := by
  rintro ⟨source⟩
  exact ⟨remapMatching coveredA coveredB future incidenceA incidenceB useful compatible
    reserved certificate used_is_useful edge_transport reservation_valid source⟩

/-- Restriction preserves an allocation provided the new tagged domains embed
in the old ones and each retained local edge remains valid. -/
def restrictAllocation
    {useful useful' : Resource → Prop} {lost lost' : Row → Prop}
    {compatible compatible' : Resource → Resource → Prop}
    {reserved reserved' : Row → Resource → Prop}
    (certificate : AllocationCertificate useful lost compatible reserved)
    (huseful : ∀ q, useful' q → useful q)
    (hlost : ∀ b, lost' b → lost b)
    (hcompatible : ∀ q r, useful' q → compatible q r → compatible' q r)
    (hreserved : ∀ b r, lost' b → reserved b r → reserved' b r) :
    AllocationCertificate useful' lost' compatible' reserved' := by
  let embed : Sum {q // useful' q} {b // lost' b} →
      Sum {q // useful q} {b // lost b} :=
    Sum.map (fun q => ⟨q.val, huseful q.val q.property⟩)
      (fun b => ⟨b.val, hlost b.val b.property⟩)
  have hinj : Function.Injective embed := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hxy := Sum.inl.inj h
        exact congrArg Sum.inl (Subtype.ext
          (congrArg (fun z : {q // useful q} => z.val) hxy))
      | inr y => cases h
    | inr x =>
      cases y with
      | inl y => cases h
      | inr y =>
        have hxy := Sum.inr.inj h
        exact congrArg Sum.inr (Subtype.ext
          (congrArg (fun z : {b // lost b} => z.val) hxy))
  refine ⟨fun x => certificate.allocate (embed x), certificate.injective.comp hinj, ?_, ?_⟩
  · intro q
    exact hcompatible q.val _ q.property
      (certificate.compatible ⟨q.val, huseful q.val q.property⟩)
  · intro b
    exact hreserved b.val _ b.property
      (certificate.reserved ⟨b.val, hlost b.val b.property⟩)

variable {n : Nat}

/-- Every resource having at least one source guard on a common residual row.
This deliberately includes resources not used by a particular suffix matching. -/
def Useful (coveredA coveredB : Row → Prop)
    (guardsA : Row → Resource → Guards.Family n) (q : Resource) : Prop :=
  ∃ b, Common coveredA coveredB b ∧ (guardsA b q).Nonempty

def GuardCompatible (coveredA coveredB : Row → Prop)
    (guardsA guardsB : Row → Resource → Guards.Family n) (q r : Resource) : Prop :=
  ∀ b, Common coveredA coveredB b → Guards.Refines (guardsB b r) (guardsA b q)

def GuardReserved (guardsB : Row → Resource → Guards.Family n)
    (b : Row) (r : Resource) : Prop := ∅ ∈ guardsB b r

abbrev GuardCertificate (coveredA coveredB : Row → Prop)
    (guardsA guardsB : Row → Resource → Guards.Family n) :=
  AllocationCertificate (Useful coveredA coveredB guardsA) (Lost coveredA coveredB)
    (GuardCompatible coveredA coveredB guardsA guardsB) (GuardReserved guardsB)

/-- One certificate works for every exact suffix, with arbitrary suffix coverage.
Future-covered common and lost-coverage rows never enter the constructed domain. -/
noncomputable def guardRemapMatching
    (coveredA coveredB future : Row → Prop)
    (guardsA guardsB : Row → Resource → Guards.Family n)
    (certificate : GuardCertificate coveredA coveredB guardsA guardsB)
    (S : Finset (Fin n))
    (source : Matching (Demand coveredA future)
      (fun b q => Guards.Available (guardsA b q) S)) :
    Matching (Demand coveredB future)
      (fun b r => Guards.Available (guardsB b r) S) := by
  apply remapMatching coveredA coveredB future
    (fun b q => Guards.Available (guardsA b q) S)
    (fun b r => Guards.Available (guardsB b r) S)
    (Useful coveredA coveredB guardsA)
    (GuardCompatible coveredA coveredB guardsA guardsB)
    (GuardReserved guardsB) certificate
  · intro b hb q h
    obtain ⟨g, hg, _⟩ := h
    exact ⟨b, hb, g, hg⟩
  · intro b hb q r h
    exact Guards.refines_available _ _ (h b hb) S
  · intro b _ r h
    exact ⟨∅, h, by simp⟩
  · exact source

theorem guard_matching_transfer
    (coveredA coveredB future : Row → Prop)
    (guardsA guardsB : Row → Resource → Guards.Family n)
    (certificate : GuardCertificate coveredA coveredB guardsA guardsB)
    (S : Finset (Fin n)) :
    HasMatching (Demand coveredA future) (fun b q => Guards.Available (guardsA b q) S) →
      HasMatching (Demand coveredB future) (fun b r => Guards.Available (guardsB b r) S) := by
  rintro ⟨source⟩
  exact ⟨guardRemapMatching coveredA coveredB future guardsA guardsB certificate S source⟩

/-- A same-cut boundary summary.  Source acquisition supplies the meaning of
these fields, including safety of the represented prefix. -/
structure State (Row : Type u) (Resource : Type v) (n : Nat) where
  covered : Row → Prop
  blocked : Finset (Fin n)
  guards : Row → Resource → Guards.Family n

/-- Source-independent suffix legality is shared at a cut.  The state-dependent
part is precisely blocked avoidance plus its residual resource matching. -/
def Successful (state : State Row Resource n)
    (futureCovered : Finset (Fin n) → Row → Prop)
    (legal : Finset (Fin n) → Prop) (S : Finset (Fin n)) : Prop :=
  legal S ∧ Disjoint state.blocked S ∧
    HasMatching (Demand state.covered (futureCovered S))
      (fun b q => Guards.Available (state.guards b q) S)

structure Certificate (A B : State Row Resource n) where
  blocked_subset : B.blocked ⊆ A.blocked
  allocation : GuardCertificate A.covered B.covered A.guards B.guards

def Simulates (futureCovered : Finset (Fin n) → Row → Prop)
    (legal : Finset (Fin n) → Prop) (A B : State Row Resource n) : Prop :=
  ∀ S, Successful A futureCovered legal S → Successful B futureCovered legal S

theorem certificate_simulates
    {A B : State Row Resource n} (certificate : Certificate A B)
    (futureCovered : Finset (Fin n) → Row → Prop)
    (legal : Finset (Fin n) → Prop) : Simulates futureCovered legal A B := by
  intro S h
  refine ⟨h.1, ?_, guard_matching_transfer A.covered B.covered (futureCovered S)
    A.guards B.guards certificate.allocation S h.2.2⟩
  exact Finset.disjoint_left.mpr (fun _ hb hs =>
    (Finset.disjoint_left.mp h.2.1) (certificate.blocked_subset hb) hs)

theorem simulates_refl
    (futureCovered : Finset (Fin n) → Row → Prop)
    (legal : Finset (Fin n) → Prop) (A : State Row Resource n) :
    Simulates futureCovered legal A A := fun _ h => h

theorem simulates_trans
    (futureCovered : Finset (Fin n) → Row → Prop)
    (legal : Finset (Fin n) → Prop) {A B C : State Row Resource n}
    (hAB : Simulates futureCovered legal A B) (hBC : Simulates futureCovered legal B C) :
    Simulates futureCovered legal A C := fun S h => hBC S (hAB S h)

/-- No transitivity property of the primitive certificate is assumed.  A checked
chain retains each primitive witness and composes the proved semantic maps. -/
inductive CheckedChain : State Row Resource n → State Row Resource n → Type (max u v)
  | refl (A) : CheckedChain A A
  | step {A B C} : Certificate A B → CheckedChain B C → CheckedChain A C

theorem checkedChain_simulates
    (futureCovered : Finset (Fin n) → Row → Prop)
    (legal : Finset (Fin n) → Prop) {A B : State Row Resource n}
    (chain : CheckedChain A B) : Simulates futureCovered legal A B := by
  induction chain with
  | refl A => exact simulates_refl futureCovered legal A
  | step certificate _ ih =>
    exact simulates_trans futureCovered legal
      (certificate_simulates certificate futureCovered legal) ih

noncomputable def CheckedChain.append {A B C : State Row Resource n}
    (first : CheckedChain A B) (second : CheckedChain B C) : CheckedChain A C := by
  induction first with
  | refl => exact second
  | step certificate _ ih => exact .step certificate (ih second)

/-- A local operator adds the same coverage to both states, transforms each
guard family, and applies a monotone change to the blocked set. -/
def transformState (guardUpdate : Guards.Family n → Guards.Family n)
    (addCovered : Row → Prop)
    (blockUpdate : Finset (Fin n) → Finset (Fin n))
    (A : State Row Resource n) : State Row Resource n where
  covered := fun b => A.covered b ∨ addCovered b
  blocked := blockUpdate A.blocked
  guards := fun b q => guardUpdate (A.guards b q)

/-- Local algebra is enough to restrict the certificate after an update.  The
domain cannot gain useful source resources or lost-coverage rows. -/
def transform_certificate
    {A B : State Row Resource n} (certificate : Certificate A B)
    (guardUpdate : Guards.Family n → Guards.Family n)
    (addCovered : Row → Prop)
    (blockUpdate : Finset (Fin n) → Finset (Fin n))
    (block_monotone : ∀ X Y, X ⊆ Y → blockUpdate X ⊆ blockUpdate Y)
    (no_birth : ∀ G, (guardUpdate G).Nonempty → G.Nonempty)
    (refinement_preserved : ∀ G H, Guards.Refines G H →
      Guards.Refines (guardUpdate G) (guardUpdate H))
    (empty_preserved : ∀ G, ∅ ∈ G → ∅ ∈ guardUpdate G) :
    Certificate (transformState guardUpdate addCovered blockUpdate A)
      (transformState guardUpdate addCovered blockUpdate B) := by
  refine ⟨block_monotone _ _ certificate.blocked_subset,
    restrictAllocation certificate.allocation ?_ ?_ ?_ ?_⟩
  · rintro q ⟨b, hb, hnonempty⟩
    exact ⟨b, ⟨fun ha => hb.1 (Or.inl ha), fun hc => hb.2 (Or.inl hc)⟩,
      no_birth _ hnonempty⟩
  · rintro b ⟨ha, hb⟩
    refine ⟨?_, fun hc => hb (Or.inl hc)⟩
    rcases ha with ha | ha
    · exact ha
    · exact False.elim (hb (Or.inr ha))
  · intro q r _ h b hb
    exact refinement_preserved _ _
      (h b ⟨fun ha => hb.1 (Or.inl ha), fun hc => hb.2 (Or.inl hc)⟩)
  · intro b r _ h
    exact empty_preserved _ h

theorem advance_no_birth (G : Guards.Family n) (p : Fin n) (selected : Bool) :
    (Guards.advance G p selected).Nonempty → G.Nonempty := by
  cases selected
  · rintro ⟨g, hg⟩
    have hraw : g ∈ Guards.skip G p := Guards.normalize_subset _ hg
    obtain ⟨h, hh, _⟩ := Finset.mem_image.mp hraw
    exact ⟨h, hh⟩
  · rintro ⟨g, hg⟩
    have hraw : g ∈ Guards.take G p := Guards.normalize_subset _ hg
    obtain ⟨h, hh, _⟩ := Finset.mem_image.mp hraw
    exact ⟨h, (Finset.mem_filter.mp hh).1⟩

theorem advance_empty (G : Guards.Family n) (p : Fin n) (selected : Bool)
    (h : ∅ ∈ G) : ∅ ∈ Guards.advance G p selected := by
  apply (Guards.mem_normalize _ _).mpr
  refine ⟨?_, fun _ _ _ => Finset.empty_subset _⟩
  cases selected
  · exact Finset.mem_image.mpr ⟨∅, h, by simp⟩
  · exact Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr ⟨h, by simp⟩, by simp⟩

/-- The same source decision is applied to both states.  `newBlocked` is the
future neighbourhood of the selected source atom; `hit` is its block incidence.
Skip supplies the empty neighbourhood and false incidence automatically. -/
def advanceState (p : Fin n) (selected : Bool) (hit : Row → Prop)
    (newBlocked : Finset (Fin n)) (A : State Row Resource n) : State Row Resource n :=
  transformState (fun G => Guards.advance G p selected)
    (fun b => selected = true ∧ hit b)
    (fun H => (H ∪ if selected then newBlocked else ∅).erase p) A

/-- Both skip and take preserve the certificate by restriction.  In particular,
take removes newly covered rows and resources whose guard families become empty.
The allocation itself is never repaired by assuming a new target matching. -/
def advance_certificate
    {A B : State Row Resource n} (certificate : Certificate A B)
    (p : Fin n) (selected : Bool) (hit : Row → Prop)
    (newBlocked : Finset (Fin n)) :
    Certificate (advanceState p selected hit newBlocked A)
      (advanceState p selected hit newBlocked B) := by
  apply transform_certificate certificate
  · intro X Y h
    exact Finset.erase_subset_erase p (Finset.union_subset_union_left h)
  · intro G h
    exact advance_no_birth G p selected h
  · intro G H h
    exact Guards.refines_advance G H h p selected
  · intro G h
    exact advance_empty G p selected h

/-- Covered rows are irrelevant to every future matching and can be omitted
from a stored key.  This definition chooses the empty table for those rows. -/
noncomputable def maskCovered (A : State Row Resource n) : State Row Resource n := by
  classical
  exact { A with guards := fun b q => if A.covered b then ∅ else A.guards b q }

theorem maskCovered_successful_iff
    (A : State Row Resource n)
    (futureCovered : Finset (Fin n) → Row → Prop)
    (legal : Finset (Fin n) → Prop) (S : Finset (Fin n)) :
    Successful (maskCovered A) futureCovered legal S ↔
      Successful A futureCovered legal S := by
  classical
  constructor
  · rintro ⟨hl, hd, ⟨m⟩⟩
    refine ⟨hl, hd, ⟨⟨m.pick, m.injective, ?_⟩⟩⟩
    intro b
    have hb : ¬ A.covered b.val := b.property.1
    simpa [maskCovered, hb] using m.valid b
  · rintro ⟨hl, hd, ⟨m⟩⟩
    refine ⟨hl, hd, ⟨⟨m.pick, m.injective, ?_⟩⟩⟩
    intro b
    have hb : ¬ A.covered b.val := b.property.1
    simpa [maskCovered, hb] using m.valid b

noncomputable def maskCovered_certificate
    {A B : State Row Resource n} (certificate : Certificate A B) :
    Certificate (maskCovered A) (maskCovered B) := by
  classical
  refine ⟨certificate.blocked_subset,
    restrictAllocation certificate.allocation ?_ ?_ ?_ ?_⟩
  · rintro q ⟨b, hb, hnonempty⟩
    refine ⟨b, hb, ?_⟩
    have ha : ¬ A.covered b := hb.1
    simpa [maskCovered, ha] using hnonempty
  · intro b hb
    exact hb
  · intro q r _ h b hb
    have ha : ¬ A.covered b := hb.1
    have hc : ¬ B.covered b := hb.2
    simpa [maskCovered, ha, hc] using h b hb
  · intro b r hb h
    have hc : ¬ B.covered b := hb.2
    simpa [GuardReserved, maskCovered, hc] using h

theorem maskCovered_advance (A : State Row Resource n)
    (p : Fin n) (selected : Bool) (hit : Row → Prop)
    (newBlocked : Finset (Fin n)) :
    maskCovered (advanceState p selected hit newBlocked (maskCovered A)) =
      maskCovered (advanceState p selected hit newBlocked A) := by
  classical
  simp only [maskCovered, advanceState, transformState]
  congr 1
  funext b q
  by_cases hc : A.covered b
  · simp [hc]
  · simp [hc]

end ResourcePush.Remapping
