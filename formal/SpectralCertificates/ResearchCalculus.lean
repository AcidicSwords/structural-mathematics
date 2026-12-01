import Mathlib

/-!
# Conditional capability derivations

A rule requires every member of its finite premise set. Derivability is a finite
proof tree, not permission to assume unresolved premises or a promise of proof
discovery. Semantic soundness is supplied for the rules and initial facts.
-/

namespace SpectralCertificates.ResearchCalculus

universe u
variable {Fact : Type u}

/-- One finite conjunction of premises licenses one conclusion. -/
structure Rule (Fact : Type u) where
  premises : Finset Fact
  conclusion : Fact
  deriving DecidableEq

/-- A finite derivation using actual rules and actual initial facts. -/
inductive Derives (rules : Set (Rule Fact)) (seeds : Set Fact) : Fact → Prop
  | seed {fact : Fact} (h : fact ∈ seeds) : Derives rules seeds fact
  | rule {r : Rule Fact} (hr : r ∈ rules)
      (premises : ∀ p ∈ r.premises, Derives rules seeds p) :
      Derives rules seeds r.conclusion

/-- Each rule preserves the supplied interpretation when all premises hold. -/
def Sound (meaning : Fact → Prop) (rules : Set (Rule Fact)) : Prop :=
  ∀ r ∈ rules, (∀ p ∈ r.premises, meaning p) → meaning r.conclusion

/-- No derivation acquires semantic truth from an unproved premise. -/
theorem semantic_soundness {meaning : Fact → Prop} {rules : Set (Rule Fact)}
    {seeds : Set Fact} (hRules : Sound meaning rules)
    (hSeeds : ∀ p ∈ seeds, meaning p) {q : Fact} (hq : Derives rules seeds q) : meaning q := by
  induction hq with
  | seed h => exact hSeeds _ h
  | rule hr hp ih => exact hRules _ hr ih

/-- Simultaneously enlarge the available rule and seed collections. -/
theorem monotone {rules rules' : Set (Rule Fact)} {seeds seeds' : Set Fact}
    (hRules : rules ⊆ rules') (hSeeds : seeds ⊆ seeds') {q : Fact}
    (hq : Derives rules seeds q) : Derives rules' seeds' q := by
  induction hq with
  | seed h => exact Derives.seed (hSeeds h)
  | rule hr hp ih => exact Derives.rule (hRules hr) ih

theorem seeds_mono {rules : Set (Rule Fact)} {seeds seeds' : Set Fact}
    (hSeeds : seeds ⊆ seeds') {q : Fact} (hq : Derives rules seeds q) :
    Derives rules seeds' q := monotone (fun _ h => h) hSeeds hq

theorem rules_mono {rules rules' : Set (Rule Fact)} {seeds : Set Fact}
    (hRules : rules ⊆ rules') {q : Fact} (hq : Derives rules seeds q) :
    Derives rules' seeds q := monotone hRules (fun _ h => h) hq

/-- Replace every seed occurrence by its actual derivation from other seeds. -/
theorem cut {rules : Set (Rule Fact)} {seeds seeds' : Set Fact}
    (hSeeds : ∀ p ∈ seeds, Derives rules seeds' p) {q : Fact}
    (hq : Derives rules seeds q) : Derives rules seeds' q := by
  induction hq with
  | seed h => exact hSeeds _ h
  | rule hr hp ih => exact Derives.rule hr ih

/-- Transport a derivation across a representation map when every source rule
has an actual target derivation from the mapped source premises. This is a
one-way theorem and assumes neither injectivity nor reflection of target facts. -/
theorem derivation_transport {Other : Type*} (φ : Fact → Other)
    {rules : Set (Rule Fact)} {target : Set (Rule Other)} {seeds : Set Fact}
    (hRules : ∀ r ∈ rules,
      Derives target (φ '' (↑r.premises : Set Fact)) (φ r.conclusion))
    {q : Fact} (hq : Derives rules seeds q) :
    Derives target (φ '' seeds) (φ q) := by
  refine semantic_soundness
    (meaning := fun p => Derives target (φ '' seeds) (φ p)) ?_ ?_ hq
  · intro r hr hPremises
    apply cut ?_ (hRules r hr)
    rintro _ ⟨p, hp, rfl⟩
    exact hPremises p hp
  · intro p hp
    exact Derives.seed ⟨p, hp, rfl⟩

/-- A predicate is closed when it contains every enabled rule conclusion. -/
def Closed (rules : Set (Rule Fact)) (facts : Set Fact) : Prop :=
  ∀ r ∈ rules, (∀ p ∈ r.premises, p ∈ facts) → r.conclusion ∈ facts

def closure (rules : Set (Rule Fact)) (seeds : Set Fact) : Set Fact :=
  {q | Derives rules seeds q}

theorem subset_closure (rules : Set (Rule Fact)) (seeds : Set Fact) :
    seeds ⊆ closure rules seeds := fun _ h => Derives.seed h

theorem closure_closed (rules : Set (Rule Fact)) (seeds : Set Fact) :
    Closed rules (closure rules seeds) := fun _ hr hp => Derives.rule hr hp

/-- Derivable facts are the least rule-closed set containing the seeds. -/
theorem closure_least {rules : Set (Rule Fact)} {seeds facts : Set Fact}
    (hSeeds : seeds ⊆ facts) (hClosed : Closed rules facts) : closure rules seeds ⊆ facts := by
  intro q hq
  exact semantic_soundness hClosed (fun _ hp => hSeeds hp) hq

theorem closure_idempotent (rules : Set (Rule Fact)) (seeds : Set Fact) :
    closure rules (closure rules seeds) = closure rules seeds := by
  apply Set.Subset.antisymm
  · exact fun _ h => cut (fun _ hp => hp) h
  · exact subset_closure _ _

/-- Derivability is exactly truth in every interpretation validating the seeds
and all conditional rules. The reverse direction uses the least closure itself
as an interpretation; it does not assert that a particular semantics is complete. -/
theorem semantic_completeness (rules : Set (Rule Fact)) (seeds : Set Fact) (q : Fact) :
    Derives rules seeds q ↔
      ∀ meaning : Fact → Prop, Sound meaning rules →
        (∀ p ∈ seeds, meaning p) → meaning q := by
  constructor
  · intro hq meaning hRules hSeeds
    exact semantic_soundness hRules hSeeds hq
  · intro h
    exact h (closure rules seeds) (closure_closed rules seeds)
      (fun _ hp => subset_closure rules seeds hp)

/-- Independently sound rule collections may be united without semantic loss. -/
theorem sound_union {meaning : Fact → Prop} {rules added : Set (Rule Fact)}
    (hRules : Sound meaning rules) (hAdded : Sound meaning added) :
    Sound meaning (rules ∪ added) := by
  intro r hr hp
  rcases hr with hr | hr
  · exact hRules r hr hp
  · exact hAdded r hr hp

/-- Any family of sound extensions remains sound at its union, including
an unbounded sequence of development stages. This is not effective discovery. -/
theorem sound_iUnion {ι : Type*} {meaning : Fact → Prop}
    (rules : ι → Set (Rule Fact)) (hRules : ∀ i, Sound meaning (rules i)) :
    Sound meaning (⋃ i, rules i) := by
  intro r hr hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr
  exact hRules i r hi hp

/-- Adding a macro rule already derivable from its own premises is conservative.
The supplied macro proof uses the old rules, so no circular admission is hidden. -/
theorem derived_extension_conservative {rules added : Set (Rule Fact)}
    (hAdded : ∀ r ∈ added, Derives rules (↑r.premises : Set Fact) r.conclusion)
    (seeds : Set Fact) (q : Fact) :
    Derives (rules ∪ added) seeds q ↔ Derives rules seeds q := by
  constructor
  · intro hq
    induction hq with
    | seed h => exact Derives.seed h
    | rule hr hp ih =>
      rcases hr with hr | hr
      · exact Derives.rule hr ih
      · exact cut (fun _ h => ih _ h) (hAdded _ hr)
  · exact rules_mono Set.subset_union_left

/-- Proof-producing macro admission preserves the original semantic contract. -/
theorem derived_extension_sound {meaning : Fact → Prop} {rules added : Set (Rule Fact)}
    (hRules : Sound meaning rules)
    (hAdded : ∀ r ∈ added, Derives rules (↑r.premises : Set Fact) r.conclusion) :
    Sound meaning (rules ∪ added) := by
  apply sound_union hRules
  intro r hr hp
  exact semantic_soundness hRules hp (hAdded r hr)

/-- With no seeds and no empty-premise rule, no circular chain creates a fact. -/
theorem no_derivation_without_base {rules : Set (Rule Fact)}
    (hPremises : ∀ r ∈ rules, r.premises.Nonempty) (q : Fact) :
    ¬Derives rules ∅ q := by
  intro hq
  induction hq with
  | seed h => exact h
  | rule hr hp ih =>
    obtain ⟨p, hp⟩ := hPremises _ hr
    exact ih p hp

section FiniteClosure

variable [DecidableEq Fact]

/-- One deterministic parallel round retains known facts and adds exactly the
conclusions of rules whose entire premise sets are already known. -/
def step (rules : Finset (Rule Fact)) (facts : Finset Fact) : Finset Fact :=
  facts ∪ (rules.filter (fun r => r.premises ⊆ facts)).image Rule.conclusion

theorem mem_step (rules : Finset (Rule Fact)) (facts : Finset Fact) (q : Fact) :
    q ∈ step rules facts ↔ q ∈ facts ∨
      ∃ r ∈ rules, r.premises ⊆ facts ∧ r.conclusion = q := by
  simp only [step, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  aesop

theorem step_extensive (rules : Finset (Rule Fact)) (facts : Finset Fact) :
    facts ⊆ step rules facts := Finset.subset_union_left

theorem step_mono (rules : Finset (Rule Fact)) : Monotone (step rules) := by
  intro facts facts' h q hq
  rcases (mem_step rules facts q).1 hq with hq | ⟨r, hr, hp, rfl⟩
  · exact (mem_step rules facts' q).2 (Or.inl (h hq))
  · exact (mem_step rules facts' r.conclusion).2 (Or.inr ⟨r, hr, hp.trans h, rfl⟩)

/-- A fixed point is exactly a set closed under all actual finite rules. -/
theorem step_eq_self_iff (rules : Finset (Rule Fact)) (facts : Finset Fact) :
    step rules facts = facts ↔ Closed (↑rules : Set (Rule Fact)) (↑facts : Set Fact) := by
  constructor
  · intro h r hr hp
    rw [← h]
    exact (mem_step rules facts r.conclusion).2 (Or.inr ⟨r, hr, hp, rfl⟩)
  · intro h
    apply Finset.Subset.antisymm
    · intro q hq
      rcases (mem_step rules facts q).1 hq with hq | ⟨r, hr, hp, rfl⟩
      · exact hq
      · exact h r hr hp
    · exact step_extensive rules facts

/-- The finite stages start from exactly the supplied seeds. -/
def stage (rules : Finset (Rule Fact)) (seeds : Finset Fact) : ℕ → Finset Fact
  | 0 => seeds
  | n + 1 => step rules (stage rules seeds n)

theorem stage_mono (rules : Finset (Rule Fact)) (seeds : Finset Fact) :
    Monotone (stage rules seeds) := by
  apply monotone_nat_of_le_succ
  intro n
  exact step_extensive rules (stage rules seeds n)

theorem seeds_subset_stage (rules : Finset (Rule Fact)) (seeds : Finset Fact) (n : ℕ) :
    seeds ⊆ stage rules seeds n := stage_mono rules seeds (Nat.zero_le n)

/-- Every algorithmically retained fact comes with a finite derivation. -/
theorem stage_sound (rules : Finset (Rule Fact)) (seeds : Finset Fact)
    (n : ℕ) {q : Fact} (hq : q ∈ stage rules seeds n) :
    Derives (↑rules : Set (Rule Fact)) (↑seeds : Set Fact) q := by
  induction n generalizing q with
  | zero => exact Derives.seed hq
  | succ n ih =>
    rcases (mem_step rules (stage rules seeds n) q).1 hq with hq | ⟨r, hr, hp, rfl⟩
    · exact ih hq
    · exact Derives.rule hr (fun p hp' => ih (hp hp'))

/-- A stable stage is a complete certificate of derivability, not just a
collection of locally observed successful applications. -/
theorem stable_stage_iff_derives (rules : Finset (Rule Fact)) (seeds : Finset Fact)
    (n : ℕ) (hStable : stage rules seeds (n + 1) = stage rules seeds n) (q : Fact) :
    q ∈ stage rules seeds n ↔ Derives (↑rules : Set (Rule Fact)) (↑seeds : Set Fact) q := by
  constructor
  · exact stage_sound rules seeds n
  · intro hq
    have hClosed := (step_eq_self_iff rules (stage rules seeds n)).1 hStable
    exact closure_least (seeds_subset_stage rules seeds n) hClosed hq

/-- Finite support arises from the seed and conclusion interfaces, even when
the ambient fact type is infinite. Premises outside this support cannot appear
as derived facts without an actual seed or a rule conclusion. -/
def support (rules : Finset (Rule Fact)) (seeds : Finset Fact) : Finset Fact :=
  seeds ∪ rules.image Rule.conclusion

theorem stage_subset_support (rules : Finset (Rule Fact)) (seeds : Finset Fact) (n : ℕ) :
    stage rules seeds n ⊆ support rules seeds := by
  induction n with
  | zero => exact Finset.subset_union_left
  | succ n ih =>
    intro q hq
    rcases (mem_step rules (stage rules seeds n) q).1 hq with hq | ⟨r, hr, hp, rfl⟩
    · exact ih hq
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)

/-- Once a stage is stable, all later stages are that same finite set. -/
theorem stage_plateau (rules : Finset (Rule Fact)) (seeds : Finset Fact) (n : ℕ)
    (hStable : stage rules seeds (n + 1) = stage rules seeds n) (k : ℕ) :
    stage rules seeds (n + k) = stage rules seeds n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, stage, ih]
    exact hStable

/-- At most the support cardinality rounds suffice to reach some stable stage.
This bounds saturation of a fixed finite rule corpus, not discovery of rules. -/
theorem exists_stable_stage (rules : Finset (Rule Fact)) (seeds : Finset Fact) :
    ∃ n ≤ (support rules seeds).card, stage rules seeds (n + 1) = stage rules seeds n := by
  by_contra h
  push_neg at h
  let bound := (support rules seeds).card
  have growth (n : ℕ) (hn : n ≤ bound) :
      (stage rules seeds n).card < (stage rules seeds (n + 1)).card := by
    have hs : stage rules seeds n ⊆ stage rules seeds (n + 1) :=
      stage_mono rules seeds (Nat.le_succ n)
    have hc := Finset.card_le_card hs
    have hne : (stage rules seeds n).card ≠ (stage rules seeds (n + 1)).card := by
      intro heq
      exact h n hn (Finset.eq_of_subset_of_card_le hs (by omega)).symm
    omega
  have count : ∀ n ≤ bound + 1, n ≤ (stage rules seeds n).card := by
    intro n
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro hn
      have hi := ih (by omega)
      have hg := growth n (by omega)
      omega
  have lower := count (bound + 1) le_rfl
  have upper := Finset.card_le_card (stage_subset_support rules seeds (bound + 1))
  omega

/-- The explicit support-cardinality stage is already stable. -/
theorem support_horizon (rules : Finset (Rule Fact)) (seeds : Finset Fact) :
    stage rules seeds ((support rules seeds).card + 1) =
      stage rules seeds (support rules seeds).card := by
  obtain ⟨n, hn, hs⟩ := exists_stable_stage rules seeds
  have h₀ := stage_plateau rules seeds n hs ((support rules seeds).card - n)
  have h₁ := stage_plateau rules seeds n hs ((support rules seeds).card - n + 1)
  have e₀ : n + ((support rules seeds).card - n) = (support rules seeds).card := by omega
  have e₁ : n + ((support rules seeds).card - n + 1) = (support rules seeds).card + 1 := by omega
  rw [e₀] at h₀
  rw [e₁] at h₁
  exact h₁.trans h₀.symm

/-- Exact finite derivability test for a fixed finite corpus and seed set. -/
theorem finite_derivability (rules : Finset (Rule Fact)) (seeds : Finset Fact) (q : Fact) :
    q ∈ stage rules seeds (support rules seeds).card ↔
      Derives (↑rules : Set (Rule Fact)) (↑seeds : Set Fact) q :=
  stable_stage_iff_derives rules seeds _ (support_horizon rules seeds) q

/-- The saturation algorithm computes the least deductive closure. -/
theorem finite_closure (rules : Finset (Rule Fact)) (seeds : Finset Fact) :
    (↑(stage rules seeds (support rules seeds).card) : Set Fact) =
      closure (↑rules : Set (Rule Fact)) (↑seeds : Set Fact) := by
  ext q
  exact finite_derivability rules seeds q

/-- A computable Boolean decision for derivability in the supplied finite corpus. -/
def decideDerives (rules : Finset (Rule Fact)) (seeds : Finset Fact) (q : Fact) : Bool :=
  decide (q ∈ stage rules seeds (support rules seeds).card)

theorem decideDerives_correct (rules : Finset (Rule Fact)) (seeds : Finset Fact) (q : Fact) :
    decideDerives rules seeds q = true ↔ Derives (↑rules : Set (Rule Fact)) (↑seeds : Set Fact) q := by
  simp only [decideDerives, decide_eq_true_eq, finite_derivability]

end FiniteClosure

end SpectralCertificates.ResearchCalculus
