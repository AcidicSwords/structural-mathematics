import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Exact response profiles and an a posteriori certificate for an anchored search.
A site may be an ordinary residual or one of the two special zero tests. -/
namespace QuantumCompetition.GaugeProfile

variable {G I M L : Type*}

/-- The complete observable at a fixed pair of field words. -/
def profile (ms : Finset M) (ls : Finset L) (score : M → L → ℕ) : ℕ :=
  ms.sup (fun m => ls.sup (score m))

theorem profile_le_iff (ms : Finset M) (ls : Finset L) (score : M → L → ℕ) (b : ℕ) :
    profile ms ls score ≤ b ↔ ∀ m ∈ ms, ∀ l ∈ ls, score m l ≤ b := by
  simp [profile, Finset.sup_le_iff]

/-- If every gauge meeting an inspected site is bounded by b, only the uninspected
sites can contribute to a better gauge. Empty or overlapping anchor sets are allowed. -/
theorem anchor_or_complement [DecidableEq I] (sites anchors : Finset I) (hits : G → Finset I)
    (valid : ∀ g, hits g ⊆ sites) (b : ℕ)
    (checked : ∀ g i, i ∈ anchors → i ∈ hits g → (hits g).card ≤ b) (g : G) :
    (hits g).card ≤ max b (sites \ anchors).card := by
  by_cases h : ∃ i ∈ anchors, i ∈ hits g
  · obtain ⟨i, ha, hi⟩ := h
    exact (checked g i ha hi).trans (Nat.le_max_left _ _)
  · have sub : hits g ⊆ sites \ anchors := by
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨valid g hi, fun ha => h ⟨i, ha, hi⟩⟩
    exact (Finset.card_le_card sub).trans (Nat.le_max_right _ _)

/-- The incumbent actually attains the upper bound when the complement is small enough. -/
theorem optimal_of_complement [DecidableEq I] (sites anchors : Finset I) (hits : G → Finset I)
    (valid : ∀ g, hits g ⊆ sites) (incumbent : G)
    (checked : ∀ g i, i ∈ anchors → i ∈ hits g → (hits g).card ≤ (hits incumbent).card)
    (remaining : (sites \ anchors).card ≤ (hits incumbent).card) (g : G) :
    (hits g).card ≤ (hits incumbent).card := by
  simpa [max_eq_left remaining] using
    anchor_or_complement sites anchors hits valid (hits incumbent).card checked g

/-- An actual improvement supplies a reachable, uninspected collection of sites. -/
theorem better_avoids_anchors (anchors : Finset I) (hits : G → Finset I) (b : ℕ)
    (checked : ∀ g i, i ∈ anchors → i ∈ hits g → (hits g).card ≤ b)
    (g : G) (better : b < (hits g).card) :
    ∀ i ∈ hits g, i ∉ anchors := by
  intro i hi ha
  exact (Nat.not_le_of_lt better) (checked g i ha hi)

/-- Full comparison dominates either output of an earlier two-way selector, regardless
of which bits it used to branch. Counts are evaluated in one common context. -/
theorem extends_old_choice (oldNative oldAnchor newAnchor : ℕ) (tookAnchor : Bool) :
    (if tookAnchor then oldAnchor else oldNative) ≤ max oldNative (max oldAnchor newAnchor) := by
  cases tookAnchor <;> simp [le_max_left, le_max_of_le_right]

#print axioms profile_le_iff
#print axioms anchor_or_complement
#print axioms optimal_of_complement
#print axioms better_avoids_anchors
#print axioms extends_old_choice

/-- A required total saving forces at least one individual merit past the threshold. -/
theorem exists_large_of_sum {J : Type*} (shots : Finset J) (merit : J → ℕ) (k : ℕ)
    (high : shots.card * k < ∑ j ∈ shots, merit j) : ∃ j ∈ shots, k < merit j := by
  by_contra! low
  have bound := Finset.sum_le_sum low
  simp only [Finset.sum_const, smul_eq_mul] at bound
  omega

#print axioms exists_large_of_sum

/-- Three roots of one genuine quadratic include a repeated coordinate. -/
theorem quadratic_roots {K : Type*} [Field K] {c a b x y z : K} (hc : c ≠ 0)
    (hx : c*x^2+a*x+b=0) (hy : c*y^2+a*y+b=0) (hz : c*z^2+a*z+b=0) :
    x = y ∨ x = z ∨ y = z := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  by_cases hxz : x = z
  · exact Or.inr (Or.inl hxz)
  have factor (s t : K) (hs : c*s^2+a*s+b=0) (ht : c*t^2+a*t+b=0) :
      (s-t)*(c*(s+t)+a)=0 := by linear_combination hs - ht
  have h₁ := (mul_eq_zero.mp (factor x y hx hy)).resolve_left (sub_ne_zero.mpr hxy)
  have h₂ := (mul_eq_zero.mp (factor x z hx hz)).resolve_left (sub_ne_zero.mpr hxz)
  have h : c*(y-z)=0 := by linear_combination h₁ - h₂
  exact Or.inr (Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)))

/-- After replacing some coordinates of a deep word with a reference codeword,
every competitor can collect at most its old agreements plus its coincidence
budget with the reference. The bound is uniform over the splice positions. -/
theorem splice_competitor_bound [DecidableEq I] (changed deep coincident : Finset I)
    {d e : ℕ} (covered : changed ⊆ deep ∪ coincident)
    (old : deep.card ≤ d) (common : coincident.card ≤ e) :
    changed.card ≤ d + e :=
  (Finset.card_le_card covered).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add old common))

/-- An attained reference with at least the competitor cap solves the full optimization. -/
theorem splice_optimum {G : Type*} (score : G → ℕ) (reference : G) {d e h : ℕ}
    (attained : score reference = h) (enough : d + e ≤ h)
    (rivals : ∀ g, g ≠ reference → score g ≤ d + e) (g : G) : score g ≤ h := by
  by_cases same : g = reference
  · simp [same, attained]
  · exact (rivals g same).trans enough

#print axioms quadratic_roots
#print axioms splice_competitor_bound
#print axioms splice_optimum

/-- A gauge receives its entire agreement count from its earliest matching site
and the later sites voting for that same gauge. -/
theorem earliest_pair_count {I : Type*} [LinearOrder I] (matched : Finset I)
    {i : I} (hit : i ∈ matched) (firstHit : ∀ j ∈ matched, i ≤ j) :
    (matched.filter (i < ·)).card + 1 = matched.card := by
  have same : matched.filter (i < ·) = matched.erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hj, h⟩
      exact ⟨ne_of_gt h, hj⟩
    · rintro ⟨h, hj⟩
      exact ⟨hj, lt_of_le_of_ne (firstHit j hj) (Ne.symm h)⟩
  rw [same]
  exact Finset.card_erase_add_one hit

#print axioms earliest_pair_count
end QuantumCompetition.GaugeProfile
