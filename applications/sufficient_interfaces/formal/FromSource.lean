import Discover

namespace Joint
variable {I B K J : Type} [DecidableEq I] [DecidableEq K]
variable {g : I → B} {is : List I} {ks : List K}
variable (cov : Covers is) (src : Covers ks) (Q : K → CrossPoly g)

def acquired (cov : Covers is) (src : Covers ks) (Q : K → CrossPoly g)
    (menu : I → J → List I) : PivotData g J K where
  active i j := (∀ t ∈ menu i j, g t ≠ g i) ∧ found is ks Q i (menu i j) = true
  neighbors := menu
  outside _ _ a := a.1
  tail i j := remainder Q i (menu i j) (originsFor is ks Q i (menu i j))
  affine i j h := found_tail cov src Q i (menu i j) h.2
  origins i j := originsFor is ks Q i (menu i j)

include cov src in
theorem acquired_source (menu : I → J → List I) :
    Sourced Q (acquired cov src Q menu) := by
  intro i j _ x
  let w := originsFor is ks Q i (menu i j)
  change (target i (menu i j) x ^^ (target i (menu i j) x ^^
    xorList (fun k => crossValue (Q k) x) w)) = _
  rw [←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  rfl

variable [Nonempty B] {P : Vec I → Prop} {h : Nat}

include cov src in
theorem acquired_count (menu : I → J → List I) (flat : Flat P)
    (bud : DefectAtMost is (rows_of_combinations Q (acquired cov src Q menu)) h) :
    ∃ k n, k ≤ (is.length ^ 3 + 1) * 2^(2*h) ∧
      Tally is (meet P (crossSystem Q)) k n ∧
      HasCount (meet P (crossSystem Q)) n ∧
      (n = 0 ↔ ¬ ∃ x, P x ∧ crossSystem Q x) ∧
      (0 < n ↔ ∃ x, P x ∧ crossSystem Q x) := by
  have ok := (probed_iff cov Q _).mpr (acquired_source cov src Q menu)
  obtain ⟨_,k,n,_,_,b,z,c,no,yes,_⟩ := source_count _ _ cov flat ok bud
  exact ⟨k,n,b,z,c,no,yes⟩

variable [DecidableEq B]
def completeTest (is : List I) (ks : List K) (Q : K → CrossPoly g) : Bool :=
  is.all fun i => is.all fun j => decide (g i = g j) || found is ks Q i [j]

omit [Nonempty B] in
theorem completeTest_iff (ci : Covers is) (ck : Covers ks) :
    completeTest is ks Q = true ↔
    ∀ i j, g i ≠ g j → ∃ w, AffBit (remainder Q i [j] w) := by
  simp only [completeTest,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro test i j diff
    exact (found_iff ci ck Q i [j]).mp ((test i (ci i) j (ci j)).resolve_left diff)
  · intro h i _ j _
    by_cases he : g i = g j
    · exact .inl he
    · exact .inr ((found_iff ci ck Q i [j]).mpr (h i j he))

omit [Nonempty B] in
theorem acquired_blind (ci : Covers is) (ck : Covers ks) (ok : completeTest is ks Q = true)
    (i : I) :
    blind (rows_of_combinations Q (acquired ci ck Q (fun _ j => [j]))) i = block g (g i) := by
  funext v
  refine propext ⟨?_,block_blind _ _ _⟩
  intro hv j hj
  have on := (found_iff ci ck Q i [j]).mpr ((completeTest_iff Q ci ck).mp ok i j (Ne.symm hj))
  have eq := hv j ⟨fun t ht => by rwa [List.mem_singleton.mp ht],on⟩
  change xorList v [j] = false at eq
  simpa [xorList] using eq

/-- Finite, executable recognition on the supplied block frame. No supplied
row lifts, descendant inequalities, deficiency estimate or tree. -/
theorem recognized_count (ci : Covers is) (ck : Covers ks) (flat : Flat P)
    (ok : completeTest is ks Q = true) :
    ∃ k n, k ≤ is.length ^ 3 + 1 ∧ Tally is (meet P (crossSystem Q)) k n ∧
      HasCount (meet P (crossSystem Q)) n ∧
      (n = 0 ↔ ¬ ∃ x, P x ∧ crossSystem Q x) ∧
      (0 < n ↔ ∃ x, P x ∧ crossSystem Q x) := by
  have bud : DefectAtMost is
      (rows_of_combinations Q (acquired ci ck Q (fun _ j => [j]))) 0 := by
    intro i
    rw [acquired_blind Q ci ck ok]
    omega
  simpa using acquired_count ci ck Q (fun _ j => [j]) flat bud

end Joint
