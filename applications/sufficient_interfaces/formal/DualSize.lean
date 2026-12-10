import FromSource
namespace Joint
namespace Acquire
variable {A K : Type} [DecidableEq K]

theorem dual_size (F : K → Vec A) (xs : List A) (rs : List (List K)) (v : Vec A)
    (ds : List A) (h : solve F xs rs v = .inr ds) : ds.length ≤ xs.length := by
  induction xs generalizing rs v ds with
  | nil => cases h
  | cons a xs ih =>
    rw [solve] at h
    rw [List.length_cons]
    cases q : rs.find? (fun p => ev F p a) with
    | none =>
      rw [q] at h
      simp only at h
      split at h
      · cases h
        simp
      · exact Nat.le.step (ih _ _ _ h)
    | some p =>
      rw [q] at h
      simp only at h
      cases e : solve F xs (rs.map (clearAt F a p)) (reduceAt F a p v) with
      | inl w => rw [e] at h; cases h
      | inr ds' =>
        rw [e] at h
        cases h
        have := ih _ _ _ e
        unfold extend
        split
        · simp only [List.length_cons]; omega
        · omega

end Acquire
open Acquire
variable {I K B : Type} [DecidableEq I] [DecidableEq K] [DecidableEq B] {g : I → B}
variable {is : List I} {ks : List K}

/-- A rejected frame has a cross pair and a short parity test that
annihilates all source rows and detects the requested cross product. -/
theorem rejected_witness (ci : Covers is) (ck : Covers ks) (Q : K → CrossPoly g)
    (bad : completeTest is ks Q = false) :
    ∃ i j, g i ≠ g j ∧ ∃ ds : List (I × I), ds.length ≤ is.length^2 ∧
      (∀ k, test ds (table Q k) = false) ∧ test ds (polar (target i [j])) = true ∧
      ¬ ∃ w, AffBit (remainder Q i [j] w) := by
  classical
  have hn := mt (completeTest_iff Q ci ck).mpr (Bool.not_eq_true _ |>.mpr bad)
  obtain ⟨i,hi⟩ := Classical.not_forall.mp hn
  obtain ⟨j,hj⟩ := Classical.not_forall.mp hi
  have diff : g i ≠ g j := fun h => hj (fun d => (d h).elim)
  have spec := discover_spec ci ck Q i [j]
  cases e : discover is ks Q i [j] <;> rw [e] at spec
  case inl w => exact False.elim (hj (fun _ => ⟨w,spec.1⟩))
  case inr ds =>
    refine ⟨i,j,diff,ds,?_,spec⟩
    have dim : ∀ l : List I, (l.flatMap (fun a => is.map (fun b => (a,b)))).length =
        l.length * is.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
    rw [Nat.pow_two,←dim is]
    exact dual_size (table Q) (pairList is) (ks.map fun k => [k]) (polar (target i [j])) ds e
end Joint
