import ProbeRows

/-!
XOR of rows as a list operation. The right-hand list is an accumulator.
Its duplicate-free invariant is preserved independently of how many
times an input letter occurs in the left-hand word.
-/

namespace Joint

variable {K : Type} [DecidableEq K]

private def flipMember (k : K) (r : List K) : List K :=
  if k ∈ r then r.erase k else k :: r

private theorem erase_xor (f : K → Bool) {r : List K} {k : K} (h : k ∈ r) :
    xorList f (r.erase k) = (f k ^^ xorList f r) := by
  induction r with
  | nil => cases h
  | cons a r ih =>
    by_cases e : a = k
    · subst a
      rw [List.erase_cons_head, xorList, ←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    · have tail : k ∈ r := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      rw [List.erase_cons_tail (by simpa using e), xorList, ih tail, xorList,
        Bool.xor_left_comm]

private theorem flip_xor (f : K → Bool) (k : K) (r : List K) :
    xorList f (flipMember k r) = (f k ^^ xorList f r) := by
  unfold flipMember
  split
  · exact erase_xor f (by assumption)
  · rfl

def fuse : List K → List K → List K
  | [], r => r
  | k :: l, r => flipMember k (fuse l r)

theorem fuse_xor (f : K → Bool) (l r : List K) :
    xorList f (fuse l r) = (xorList f l ^^ xorList f r) := by
  induction l with
  | nil => simp [fuse,xorList]
  | cons k l ih => rw [fuse,flip_xor,ih,xorList,Bool.xor_assoc]

theorem fuse_nodup {l r : List K} (hr : r.Nodup) : (fuse l r).Nodup := by
  induction l with
  | nil => exact hr
  | cons k l ih =>
    rw [fuse,flipMember]
    split
    · exact ih.erase _
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem fuse_mem {l r : List K} {k : K} (h : k ∈ fuse l r) : k ∈ l ∨ k ∈ r := by
  induction l with
  | nil => exact .inr h
  | cons a l ih =>
    suffices k = a ∨ k ∈ fuse l r by
      rcases this with eq | mem
      · exact .inl (List.mem_cons.mpr (.inl eq))
      · exact (ih mem).imp_left (List.mem_cons_of_mem _)
    rw [fuse,flipMember] at h
    split at h
    · exact .inr (List.mem_of_mem_erase h)
    · exact List.mem_cons.mp h

private theorem singleton_true (k : K) {xs : List K} (nd : xs.Nodup) (h : k ∈ xs) :
    xorList (fun a => decide (a = k)) xs = true := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    obtain ⟨na,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with rfl | hm
    · have clear : ∀ i, i ∈ xs → decide (i = k) = false := by
        intro i hi
        exact decide_eq_false (fun e => na (e ▸ hi))
      rw [xorList,xorList_zero _ _ clear]
      simp
    · have ne : a ≠ k := fun e => na (e.symm ▸ hm)
      rw [xorList,ih tail hm,decide_eq_false ne]
      rfl

/-- For formal generators, every universally equivalent expression must
include every letter left by fusion. Extra relations among a particular
family of rows can still justify additional reductions. -/
theorem fuse_min_support {l r w : List K} (hr : r.Nodup)
    (eq : ∀ f : K → Bool, xorList f w = (xorList f l ^^ xorList f r)) :
    ∀ k, k ∈ fuse l r → k ∈ w := by
  intro k hk
  apply Decidable.byContradiction
  intro gone
  let f := fun a => decide (a = k)
  have clear : ∀ i, i ∈ w → f i = false := by
    intro i hi
    exact decide_eq_false (fun e => gone (e ▸ hi))
  have one : xorList f (fuse l r) = true := singleton_true k (fuse_nodup hr) hk
  rw [fuse_xor,←eq f,xorList_zero f w clear] at one
  cases one

end Joint
