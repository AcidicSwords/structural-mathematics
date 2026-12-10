import ThreeBlocks
import Tally

/-!
A disjoint affine cover with one fewer leaf than the coordinate-pivot
partition. One line pairs isolated nonzero witnesses across two blocks.
-/
namespace Joint

private theorem grow_by_probes {I : Type} {P Q : Vec I → Prop} {k : Nat}
    (base : Cover P k) (flat : Flat Q) (probes : List I)
    (silent : ∀ x, P x → ∀ i, i ∈ probes → x i = false) :
    Cover (fun x => P x ∨ (Q x ∧ ∃ i, i ∈ probes ∧ x i = true)) (k+probes.length) := by
  induction probes with
  | nil => simpa using base
  | cons i probes ih =>
    have prev := ih (fun x h j hj => silent x h j (List.mem_cons_of_mem i hj))
    let R := fun x : Vec I => Q x ∧ x i = true ∧ ∀ j, j ∈ probes → x j = false
    have layer : Flat R := by
      intro x y z hx hy hz
      refine ⟨flat _ _ _ hx.1 hy.1 hz.1,?_,?_⟩
      · simp [add,hx.2.1,hy.2.1,hz.2.1]
      · intro j hj
        simp [add,hx.2.2 j hj,hy.2.2 j hj,hz.2.2 j hj]
    rw [List.length_cons,←Nat.add_assoc]
    apply Cover.join prev (.leaf layer)
    · rintro x (h | ⟨_,j,hj,e⟩) r
      · exact Bool.false_ne_true ((silent x h i (by simp)).symm.trans r.2.1)
      · exact Bool.false_ne_true ((r.2.2 j hj).symm.trans e)
    · intro x
      constructor
      · rintro (h | ⟨q,j,hj,e⟩)
        · exact Or.inl (Or.inl h)
        by_cases f : ∃ l, l ∈ probes ∧ x l = true
        · exact Or.inl (Or.inr ⟨q,f⟩)
        rcases List.mem_cons.mp hj with rfl | hj
        · refine Or.inr ⟨q,e,?_⟩
          intro s hs
          cases es : x s
          · rfl
          · exact False.elim (f ⟨s,hs,es⟩)
        · exact False.elim (f ⟨j,hj,e⟩)
      · rintro ((h | ⟨q,j,hj,e⟩) | r)
        · exact Or.inl h
        · exact Or.inr ⟨q,j,List.mem_cons_of_mem i hj,e⟩
        · exact Or.inr ⟨r.1,i,by simp,r.2.1⟩

private theorem pair_flat {I : Type} (u v : Vec I) :
    Flat (fun x => x = u ∨ x = v) := by
  have cross (a b : Vec I) : add (add a b) a = b := by
    rw [add_comm a b,add_assoc,add_self,add_zero]
  rintro x y z (rfl | rfl) (rfl | rfl) (rfl | rfl) <;>
    simp only [cross,add_self,zero_add,add_assoc,add_zero] <;> simp

private abbrev Axis (t : Nat) := Grid (Fin 3) (t+1)
private abbrev lineBlock {t : Nat} (b : Fin 3) : Vec (Axis t) → Prop := block Prod.fst b
private def marker (t : Nat) (b : Fin 3) : Vec (Axis t) :=
  fun j => decide (j = (b,0))

private theorem marker_in (t : Nat) (b : Fin 3) : lineBlock b (marker t b) := by
  intro i hi
  have ne : i ≠ (b,0) := fun e => hi (congrArg Prod.fst e)
  simp [marker,ne]

private theorem block_flat (t : Nat) (b : Fin 3) : Flat (lineBlock (t:=t) b) := by
  intro x y z hx hy hz
  have s := space_block (Prod.fst : Axis t → Fin 3) b
  exact s.2 _ _ (s.2 _ _ hx hy) hz

private theorem in_one_block {t : Nat} {x : Vec (Axis t)} {b : Fin 3}
    (h : lineBlock b x) : good (zeroRows (t+1)) x := by
  intro i j neq
  by_cases e : i.1 = b
  · have f : j.1 ≠ b := fun f => neq (e.trans f.symm)
    rw [h j f,Bool.and_false]
    rfl
  · rw [h i e,Bool.false_and]
    rfl

private def tailActive {t : Nat} (b : Fin 3) (x : Vec (Axis t)) :=
  lineBlock b x ∧ ∃ j : Fin t, x (b,j.succ) = true

private theorem add_block {t k : Nat} {P : Vec (Axis t) → Prop}
    (base : Cover P k) (b : Fin 3)
    (silent : ∀ x, P x → ∀ j : Fin t, x (b,j.succ) = false) :
    Cover (fun x => P x ∨ tailActive b x) (k+t) := by
  let probes := List.ofFn fun j : Fin t => (b,j.succ)
  have aux : ∀ x, P x → ∀ i, i ∈ probes → x i = false := by
    intro x hx i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact silent x hx j
  have s := grow_by_probes base (block_flat t b) probes aux
  have eq (x : Vec (Axis t)) : (∃ i, i ∈ probes ∧ x i = true) ↔ ∃ j : Fin t, x (b,j.succ) = true := by
    constructor
    · rintro ⟨i,hi,e⟩
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact ⟨j,e⟩
    · rintro ⟨j,hj⟩
      exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hj⟩
  have len : probes.length = t := List.length_ofFn
  simpa only [eq,tailActive,len] using s

private theorem classify_block {t : Nat} {x : Vec (Axis t)} {b : Fin 3}
    (h : lineBlock b x) :
    lineBlock 0 x ∨ x = marker t b ∨ tailActive b x := by
  by_cases tail : ∃ j : Fin t, x (b,j.succ) = true
  · exact Or.inr (Or.inr ⟨h,tail⟩)
  have dead (j : Fin t) : x (b,j.succ) = false := by
    cases e : x (b,j.succ) with
    | false => rfl
    | true => exact False.elim (tail ⟨j,e⟩)
  cases e : x (b,0) with
  | false =>
    left
    rintro ⟨a,i⟩ _
    by_cases f : a = b
    · subst a
      cases i using Fin.cases with
      | zero => exact e
      | succ i => exact dead i
    · exact h _ f
  | true =>
    apply Or.inr
    left
    funext i
    obtain ⟨a,j⟩ := i
    by_cases f : a = b
    · subst a
      cases j using Fin.cases with
      | zero => simp [marker,e]
      | succ i => simp [marker,dead i,Fin.succ_ne_zero]
    · exact (h (a,j) f).trans ((marker_in t b) (a,j) f).symm

/-- One affine line can contain both remaining isolated block points.
The rest of each noncentral block splits into t layers. -/
theorem three_cover (t : Nat) : Cover (good (zeroRows (t+1))) (2*(t+1)) := by
  let A := fun x : Vec (Axis t) => lineBlock 0 x ∨ x = marker t 1 ∨ x = marker t 2
  have markers (b : Fin 3) (e : b ≠ 0) : ¬lineBlock 0 (marker t b) := by
    intro h
    have f := h (b,0) e
    simp [marker] at f
  have base : Cover A 2 := by
    refine .join (.leaf (block_flat t 0)) (.leaf (pair_flat (marker t 1) (marker t 2)))
      ?_ (fun _ => Iff.rfl)
    rintro x h (rfl | rfl)
    · exact markers 1 (by decide) h
    · exact markers 2 (by decide) h
  have silent (b : Fin 3) (e : b ≠ 0) : ∀ x, A x → ∀ j : Fin t, x (b,j.succ) = false := by
    rintro x (h | rfl | rfl) j
    · exact h _ e
    · simp [marker,Fin.succ_ne_zero]
    · simp [marker,Fin.succ_ne_zero]
  have B := add_block base 1 (silent 1 (by decide))
  have stay : ∀ x, A x ∨ tailActive 1 x → ∀ j : Fin t, x (2,j.succ) = false := by
    rintro x (h | h) j
    · exact silent 2 (by decide) x h j
    · exact h.1 (2,j.succ) (show (2 : Fin 3) ≠ 1 by decide)
  have C := add_block B 2 stay
  have set_eq : good (zeroRows (t+1)) = fun x => (A x ∨ tailActive 1 x) ∨ tailActive 2 x := by
    funext x
    apply propext
    constructor
    · intro h
      by_cases z : x = zero _
      · subst x
        exact Or.inl (Or.inl (Or.inl (fun _ _ => rfl)))
      have live : ∃ i, x i = true := by
        apply Classical.byContradiction
        intro bad
        apply z
        funext i
        cases e : x i with
        | false => rfl
        | true => exact False.elim (bad ⟨i,e⟩)
      obtain ⟨i,hi⟩ := live
      have b : lineBlock i.1 x :=
        fun j e => Bool.and_eq_false_imp.mp (h i j (Ne.symm e)) hi
      have labels : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
      rcases labels i.1 with e | e | e
      · rw [e] at b
        exact Or.inl (Or.inl (Or.inl b))
      · rw [e] at b
        rcases classify_block b with f | f | f
        · exact Or.inl (Or.inl (Or.inl f))
        · exact Or.inl (Or.inl (Or.inr (Or.inl f)))
        · exact Or.inl (Or.inr f)
      · rw [e] at b
        rcases classify_block b with f | f | f
        · exact Or.inl (Or.inl (Or.inl f))
        · exact Or.inl (Or.inl (Or.inr (Or.inr f)))
        · exact Or.inr f
    · rintro (((h | rfl | rfl) | f) | f)
      · exact in_one_block h
      · exact in_one_block (marker_in t 1)
      · exact in_one_block (marker_in t 2)
      · exact in_one_block f.1
      · exact in_one_block f.1
  rw [set_eq,show 2*(t+1) = 2+t+t by omega]
  exact C

theorem sixteen : Cover (good (zeroRows 8)) 16 := three_cover 7

theorem sixteen_count {is : List (Grid (Fin 3) 8)} (cov : Covers is) :
    Tally is (good (zeroRows 8)) 16 766 := by
  obtain ⟨n,h⟩ := cover_tally (is:=is) sixteen
  have eq := hasCount_unique (tally_sound cov h) count_766
  exact eq ▸ h

end Joint
