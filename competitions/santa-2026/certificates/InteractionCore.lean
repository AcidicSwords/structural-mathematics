import Mathlib

/-! Persistent arithmetic trace factorization. The underlying ternary legal
relation is arbitrary; the unary/interaction distinction is relative to one
fixed attained base. The physical register bound is a separate contract. -/

namespace SantaCompetition.InteractionCore

universe u
variable {V : Type u}

structure Gate (V : Type u) where
  left : V
  right : V
  out : V

def Unary (B : Set V) (g : Gate V) : Prop :=
  g.left ∈ B ∨ g.right ∈ B ∨ g.left = g.right

def Enabled (A : Set V) (g : Gate V) : Prop :=
  g.left ∈ A ∧ g.right ∈ A

def finish (A : Set V) : List (Gate V) → Set V
  | [] => A
  | g :: gs => finish (insert g.out A) gs

def Valid (legal : Gate V → Prop) (A : Set V) : List (Gate V) → Prop
  | [] => True
  | g :: gs => legal g ∧ Enabled A g ∧ Valid legal (insert g.out A) gs

noncomputable def merges (B : Set V) (xs : List (Gate V)) : Nat := by
  classical
  exact (xs.filter (fun g => decide (¬ Unary B g))).length

theorem finish_mono {A A' : Set V} (h : A ⊆ A') (xs : List (Gate V)) :
    finish A xs ⊆ finish A' xs := by
  induction xs generalizing A A' with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    intro x hx
    rcases Set.mem_insert_iff.mp hx with he | hm
    · exact Set.mem_insert_iff.mpr (Or.inl he)
    · exact Set.mem_insert_iff.mpr (Or.inr (h hm))

theorem subset_finish (A : Set V) (xs : List (Gate V)) : A ⊆ finish A xs := by
  induction xs generalizing A with
  | nil => exact fun _ hx => hx
  | cons g gs ih =>
    intro x hx
    exact ih (insert g.out A) (Set.mem_insert_iff.mpr (Or.inr hx))

theorem valid_mono {legal : Gate V → Prop} {A A' : Set V} {xs : List (Gate V)}
    (h : A ⊆ A') (hv : Valid legal A xs) : Valid legal A' xs := by
  induction xs generalizing A A' with
  | nil => trivial
  | cons g gs ih =>
    rcases hv with ⟨hl, he, hr⟩
    refine ⟨hl, ⟨h he.1, h he.2⟩, ih ?_ hr⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with he | hm
    · exact Set.mem_insert_iff.mpr (Or.inl he)
    · exact Set.mem_insert_iff.mpr (Or.inr (h hm))

theorem finish_append (A : Set V) (xs ys : List (Gate V)) :
    finish A (xs ++ ys) = finish (finish A xs) ys := by
  induction xs generalizing A with
  | nil => rfl
  | cons g gs ih => exact ih (insert g.out A)

theorem valid_append {legal : Gate V → Prop} (A : Set V) (xs ys : List (Gate V)) :
    Valid legal A (xs ++ ys) ↔ Valid legal A xs ∧ Valid legal (finish A xs) ys := by
  induction xs generalizing A with
  | nil => simp [Valid, finish]
  | cons g gs ih => simp only [List.cons_append, Valid, finish, ih] <;> tauto

theorem merges_append (B : Set V) (xs ys : List (Gate V)) :
    merges B (xs ++ ys) = merges B xs + merges B ys := by
  classical
  simp [merges]

theorem merges_cons_unary (B : Set V) (g : Gate V) (xs : List (Gate V))
    (h : Unary B g) : merges B (g :: xs) = merges B xs := by
  classical
  simp [merges, h]

theorem merges_cons_binary (B : Set V) (g : Gate V) (xs : List (Gate V))
    (h : ¬ Unary B g) : merges B (g :: xs) = merges B xs + 1 := by
  classical
  simp [merges, h]

theorem unary_merges_zero (B : Set V) (xs : List (Gate V))
    (h : ∀ g ∈ xs, Unary B g) : merges B xs = 0 := by
  induction xs with
  | nil => simp [merges]
  | cons g gs ih =>
    have hg := h g (List.mem_cons_self)
    have hs := ih (fun q hq => h q (List.mem_cons_of_mem g hq))
    rw [merges_cons_unary B g gs hg, hs]

/-- A unary operation enabled by the union of two carriers containing the
same base must be enabled by at least one carrier separately. -/
theorem unary_local {B P Q : Set V} {g : Gate V}
    (hP : B ⊆ P) (hQ : B ⊆ Q) (hu : Unary B g)
    (he : Enabled (P ∪ Q) g) : Enabled P g ∨ Enabled Q g := by
  rcases he with ⟨ha, hb⟩
  rcases hu with h | h | h
  · rcases hb with hb | hb
    · exact Or.inl ⟨hP h, hb⟩
    · exact Or.inr ⟨hQ h, hb⟩
  · rcases ha with ha | ha
    · exact Or.inl ⟨ha, hP h⟩
    · exact Or.inr ⟨ha, hQ h⟩
  · rcases ha with ha | ha
    · exact Or.inl ⟨ha, h ▸ ha⟩
    · exact Or.inr ⟨ha, h ▸ ha⟩

/-- Exact two-colour partition of the unary tail. No step is duplicated or
lost, and the union of the resulting attained sets is unchanged. -/
theorem partition_unary (legal : Gate V → Prop) (B P Q : Set V)
    (xs : List (Gate V)) (hP : B ⊆ P) (hQ : B ⊆ Q)
    (hu : ∀ g ∈ xs, Unary B g) (hv : Valid legal (P ∪ Q) xs) :
    ∃ p q : List (Gate V),
      Valid legal P p ∧ Valid legal Q q ∧
      (∀ g ∈ p, Unary B g) ∧ (∀ g ∈ q, Unary B g) ∧
      p.length + q.length = xs.length ∧
      finish (P ∪ Q) xs = finish P p ∪ finish Q q := by
  induction xs generalizing P Q with
  | nil => exact ⟨[], [], trivial, trivial, by simp, by simp, rfl, rfl⟩
  | cons g gs ih =>
    rcases hv with ⟨hl, he, hs⟩
    have hg : Unary B g := hu g List.mem_cons_self
    have ht : ∀ z ∈ gs, Unary B z := fun z hz => hu z (List.mem_cons_of_mem g hz)
    rcases unary_local hP hQ hg he with hp | hq
    · have eqn : insert g.out (P ∪ Q) = insert g.out P ∪ Q := by
        ext x <;> simp <;> tauto
      have hs' : Valid legal (insert g.out P ∪ Q) gs := by rw [← eqn]; exact hs
      have hP' : B ⊆ insert g.out P := fun x hx => Set.mem_insert_iff.mpr (Or.inr (hP hx))
      obtain ⟨p, q, vp, vq, up, uq, hlen, hend⟩ := ih (insert g.out P) Q hP' hQ ht hs'
      refine ⟨g :: p, q, ⟨hl, hp, vp⟩, vq, ?_, uq, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hg
        · exact up z hz
      · simp only [List.length_cons]; omega
      · simpa only [finish, eqn] using hend
    · have eqn : insert g.out (P ∪ Q) = P ∪ insert g.out Q := by
        ext x <;> simp <;> tauto
      have hs' : Valid legal (P ∪ insert g.out Q) gs := by rw [← eqn]; exact hs
      have hQ' : B ⊆ insert g.out Q := fun x hx => Set.mem_insert_iff.mpr (Or.inr (hQ hx))
      obtain ⟨p, q, vp, vq, up, uq, hlen, hend⟩ := ih P (insert g.out Q) hP hQ' ht hs'
      refine ⟨p, g :: q, vp, ⟨hl, hq, vq⟩, up, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hg
        · exact uq z hz
      · simp only [List.length_cons]; omega
      · simpa only [finish, eqn] using hend

/-- Locate the last nonunary step of any finite trace. -/
theorem split_last (B : Set V) (xs : List (Gate V))
    (h : ∃ g ∈ xs, ¬ Unary B g) :
    ∃ p g q, xs = p ++ g :: q ∧ ¬ Unary B g ∧ ∀ z ∈ q, Unary B z := by
  classical
  induction xs with
  | nil => simp at h
  | cons g gs ih =>
    by_cases htail : ∃ z ∈ gs, ¬ Unary B z
    · obtain ⟨p, z, q, he, hn, hu⟩ := ih htail
      exact ⟨g :: p, z, q, by simp [he], hn, hu⟩
    · have hg : ¬ Unary B g := by
        intro hg
        obtain ⟨z, hz, hn⟩ := h
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hn hg
        · exact htail ⟨z, hz, hn⟩
      refine ⟨[], g, gs, rfl, hg, ?_⟩
      intro z hz
      by_contra hn
      exact htail ⟨z,hz,hn⟩

/-- Exact last-interaction factorization on a source-rooted persistent trace.
The unary steps of the last component are separated from the remainder,
including independent steps originally written after the last interaction. -/
theorem last_interaction_factor (legal : Gate V → Prop) (B : Set V)
    (xs : List (Gate V)) (hv : Valid legal B xs)
    (hm : ∃ g ∈ xs, ¬ Unary B g) :
    ∃ pre g post,
      Valid legal B pre ∧ legal g ∧ ¬ Unary B g ∧
      Enabled (finish B pre) g ∧
      Valid legal (insert g.out B) post ∧ (∀ z ∈ post, Unary B z) ∧
      pre.length + 1 + post.length = xs.length ∧
      merges B pre + 1 = merges B xs ∧
      finish B xs = finish B pre ∪ finish (insert g.out B) post := by
  obtain ⟨p, g, q, he, hn, hu⟩ := split_last B xs hm
  have hv' : Valid legal B (p ++ g :: q) := he ▸ hv
  obtain ⟨hp, hg, hEn, hq⟩ := (valid_append B p (g :: q)).mp hv'
  let P := finish B p
  let Q := insert g.out B
  have hP : B ⊆ P := subset_finish B p
  have hQ : B ⊆ Q := fun x hx => Set.mem_insert_iff.mpr (Or.inr hx)
  have eqn : insert g.out P = P ∪ Q := by
    ext x
    change x ∈ insert g.out P ↔ x ∈ P ∪ insert g.out B
    simp only [Set.mem_insert_iff, Set.mem_union]
    constructor
    · tauto
    · rintro (h | h | h)
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inr (hP h)
  have hq' : Valid legal (P ∪ Q) q := by rw [← eqn]; exact hq
  obtain ⟨p', q', vp, vq, up, uq, hlen, hend⟩ := partition_unary legal B P Q q hP hQ hu hq'
  refine ⟨p ++ p', g, q', (valid_append B p p').mpr ⟨hp,vp⟩, hg, hn, ?_, vq, uq, ?_, ?_, ?_⟩
  · rw [finish_append]
    exact ⟨subset_finish P p' hEn.1, subset_finish P p' hEn.2⟩
  · rw [he]
    simp only [List.length_append,List.length_cons]
    omega
  · have h1 := unary_merges_zero B p' up
    have h2 := unary_merges_zero B q hu
    rw [merges_append,h1,he,merges_append,merges_cons_binary B g q hn,h2]
  · simp only [he,finish_append,finish]
    change finish (insert g.out P) q = finish P p' ∪ finish Q q'
    rw [eqn]
    exact hend

/-- The last interaction of a shortest trace serves a nonempty new receiver.
The prefix solves the complement and the two actual merge operands. -/
theorem shortest_last_receiver (legal : Gate V → Prop) (B E : Set V)
    (xs : List (Gate V)) (hv : Valid legal B xs) (hc : E ⊆ finish B xs)
    (hm : ∃ g ∈ xs, ¬ Unary B g)
    (hmin : ∀ ys, Valid legal B ys → E ⊆ finish B ys →
      merges B ys ≤ merges B xs → xs.length ≤ ys.length) :
    ∃ (pre : List (Gate V)) (g : Gate V) (post : List (Gate V)) (U : Set V),
      Valid legal B pre ∧ legal g ∧ ¬ Unary B g ∧
      Enabled (finish B pre) g ∧ Valid legal (insert g.out B) post ∧
      (∀ z ∈ post, Unary B z) ∧ U ⊆ E ∧ U.Nonempty ∧
      (E \ U) ⊆ finish B pre ∧ U ⊆ finish (insert g.out B) post ∧
      pre.length + 1 + post.length = xs.length ∧ merges B pre + 1 = merges B xs := by
  classical
  obtain ⟨pre,g,post,hp,hg,hn,he,hq,hu,hlen,hm',hend⟩ := last_interaction_factor legal B xs hv hm
  let U : Set V := E \ finish B pre
  have hne : U.Nonempty := by
    by_contra h
    have hcov : E ⊆ finish B pre := by
      intro x hx
      by_contra hnot
      exact h ⟨x,hx,hnot⟩
    have hcost := hmin pre hp hcov (by omega)
    omega
  refine ⟨pre,g,post,U,hp,hg,hn,he,hq,hu,?_,hne,?_,?_,hlen,hm'⟩
  · exact fun _ hx => hx.1
  · intro x hx
    by_contra hnot
    exact hx.2 ⟨hx.1,hnot⟩
  · intro x hx
    have h := hc hx.1
    rw [hend] at h
    rcases h with h | h
    · exact False.elim (hx.2 h)
    · exact h

/-- Sound composition of a prefix receiver and an isolated unary suffix.
The suffix need not know the prefix's private values. -/
theorem compose_receivers (legal : Gate V → Prop) (B E U : Set V)
    (pre post : List (Gate V)) (g : Gate V)
    (hp : Valid legal B pre) (hl : legal g) (he : Enabled (finish B pre) g)
    (hq : Valid legal (insert g.out B) post)
    (hleft : E \ U ⊆ finish B pre) (hright : U ⊆ finish (insert g.out B) post) :
    Valid legal B (pre ++ g :: post) ∧ E ⊆ finish B (pre ++ g :: post) := by
  have hbase : insert g.out B ⊆ insert g.out (finish B pre) := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · exact Set.mem_insert_iff.mpr (Or.inl h)
    · exact Set.mem_insert_iff.mpr (Or.inr (subset_finish B pre h))
  constructor
  · exact (valid_append B pre (g :: post)).mpr ⟨hp,hl,he,valid_mono hbase hq⟩
  · rw [finish_append,finish]
    intro x hx
    by_cases hU : x ∈ U
    · exact finish_mono hbase post (hright hU)
    · exact subset_finish (insert g.out (finish B pre)) post
        (Set.mem_insert_iff.mpr (Or.inr (hleft ⟨hx,hU⟩)))

def Attain (legal : Gate V → Prop) (B E : Set V) (k m : ℕ) : Prop :=
  ∃ xs : List (Gate V), Valid legal B xs ∧ E ⊆ finish B xs ∧
    xs.length ≤ k ∧ merges B xs ≤ m

/-- Exact budget recurrence for arbitrary interaction count. Both directions
use actual traces; no assumption of an enumerable or cheaply acquired
numerical universe is part of this theorem. -/
theorem attain_succ_iff (legal : Gate V → Prop) (B E : Set V) (k m : ℕ) :
    Attain legal B E k (m+1) ↔
    Attain legal B E k 0 ∨
      ∃ (g : Gate V) (U : Set V) (i j : ℕ) (post : List (Gate V)),
        legal g ∧ ¬ Unary B g ∧ U ⊆ E ∧ U.Nonempty ∧
        i + 1 + j ≤ k ∧
        Attain legal B ((E \ U) ∪ {g.left, g.right}) i m ∧
        Valid legal (insert g.out B) post ∧
        (∀ z ∈ post, Unary B z) ∧ U ⊆ finish (insert g.out B) post ∧ post.length ≤ j := by
  classical
  constructor
  · rintro ⟨xs,hv,hc,hk,hm⟩
    let Q (n : ℕ) : Prop := ∃ ys : List (Gate V),
      Valid legal B ys ∧ E ⊆ finish B ys ∧ merges B ys ≤ m+1 ∧ ys.length = n
    have hex : ∃ n, Q n := ⟨xs.length,xs,hv,hc,hm,rfl⟩
    obtain ⟨ys,vy,cy,my,ly⟩ := Nat.find_spec hex
    have hshort : ys.length ≤ k := by
      have hh : Nat.find hex ≤ xs.length := Nat.find_min' hex (show Q xs.length from ⟨xs,hv,hc,hm,rfl⟩)
      omega
    by_cases hmerge : ∃ g ∈ ys, ¬ Unary B g
    · have hmin : ∀ zs, Valid legal B zs → E ⊆ finish B zs →
          merges B zs ≤ merges B ys → ys.length ≤ zs.length := by
        intro zs vz cz mz
        have hmz : merges B zs ≤ m+1 := le_trans mz my
        have hfind : Nat.find hex ≤ zs.length := Nat.find_min' hex
          (show Q zs.length from ⟨zs,vz,cz,hmz,rfl⟩)
        omega
      obtain ⟨pre,g,post,U,hp,hg,hn,he,hq,hu,hs,hnon,hleft,hright,hlen,hmc⟩ :=
        shortest_last_receiver legal B E ys vy cy hmerge hmin
      right
      refine ⟨g,U,pre.length,post.length,post,hg,hn,hs,hnon,by omega,?_,hq,hu,hright,le_rfl⟩
      refine ⟨pre,hp,?_,le_rfl,by omega⟩
      intro x hx
      rcases hx with hx | hx
      · exact hleft hx
      · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact he.1
        · exact he.2
    · left
      have hu : ∀ g ∈ ys, Unary B g := by
        intro g hg
        by_contra hn
        exact hmerge ⟨g,hg,hn⟩
      exact ⟨ys,vy,cy,hshort,by rw [unary_merges_zero B ys hu]⟩
  · rintro (h | ⟨g,U,i,j,post,hg,hn,hs,hnon,hcost,hpre,hq,hu,hright,hj⟩)
    · obtain ⟨xs,hv,hc,hk,hm⟩ := h
      exact ⟨xs,hv,hc,hk,by omega⟩
    · obtain ⟨pre,hp,hcov,hi,hm⟩ := hpre
      have he : Enabled (finish B pre) g := by
        constructor
        · apply hcov
          exact Or.inr (by simp)
        · apply hcov
          exact Or.inr (by simp)
      obtain ⟨hv,hc⟩ := compose_receivers legal B E U pre post g hp hg he hq
        (fun x hx => hcov (Or.inl hx)) hright
      refine ⟨pre ++ g :: post,hv,hc,?_,?_⟩
      · simp only [List.length_append,List.length_cons]
        omega
      · rw [merges_append,merges_cons_binary B g post hn,unary_merges_zero B post hu]
        omega

/-- Actual first entry across a closed numerical carrier. -/
theorem first_exit (legal : Gate V → Prop) (A R : Set V) (xs : List (Gate V))
    (hA : A ⊆ R) (hv : Valid legal A xs) (hout : ¬ finish A xs ⊆ R) :
    ∃ g ∈ xs, legal g ∧ Enabled R g ∧ g.out ∉ R := by
  classical
  induction xs generalizing A with
  | nil => exact False.elim (hout hA)
  | cons g gs ih =>
    obtain ⟨hl, he, ht⟩ := hv
    by_cases hg : g.out ∈ R
    · have hh : insert g.out A ⊆ R := by
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact hg
        · exact hA hx
      obtain ⟨q,hq,hlegal,hen,hqout⟩ := ih (insert g.out A) hh ht hout
      exact ⟨q,List.mem_cons_of_mem g hq,hlegal,hen,hqout⟩
    · exact ⟨g,List.mem_cons_self,hl,⟨hA he.1,hA he.2⟩,hg⟩

/-- A first crossing makes at least one actually acquired polynomial
alternative of the cut vanish. Granting a larger region is safe as a
necessary condition, not as an executable initial state. -/
theorem cut_clause (legal : Gate V → Prop) (A E R : Set V) (xs : List (Gate V))
    (p : Gate V → ℤ) (hA : A ⊆ R) (hv : Valid legal A xs)
    (hE : E ⊆ finish A xs) (hmissing : ¬ E ⊆ R)
    (hpoly : ∀ g, legal g → p g = 0) :
    ∃ g, Enabled R g ∧ g.out ∉ R ∧ p g = 0 := by
  have hout : ¬ finish A xs ⊆ R := fun h => hmissing (fun x hx => h (hE hx))
  obtain ⟨g,hg,hl,he,ho⟩ := first_exit legal A R xs hA hv hout
  exact ⟨g,he,ho,hpoly g hl⟩

/-- Cross multiplication of a common-ancestor fork. These equalities remain
necessary at every positive integral evaluation of the paths. -/
theorem fork_product (a b n d u v t : ℤ)
    (ha : a*d=n) (hb : b*v=u) (ht : a*b=t) : n*u=t*d*v := by
  rw [← ha, ← hb, ← ht] <;> ring

theorem fork_sum (a b n d u v t : ℤ)
    (ha : a*d=n) (hb : b*v=u) (ht : a+b=t) : n*v+u*d=t*d*v := by
  rw [← ha, ← hb, ← ht] <;> ring

theorem fork_difference (a b n d u v t : ℤ)
    (ha : a*d=n) (hb : b*v=u) (ht : a-b=t) : n*v-u*d=t*d*v := by
  rw [← ha, ← hb, ← ht] <;> ring

theorem fork_division (a b n d u v t : ℤ)
    (ha : a*d=n) (hb : b*v=u) (ht : a=t*b) : n*v=t*u*d := by
  rw [← ha, ← hb, ht] <;> ring

#print axioms cut_clause
#print axioms first_exit
#print axioms partition_unary
#print axioms last_interaction_factor
#print axioms shortest_last_receiver
#print axioms compose_receivers
#print axioms attain_succ_iff
#print axioms fork_product
#print axioms fork_sum
#print axioms fork_difference
#print axioms fork_division

end SantaCompetition.InteractionCore
