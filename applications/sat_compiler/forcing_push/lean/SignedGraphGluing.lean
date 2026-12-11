import SignedMatchingEscape
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.Sublists
import Mathlib.Tactic

/-!
# Exact graph gluing for signed weighted matching sums

The identities below are derived from the actual weighted pairing recurrence.
They do not assume a factorization or a boundary-composition axiom.  The signed
weights may cancel.  These are exact algebraic identities, not polynomial-time
claims for evaluating arbitrary matching sums.
-/

namespace SignedGraphGluing

open SignedMatchingEscape

private theorem sum_map_zero (xs : List Nat) (f : Nat → ℚ)
    (hf : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, hf x (by simp), zero_add]
      exact ih (fun y hy ↦ hf y (by simp [hy]))

/-- With all cross weights zero, the actual pairing sum of concatenated blocks
is the product of their pairing sums.  No positivity is required. -/
theorem partition_append_of_no_cross (w : Nat → Nat → ℚ)
    (A B : List Nat) (hcross : ∀ a ∈ A, ∀ b ∈ B, w a b = 0) :
    partition w (A ++ B) = partition w A * partition w B := by
  induction A using WellFounded.induction (measure List.length).wf with
  | h A ih =>
      cases A with
      | nil => simp [partition]
      | cons a A =>
          have hleft :
              (A.map fun b ↦ w a b * partition w ((A ++ B).erase b)).sum =
              (A.map fun b ↦ w a b * partition w (A.erase b)).sum * partition w B := by
            calc
              _ = (A.map fun b ↦ (w a b * partition w (A.erase b)) * partition w B).sum := by
                congr 1
                apply List.map_congr_left
                intro b hb
                rw [List.erase_append_left B hb]
                have hz : ∀ x ∈ A.erase b, ∀ y ∈ B, w x y = 0 := by
                  intro x hx y hy
                  exact hcross x (by simp [List.mem_of_mem_erase hx]) y hy
                rw [ih (A.erase b) (Nat.lt_succ_of_le List.length_erase_le) hz]
                ring
              _ = _ := List.sum_map_mul_right _ _ _
          have hright :
              (B.map fun b ↦ w a b * partition w ((A ++ B).erase b)).sum = 0 := by
            apply sum_map_zero
            intro b hb
            rw [hcross a (by simp) b hb, zero_mul]
          rw [List.cons_append, partition, List.map_append, List.sum_append,
            hleft, hright, add_zero, partition]

/-- Endpoint-first exact gluing.  The only edge joining the two vertex blocks
is `u-v`, of weight `c`.  The graph lists are required to be duplicate-free and
disjoint, and the weight is explicitly symmetric for undirected semantics.

The first product counts matchings not using the bridge.  The second product
counts matchings using it, with both bridge endpoints removed. -/
theorem partition_one_bridge_head
    (w : Nat → Nat → ℚ) (_hsymm : ∀ a b, w a b = w b a)
    (u v : Nat) (A B : List Nat) (c : ℚ)
    (hA : (u :: A).Nodup) (hB : (v :: B).Nodup)
    (hdisjoint : List.Disjoint (u :: A) (v :: B))
    (hcross : ∀ a ∈ u :: A, ∀ b ∈ v :: B,
      w a b = if a = u ∧ b = v then c else 0) :
    partition w ((u :: A) ++ (v :: B)) =
      partition w (u :: A) * partition w (v :: B) +
      c * partition w A * partition w B := by
  have huA : u ∉ A := (List.nodup_cons.mp hA).1
  have hvB : v ∉ B := (List.nodup_cons.mp hB).1
  have hvA : v ∉ A := by
    intro hv
    exact hdisjoint (show v ∈ u :: A by simp [hv]) (by simp)
  have htailcross : ∀ a ∈ A, ∀ b ∈ v :: B, w a b = 0 := by
    intro a ha b hb
    have hau : a ≠ u := by intro heq; subst a; exact huA ha
    simpa [hau] using hcross a (by simp [ha]) b hb
  have huB : ∀ b ∈ B, w u b = 0 := by
    intro b hb
    have hbv : b ≠ v := by intro heq; subst b; exact hvB hb
    simpa [hbv] using hcross u (by simp) b (by simp [hb])
  have huv : w u v = c := by simpa using hcross u (by simp) v (by simp)
  have hleft :
      (A.map fun b ↦ w u b * partition w ((A ++ v :: B).erase b)).sum =
      partition w (u :: A) * partition w (v :: B) := by
    calc
      _ = (A.map fun b ↦ (w u b * partition w (A.erase b)) * partition w (v :: B)).sum := by
        congr 1
        apply List.map_congr_left
        intro b hb
        rw [List.erase_append_left (v :: B) hb]
        have hz : ∀ x ∈ A.erase b, ∀ y ∈ v :: B, w x y = 0 := by
          intro x hx y hy
          exact htailcross x (List.mem_of_mem_erase hx) y hy
        rw [partition_append_of_no_cross w _ _ hz]
        ring
      _ = (A.map fun b ↦ w u b * partition w (A.erase b)).sum * partition w (v :: B) :=
        List.sum_map_mul_right _ _ _
      _ = _ := by conv_rhs => rw [partition]
  have hright :
      ((v :: B).map fun b ↦ w u b * partition w ((A ++ v :: B).erase b)).sum =
      c * partition w A * partition w B := by
    rw [List.map_cons, List.sum_cons]
    have hzero : (B.map fun b ↦ w u b * partition w ((A ++ v :: B).erase b)).sum = 0 := by
      apply sum_map_zero
      intro b hb
      rw [huB b hb, zero_mul]
    rw [hzero, add_zero, huv, List.erase_append_right (v :: B) hvA, List.erase_cons_head]
    have hz : ∀ x ∈ A, ∀ y ∈ B, w x y = 0 := by
      intro x hx y hy
      exact htailcross x hx y (by simp [hy])
    rw [partition_append_of_no_cross w A B hz]
    ring
  rw [List.cons_append, partition, List.map_append, List.sum_append, hleft, hright]

/-! Deletion minors are zero if a requested vertex is absent.  This convention
makes the exact pairing recurrence uniform, including partners that consume a
required terminal. -/

def deletionMinor (w : Nat → Nat → ℚ) (D : Finset Nat) (V : List Nat) : ℚ :=
  if D ⊆ V.toFinset then partition w (V.filter fun x ↦ x ∉ D) else 0

private theorem sum_map_filter_of_zero (xs : List Nat) (p : Nat → Bool)
    (f : Nat → ℚ) (hz : ∀ x ∈ xs, p x = false → f x = 0) :
    ((xs.filter p).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have htail : ∀ y ∈ xs, p y = false → f y = 0 :=
        fun y hy ↦ hz y (by simp [hy])
      by_cases hp : p x = true
      · simp [hp, ih htail]
      · have hp' : p x = false := Bool.eq_false_iff.mpr hp
        simp [hp', hz x (by simp) hp', ih htail]

/-- The ordinary head-partner expansion remains exact after deleting a fixed
set of required terminals, as long as the head itself is not deleted. -/
theorem deletionMinor_cons (w : Nat → Nat → ℚ) (D : Finset Nat)
    (a : Nat) (rest : List Nat) (hNodup : rest.Nodup) (ha : a ∉ D) :
    deletionMinor w D (a :: rest) =
      (rest.map fun b ↦ w a b * deletionMinor w D (rest.erase b)).sum := by
  have hcover : D ⊆ (a :: rest).toFinset ↔ D ⊆ rest.toFinset := by
    constructor
    · intro h z hz
      have hmem := h hz
      simp only [List.mem_toFinset, List.mem_cons] at hmem ⊢
      rcases hmem with rfl | hmem
      · exact (ha hz).elim
      · exact hmem
    · intro h z hz
      simpa only [List.mem_toFinset, List.mem_cons] using Or.inr (List.mem_toFinset.mp (h hz))
  by_cases hD : D ⊆ rest.toFinset
  · have hfull : D ⊆ (a :: rest).toFinset := hcover.mpr hD
    have hzero : ∀ b ∈ rest, (decide (b ∉ D)) = false →
        w a b * deletionMinor w D (rest.erase b) = 0 := by
      intro b hb hbD
      have hbD' : b ∈ D := by simpa using hbD
      have hn : ¬ D ⊆ (rest.erase b).toFinset := by
        intro h
        exact hNodup.not_mem_erase (List.mem_toFinset.mp (h hbD'))
      simp [deletionMinor, hn]
    have hminor : ∀ b ∈ rest.filter (fun x ↦ x ∉ D),
        deletionMinor w D (rest.erase b) =
          partition w ((rest.filter fun x ↦ x ∉ D).erase b) := by
      intro b hb
      have hbD : b ∉ D := by simpa using (List.mem_filter.mp hb).2
      have hcoverB : D ⊆ (rest.erase b).toFinset := by
        intro z hz
        have hzb : z ≠ b := by intro heq; subst z; exact hbD hz
        simp only [List.mem_toFinset, List.mem_erase_of_ne hzb]
        exact List.mem_toFinset.mp (hD hz)
      simp only [deletionMinor, hcoverB, ↓reduceIte, List.erase_filter]
    calc
      deletionMinor w D (a :: rest) =
          ((rest.filter fun x ↦ x ∉ D).map fun b ↦
            w a b * partition w ((rest.filter fun x ↦ x ∉ D).erase b)).sum := by
        simp only [deletionMinor, hfull, ↓reduceIte]
        rw [List.filter_cons_of_pos (by simp [ha]), partition]
      _ = ((rest.filter fun x ↦ x ∉ D).map fun b ↦
          w a b * deletionMinor w D (rest.erase b)).sum := by
        congr 1
        apply List.map_congr_left
        intro b hb
        rw [hminor b hb]
      _ = _ := sum_map_filter_of_zero rest (fun x ↦ decide (x ∉ D)) _ hzero
  · have hfull : ¬ D ⊆ (a :: rest).toFinset := fun h ↦ hD (hcover.mp h)
    simp only [deletionMinor, hfull, ↓reduceIte]
    symm
    apply sum_map_zero
    intro b hb
    have hn : ¬ D ⊆ (rest.erase b).toFinset := by
      intro h
      apply hD
      intro z hz
      exact List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_toFinset.mp (h hz)))
    simp [hn]

/-- The pairing recurrence depends only on edge weights between vertices that
are actually present. -/
theorem partition_congr_on (w w' : Nat → Nat → ℚ) (V : List Nat)
    (hweights : ∀ a ∈ V, ∀ b ∈ V, w a b = w' a b) :
    partition w V = partition w' V := by
  induction V using WellFounded.induction (measure List.length).wf with
  | h V ih =>
      cases V with
      | nil => simp [partition]
      | cons a rest =>
          rw [partition, partition]
          congr 1
          apply List.map_congr_left
          intro b hb
          rw [hweights a (by simp) b (by simp [hb])]
          congr 1
          apply ih (rest.erase b) (Nat.lt_succ_of_le List.length_erase_le)
          intro x hx y hy
          exact hweights x (by simp [List.mem_of_mem_erase hx]) y
            (by simp [List.mem_of_mem_erase hy])

private theorem sum_map_single (xs : List Nat) (hN : xs.Nodup)
    (v : Nat) (hv : v ∈ xs) (f : Nat → ℚ)
    (hz : ∀ b ∈ xs, b ≠ v → f b = 0) : (xs.map f).sum = f v := by
  induction xs with
  | nil => simp at hv
  | cons a rest ih =>
      have ht := List.nodup_cons.mp hN
      by_cases hav : a = v
      · subst a
        have hzrest : (rest.map f).sum = 0 := by
          apply sum_map_zero
          intro b hb
          exact hz b (by simp [hb]) (by intro h; subst b; exact ht.1 hb)
        simp [hzrest]
      · have hvrest : v ∈ rest := by simpa [Ne.symm hav] using hv
        have hfa : f a = 0 := hz a (by simp) hav
        simp only [List.map_cons, List.sum_cons, hfa, zero_add]
        exact ih ht.2 hvrest (fun b hb ↦ hz b (by simp [hb]))

/-- Add a rational weight to one undirected edge, including both orientations.
The old edge weight is not required to be zero. -/
def addEdge (w : Nat → Nat → ℚ) (u v : Nat) (c : ℚ) (a b : Nat) : ℚ :=
  w a b + if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then c else 0

theorem addEdge_symmetric (w : Nat → Nat → ℚ) (hs : ∀ a b, w a b = w b a)
    (u v : Nat) (c : ℚ) (a b : Nat) : addEdge w u v c a b = addEdge w u v c b a := by
  simp [addEdge, hs a b, and_comm, or_comm]

theorem partition_addEdge_of_missing (w : Nat → Nat → ℚ) (u v : Nat) (c : ℚ)
    (V : List Nat) (hmissing : u ∉ V ∨ v ∉ V) :
    partition (addEdge w u v c) V = partition w V := by
  apply partition_congr_on
  intro a ha b hb
  rcases hmissing with hu | hv
  · have hau : a ≠ u := by intro h; subst a; exact hu ha
    have hbu : b ≠ u := by intro h; subst b; exact hu hb
    simp [addEdge, hau, hbu]
  · have hav : a ≠ v := by intro h; subst a; exact hv ha
    have hbv : b ≠ v := by intro h; subst b; exact hv hb
    simp [addEdge, hav, hbv]

theorem deletionMinor_pair (w : Nat → Nat → ℚ) (u v : Nat) (V : List Nat)
    (hN : V.Nodup) (hu : u ∈ V) (hv : v ∈ V) :
    deletionMinor w {u, v} V = partition w ((V.erase u).erase v) := by
  have hcover : ({u, v} : Finset Nat) ⊆ V.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [*]
  simp only [deletionMinor, hcover, ↓reduceIte]
  congr 1
  rw [(hN.erase u).erase_eq_filter, hN.erase_eq_filter, List.filter_filter]
  apply List.filter_congr
  intro x hx
  by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp_all

private theorem partition_addEdge_head (w : Nat → Nat → ℚ) (u v : Nat) (c : ℚ)
    (rest : List Nat) (hne : u ≠ v) (hN : (u :: rest).Nodup) (hv : v ∈ rest) :
    partition (addEdge w u v c) (u :: rest) =
      partition w (u :: rest) + c * partition w (rest.erase v) := by
  have ht := List.nodup_cons.mp hN
  have hrest : ∀ b ∈ rest,
      partition (addEdge w u v c) (rest.erase b) = partition w (rest.erase b) := by
    intro b hb
    apply partition_addEdge_of_missing
    exact Or.inl (fun h ↦ ht.1 (List.mem_of_mem_erase h))
  have hsingle : (rest.map fun b ↦ (if b = v then c else 0) *
      partition w (rest.erase b)).sum = c * partition w (rest.erase v) := by
    rw [sum_map_single rest ht.2 v hv]
    · simp
    · intro b hb hbv
      simp [hbv]
  calc
    partition (addEdge w u v c) (u :: rest) =
        (rest.map fun b ↦ (w u b + if b = v then c else 0) *
          partition w (rest.erase b)).sum := by
      rw [partition]
      congr 1
      apply List.map_congr_left
      intro b hb
      rw [hrest b hb]
      simp [addEdge, hne]
    _ = (rest.map fun b ↦ w u b * partition w (rest.erase b)).sum +
        (rest.map fun b ↦ (if b = v then c else 0) * partition w (rest.erase b)).sum := by
      simp only [add_mul, List.sum_map_add]
    _ = _ := by rw [hsingle]; conv_rhs => rw [partition]

/-- Uniform edge insertion, including vertex lists where an endpoint is absent.
The deletion-minor convention makes the absent-endpoint contribution zero. -/
theorem partition_addEdge_minor (w : Nat → Nat → ℚ) (u v : Nat) (c : ℚ)
    (V : List Nat) (hne : u ≠ v) (hN : V.Nodup) :
    partition (addEdge w u v c) V =
      partition w V + c * deletionMinor w {u, v} V := by
  induction V using WellFounded.induction (measure List.length).wf with
  | h V ih =>
      by_cases hu : u ∈ V
      · by_cases hv : v ∈ V
        · cases V with
          | nil => simp at hu
          | cons a rest =>
              have ht := List.nodup_cons.mp hN
              by_cases hau : a = u
              · subst a
                have hvrest : v ∈ rest := by simpa [Ne.symm hne] using hv
                rw [deletionMinor_pair w u v (u :: rest) hN hu hv, List.erase_cons_head]
                exact partition_addEdge_head w u v c rest hne hN hvrest
              by_cases hav : a = v
              · subst a
                have hurest : u ∈ rest := by simpa [hne] using hu
                have hswap : addEdge w u v c = addEdge w v u c := by
                  funext x y
                  simp [addEdge, or_comm]
                rw [hswap, deletionMinor_pair w u v (v :: rest) hN hu hv,
                  List.erase_comm u v, List.erase_cons_head]
                exact partition_addEdge_head w v u c rest (Ne.symm hne) hN hurest
              have haD : a ∉ ({u, v} : Finset Nat) := by simp [hau, hav]
              calc
                partition (addEdge w u v c) (a :: rest) =
                    (rest.map fun b ↦ w a b *
                      (partition w (rest.erase b) + c * deletionMinor w {u, v} (rest.erase b))).sum := by
                  rw [partition]
                  congr 1
                  apply List.map_congr_left
                  intro b hb
                  rw [ih (rest.erase b) (Nat.lt_succ_of_le List.length_erase_le) (ht.2.erase b)]
                  simp [addEdge, hau, hav]
                _ = (rest.map fun b ↦ w a b * partition w (rest.erase b) +
                    c * (w a b * deletionMinor w {u, v} (rest.erase b))).sum := by
                  congr 1
                  apply List.map_congr_left
                  intro b hb
                  ring
                _ = (rest.map fun b ↦ w a b * partition w (rest.erase b)).sum +
                    c * (rest.map fun b ↦ w a b * deletionMinor w {u, v} (rest.erase b)).sum := by
                  rw [List.sum_map_add, List.sum_map_mul_left]
                _ = partition w (a :: rest) + c * deletionMinor w {u, v} (a :: rest) := by
                  rw [deletionMinor_cons w {u, v} a rest ht.2 haD]
                  conv_rhs => rw [partition]
        · have hcover : ¬ ({u, v} : Finset Nat) ⊆ V.toFinset := by
            intro h
            exact hv (List.mem_toFinset.mp (h (by simp)))
          rw [partition_addEdge_of_missing w u v c V (Or.inr hv)]
          simp [deletionMinor, hcover]
      · have hcover : ¬ ({u, v} : Finset Nat) ⊆ V.toFinset := by
          intro h
          exact hu (List.mem_toFinset.mp (h (by simp)))
        rw [partition_addEdge_of_missing w u v c V (Or.inl hu)]
        simp [deletionMinor, hcover]

/-- Exact within-component gluing, valid in graphs with cycles.  Increasing
the undirected edge weight `u-v` by `c` changes the matching sum by exactly
`c` times the partition with `u,v` removed.  The edge may already be present.

This identity is derived for arbitrary endpoint positions, without an assumed
permutation invariance or a factorization premise. -/
theorem partition_addEdge (w : Nat → Nat → ℚ)
    (_hsymm : ∀ a b, w a b = w b a) (u v : Nat) (c : ℚ)
    (V : List Nat) (hne : u ≠ v) (hN : V.Nodup) (hu : u ∈ V) (hv : v ∈ V) :
    partition (addEdge w u v c) V =
      partition w V + c * partition w ((V.erase u).erase v) := by
  rw [partition_addEdge_minor w u v c V hne hN,
    deletionMinor_pair w u v V hN hu hv]

theorem addEdge_add (w : Nat → Nat → ℚ) (u v : Nat) (c d : ℚ) :
    addEdge (addEdge w u v c) u v d = addEdge w u v (c + d) := by
  funext a b
  simp only [addEdge]
  split_ifs <;> ring

/-- General one-bridge gluing, with arbitrary endpoint positions. -/
theorem partition_one_bridge
    (w : Nat → Nat → ℚ) (hsymm : ∀ a b, w a b = w b a)
    (u v : Nat) (A B : List Nat) (c : ℚ)
    (hA : A.Nodup) (hB : B.Nodup) (hdisjoint : List.Disjoint A B)
    (hu : u ∈ A) (hv : v ∈ B)
    (hcross : ∀ a ∈ A, ∀ b ∈ B,
      w a b = if a = u ∧ b = v then c else 0) :
    partition w (A ++ B) = partition w A * partition w B +
      c * partition w (A.erase u) * partition w (B.erase v) := by
  have huB : u ∉ B := hdisjoint hu
  have hvA : v ∉ A := fun h ↦ hdisjoint h hv
  have hne : u ≠ v := by intro h; subst v; exact huB hv
  let w₀ := addEdge w u v (-c)
  have hs₀ : ∀ a b, w₀ a b = w₀ b a := addEdge_symmetric w hsymm u v (-c)
  have hrestore : addEdge w₀ u v c = w := by
    dsimp [w₀]
    rw [addEdge_add]
    funext a b
    simp [addEdge]
  have hzero : ∀ a ∈ A, ∀ b ∈ B, w₀ a b = 0 := by
    intro a ha b hb
    have hav : a ≠ v := by intro h; subst a; exact hvA ha
    have hbu : b ≠ u := by intro h; subst b; exact huB hb
    dsimp [w₀, addEdge]
    rw [hcross a ha b hb]
    by_cases h : a = u ∧ b = v <;> simp [h, hav, hbu]
  have hnodup : (A ++ B).Nodup := List.nodup_append.mpr ⟨hA, hB, by
    intro a ha b hb hab
    subst b
    exact hdisjoint ha hb⟩
  have hminor : ((A ++ B).erase u).erase v = (A.erase u) ++ (B.erase v) := by
    rw [List.erase_append_left B hu, List.erase_append_right B]
    exact fun h ↦ hvA (List.mem_of_mem_erase h)
  have hminorzero : ∀ a ∈ A.erase u, ∀ b ∈ B.erase v, w₀ a b = 0 := by
    intro a ha b hb
    exact hzero a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb)
  have hbase := partition_append_of_no_cross w₀ A B hzero
  have hdeleted := partition_append_of_no_cross w₀ (A.erase u) (B.erase v) hminorzero
  have hAvalue : partition w₀ A = partition w A :=
    partition_addEdge_of_missing w u v (-c) A (Or.inr hvA)
  have hBvalue : partition w₀ B = partition w B :=
    partition_addEdge_of_missing w u v (-c) B (Or.inl huB)
  have hAminor : partition w₀ (A.erase u) = partition w (A.erase u) :=
    partition_addEdge_of_missing w u v (-c) (A.erase u)
      (Or.inl hA.not_mem_erase)
  have hBminor : partition w₀ (B.erase v) = partition w (B.erase v) :=
    partition_addEdge_of_missing w u v (-c) (B.erase v)
      (Or.inr hB.not_mem_erase)
  have heq := partition_addEdge w₀ hs₀ u v c (A ++ B) hne hnodup
    (by simp [hu]) (by simp [hv])
  rw [hrestore, hbase, hminor, hdeleted, hAvalue, hBvalue, hAminor, hBminor] at heq
  simpa [mul_assoc] using heq

/-! Arbitrary finite interfaces.  Port distinctness is explicit; base graphs
may already be connected, and the added wires may form cycles between blocks.
The powerset sum is an exact representation, not an efficient evaluator. -/

structure Wire where
  left : Nat
  right : Nat
  coefficient : ℚ
  deriving DecidableEq

def ports (W : List Wire) : List Nat := W.flatMap fun e ↦ [e.left, e.right]

def applyWires (w : Nat → Nat → ℚ) : List Wire → Nat → Nat → ℚ
  | [] => w
  | e :: W => addEdge (applyWires w W) e.left e.right e.coefficient

def deleteWires (V : List Nat) : List Wire → List Nat
  | [] => V
  | e :: W => deleteWires ((V.erase e.left).erase e.right) W

/-- Every selected sublist is one subset of the port-disjoint wire family.
Its coefficient is the product of its wire weights, and its endpoints are
removed before evaluating the original graph. -/
def boundaryExpansion (w : Nat → Nat → ℚ) (V : List Nat) (W : List Wire) : ℚ :=
  (W.sublists'.map fun J ↦
    (J.map Wire.coefficient).prod * partition w (deleteWires V J)).sum

theorem boundaryExpansion_cons (w : Nat → Nat → ℚ) (V : List Nat)
    (e : Wire) (W : List Wire) :
    boundaryExpansion w V (e :: W) = boundaryExpansion w V W +
      e.coefficient * boundaryExpansion w ((V.erase e.left).erase e.right) W := by
  simp only [boundaryExpansion, List.sublists'_cons, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, List.map_cons, List.prod_cons, deleteWires,
    mul_assoc, List.sum_map_mul_left]

theorem applyWires_symmetric (w : Nat → Nat → ℚ)
    (hsymm : ∀ a b, w a b = w b a) (W : List Wire) :
    ∀ a b, applyWires w W a b = applyWires w W b a := by
  induction W with
  | nil => exact hsymm
  | cons e W ih =>
      exact addEdge_symmetric (applyWires w W) ih e.left e.right e.coefficient

/-- Exact multi-edge expansion at every finite port-disjoint interface.  No
planarity or acyclicity assumption occurs.  The theorem is proved by the actual
edge-insertion identity, including within-component insertions. -/
theorem partition_applyWires (w : Nat → Nat → ℚ)
    (hsymm : ∀ a b, w a b = w b a) (V : List Nat) (W : List Wire)
    (hV : V.Nodup) (hports : (ports W).Nodup)
    (hpresent : ∀ x ∈ ports W, x ∈ V) :
    partition (applyWires w W) V = boundaryExpansion w V W := by
  induction W generalizing V with
  | nil => simp [applyWires, boundaryExpansion, deleteWires]
  | cons e W ih =>
      change (e.left :: e.right :: ports W).Nodup at hports
      have hleft := List.nodup_cons.mp hports
      have hright := List.nodup_cons.mp hleft.2
      have hne : e.left ≠ e.right := by
        intro heq
        exact hleft.1 (by simp [heq])
      have hu : e.left ∈ V := hpresent e.left (by simp [ports])
      have hv : e.right ∈ V := hpresent e.right (by simp [ports])
      have htailpresent : ∀ x ∈ ports W, x ∈ V := by
        intro x hx
        exact hpresent x (by change x ∈ e.left :: e.right :: ports W; simp [hx])
      have hdeletepresent : ∀ x ∈ ports W, x ∈ (V.erase e.left).erase e.right := by
        intro x hx
        have hxl : x ≠ e.left := by
          intro heq
          subst x
          exact hleft.1 (by simp [hx])
        have hxr : x ≠ e.right := by
          intro heq
          subst x
          exact hright.1 hx
        simpa only [List.mem_erase_of_ne hxr, List.mem_erase_of_ne hxl] using htailpresent x hx
      rw [applyWires, partition_addEdge (applyWires w W) (applyWires_symmetric w hsymm W)
        e.left e.right e.coefficient V hne hV hu hv]
      rw [ih V hV hright.2 htailpresent,
        ih ((V.erase e.left).erase e.right) ((hV.erase e.left).erase e.right)
          hright.2 hdeletepresent]
      exact (boundaryExpansion_cons w V e W).symm

/-- Independent base blocks factor exactly before wires are added. -/
theorem partition_flatten_of_no_cross (w : Nat → Nat → ℚ) (blocks : List (List Nat))
    (hcross : blocks.Pairwise (fun A B ↦ ∀ a ∈ A, ∀ b ∈ B, w a b = 0)) :
    partition w blocks.flatten = (blocks.map (partition w)).prod := by
  induction blocks with
  | nil => simp [partition]
  | cons A blocks ih =>
      have hp := List.pairwise_cons.mp hcross
      have hzero : ∀ a ∈ A, ∀ b ∈ blocks.flatten, w a b = 0 := by
        intro a ha b hb
        obtain ⟨B, hB, hbB⟩ := List.mem_flatten.mp hb
        exact hp.1 B hB a ha b hbB
      rw [List.flatten_cons, partition_append_of_no_cross w A blocks.flatten hzero,
        ih hp.2]
      simp

/-- On distinct vertices, sequential endpoint erasure is exactly filtering
out all selected wire endpoints. -/
theorem deleteWires_eq_filter (V : List Nat) (W : List Wire) (hV : V.Nodup) :
    deleteWires V W = V.filter (fun x ↦ x ∉ ports W) := by
  induction W generalizing V with
  | nil => simp [deleteWires, ports]
  | cons e W ih =>
      rw [deleteWires, ih _ ((hV.erase e.left).erase e.right),
        (hV.erase e.left).erase_eq_filter, hV.erase_eq_filter,
        List.filter_filter, List.filter_filter]
      apply List.filter_congr
      intro x hx
      by_cases hxl : x = e.left <;> by_cases hxr : x = e.right <;>
        by_cases hxW : x ∈ ports W <;> simp_all [ports]

/-- A deletion term factors into the actual local deletion signatures of the
independent base blocks.  This is derived, rather than assumed as a receiver
or factorization contract. -/
theorem partition_deleted_blocks (w : Nat → Nat → ℚ)
    (blocks : List (List Nat)) (J : List Wire) (hV : blocks.flatten.Nodup)
    (hcross : blocks.Pairwise (fun A B ↦ ∀ a ∈ A, ∀ b ∈ B, w a b = 0)) :
    partition w (deleteWires blocks.flatten J) =
      (blocks.map fun A ↦ partition w (A.filter fun x ↦ x ∉ ports J)).prod := by
  rw [deleteWires_eq_filter _ J hV, List.filter_flatten]
  have hfiltered :
      (blocks.map fun A ↦ A.filter (fun x ↦ x ∉ ports J)).Pairwise
        (fun A B ↦ ∀ a ∈ A, ∀ b ∈ B, w a b = 0) := by
    apply List.pairwise_map.mpr
    apply hcross.imp
    intro A B hAB a ha b hb
    exact hAB a (List.mem_of_mem_filter ha) b (List.mem_of_mem_filter hb)
  rw [partition_flatten_of_no_cross w _ hfiltered, List.map_map]
  rfl

/-- Full finite graph-to-tensor interface theorem.  The left side is the actual
signed weighted matching partition of the graph obtained by adding every wire.
The right side sums products of actual local deletion signatures over all wire
states.  Cycles and signed weights are allowed.  Every port belongs to exactly
one wire, and every base vertex occurs once in the concatenated block lists.

There is no claim that the explicit powerset expansion can be evaluated in
polynomial time.  The theorem establishes exact semantics and composition. -/
theorem partition_assembled_blocks (w : Nat → Nat → ℚ)
    (hsymm : ∀ a b, w a b = w b a) (blocks : List (List Nat)) (W : List Wire)
    (hV : blocks.flatten.Nodup)
    (hcross : blocks.Pairwise (fun A B ↦ ∀ a ∈ A, ∀ b ∈ B, w a b = 0))
    (hports : (ports W).Nodup) (hpresent : ∀ x ∈ ports W, x ∈ blocks.flatten) :
    partition (applyWires w W) blocks.flatten =
      (W.sublists'.map fun J ↦ (J.map Wire.coefficient).prod *
        (blocks.map fun A ↦ partition w (A.filter fun x ↦ x ∉ ports J)).prod).sum := by
  rw [partition_applyWires w hsymm blocks.flatten W hV hports hpresent]
  unfold boundaryExpansion
  congr 1
  apply List.map_congr_left
  intro J hJ
  rw [partition_deleted_blocks w blocks J hV hcross]

end SignedGraphGluing
