import SpectralCertificates.ContextualInteraction
import Mathlib.Data.Nat.Choose.Sum

/-! RR.03. Boolean reconstruction of a protected integer word series by independent occurrences
of listed relations, with a common coefficient theorem for exact and residue observations. -/

namespace SpectralCertificates.ContextualDegree

open ContextualInteraction Matrix
open scoped BigOperators Matrix

variable {α J : Type*} {r : ℕ}

/-- Chronologically append letters of fixed contexts or independent occurrences of a listed
substitution. Distinct occurrences are independent even if their relation labels coincide. -/
inductive Cube (α J : Type*) where
  | empty
  | letter (past : Cube α J) (a : α)
  | slot (past : Cube α J) (j : J)

namespace Cube

def arity : Cube α J → ℕ
  | .empty => 0
  | .letter past _ => past.arity
  | .slot past _ => past.arity + 1

/-- The actual unmarked source word queried at this Boolean vertex. -/
def vertex (left right : J → List α) : Cube α J → Finset ℕ → List α
  | .empty, _ => []
  | .letter past a, S => past.vertex left right S ++ [a]
  | .slot past j, S => past.vertex left right S ++ (if past.arity ∈ S then left j else right j)

/-- At selected positions keep the relation difference. At every other position use the
baseline word, preserving order and all context letters. -/
def mixed (right : J → List α) : Cube α J → Finset ℕ → List (α ⊕ J)
  | .empty, _ => []
  | .letter past a, S => past.mixed right S ++ [.inl a]
  | .slot past j, S => past.mixed right S ++
      (if past.arity ∈ S then [.inr j] else (right j).map Sum.inl)

private theorem mixed_congr (right : J → List α) (q : Cube α J) {S H : Finset ℕ}
    (h : ∀ i < q.arity, i ∈ S ↔ i ∈ H) : q.mixed right S = q.mixed right H := by
  induction q with
  | empty => rfl
  | letter q a ih => simp only [mixed,ih h]
  | slot q j ih =>
    rw [mixed,mixed,ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    simp only [h q.arity (Nat.lt_succ_self _)]

private theorem marks_append (u v : List (α ⊕ J)) :
    Returns.marks (u ++ v) = Returns.marks u + Returns.marks v := by
  induction u with
  | nil => simp [Returns.marks]
  | cons a u ih =>
    cases a <;> simp [Returns.marks,ih,Nat.add_right_comm]

private theorem marks_mixed_aux (right : J → List α) (q : Cube α J) (S : Finset ℕ) :
    Returns.marks (q.mixed right S) = (S ∩ Finset.range q.arity).card := by
  induction q with
  | empty => simp [mixed,arity,Returns.marks]
  | letter q a ih => simp [mixed,arity,marks_append,Returns.marks,ih]
  | slot q j ih =>
    rw [mixed,marks_append,ih,arity,Finset.range_add_one]
    by_cases h : q.arity ∈ S
    · rw [if_pos h,Finset.inter_insert_of_mem h,Finset.card_insert_of_not_mem]
      · rfl
      · simp
    · have no : Returns.marks ((right j).map (Sum.inl : α → α ⊕ J)) = 0 := by
        simpa [Returns.marks] using (Returns.marks_prefix (right j) ([] : List (α ⊕ J)))
      simp [h,no,Finset.inter_insert_of_not_mem]

theorem marks_mixed (right : J → List α) (q : Cube α J) {S : Finset ℕ}
    (h : S ⊆ Finset.range q.arity) : Returns.marks (q.mixed right S) = S.card := by
  rw [marks_mixed_aux,Finset.inter_eq_left.mpr h]

private def extend (q : Cube α J) : α ⊕ J → Cube α J
  | .inl a => q.letter a
  | .inr j => q.slot j

/-- A chronological marked word supplies its own cube; no unrelated assignment is needed. -/
def ofWord (w : List (α ⊕ J)) : Cube α J := w.foldl extend .empty

theorem top_ofWord (right : J → List α) (w : List (α ⊕ J)) :
    (ofWord w).mixed right (Finset.range (ofWord w).arity) = w ∧ (ofWord w).arity = Returns.marks w := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton w a ih =>
    have step : ofWord (w ++ [a]) = extend (ofWord w) a := by simp [ofWord,List.foldl_append]
    rw [step,marks_append]
    cases a with
    | inl a =>
      exact ⟨congrArg (· ++ [Sum.inl a]) ih.1,by simpa [extend,arity,Returns.marks] using ih.2⟩
    | inr j =>
      let q := ofWord w
      have stable : q.mixed right (Finset.range (q.arity+1)) = q.mixed right (Finset.range q.arity) :=
        mixed_congr right q (fun i hi => by simp [hi,Nat.lt_succ_of_lt hi])
      constructor
      · change q.mixed right (Finset.range (q.arity+1)) ++
          (if q.arity ∈ Finset.range (q.arity+1) then [Sum.inr j] else _) = _
        rw [stable,if_pos (Finset.mem_range.mpr (Nat.lt_succ_self _))]
        exact congrArg (· ++ [Sum.inr j]) ih.1
      · simp [extend,arity,ih.2,Returns.marks]

end Cube

/-- The cumulative sum of the interactions supported on subfaces of a Boolean vertex. -/
def zeta {G : Type*} [AddCommMonoid G] (a : Finset ℕ → G) (S : Finset ℕ) : G :=
  ∑ H ∈ S.powerset, a H

/-- The signed Boolean Möbius coefficient at the baseline vertex, including the empty face. -/
def mobius {G : Type*} [AddCommGroup G] (f : Finset ℕ → G) (S : Finset ℕ) : G :=
  ∑ H ∈ S.powerset, ((-1 : ℤ)^(S.card-H.card)) • f H

private theorem zeta_insert {G : Type*} [AddCommMonoid G] (a : Finset ℕ → G) (i : ℕ)
    (S : Finset ℕ) (hi : i ∉ S) :
    zeta a (insert i S) = zeta a S + zeta (fun H => a (insert i H)) S := by
  exact Finset.sum_powerset_insert hi _

private theorem mobius_insert {G : Type*} [AddCommGroup G] (f : Finset ℕ → G) (i : ℕ)
    (S : Finset ℕ) (hi : i ∉ S) :
    mobius f (insert i S) = mobius (fun H => f (insert i H) - f H) S := by
  unfold mobius
  rw [Finset.sum_powerset_insert hi,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro H hH
  have sub := Finset.mem_powerset.mp hH
  have no : i ∉ H := fun h => hi (sub h)
  have hc := Finset.card_le_card sub
  rw [Finset.card_insert_of_not_mem hi,Finset.card_insert_of_not_mem no]
  have hsub : S.card+1-H.card = (S.card-H.card)+1 := by omega
  rw [hsub,pow_succ,smul_sub]
  simp [sub_eq_add_neg,add_comm]

private theorem mobius_congr {G : Type*} [AddCommGroup G] {f g : Finset ℕ → G} (S : Finset ℕ)
    (h : ∀ H ⊆ S, f H = g H) : mobius f S = mobius g S :=
  Finset.sum_congr rfl (fun H hH => congrArg _ (h H (Finset.mem_powerset.mp hH)))

theorem mobius_zeta {G : Type*} [AddCommGroup G] (a : Finset ℕ → G) (S : Finset ℕ) :
    mobius (zeta a) S = a S := by
  induction S using Finset.induction_on generalizing a with
  | empty => simp [mobius,zeta]
  | @insert i S hi ih =>
    rw [mobius_insert _ _ _ hi,← ih (fun H => a (insert i H))]
    apply mobius_congr
    intro H hH
    rw [zeta_insert _ _ _ (fun h => hi (hH h)),add_sub_cancel_left]

private theorem zeta_mobius {G : Type*} [AddCommGroup G] (f : Finset ℕ → G) (S : Finset ℕ) :
    zeta (mobius f) S = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [zeta,mobius]
  | @insert i S hi ih =>
    rw [zeta_insert _ _ _ hi,ih]
    have next : zeta (fun H => mobius f (insert i H)) S =
        zeta (mobius (fun H => f (insert i H) - f H)) S :=
      Finset.sum_congr rfl fun H hH => mobius_insert f i H (fun h => hi (Finset.mem_powerset.mp hH h))
    rw [next,ih]
    abel

private def physical (T : α → Mat r) (left right : J → List α) (q : Cube α J) (S : Finset ℕ) :
    Mat r := Returns.wordValue T (q.vertex left right S)

private def mixedMatrix (T : α → Mat r) (left right : J → List α) (q : Cube α J) (S : Finset ℕ) :
    Mat r := markedValue T left right (q.mixed right S)

private theorem mixed_slot (T : α → Mat r) (left right : J → List α) (q : Cube α J)
    (j : J) (S : Finset ℕ) : mixedMatrix T left right (q.slot j) S =
      mixedMatrix T left right q S * (if q.arity ∈ S then defect T left right j
        else Returns.wordValue T (right j)) := by
  by_cases h : q.arity ∈ S <;>
    simp [mixedMatrix,Cube.mixed,markedValue,Returns.wordValue,h,List.map_map,Function.comp_def]

/-- The actual substitution product is the ordered, noncommutative expansion over all selected
subsets of the active coordinates. Matrix multiplication is never permuted. -/
private theorem matrix_expansion (T : α → Mat r) (left right : J → List α) (q : Cube α J)
    (S : Finset ℕ) : physical T left right q S =
      zeta (mixedMatrix T left right q) (S ∩ Finset.range q.arity) := by
  induction q with
  | empty => simp [physical,Cube.vertex,Cube.arity,zeta,mixedMatrix,Cube.mixed,markedValue,Returns.wordValue]
  | letter q a ih =>
    have phys : physical T left right (q.letter a) S = physical T left right q S * T a := by
      simp [physical,Cube.vertex,Returns.wordValue]
    rw [phys,ih]
    unfold zeta
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro H _
    simp [mixedMatrix,markedValue,Returns.wordValue,Cube.mixed]
  | slot q j ih =>
    let H := S ∩ Finset.range q.arity
    have no : q.arity ∉ H := by simp [H]
    have phys : physical T left right (q.slot j) S = physical T left right q S *
        (if q.arity ∈ S then Returns.wordValue T (left j) else Returns.wordValue T (right j)) := by
      by_cases hit : q.arity ∈ S <;> simp [physical,Cube.vertex,Returns.wordValue,hit]
    have low : zeta (mixedMatrix T left right (q.slot j)) H =
        zeta (mixedMatrix T left right q) H * Returns.wordValue T (right j) := by
      unfold zeta
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A hA
      have na : q.arity ∉ A := fun ha => no ((Finset.mem_powerset.mp hA) ha)
      simp [mixed_slot,na]
    have high : zeta (fun A => mixedMatrix T left right (q.slot j) (insert q.arity A)) H =
        zeta (mixedMatrix T left right q) H * defect T left right j := by
      unfold zeta
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A _
      change mixedMatrix T left right (q.slot j) (insert q.arity A) = _
      rw [mixed_slot,if_pos (Finset.mem_insert_self _ _)]
      have stable : q.mixed right (insert q.arity A) = q.mixed right A :=
        Cube.mixed_congr right q (fun i hi => by simp [hi.ne])
      simp only [mixedMatrix,stable]
    rw [phys,ih,Cube.arity,Finset.range_add_one]
    by_cases h : q.arity ∈ S
    · rw [if_pos h,Finset.inter_insert_of_mem h,zeta_insert _ _ H no,low,high,← mul_add]
      congr 1
      unfold defect Returns.wordValue
      abel
    · rw [if_neg h,Finset.inter_insert_of_not_mem h,low]

private def pairing (c b : Fin r → ℤ) : Mat r →+ ℤ where
  toFun M := (c ᵥ* M) ⬝ᵥ b
  map_zero' := by simp
  map_add' A B := by rw [Matrix.vecMul_add,add_dotProduct]

/-- Scalar evaluation of an actual substituted word, followed by exact or modular reduction. -/
def query {R : Type*} [Ring R] (output : ℤ →+* R) (T : α → Mat r) (left right : J → List α)
    (c b : Fin r → ℤ) (q : Cube α J) (S : Finset ℕ) : R :=
  output ((c ᵥ* Returns.wordValue T (q.vertex left right S)) ⬝ᵥ b)

/-- For a legal face, the source output is the zeta sum of its marked-word interactions. -/
theorem query_expansion {R : Type*} [Ring R] (output : ℤ →+* R) (T : α → Mat r)
    (left right : J → List α) (c b : Fin r → ℤ) (q : Cube α J) {S : Finset ℕ}
    (h : S ⊆ Finset.range q.arity) : query output T left right c b q S =
      zeta (fun H => output (observation T left right c b (q.mixed right H))) S := by
  let p := output.toAddMonoidHom.comp (pairing c b)
  change p (physical T left right q S) = _
  rw [matrix_expansion,Finset.inter_eq_left.mpr h,zeta,map_sum]
  rfl

/-- The signed sum of actual Boolean vertices is exactly the chronological mixed word with
the listed defects at I and the baseline relation words at every unselected occurrence. -/
theorem mobius_mixed {R : Type*} [Ring R] (output : ℤ →+* R) (T : α → Mat r)
    (left right : J → List α) (c b : Fin r → ℤ) (q : Cube α J) {I : Finset ℕ}
    (h : I ⊆ Finset.range q.arity) :
    mobius (query output T left right c b q) I =
      output (observation T left right c b (q.mixed right I)) := by
  rw [← mobius_zeta (fun H => output (observation T left right c b (q.mixed right H))) I]
  apply mobius_congr
  exact fun H hH => query_expansion output T left right c b q (hH.trans h)

/-- Truncate the signed subset expansion using only queries in faces of size at most K. -/
def reconstruct {G : Type*} [AddCommGroup G] (K : ℕ) (f : Finset ℕ → G) (S : Finset ℕ) : G :=
  zeta (fun H => if H.card ≤ K then mobius f H else 0) S

private theorem mobius_reconstruct {G : Type*} [AddCommGroup G] (K : ℕ)
    (f : Finset ℕ → G) (S : Finset ℕ) :
    mobius (reconstruct K f) S = if S.card ≤ K then mobius f S else 0 := mobius_zeta _ _

theorem reconstruct_low_queries {G : Type*} [AddCommGroup G] {f g : Finset ℕ → G}
    (K : ℕ) (S : Finset ℕ) (same : ∀ H ⊆ S, H.card ≤ K → f H = g H) :
    reconstruct K f S = reconstruct K g S := by
  unfold reconstruct zeta
  apply Finset.sum_congr rfl
  intro H hH
  dsimp only
  split_ifs with size
  · exact mobius_congr H (fun A hA => same A (hA.trans (Finset.mem_powerset.mp hH))
      ((Finset.card_le_card hA).trans size))
  · rfl

/-- Omitting just the full face misses exactly its signed Möbius coefficient at the top vertex. -/
theorem top_error {G : Type*} [AddCommGroup G] (f : Finset ℕ → G) (S : Finset ℕ)
    (h : S.Nonempty) : f S - reconstruct (S.card-1) f S = mobius f S := by
  have hp := Finset.card_pos.mpr h
  conv_lhs => lhs; rw [← zeta_mobius f S]
  unfold reconstruct zeta
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single S]
  · simp [show ¬S.card ≤ S.card-1 by omega]
  · intro H hH hne
    have less := Finset.card_lt_card (lt_of_le_of_ne (Finset.mem_powerset.mp hH) hne)
    simp [show H.card ≤ S.card-1 by omega]
  · simp

private theorem reconstruct_zero {G : Type*} [AddCommGroup G] (f : Finset ℕ → G) (S : Finset ℕ) :
    reconstruct 0 f S = f ∅ := by
  unfold reconstruct zeta
  rw [Finset.sum_eq_single ∅]
  · simp [mobius]
  · intro H _ hne
    simp [hne]
  · simp

/-- The number of distinct small-face queries in the stated reconstruction algorithm. -/
theorem query_count (N K : ℕ) :
    (((Finset.range N).powerset).filter fun H => H.card ≤ K).card =
      ∑ j ∈ Finset.range (min K N + 1), N.choose j := by
  let s := ((Finset.range N).powerset).filter (fun H => H.card ≤ K)
  have hmap : Set.MapsTo Finset.card (s : Set (Finset ℕ)) (Finset.range (min K N + 1)) := by
    intro H hH
    obtain ⟨sub,hk⟩ := Finset.mem_filter.mp hH
    have hn := Finset.card_le_card (Finset.mem_powerset.mp sub)
    simpa only [Finset.mem_coe,Finset.mem_range,Nat.lt_succ_iff] using le_min hk
      (by simpa only [Finset.card_range] using hn)
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro j hj
  have jK : j ≤ K := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans (min_le_left _ _)
  have fib : {H ∈ s | H.card = j} = (Finset.range N).powersetCard j := by
    ext H
    simp only [s,Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ jK⟩,h.2⟩⟩
  rw [fib,Finset.card_powersetCard,Finset.card_range]

section Degree

variable {R : Type*} [Ring R] (output : ℤ →+* R) (T : α → Mat r) (left right : J → List α)
  (c b : Fin r → ℤ)

/-- A bound quantifies over every actual marked source word in every independent context. -/
def DegreeAtMost (K : ℕ) : Prop := ∀ w, K < Returns.marks w →
  output (observation T left right c b w) = 0

/-- Each marked observation is the top coefficient of an actual cube with exactly as many
independent positions as the word has marks. -/
theorem actual_top (w : List (α ⊕ J)) :
    ∃ q : Cube α J, q.arity = Returns.marks w ∧
      mobius (query output T left right c b q) (Finset.range q.arity) =
        output (observation T left right c b w) := by
  let q := Cube.ofWord w
  obtain ⟨hword,hcard⟩ := Cube.top_ofWord right w
  refine ⟨q,hcard,?_⟩
  rw [mobius_mixed _ _ _ _ _ _ _ (Finset.Subset.refl _)]
  exact congrArg (fun t => output (observation T left right c b t)) hword

theorem bounded_degree_iff_cubes (K : ℕ) :
    DegreeAtMost output T left right c b K ↔
      ∀ (q : Cube α J) (I : Finset ℕ), I ⊆ Finset.range q.arity → K < I.card →
        mobius (query output T left right c b q) I = 0 := by
  constructor
  · intro h q I hi hK
    rw [mobius_mixed _ _ _ _ _ _ _ hi]
    exact h _ (by simpa [Cube.marks_mixed right q hi] using hK)
  · intro h w hw
    obtain ⟨q,hsize,hq⟩ := actual_top output T left right c b w
    rw [← hq]
    exact h q _ (Finset.Subset.refl _) (by simpa [hsize] using hw)

theorem bounded_degree_iff_reconstruction (K : ℕ) :
    DegreeAtMost output T left right c b K ↔
      ∀ (q : Cube α J) (S : Finset ℕ), S ⊆ Finset.range q.arity →
        query output T left right c b q S = reconstruct K (query output T left right c b q) S := by
  rw [bounded_degree_iff_cubes]
  constructor
  · intro hz q S hs
    rw [query_expansion _ _ _ _ _ _ _ hs]
    unfold reconstruct zeta
    apply Finset.sum_congr rfl
    intro I hi
    dsimp only
    have dom := (Finset.mem_powerset.mp hi).trans hs
    rw [← mobius_mixed output T left right c b q dom]
    split_ifs with hle
    · rfl
    · exact hz q I dom (lt_of_not_ge hle)
  · intro hr q I hi hK
    rw [mobius_congr I (fun H hH => hr q H (hH.trans hi)),mobius_reconstruct]
    exact if_neg (not_le_of_gt hK)

/-- The explicit low-query formula, including the sum over H⊆I and its Möbius signs. -/
theorem finite_reconstruction (K : ℕ) (degree : DegreeAtMost output T left right c b K)
    (q : Cube α J) {S : Finset ℕ} (hs : S ⊆ Finset.range q.arity) :
    query output T left right c b q S =
      ∑ I ∈ S.powerset.filter (fun I => I.card ≤ K),
        ∑ H ∈ I.powerset, ((-1 : ℤ)^(I.card-H.card)) • query output T left right c b q H := by
  rw [(bounded_degree_iff_reconstruction output T left right c b K).mp degree q S hs]
  exact (Finset.sum_filter _ _).symm

/-- A nonzero k-marked source product gives an actual k-cube on which each lower degree
truncation fails at some vertex. This concerns this expansion and its uniform degree. -/
theorem sharp_marked_witness {k : ℕ} (w : List (α ⊕ J)) (hk : Returns.marks w = k)
    (hn : output (observation T left right c b w) ≠ 0) :
    ∃ q : Cube α J, q.arity = k ∧
      mobius (query output T left right c b q) (Finset.range q.arity) ≠ 0 ∧
      ∀ K < k, ∃ H ⊆ Finset.range q.arity, query output T left right c b q H ≠
        reconstruct K (query output T left right c b q) H := by
  obtain ⟨q,hsize,hq⟩ := actual_top output T left right c b w
  refine ⟨q,hsize.trans hk,hq.trans_ne hn,?_⟩
  intro K hsmall
  by_contra! all
  have h := mobius_congr (Finset.range q.arity) all
  rw [mobius_reconstruct,if_neg (by simpa [hsize,hk] using (not_le_of_gt hsmall))] at h
  exact hn (hq.symm.trans h)

/-- Degree −1 is the identically zero series. Testing every order-zero (ordinary word)
observation suffices, because all higher observations are signed sums of those actual values. -/
theorem all_zero_iff_order_zero :
    (∀ w, output (observation T left right c b w) = 0) ↔
      ∀ w, Returns.marks w = 0 → output (observation T left right c b w) = 0 := by
  refine ⟨fun all w _ => all w,?_⟩
  intro onlyZero w
  have van (u : List α) : output ((c ᵥ* Returns.wordValue T u) ⬝ᵥ b) = 0 := by
    have h := onlyZero (u.map Sum.inl)
      (by simpa [Returns.marks] using Returns.marks_prefix u ([] : List (α ⊕ J)))
    simpa [observation,markedValue,Returns.wordValue,List.map_map,Function.comp_def] using h
  obtain ⟨q,_,hq⟩ := actual_top output T left right c b w
  rw [← hq]
  simp [mobius,query,van]

/-- Degree at most zero is exactly the independence of the protected output from all switches. -/
theorem degree_zero_iff_constant_cubes :
    DegreeAtMost output T left right c b 0 ↔
      ∀ (q : Cube α J) (S : Finset ℕ), S ⊆ Finset.range q.arity →
        query output T left right c b q S = query output T left right c b q ∅ := by
  simp only [bounded_degree_iff_reconstruction,reconstruct_zero]

/-- In the infinite-degree case every fixed cutoff fails on some actual cube and vertex. -/
theorem unbounded_degree_iff :
    (∀ K, ¬DegreeAtMost output T left right c b K) ↔
      ∀ K, ∃ (q : Cube α J) (S : Finset ℕ), S ⊆ Finset.range q.arity ∧
        query output T left right c b q S ≠ reconstruct K (query output T left right c b q) S := by
  classical
  simp only [bounded_degree_iff_reconstruction,not_forall,_root_.not_imp,exists_prop]

/-- Embed an actual number of marked occurrences between the separate −1 and infinity cases. -/
def finiteOrder (k : ℕ) : WithBot (WithTop ℕ) := ((k : WithTop ℕ) : WithBot (WithTop ℕ))

/-- The exact degree is the supremum of the realized nonzero orders. Its bottom element means
the identically zero series and its top element means that nonzero orders are unbounded. -/
noncomputable def interactionDegree : WithBot (WithTop ℕ) :=
  sSup {x | ∃ w, output (observation T left right c b w) ≠ 0 ∧ x = finiteOrder (Returns.marks w)}

theorem degree_le_finite_iff (K : ℕ) :
    interactionDegree output T left right c b ≤ finiteOrder K ↔ DegreeAtMost output T left right c b K := by
  rw [interactionDegree,sSup_le_iff]
  constructor
  · intro h w hw
    by_contra nonzero
    have hl := h _ ⟨w,nonzero,rfl⟩
    exact (not_le_of_gt hw) (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hl))
  · rintro h _ ⟨w,nonzero,rfl⟩
    apply WithBot.coe_le_coe.mpr
    apply WithTop.coe_le_coe.mpr
    by_contra! tooMany
    exact nonzero (h w tooMany)

theorem degree_eq_bottom_iff :
    interactionDegree output T left right c b = ⊥ ↔ ∀ w, output (observation T left right c b w) = 0 := by
  rw [← le_bot_iff,interactionDegree,sSup_le_iff]
  constructor
  · intro h w
    by_contra nonzero
    exact WithBot.coe_ne_bot (le_bot_iff.mp (h _ ⟨w,nonzero,rfl⟩))
  · rintro h _ ⟨w,nonzero,rfl⟩
    exact (nonzero (h w)).elim

theorem degree_eq_finite_iff (k : ℕ) :
    interactionDegree output T left right c b = finiteOrder k ↔
      DegreeAtMost output T left right c b k ∧
        ∃ w, Returns.marks w = k ∧ output (observation T left right c b w) ≠ 0 := by
  constructor
  · intro e
    have bound := (degree_le_finite_iff output T left right c b k).mp e.le
    refine ⟨bound,?_⟩
    by_contra! none
    cases k with
    | zero =>
      have zero : ∀ w, output (observation T left right c b w) = 0 := by
        intro w
        rcases Nat.eq_zero_or_pos (Returns.marks w) with h | h
        · exact none w h
        · exact bound w h
      exact WithBot.coe_ne_bot (e.symm.trans ((degree_eq_bottom_iff _ _ _ _ _ _).mpr zero))
    | succ t =>
      have prev : DegreeAtMost output T left right c b t := by
        intro w hw
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hw) with h | h
        · exact none w h.symm
        · exact bound w h
      have lt := (degree_le_finite_iff output T left right c b t).mpr prev
      rw [e] at lt
      exact (Nat.not_succ_le_self t) (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp lt))
  · rintro ⟨bound,w,hw,nonzero⟩
    apply le_antisymm ((degree_le_finite_iff _ _ _ _ _ _ _).mpr bound)
    rw [← hw]
    exact le_sSup ⟨w,nonzero,rfl⟩

theorem degree_eq_infinity_iff :
    interactionDegree output T left right c b = ⊤ ↔ ∀ K, ¬DegreeAtMost output T left right c b K := by
  simp only [← degree_le_finite_iff]
  constructor
  · intro h K
    rw [h]
    exact not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top K))
  · intro h
    by_contra notTop
    let d := interactionDegree output T left right c b
    by_cases bottom : d = ⊥
    · exact h 0 (bottom.le.trans bot_le)
    obtain ⟨z,hz⟩ := WithBot.ne_bot_iff_exists.mp bottom
    have nz : z ≠ ⊤ := by
      intro ht
      exact notTop (by simpa [ht] using hz.symm)
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp nz
    exact h k (hz.symm.le.trans_eq (congrArg (fun x : WithTop ℕ => (x : WithBot (WithTop ℕ))) hk.symm))

end Degree

section Residues

variable (T : α → Mat r) (left right : J → List α) (c b : Fin r → ℤ)

/-- The first omitted observable ideal suffices for a uniform modular reconstruction cutoff.
This holds for every positive modulus and also for the exact-model convention ZMod 0. -/
theorem cutoff_iff_next_gcd (m K : ℕ) :
    DegreeAtMost (Int.castRingHom (ZMod m)) T left right c b K ↔
      m ∣ mixedGCD T left right c b (K+1) := by
  constructor
  · intro h
    apply (mixed_modulus T left right c b (K+1) m).mpr
    intro w hw
    exact h w (by omega)
  · intro h w hw
    exact (mixed_modulus T left right c b _ m).mp
      (h.trans (gcd_chain T left right c b (Nat.succ_le_of_lt hw))) w rfl

/-- The exceptional degree −1 is detected by the ordinary-word gcd alone. -/
theorem zero_series_iff_gcd (m : ℕ) :
    (∀ w, (observation T left right c b w : ZMod m) = 0) ↔
      m ∣ mixedGCD T left right c b 0 :=
  (all_zero_iff_order_zero (Int.castRingHom (ZMod m)) T left right c b).trans
    (mixed_modulus T left right c b 0 m).symm

/-- Consecutive observable gcds give the exact finite degree, witnessed by a nonzero top
coefficient of one actual k-cube, while every larger cube admits degree-k reconstruction. -/
theorem exact_modular_degree (m k : ℕ) :
    (¬m ∣ mixedGCD T left right c b k) ∧ m ∣ mixedGCD T left right c b (k+1) ↔
      DegreeAtMost (Int.castRingHom (ZMod m)) T left right c b k ∧
        ∃ q : Cube α J, q.arity = k ∧
          mobius (query (Int.castRingHom (ZMod m)) T left right c b q) (Finset.range q.arity) ≠ 0 := by
  constructor
  · rintro ⟨undiv,div⟩
    refine ⟨(cutoff_iff_next_gcd T left right c b m k).mpr div,?_⟩
    have ex : ∃ w, Returns.marks w = k ∧ (observation T left right c b w : ZMod m) ≠ 0 := by
      by_contra! h
      exact undiv ((mixed_modulus T left right c b k m).mpr h)
    obtain ⟨w,hw,hn⟩ := ex
    obtain ⟨q,hsize,hm⟩ := actual_top (Int.castRingHom (ZMod m)) T left right c b w
    exact ⟨q,hsize.trans hw,hm.trans_ne hn⟩
  · rintro ⟨bound,q,hsize,nonzero⟩
    refine ⟨?_,(cutoff_iff_next_gcd T left right c b m k).mp bound⟩
    intro divides
    apply nonzero
    rw [mobius_mixed _ _ _ _ _ _ _ (Finset.Subset.refl _)]
    exact (mixed_modulus T left right c b k m).mp divides _ (by
      rw [Cube.marks_mixed _ _ (Finset.Subset.refl _),Finset.card_range,hsize])

/-- Absence of a finite degree is equivalent to nonvanishing in every observable order. -/
theorem infinite_modular_degree (m : ℕ) :
    (∀ K, ¬DegreeAtMost (Int.castRingHom (ZMod m)) T left right c b K) ↔
      ∀ k, ¬m ∣ mixedGCD T left right c b k := by
  simp only [cutoff_iff_next_gcd]
  exact ⟨fun h k hk => h k (hk.trans (gcd_chain T left right c b (Nat.le_succ k))),
    fun h K => h (K+1)⟩

/-- The complete −1 / finite / infinity classification of the single degree value at modulus m. -/
theorem modular_degree_values (m : ℕ) :
    let d := interactionDegree (Int.castRingHom (ZMod m)) T left right c b
    let g := mixedGCD T left right c b
    (d = ⊥ ↔ m ∣ g 0) ∧
      (∀ k, d = finiteOrder k ↔ (¬m ∣ g k) ∧ m ∣ g (k+1)) ∧
      (d = ⊤ ↔ ∀ k, ¬m ∣ g k) := by
  dsimp only
  refine ⟨(degree_eq_bottom_iff _ _ _ _ _ _).trans (zero_series_iff_gcd _ _ _ _ _ _),?_,
    (degree_eq_infinity_iff _ _ _ _ _ _).trans (infinite_modular_degree _ _ _ _ _ _)⟩
  intro k
  rw [degree_eq_finite_iff,cutoff_iff_next_gcd,and_comm]
  apply and_congr_left'
  rw [mixed_modulus]
  push_neg
  rfl

end Residues

/-- A concrete scalar family separates uniform interaction degree from unrestricted query
complexity. One optional block multiplies by two or by one; its unknown amplitude is observed
at the empty vertex. -/
private def doubleLetter (_ : Unit) : Mat 1 := (2 : ℤ) • (1 : Mat 1)
private def chosen (_ : Unit) : List Unit := [()]
private def base (_ : Unit) : List Unit := []
private def repeatCube : ℕ → Cube Unit Unit
  | 0 => .empty
  | n+1 => (repeatCube n).slot ()

private theorem repeat_arity (n : ℕ) : (repeatCube n).arity = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatCube,Cube.arity,ih]

private theorem repeated_matrix (n : ℕ) (H : Finset ℕ) :
    mixedMatrix doubleLetter chosen base (repeatCube n) H = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatCube,mixed_slot,ih,one_mul]
    have d : defect doubleLetter chosen base () = 1 := by
      simp [defect,doubleLetter,chosen,base,two_smul]
    by_cases h : (repeatCube n).arity ∈ H <;> simp [h,d,Returns.wordValue,base]

private theorem repeated_value (n : ℕ) (A : ℤ) (H : Finset ℕ) :
    observation doubleLetter chosen base ![A] ![1] ((repeatCube n).mixed base H) = A := by
  change ((![A] : Fin 1 → ℤ) ᵥ* mixedMatrix doubleLetter chosen base (repeatCube n) H) ⬝ᵥ ![1] = A
  rw [repeated_matrix,Matrix.vecMul_one]
  simp [dotProduct,Fin.sum_univ_one]

/-- For every amplitude and dimension, the value at the empty vertex determines every answer.
At amplitude one the same family has a nonzero top coefficient in every dimension. -/
theorem one_query_with_unbounded_degree (n : ℕ) (A : ℤ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range n) :
    let f := query (RingHom.id ℤ) doubleLetter chosen base ![A] ![1] (repeatCube n)
    f S = (2 : ℤ)^S.card * f ∅ ∧ mobius f (Finset.range n) = A ∧
      (A ≠ 0 → ∀ K, ¬DegreeAtMost (RingHom.id ℤ) doubleLetter chosen base ![A] ![1] K) := by
  let f := query (RingHom.id ℤ) doubleLetter chosen base ![A] ![1] (repeatCube n)
  have val (H : Finset ℕ) (h : H ⊆ Finset.range n) : f H = (2 : ℤ)^H.card * A := by
    rw [show f H = _ from query_expansion (RingHom.id ℤ) doubleLetter chosen base
      ![A] ![1] (repeatCube n) (by simpa [repeat_arity] using h)]
    simp [zeta,repeated_value]
  constructor
  · change f S = (2 : ℤ)^S.card * f ∅
    rw [val S hS,val ∅ (Finset.empty_subset _)]
    simp
  · constructor
    · rw [mobius_mixed _ _ _ _ _ _ _ (by simp [repeat_arity])]
      exact repeated_value n A _
    · intro nonzero K bound
      have vanished := (bounded_degree_iff_cubes _ _ _ _ _ _ K).mp bound
        (repeatCube (K+1)) (Finset.range (K+1)) (by simp [repeat_arity]) (by simp)
      rw [mobius_mixed _ _ _ _ _ _ _ (by simp [repeat_arity]),repeated_value] at vanished
      exact nonzero vanished

/-- Two arbitrary-rank integer realizations agree on every marked observation if and only if
they agree on every ordinary word. The identical Boolean cube uses the same relation words on both. -/
theorem ordinary_eq_iff_marked_eq {α J R : Type*} [Ring R] {r s : ℕ} (output : ℤ →+* R)
    (T : α → Mat r) (T' : α → Mat s) (left right : J → List α)
    (c b : Fin r → ℤ) (c' b' : Fin s → ℤ) :
    (∀ u : List α, output ((c ᵥ* Returns.wordValue T u) ⬝ᵥ b) =
      output ((c' ᵥ* Returns.wordValue T' u) ⬝ᵥ b')) ↔
      ∀ w : List (α ⊕ J), output (observation T left right c b w) =
        output (observation T' left right c' b' w) := by
  constructor
  · intro ordinary w
    let q := Cube.ofWord w
    have eqs : query output T left right c b q = query output T' left right c' b' q :=
      funext (fun H => ordinary (q.vertex left right H))
    have h := congrArg (fun f => mobius f (Finset.range q.arity)) eqs
    change mobius _ _ = mobius _ _ at h
    rw [mobius_mixed _ _ _ _ _ _ _ (Finset.Subset.refl _),
      mobius_mixed _ _ _ _ _ _ _ (Finset.Subset.refl _)] at h
    simpa only [q,(Cube.top_ofWord right w).1] using h
  · intro marked u
    simpa [observation,markedValue,Returns.wordValue,List.map_map,Function.comp_def] using
      marked (u.map Sum.inl)

section Commutators

variable [LinearOrder α]

/-- No fixed context between two marks contains an adjacent inversion. -/
def SortedRuns (w : List (α ⊕ J)) : Prop := ∀ (p s : List (α ⊕ J)) (a b : α),
  w = p ++ .inl a :: .inl b :: s → a ≤ b

/-- Expand a mark to its original (unswapped) left word when counting its letters. -/
def originalLetters (left : J → List α) (w : List (α ⊕ J)) : List α :=
  w.flatMap (Sum.elim (fun a => [a]) left)

private theorem pairwise_of_adjacent (u : List α)
    (h : ∀ (p s : List α) (a b : α), u = p ++ a::b::s → a ≤ b) : u.Pairwise (· ≤ ·) := by
  induction u with
  | nil => simp
  | cons a tail ih =>
    have sorted := ih (fun p s x y hp => h (a::p) s x y (congrArg (List.cons a) hp))
    cases tail with
    | nil => simp
    | cons b t =>
      have hab := h [] t a b rfl
      refine List.pairwise_cons.mpr ⟨?_,sorted⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hab
      · exact hab.trans ((List.pairwise_cons.mp sorted).1 y hy)

/-- Every contiguous run of unmarked letters in a normal expression is globally sorted. -/
theorem sorted_context_block {w : List (α ⊕ J)} (h : SortedRuns w) (p s : List (α ⊕ J))
    (u : List α) (he : w = p ++ u.map Sum.inl ++ s) : u.Pairwise (· ≤ ·) := by
  apply pairwise_of_adjacent
  rintro q t a b rfl
  exact h (p ++ q.map Sum.inl) (t.map Sum.inl ++ s) a b (by
    simpa [List.map_append,List.append_assoc] using he)

private def inverted : α ⊕ J → α ⊕ J → Bool
  | .inl a,.inl b => decide (b<a)
  | _,_ => false

private def inversions : List (α ⊕ J) → ℕ
  | [] => 0
  | a::t => t.countP (inverted a) + inversions t

private theorem swap_inversions (p s : List (α ⊕ J)) (a b : α) (h : b<a) :
    inversions (p ++ .inl a :: .inl b :: s) =
      inversions (p ++ .inl b :: .inl a :: s) + 1 := by
  induction p with
  | nil =>
    simp only [List.nil_append,inversions,List.countP_cons,inverted,decide_eq_true h,
      decide_eq_false (not_lt_of_ge h.le)]
    simp only [Bool.false_eq_true,if_false,if_true]
    omega
  | cons z p ih =>
    simp only [List.cons_append,inversions,List.countP_append,List.countP_cons]
    omega

private def permitted (A : Set α) (left right : J → List α) : α ⊕ J → Prop
  | .inl a => a ∈ A
  | .inr j => ∃ a ∈ A, ∃ b ∈ A, b<a ∧ left j=[a,b] ∧ right j=[b,a]

omit [LinearOrder α] in
private theorem swap_identity (T : α → Mat r) (left right : J → List α) (p s : List (α ⊕ J))
    (a b : α) (j : J) (hu : left j=[a,b]) (hv : right j=[b,a]) :
    markedValue T left right (p ++ .inl a :: .inl b :: s) =
      markedValue T left right (p ++ .inl b :: .inl a :: s) +
        markedValue T left right (p ++ .inr j :: s) := by
  simp [markedValue,Returns.wordValue,defect,hu,hv,mul_sub,sub_mul,mul_assoc]

private theorem sorted_expansion_aux (T : α → Mat r) (left right : J → List α) (A : Set α)
    (available : ∀ a ∈ A, ∀ b ∈ A, b<a → ∃ j, left j=[a,b] ∧ right j=[b,a])
    (w : List (α ⊕ J)) (lawful : ∀ z∈w, permitted A left right z) :
    ∃ L : List (List (α ⊕ J)), (∀ z∈L, SortedRuns z ∧
      (originalLetters left z).Perm (originalLetters left w) ∧ ∀ x∈z, permitted A left right x) ∧
      markedValue T left right w = (L.map (markedValue T left right)).sum := by
  classical
  generalize hn : w.length = N
  induction N using Nat.strong_induction_on generalizing w with
  | h N shorter =>
    generalize hI : inversions w = I
    induction I using Nat.strong_induction_on generalizing w with
    | h I lower =>
      by_cases sorted : SortedRuns w
      · exact ⟨[w],by simpa using And.intro sorted lawful,by simp⟩
      · simp only [SortedRuns,not_forall,_root_.not_imp,not_le] at sorted
        obtain ⟨p,s,a,b,he,hba⟩ := sorted
        subst w
        let old := p ++ Sum.inl a :: Sum.inl b :: s
        let swapped := p ++ Sum.inl b :: Sum.inl a :: s
        have ha : a ∈ A := lawful (.inl a) (by simp)
        have hb : b ∈ A := lawful (.inl b) (by simp)
        obtain ⟨j,hleft,hright⟩ := available a ha b hb hba
        let marked := p ++ Sum.inr j :: s
        have permSwap : (originalLetters left swapped).Perm (originalLetters left old) := by
          simp only [originalLetters,swapped,old,List.flatMap_append,List.flatMap_cons,
            Sum.elim_inl,List.cons_append,List.nil_append]
          exact (List.Perm.swap _ _ _).append_left _
        have eqMark : originalLetters left marked = originalLetters left old := by
          simp [originalLetters,marked,old,hleft]
        have legalSwap : ∀ z∈swapped, permitted A left right z := by
          intro z hz
          apply lawful z
          simp only [swapped,List.mem_append,List.mem_cons] at hz ⊢
          tauto
        have legalMark : ∀ z∈marked, permitted A left right z := by
          intro z hz
          rcases List.mem_append.mp hz with hp|hq
          · exact lawful z (List.mem_append_left _ hp)
          · rcases List.mem_cons.mp hq with rfl|hs
            · exact ⟨a,ha,b,hb,hba,hleft,hright⟩
            · exact lawful z (by simp [hs])
        have sameLen : swapped.length = N := by simpa [swapped] using hn
        have lessLen : marked.length < N := by simp [marked] at hn ⊢; omega
        have fewer : inversions swapped < I := by
          have h := swap_inversions p s a b hba
          dsimp [swapped]
          omega
        obtain ⟨U,hU,eU⟩ := lower _ fewer swapped legalSwap sameLen rfl
        obtain ⟨V,hV,eV⟩ := shorter _ lessLen marked legalMark rfl
        refine ⟨U++V,?_,?_⟩
        · intro z hz
          rcases List.mem_append.mp hz with h|h
          · obtain ⟨ok,perm,allowed⟩ := hU z h
            exact ⟨ok,perm.trans permSwap,allowed⟩
          · obtain ⟨ok,perm,allowed⟩ := hV z h
            exact ⟨ok,by simpa only [eqMark] using perm,allowed⟩
        · rw [List.map_append,List.sum_append,← eU,← eV]
          exact swap_identity T left right p s a b j hleft hright

/-- At the matrix level every ordinary word is a finite sum of sorted runs separated by
actual listed commutators. Repetitions in the sum retain the exact integer multiplicities. -/
theorem sorted_matrix_expansion (T : α → Mat r) (left right : J → List α) (u : List α)
    (available : ∀ a ∈ u, ∀ b ∈ u, b<a → ∃ j, left j=[a,b] ∧ right j=[b,a]) :
    ∃ L : List (List (α ⊕ J)),
      (∀ w∈L, SortedRuns w ∧ (originalLetters left w).Perm u ∧ ∀ j, Sum.inr j ∈ w →
        ∃ a ∈ u, ∃ b ∈ u, b<a ∧ left j=[a,b] ∧ right j=[b,a]) ∧
      Returns.wordValue T u = (L.map (markedValue T left right)).sum := by
  let A := {a | a ∈ u}
  obtain ⟨L,hL,eq⟩ := sorted_expansion_aux T left right A available (u.map Sum.inl) (by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact ha)
  refine ⟨L,fun w hw => ⟨(hL w hw).1,?_,fun j hj => (hL w hw).2.2 (.inr j) hj⟩,?_⟩
  · simpa [originalLetters,List.flatMap_map,Function.comp_def] using (hL w hw).2.1
  · simpa [markedValue,Returns.wordValue,List.map_map,Function.comp_def] using eq

/-- A degree bound discards every normal-expression term with more than K commutators,
after applying the protected observation. The remaining integer multiplicities are exact. -/
theorem sorted_run_reconstruction {R : Type*} [Ring R] (out : ℤ →+* R)
    (T : α → Mat r) (left right : J → List α) (c b : Fin r → ℤ) (K : ℕ)
    (degree : DegreeAtMost out T left right c b K) (u : List α)
    (available : ∀ a ∈ u, ∀ b ∈ u, b<a → ∃ j, left j=[a,b] ∧ right j=[b,a]) :
    ∃ L : List (List (α ⊕ J)),
      (∀ w∈L, SortedRuns w ∧ (originalLetters left w).Perm u ∧ Returns.marks w ≤ K ∧
        ∀ j, Sum.inr j ∈ w →
        ∃ a ∈ u, ∃ b ∈ u, b<a ∧ left j=[a,b] ∧ right j=[b,a]) ∧
      out ((c ᵥ* Returns.wordValue T u) ⬝ᵥ b) =
        (L.map (fun w => out (observation T left right c b w))).sum := by
  classical
  obtain ⟨raw,hr,eq⟩ := sorted_matrix_expansion T left right u available
  let keep (w : List (α ⊕ J)) := decide (Returns.marks w ≤ K)
  let obs (w) := out (observation T left right c b w)
  refine ⟨raw.filter keep,?_,?_⟩
  · intro w hw
    obtain ⟨mem,cut⟩ := List.mem_filter.mp hw
    exact ⟨(hr w mem).1,(hr w mem).2.1,of_decide_eq_true cut,(hr w mem).2.2⟩
  · have step := congrArg (out.toAddMonoidHom.comp (pairing c b)) eq
    rw [map_list_sum,List.map_map] at step
    change out ((c ᵥ* Returns.wordValue T u) ⬝ᵥ b) = (raw.map obs).sum at step
    rw [step]
    clear step hr eq
    change (raw.map obs).sum = ((raw.filter keep).map obs).sum
    induction raw with
    | nil => rfl
    | cons w t ih =>
      by_cases hk : Returns.marks w ≤ K
      · simp [keep,hk,obs] at ih ⊢
        exact ih
      · have van : obs w = 0 := degree w (lt_of_not_ge hk)
        simp [keep,hk,van] at ih ⊢
        exact ih

private def missingSwapMatrices (a : Fin 2) : Mat 2 :=
  if a = 1 then !![0,1;0,0] else !![0,0;1,0]

/-- When no relation is listed the marked degree is at most zero, but sorting two
noncommuting letters can change the protected observation from one to zero. -/
theorem unlisted_swap_changes_observation (left right : Empty → List (Fin 2)) :
    DegreeAtMost (RingHom.id ℤ) missingSwapMatrices left right ![1,0] ![1,0] 0 ∧
      ((![1,0] : Fin 2 → ℤ) ᵥ* Returns.wordValue missingSwapMatrices [1,0]) ⬝ᵥ ![1,0] = 1 ∧
      ((![1,0] : Fin 2 → ℤ) ᵥ* Returns.wordValue missingSwapMatrices [0,1]) ⬝ᵥ ![1,0] = 0 := by
  constructor
  · intro w bad
    have h : Returns.marks w = 0 := by
      clear bad
      induction w with
      | nil => rfl
      | cons a w ih =>
        cases a with
        | inl _ => exact ih
        | inr j => exact j.elim
    omega
  · norm_num [missingSwapMatrices,Returns.wordValue,Matrix.vecMul,Matrix.mul_apply,dotProduct,Fin.sum_univ_two]

end Commutators

end SpectralCertificates.ContextualDegree
