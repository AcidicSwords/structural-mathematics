import SpectralCertificates.BoundedOrbitLattice

/-! Exact path costs for products with rank-one perturbations and independent nominal contexts. -/

namespace SpectralCertificates.RankOneGraph

open Matrix
open scoped Matrix

section Graph

variable {J : Type*}

/-- Infinite weight records an identically zero coupling. -/
def edgeSum (W : J → J → WithTop ℚ) : J → List J → WithTop ℚ
  | _, [] => 0
  | j, k :: ks => W j k + edgeSum W k ks

private theorem end_append (j : J) (s t : List J) :
    pathEnd j (s ++ t) = pathEnd (pathEnd j s) t := by
  induction s generalizing j with
  | nil => rfl
  | cons k s ih => exact ih k

private theorem cost_append (W : J → J → WithTop ℚ) (j : J) (s t : List J) :
    edgeSum W j (s ++ t) = edgeSum W j s + edgeSum W (pathEnd j s) t := by
  induction s generalizing j with
  | nil => simp [edgeSum, pathEnd]
  | cons k s ih => simp [edgeSum, pathEnd, ih, add_assoc]

def NoNegativeCycle (W : J → J → WithTop ℚ) : Prop :=
  ∀ j s, pathEnd j s = j → 0 ≤ edgeSum W j s

def NonnegativeSimpleCycles (W : J → J → WithTop ℚ) : Prop :=
  ∀ j s, (j :: s).Nodup → 0 ≤ edgeSum W j (s ++ [j])

/-- Erasing closed subwalks preserves the endpoints, including for absent edges. -/
private theorem simplify_of_simple (W : J → J → WithTop ℚ) (hn : NonnegativeSimpleCycles W) (j : J) (s : List J) :
    ∃ t, (j :: t).Nodup ∧ pathEnd j t = pathEnd j s ∧ edgeSum W j t ≤ edgeSum W j s := by
  classical
  induction s generalizing j with
  | nil => exact ⟨[], by simp, rfl, le_rfl⟩
  | cons k s ih =>
    obtain ⟨t, ht, he, hc⟩ := ih k
    by_cases hj : j ∈ k :: t
    · obtain ⟨u, v, huv, hju⟩ := List.eq_append_cons_of_mem hj
      have split : k :: t = (u ++ [j]) ++ v := by simpa using huv
      have closed : pathEnd j (u ++ [j]) = j := by rw [end_append]; rfl
      have same : pathEnd j (k :: t) = pathEnd j v := by rw [split, end_append, closed]
      have reduced : edgeSum W j v ≤ edgeSum W j (k :: t) := by
        rw [split, cost_append, closed]
        have distinct := List.nodup_cons.mpr ⟨hju, List.Nodup.of_append_left (huv ▸ ht)⟩
        simpa using add_le_add_right (hn j u distinct) (edgeSum W j v)
      refine ⟨v, List.Nodup.of_append_right (huv ▸ ht), same.symm.trans he, ?_⟩
      exact reduced.trans (add_le_add_left hc _)
    · exact ⟨k :: t, List.nodup_cons.mpr ⟨hj, ht⟩, he, add_le_add_left hc _⟩

theorem simplify_path (W : J → J → WithTop ℚ) (hn : NoNegativeCycle W) (j : J) (s : List J) :
    ∃ t, (j :: t).Nodup ∧ pathEnd j t = pathEnd j s ∧ edgeSum W j t ≤ edgeSum W j s :=
  simplify_of_simple W (fun k t _ => hn k (t ++ [k]) (by rw [end_append]; rfl)) j s

private theorem end_mem (j : J) (s : List J) : pathEnd j s ∈ j :: s := by
  induction s generalizing j with
  | nil => exact List.mem_cons_self
  | cons k s ih => exact List.mem_cons_of_mem _ (ih k)

theorem noNegative_iff_simple (W : J → J → WithTop ℚ) :
    NoNegativeCycle W ↔ NonnegativeSimpleCycles W := by
  constructor
  · exact fun h j s _ => h j (s ++ [j]) (by rw [end_append]; rfl)
  · intro h j s he
    obtain ⟨t, ht, et, low⟩ := simplify_of_simple W h j s
    cases t with
    | nil => exact low
    | cons k u =>
      have whereEnd : j ∈ k :: u := (et.trans he) ▸ end_mem k u
      exact (List.nodup_cons.mp ht).1 whereEnd |>.elim

private theorem finite_simple [Fintype J] :
    {p : J × List J | (p.1 :: p.2).Nodup}.Finite := by
  classical
  let paths (q : J × (Σ n : Fin (Fintype.card J + 1), Fin n.val → J)) : J × List J :=
    (q.1, List.ofFn q.2.2)
  apply (Set.finite_range paths).subset
  rintro ⟨j,s⟩ (hs : (j :: s).Nodup)
  have len := hs.length_le_card
  refine ⟨(j, ⟨⟨s.length, by simp at len; omega⟩, s.get⟩), ?_⟩
  simp [paths]

/-- The shortest distance to a given port is attained with distinct vertices. An
initial cost is permitted independently at every possible starting port. -/
theorem shortest [Fintype J] (W : J → J → WithTop ℚ) (hn : NoNegativeCycle W)
    (P : J → ℚ) (last : J) :
    ∃ j s, (j :: s).Nodup ∧ pathEnd j s = last ∧
      ∀ k t, pathEnd k t = last → (P j : WithTop ℚ) + edgeSum W j s ≤ P k + edgeSum W k t := by
  classical
  let S : Set (J × List J) := {p | (p.1 :: p.2).Nodup ∧ pathEnd p.1 p.2 = last}
  have fin : S.Finite := finite_simple.subset fun _ h => h.1
  have non : S.Nonempty := ⟨(last, []), by simp [S, pathEnd]⟩
  obtain ⟨⟨j,s⟩, h, least⟩ := Set.exists_min_image S
    (fun p => (P p.1 : WithTop ℚ) + edgeSum W p.1 p.2) fin non
  refine ⟨j, s, h.1, h.2, ?_⟩
  intro k t he
  obtain ⟨t', ht', he', hc⟩ := simplify_path W hn k t
  exact (least (k,t') ⟨ht', he'.trans he⟩).trans (add_le_add_left hc _)

/-- A finite distance vector with attaining simple paths and the Bellman edge
inequalities. Empty sets of ports require no auxiliary inhabitance hypothesis. -/
theorem shortest_distances [Fintype J] (W : J → J → WithTop ℚ) (hn : NoNegativeCycle W)
    (P : J → ℚ) :
    ∃ D : J → ℚ, (∀ j, D j ≤ P j) ∧ (∀ j k, (D k : WithTop ℚ) ≤ D j + W j k) ∧
      (∀ j s, (D (pathEnd j s) : WithTop ℚ) ≤ P j + edgeSum W j s) ∧
      ∀ k, ∃ j s, (j :: s).Nodup ∧ pathEnd j s = k ∧
        (D k : WithTop ℚ) = P j + edgeSum W j s := by
  classical
  choose start path nodup ends least using shortest W hn P
  let cost := fun k => (P (start k) : WithTop ℚ) + edgeSum W (start k) (path k)
  have upper (k : J) : cost k ≤ P k := by simpa [cost, edgeSum] using least k k [] rfl
  have finite (k : J) : cost k ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) (upper k)
  choose D hD using fun k => WithTop.ne_top_iff_exists.mp (finite k)
  refine ⟨D, fun k => WithTop.coe_le_coe.mp ((hD k).trans_le (upper k)), ?_, ?_, ?_⟩
  · intro j k
    have he : pathEnd (start j) (path j ++ [k]) = k := by rw [end_append]; rfl
    have h := least k (start j) (path j ++ [k]) he
    rw [hD k, hD j]
    simpa [cost, cost_append, ends, edgeSum, add_assoc] using h
  · intro j s
    rw [hD]
    exact least (pathEnd j s) j s rfl
  · intro k
    exact ⟨start k, path k, nodup k, ends k, hD k⟩

private theorem potential_path_bound (W : J → J → WithTop ℚ) (z : J → ℚ)
    (h : ∀ j k, (z k : WithTop ℚ) ≤ z j + W j k) (j : J) (s : List J) :
    (z (pathEnd j s) : WithTop ℚ) ≤ z j + edgeSum W j s := by
  induction s generalizing j with
  | nil => simp [pathEnd, edgeSum]
  | cons k s ih =>
    simpa [pathEnd, edgeSum, add_assoc] using
      (ih k).trans (add_le_add_right (h j k) (edgeSum W k s))

/-- Difference potentials describe exactly the graphs whose finite directed cycles
have nonnegative weight. -/
theorem noNegative_iff_potential [Fintype J] (W : J → J → WithTop ℚ) :
    NoNegativeCycle W ↔ ∃ z : J → ℚ, ∀ j k, (z k : WithTop ℚ) ≤ z j + W j k := by
  constructor
  · intro h
    obtain ⟨z, _, hz, _⟩ := shortest_distances W h (fun _ => 0)
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩ j s he
    have h := potential_path_bound W z hz j s
    rw [he] at h
    rcases heq : edgeSum W j s with _ | q
    · exact le_top
    · rw [heq] at h
      change (z j : WithTop ℚ) ≤ (z j : WithTop ℚ) + (q : WithTop ℚ) at h
      rw [← WithTop.coe_add] at h
      exact WithTop.coe_nonneg.mpr (by simpa using WithTop.coe_le_coe.mp h)

end Graph


section Products

variable {K d α J : Type*} [Field K] [Fintype d] [DecidableEq d]

abbrev nominal (A : α → Matrix d d K) (w : List α) := (w.map A).prod

def vecOrder (v : AddValuation K (WithTop ℚ)) (x : d → K) : WithTop ℚ :=
  Finset.univ.inf fun i => v (x i)

omit [DecidableEq d] in
theorem vecOrder_attained [Nonempty d] (v : AddValuation K (WithTop ℚ)) (x : d → K) :
    ∃ i, vecOrder v x = v (x i) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (Finset.univ : Finset d).Nonempty)
    (fun i => v (x i))
  exact ⟨i, (Finset.inf'_eq_inf _ _).symm.trans hi⟩

omit [DecidableEq d] in
private theorem ambient_left (U : Matrix d d K) (b c : d → K) :
    U * rankOne b c = rankOne (U *ᵥ b) c := by
  ext i j
  simp [Matrix.mul_apply, rankOne, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

omit [DecidableEq d] in
private theorem ambient_right (V : Matrix d d K) (b c : d → K) :
    rankOne b c * V = rankOne b (c ᵥ* V) := by
  ext i j
  simp [Matrix.mul_apply, rankOne, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

private theorem outer_pair (b c e f : d → K) :
    rankOne b c * rankOne e f = (c ⬝ᵥ e) • rankOne b f := by
  ext i j
  rw [rankOne_mul_entry]
  change _ = (c ⬝ᵥ e) * (b i * f j)
  change b i * (c ⬝ᵥ e) * f j = _
  ring

omit [DecidableEq d] in
theorem outer_order [Nonempty d] (v : AddValuation K (WithTop ℚ)) (t : K) (b c : d → K) :
    Switching.entryOrder v (t • rankOne b c) = v t + vecOrder v b + vecOrder v c := by
  classical
  obtain ⟨i, hi⟩ := vecOrder_attained v b
  obtain ⟨j, hj⟩ := vecOrder_attained v c
  have val (k l : d) : v ((t • rankOne b c) k l) = v t + v (b k) + v (c l) := by
    change v (t * (b k * c l)) = _
    simp [v.map_mul, add_assoc]
  apply le_antisymm
  · rw [hi, hj, ← val i j]
    exact (Switching.le_entryOrder_iff v _ _).mp le_rfl i j
  · apply (Switching.le_entryOrder_iff v _ _).mpr
    intro k l
    rw [val]
    exact add_le_add (add_le_add_left (Finset.inf_le (Finset.mem_univ k)) _)
      (Finset.inf_le (Finset.mem_univ l))

/-- Chronological nominal segments between two successive physical error ports. -/
def tailProduct (A : α → Matrix d d K) (t : J → K) (b c : J → d → K)
    (j : J) (rest : List (List α × J)) (V : Matrix d d K) : Matrix d d K :=
  match rest with
  | [] => (t j • rankOne (b j) (c j)) * V
  | (w,k) :: next => (t j • rankOne (b j) (c j)) * nominal A w * tailProduct A t b c k next V

def portScalar (A : α → Matrix d d K) (t : J → K) (b c : J → d → K)
    (j : J) (rest : List (List α × J)) : K :=
  match rest with
  | [] => t j
  | (w,k) :: next => t j * ((c j ᵥ* nominal A w) ⬝ᵥ b k) * portScalar A t b c k next

/-- Exact matrix identity for every finite list of signed, noncommuting nominal contexts.
Vanishing couplings are retained as zero factors. -/
theorem product_factor (A : α → Matrix d d K) (t : J → K) (b c : J → d → K)
    (j : J) (rest : List (List α × J)) (U V : Matrix d d K) :
    U * tailProduct A t b c j rest V = portScalar A t b c j rest •
      rankOne (U *ᵥ b j) (c (pathEnd j (rest.map Prod.snd)) ᵥ* V) := by
  induction rest generalizing j U with
  | nil =>
    simp only [tailProduct, portScalar, List.map_nil, pathEnd, Matrix.smul_mul, Matrix.mul_smul,
      ambient_right, ambient_left]
  | cons step next ih =>
    obtain ⟨w,k⟩ := step
    have inner := ih k 1
    rw [one_mul, Matrix.one_mulVec] at inner
    have two (q : K) (r : d → K) : (t j • rankOne (b j) (c j)) * nominal A w *
        (q • rankOne (b k) r) = (t j * ((c j ᵥ* nominal A w) ⬝ᵥ b k) * q) • rankOne (b j) r := by
      rw [Matrix.smul_mul, ambient_right, Matrix.smul_mul, Matrix.mul_smul, outer_pair]
      simp only [smul_smul]
      congr 1
      ring
    simp only [tailProduct, portScalar, List.map_cons, pathEnd, inner, two, Matrix.mul_smul, ambient_left]


/-- The source records an attained nominal word of length strictly below d,
including when every value is infinite. -/
def ShortMinimum (d : ℕ) (f : List α → WithTop ℚ) (x : WithTop ℚ) : Prop :=
  (∀ w, x ≤ f w) ∧ ∃ w, w.length < d ∧ f w = x

structure PortMinima (v : AddValuation K (WithTop ℚ)) (A : α → Matrix d d K)
    (b c : J → d → K) where
  initial : J → ℚ
  terminal : J → ℚ
  coupling : J → J → WithTop ℚ
  initial_min (j) : ShortMinimum (Fintype.card d) (fun w => vecOrder v (nominal A w *ᵥ b j)) (initial j)
  terminal_min (j) : ShortMinimum (Fintype.card d) (fun w => vecOrder v (c j ᵥ* nominal A w)) (terminal j)
  coupling_min (j k) : ShortMinimum (Fintype.card d) (fun w => v ((c j ᵥ* nominal A w) ⬝ᵥ b k)) (coupling j k)

variable (v : AddValuation K (WithTop ℚ)) (A : α → Matrix d d K) (t : J → K) (b c : J → d → K)
    (ell : J → ℚ) (ht : ∀ j, v (t j) = (ell j : WithTop ℚ)) (m : PortMinima v A b c)

def weights (ell : J → ℚ) (coupling : J → J → WithTop ℚ) (j k : J) : WithTop ℚ :=
  ell j + coupling j k

include ht

private theorem scalar_lower (j : J) (rest : List (List α × J)) :
    edgeSum (weights ell m.coupling) j (rest.map Prod.snd) +
        ell (pathEnd j (rest.map Prod.snd)) ≤ v (portScalar A t b c j rest) := by
  induction rest generalizing j with
  | nil => simp [edgeSum, pathEnd, portScalar, ht]
  | cons step next ih =>
    obtain ⟨w,k⟩ := step
    simp only [List.map_cons, edgeSum, weights, pathEnd, portScalar, v.map_mul, ht]
    rw [add_assoc ((ell j : WithTop ℚ) + m.coupling j k)]
    exact add_le_add (add_le_add_left ((m.coupling_min j k).1 w) _) (ih k)

private theorem scalar_attained (j : J) (ports : List J) :
    ∃ rest : List (List α × J), rest.map Prod.snd = ports ∧
      (∀ e ∈ rest, e.1.length < Fintype.card d) ∧
      v (portScalar A t b c j rest) =
        edgeSum (weights ell m.coupling) j ports + ell (pathEnd j ports) := by
  induction ports generalizing j with
  | nil => exact ⟨[], rfl, by simp, by simp [portScalar, edgeSum, pathEnd, ht]⟩
  | cons k ports ih =>
    obtain ⟨rest, hrest, hshort, hval⟩ := ih k
    obtain ⟨w, hw, hcouple⟩ := (m.coupling_min j k).2
    refine ⟨(w,k) :: rest, by simp [hrest], ?_, ?_⟩
    · simpa using And.intro hw hshort
    · simp only [portScalar, edgeSum, weights, pathEnd, v.map_mul, ht, hcouple, hval, add_assoc]

def pathCost (P F : J → ℚ) (W : J → J → WithTop ℚ) (j : J) (ports : List J) : WithTop ℚ :=
  P j + edgeSum W j ports + F (pathEnd j ports)

def contextOrder (u : List α) (j : J) (rest : List (List α × J)) (w : List α) :=
  Switching.entryOrder v (nominal A u * tailProduct A t b c j rest (nominal A w))

theorem path_lower [Nonempty d] (u : List α) (j : J) (rest : List (List α × J)) (w : List α) :
    pathCost m.initial (fun k => ell k + m.terminal k) (weights ell m.coupling)
      j (rest.map Prod.snd) ≤ contextOrder v A t b c u j rest w := by
  rw [contextOrder, product_factor, outer_order]
  have h := add_le_add (add_le_add (scalar_lower v A t b c ell ht m j rest)
    ((m.initial_min j).1 u)) ((m.terminal_min (pathEnd j (rest.map Prod.snd))).1 w)
  simpa only [pathCost, WithTop.coe_add, add_assoc, add_left_comm, add_comm] using h

/-- For a fixed nonempty port sequence the exact minimum over all independent
nominal segments equals the graph expression. One short word at each position
attains it, even when an absent edge makes the minimum infinite. -/
theorem path_attained [Nonempty d] (j : J) (ports : List J) :
    ∃ u rest w, rest.map Prod.snd = ports ∧ u.length < Fintype.card d ∧
      (∀ e ∈ rest, e.1.length < Fintype.card d) ∧ w.length < Fintype.card d ∧
      contextOrder v A t b c u j rest w =
        pathCost m.initial (fun k => ell k + m.terminal k) (weights ell m.coupling) j ports := by
  obtain ⟨rest, hrest, hwords, hval⟩ := scalar_attained v A t b c ell ht m j ports
  obtain ⟨u, hu, hp⟩ := (m.initial_min j).2
  obtain ⟨w, hw, hs⟩ := (m.terminal_min (pathEnd j ports)).2
  dsimp only at hp hs
  refine ⟨u, rest, w, hrest, hu, hwords, hw, ?_⟩
  rw [contextOrder, product_factor, outer_order, hrest, hp, hs, hval]
  simp only [pathCost, WithTop.coe_add, add_assoc, add_left_comm, add_comm]


end Products

section PathBounds

variable {J : Type*}

/-- Concatenate a single cycle word a specified number of times. -/
def repeatEdges (s : List J) : ℕ → List J
  | 0 => []
  | n+1 => s ++ repeatEdges s n

private theorem repeated_cost (W : J → J → WithTop ℚ) (j : J) (s : List J)
    (he : pathEnd j s = j) (n : ℕ) :
    pathEnd j (repeatEdges s n) = j ∧ edgeSum W j (repeatEdges s n) = n • edgeSum W j s := by
  induction n with
  | zero => simp [repeatEdges, pathEnd, edgeSum]
  | succ n ih => simp [repeatEdges, end_append, cost_append, he, ih, succ_nsmul, add_comm]

/-- Any finite uniform lower bound on the endpoint-corrected cost rules out a
negative cycle. Repeating its actual ordered list of edges preserves both endpoints. -/
theorem noNegative_of_lower (P F : J → ℚ) (W : J → J → WithTop ℚ) (L : ℚ)
    (lower : ∀ j s, (L : WithTop ℚ) ≤ pathCost P F W j s) : NoNegativeCycle W := by
  intro j s closed
  by_contra! neg
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt neg)
  have nq : q < 0 := WithTop.coe_lt_zero.mp (hq ▸ neg)
  obtain ⟨n, hn⟩ := exists_nat_gt ((P j + F j - L) / -q)
  have more := (div_lt_iff₀ (neg_pos.mpr nq)).mp hn
  have bound := lower j (repeatEdges s n)
  obtain ⟨he, hw⟩ := repeated_cost W j s closed n
  rw [pathCost, he, hw, ← hq, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_add] at bound
  have base := WithTop.coe_le_coe.mp bound
  rw [nsmul_eq_mul] at base
  linarith

/-- The sharp endpoint-corrected path cost is a finite rational, attained at a
simple path. Starting and finishing are both optimized, not charged as zero. -/
theorem least_path_cost [Fintype J] [Nonempty J] (P F : J → ℚ)
    (W : J → J → WithTop ℚ) (hn : NoNegativeCycle W) :
    ∃ L : ℚ, ∃ j s, (j :: s).Nodup ∧ pathCost P F W j s = L ∧
      ∀ k t, (L : WithTop ℚ) ≤ pathCost P F W k t := by
  classical
  obtain ⟨D, _, _, lower, att⟩ := shortest_distances W hn P
  obtain ⟨k, _, hk⟩ := Set.exists_min_image (Set.univ : Set J) (fun k => D k + F k)
    Set.finite_univ Set.univ_nonempty
  obtain ⟨j, s, hs, he, hw⟩ := att k
  refine ⟨D k + F k, j, s, hs, ?_, ?_⟩
  · rw [pathCost, he, ← hw, WithTop.coe_add]
  · intro i t
    have hl := WithTop.coe_le_coe.mpr (hk (pathEnd i t) (Set.mem_univ _))
    rw [WithTop.coe_add (D (pathEnd i t))] at hl
    exact hl.trans (add_le_add_right (lower i t) _)

theorem graph_bounded_iff [Fintype J] (P F : J → ℚ) (W : J → J → WithTop ℚ) :
    (∃ L : ℚ, ∀ j s, (L : WithTop ℚ) ≤ pathCost P F W j s) ↔ NoNegativeCycle W := by
  constructor
  · rintro ⟨L,h⟩
    exact noNegative_of_lower P F W L h
  · intro h
    cases isEmpty_or_nonempty J with
    | inl empty => exact ⟨0, fun j => isEmptyElim j⟩
    | inr inhabited =>
      obtain ⟨L, _, _, _, _, lower⟩ := least_path_cost P F W h
      exact ⟨L, lower⟩

/-- Linear epigraph with finite difference potentials. Arbitrary absent edges
and the empty-port case are included. -/
theorem path_epigraph_iff [Fintype J] (P F : J → ℚ) (W : J → J → WithTop ℚ) (L : ℚ) :
    (∀ j s, (L : WithTop ℚ) ≤ pathCost P F W j s) ↔ ∃ D : J → ℚ,
      (∀ j, D j ≤ P j) ∧ (∀ j k, (D k : WithTop ℚ) ≤ D j + W j k) ∧
      ∀ j, L ≤ D j + F j := by
  constructor
  · intro h
    obtain ⟨D, hp, edge, _, att⟩ := shortest_distances W (noNegative_of_lower P F W L h) P
    refine ⟨D, hp, edge, ?_⟩
    intro k
    obtain ⟨j,s,_,he,hw⟩ := att k
    have bound := h j s
    rw [pathCost, he, ← hw, ← WithTop.coe_add] at bound
    exact WithTop.coe_le_coe.mp bound
  · rintro ⟨D, hp, edge, finish⟩ j s
    have path := potential_path_bound W D edge j s
    have bound := WithTop.coe_le_coe.mpr (finish (pathEnd j s))
    rw [WithTop.coe_add] at bound
    exact bound.trans (add_le_add_right (path.trans
      (add_le_add_right (WithTop.coe_le_coe.mpr (hp j)) _)) _)

end PathBounds

section Acquisition

variable {K d α J : Type*} [Field K] [Fintype d] [DecidableEq d] [Nonempty d]
    (v : AddValuation K (WithTop ℚ)) (A : α → Matrix d d K)

def NominalBounded := ∃ B : ℚ, ∀ w : List α, (B : WithTop ℚ) ≤ Switching.entryOrder v (nominal A w)

omit [Nonempty d] in
private theorem row_lower (H : NominalBounded v A) (c : d → K) :
    ∃ B : ℚ, ∀ w : List α, ∀ i, (B : WithTop ℚ) ≤ v ((c ᵥ* nominal A w) i) := by
  classical
  obtain ⟨B, hB⟩ := H
  have floor : ∃ q : ℚ, (q : WithTop ℚ) ≤ vecOrder v c := by
    cases h : vecOrder v c with
    | top => exact ⟨0, le_top⟩
    | coe q => exact ⟨q, le_rfl⟩
  obtain ⟨q,hq⟩ := floor
  refine ⟨q+B, ?_⟩
  intro w i
  have term (k : d) : ((q+B : ℚ) : WithTop ℚ) ≤ v (c k * nominal A w k i) := by
    rw [WithTop.coe_add, v.map_mul]
    exact add_le_add (hq.trans (Finset.inf_le (Finset.mem_univ k)))
      ((Switching.le_entryOrder_iff v _ _).mp (hB w) k i)
  have total (S : Finset d) : ((q+B : ℚ) : WithTop ℚ) ≤ v (∑ k ∈ S, c k * nominal A w k i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      rw [Finset.sum_insert hk]
      exact (le_min (term k) ih).trans (v.map_add _ _)
  exact total Finset.univ

private theorem finite_min_words {ι : Type*} [Fintype ι] [Nonempty ι] (dim : ℕ)
    (f : List α → ι → WithTop ℚ)
    (h : ∀ i, ∃ w, w.length < dim ∧ ∀ u, f w i ≤ f u i) :
    ∃ w, w.length < dim ∧ ∀ u, (Finset.univ.inf (f w)) ≤ Finset.univ.inf (f u) := by
  classical
  choose words short low using h
  obtain ⟨i, _, hi⟩ := Set.exists_min_image (Set.univ : Set ι) (fun i => f (words i) i)
    Set.finite_univ Set.univ_nonempty
  refine ⟨words i, short i, ?_⟩
  intro u
  apply Finset.le_inf
  intro j _
  exact (Finset.inf_le (Finset.mem_univ i)).trans ((hi j (Set.mem_univ j)).trans (low j u))

private theorem finite_value {f : List α → WithTop ℚ} {n : ℕ} (hn : f [] ≠ ⊤)
    (h : ∃ w, w.length < n ∧ ∀ u, f w ≤ f u) : ∃ q : ℚ, ShortMinimum n f q := by
  obtain ⟨w, hw, hl⟩ := h
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top hn (hl []))
  exact ⟨q, fun u => hq.trans_le (hl u), w, hw, hq.symm⟩

omit [DecidableEq d] [Nonempty d] in
private theorem vec_ne_top {x : d → K} (hx : x ≠ 0) : vecOrder v x ≠ ⊤ := by
  intro h
  apply hx
  funext i
  apply v.top_iff.mp
  apply top_le_iff.mp
  exact h ▸ (Finset.inf_le (Finset.mem_univ i) : vecOrder v x ≤ v (x i))

variable [IsPrincipalIdealRing (Switching.integers v)] (π : Kˣ) (q : ℚ) (hq : 0 < q)
    (hπ : v (π : K) = (q : WithTop ℚ)) (H : NominalBounded v A)

include π q hq hπ H

private theorem short_scalar (c b : d → K) :
    ∃ w : List α, w.length < Fintype.card d ∧ ∀ u, v ((c ᵥ* nominal A w) ⬝ᵥ b) ≤
      v ((c ᵥ* nominal A u) ⬝ᵥ b) :=
  BoundedOrbitLattice.short_pairing_minimum v A c b π q hq hπ (row_lower v A H c)

/-- The actual source supplies every cost, without requiring that all orbit-lattice
linear combinations be reached by a nominal word. Entrywise minimization lets
one use unit tests on both sides in chronological order. -/
theorem acquire (b c : J → d → K) (hb : ∀ j, b j ≠ 0) (hc : ∀ j, c j ≠ 0) :
    Nonempty (PortMinima v A b c) := by
  classical
  have ini (j : J) : ∃ z : ℚ, ShortMinimum (Fintype.card d)
      (fun w => vecOrder v (nominal A w *ᵥ b j)) z := by
    apply finite_value (by simpa [nominal] using vec_ne_top v (hb j))
    apply finite_min_words (Fintype.card d) (fun w i => v ((nominal A w *ᵥ b j) i))
    intro i
    simpa only [← Matrix.dotProduct_mulVec, single_one_dotProduct] using
      short_scalar v A π q hq hπ H (Pi.single i 1) (b j)
  have last (j : J) : ∃ z : ℚ, ShortMinimum (Fintype.card d)
      (fun w => vecOrder v (c j ᵥ* nominal A w)) z := by
    apply finite_value (by simpa [nominal] using vec_ne_top v (hc j))
    apply finite_min_words (Fintype.card d) (fun w i => v ((c j ᵥ* nominal A w) i))
    intro i
    simpa only [dotProduct_single_one] using short_scalar v A π q hq hπ H (c j) (Pi.single i 1)
  choose P hP using ini
  choose S hS using last
  choose words short low using fun j k => short_scalar v A π q hq hπ H (c j) (b k)
  exact ⟨⟨P, S, fun j k => v ((c j ᵥ* nominal A (words j k)) ⬝ᵥ b k), hP, hS,
    fun j k => ⟨low j k, words j k, short j k, rfl⟩⟩⟩

theorem nominal_minimum : ∃ z : ℚ, ShortMinimum (Fintype.card d)
    (fun w => Switching.entryOrder v (nominal A w)) z := by
  classical
  apply finite_value (by simp [nominal, Switching.entryOrder_eq_top])
  apply finite_min_words (Fintype.card d) (fun w (i : d × d) => v (nominal A w i.1 i.2))
  intro i
  simpa only [single_one_vecMul, dotProduct_single_one] using
    short_scalar v A π q hq hπ H (Pi.single i.1 1) (Pi.single i.2 1)

end Acquisition

section Words

variable {K d α J : Type*} [Field K] [Fintype d] [DecidableEq d]

def spellTail (j : J) (rest : List (List α × J)) (w : List α) : List (α ⊕ J) :=
  Sum.inr j :: match rest with
    | [] => w.map Sum.inl
    | (u,k) :: next => u.map Sum.inl ++ spellTail k next w

def errorMatrix (t : J → K) (b c : J → d → K) (j : J) := t j • rankOne (b j) (c j)

abbrev evaluate (A : α → Matrix d d K) (E : J → Matrix d d K) (l : List (α ⊕ J)) :=
  (l.map (Sum.elim A E)).prod

private theorem eval_nom (A : α → Matrix d d K) (E : J → Matrix d d K) (u : List α) :
    evaluate A E (u.map Sum.inl) = nominal A u := by simp [evaluate, nominal, Function.comp_def]

private theorem eval_append (A : α → Matrix d d K) (E : J → Matrix d d K) (u w : List (α ⊕ J)) :
    evaluate A E (u ++ w) = evaluate A E u * evaluate A E w := by simp [evaluate]

private theorem eval_tail (A : α → Matrix d d K) (t : J → K) (b c : J → d → K)
    (j : J) (rest : List (List α × J)) (w : List α) :
    evaluate A (errorMatrix t b c) (spellTail j rest w) = tailProduct A t b c j rest (nominal A w) := by
  induction rest generalizing j with
  | nil => simp [spellTail, evaluate, errorMatrix, nominal, tailProduct, Function.comp_def]
  | cons step rest ih =>
    obtain ⟨u,k⟩ := step
    change errorMatrix t b c j * evaluate A (errorMatrix t b c) (u.map Sum.inl ++ spellTail k rest w) = _
    rw [eval_append, eval_nom, ih k]
    simp [errorMatrix, tailProduct, mul_assoc]

private theorem eval_segments (A : α → Matrix d d K) (t : J → K) (b c : J → d → K)
    (u : List α) (j : J) (rest : List (List α × J)) (w : List α) :
    evaluate A (errorMatrix t b c) (u.map Sum.inl ++ spellTail j rest w) =
      nominal A u * tailProduct A t b c j rest (nominal A w) := by
  rw [eval_append, eval_nom, eval_tail]

private theorem split_word (l : List (α ⊕ J)) :
    (∃ u : List α, l = u.map Sum.inl) ∨
    ∃ (u : List α) (j : J) (rest : List (List α × J)) (w : List α),
      l = u.map Sum.inl ++ spellTail j rest w := by
  induction l with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons a l ih =>
    rcases a with a | k
    · rcases ih with ⟨u,rfl⟩ | ⟨u,j,rest,w,rfl⟩
      · exact Or.inl ⟨a :: u, rfl⟩
      · exact Or.inr ⟨a :: u,j,rest,w,rfl⟩
    · rcases ih with ⟨u,rfl⟩ | ⟨u,j,rest,w,rfl⟩
      · exact Or.inr ⟨[],k,[],u,rfl⟩
      · exact Or.inr ⟨[],k,(u,j) :: rest,w,rfl⟩

private theorem length_tail (dim : ℕ) (j : J) (rest : List (List α × J)) (w : List α)
    (h : ∀ e ∈ rest, e.1.length < dim) (hw : w.length < dim) :
    (spellTail j rest w).length ≤ (rest.length + 1) * dim := by
  induction rest generalizing j with
  | nil => simpa [spellTail] using hw
  | cons step rest ih =>
    obtain ⟨u,k⟩ := step
    have hu := h (u,k) (List.mem_cons_self)
    have bound := ih k (fun e he => h e (List.mem_cons_of_mem _ he))
    simp [spellTail, Nat.add_mul] at bound ⊢
    dsimp at hu
    omega

private theorem length_segments (dim : ℕ) (u : List α) (j : J) (rest : List (List α × J)) (w : List α)
    (hu : u.length < dim) (h : ∀ e ∈ rest, e.1.length < dim) (hw : w.length < dim) :
    (u.map Sum.inl ++ spellTail j rest w).length < (rest.length + 2) * dim := by
  have bound := length_tail dim j rest w h hw
  simp only [List.length_append, List.length_map, Nat.add_mul, Nat.one_mul, Nat.two_mul] at bound ⊢
  omega

abbrev restricted (parent : J → α) (E : J → Matrix d d K) (a : α) (k : {j // parent j = a}) := E k.val

private theorem eval_mem (parent : J → α) (A : α → Matrix d d K) (E : J → Matrix d d K)
    (l : List (α ⊕ J)) :
    evaluate A E l ∈ Switching.products (fun a => Switching.augmented (A a) (restricted parent E a))
      (l.map (Sum.elim id parent)) := by
  induction l with
  | nil => exact rfl
  | cons x l ih =>
    cases x with
    | inl a => exact ⟨_, Or.inl rfl, _, ih, rfl⟩
    | inr j => exact ⟨_, Or.inr ⟨⟨j,rfl⟩, rfl⟩, _, ih, rfl⟩

private theorem augmented_word (parent : J → α) (A : α → Matrix d d K) (E : J → Matrix d d K)
    (w : List α) (X : Matrix d d K)
    (hx : X ∈ Switching.products (fun a => Switching.augmented (A a) (restricted parent E a)) w) :
    ∃ l : List (α ⊕ J), l.map (Sum.elim id parent) = w ∧ evaluate A E l = X := by
  induction w generalizing X with
  | nil => exact ⟨[],rfl,hx.symm⟩
  | cons a w ih =>
    obtain ⟨B,hB,C,hC,rfl⟩ := hx
    obtain ⟨l,hl,rfl⟩ := ih C hC
    rcases hB with rfl | ⟨⟨j,hj⟩,rfl⟩
    · exact ⟨Sum.inl a :: l, by simp [hl], rfl⟩
    · exact ⟨Sum.inr j :: l, by simp [hl, hj], rfl⟩

variable [Nonempty d] (v : AddValuation K (WithTop ℚ)) (A : α → Matrix d d K)
    (t : J → K) (b c : J → d → K) (ell : J → ℚ) (ht : ∀ j, v (t j) = (ell j : WithTop ℚ))
    (m : PortMinima v A b c)

include ht

theorem graph_lower_iff (L : WithTop ℚ) :
    (∀ l : List (α ⊕ J), L ≤ Switching.entryOrder v (evaluate A (errorMatrix t b c) l)) ↔
      (∀ w, L ≤ Switching.entryOrder v (nominal A w)) ∧
      (∀ j s, L ≤ pathCost m.initial (fun k => ell k + m.terminal k) (weights ell m.coupling) j s) := by
  constructor
  · intro h
    refine ⟨fun w => (eval_nom A (errorMatrix t b c) w) ▸ h (w.map Sum.inl), ?_⟩
    intro j s
    obtain ⟨u,rest,w,_,_,_,_,same⟩ := path_attained v A t b c ell ht m j s
    have bound := h (u.map Sum.inl ++ spellTail j rest w)
    rw [eval_segments] at bound
    exact bound.trans_eq same
  · rintro ⟨hN,hP⟩ l
    rcases split_word l with ⟨u,rfl⟩ | ⟨u,j,rest,w,rfl⟩
    · rw [eval_nom]
      exact hN u
    · rw [eval_segments]
      exact (hP j _).trans (path_lower v A t b c ell ht m u j rest w)

end Words

section Actual

variable {K d α J : Type*} [Field K] [Fintype d] [DecidableEq d] [Fintype J] [DecidableEq α]

def SourceLower (v : AddValuation K (WithTop ℚ)) (S : α → Set (Matrix d d K)) (z : WithTop ℚ) :=
  ∀ w : List α, ∀ X ∈ Switching.products S w, z ≤ Switching.entryOrder v X

variable (v : AddValuation K (WithTop ℚ)) (parent : J → α) (A : α → Matrix d d K)
  (t : J → K) (b c : J → d → K) (ell : J → ℚ) (ht : ∀ j, v (t j) = (ell j : WithTop ℚ))
  (S : α → Set (Matrix d d K))
variable (small : ∀ a, Switching.variants (A a) ((restricted parent (errorMatrix t b c)) a) ⊆ S a)
  (large : ∀ a, S a ⊆ Switching.actual (Switching.integers v) (A a) ((restricted parent (errorMatrix t b c)) a))

include small large

private theorem actual_words (z : WithTop ℚ) : SourceLower v S z ↔
    ∀ l : List (α ⊕ J), z ≤ Switching.entryOrder v (evaluate A (errorMatrix t b c) l) := by
  apply (Switching.uniform_bounds_between v A (restricted parent (errorMatrix t b c)) S small large (fun _ => z)).trans
  constructor
  · exact fun h l => h _ _ (eval_mem parent A (errorMatrix t b c) l)
  · intro h w X hX
    obtain ⟨l,_,rfl⟩ := augmented_word parent A (errorMatrix t b c) w X hX
    exact h l

variable [Nonempty d]
include ht

/-- Sharp uniform-order test for actual independent uncertainty over a source-bound
alphabet. Each occurrence is assigned its declared parent. -/
theorem actual_lower_iff (m : PortMinima v A b c) (z : WithTop ℚ) : SourceLower v S z ↔
    (∀ w, z ≤ Switching.entryOrder v (nominal A w)) ∧
    ∀ j s, z ≤ pathCost m.initial (fun k => ell k + m.terminal k) (weights ell m.coupling) j s :=
  (actual_words v parent A t b c S small large z).trans (graph_lower_iff v A t b c ell ht m z)

/-- The exact least intercept epigraph, expressed with only one rational distance
per physical port and its individual edge inequalities. -/
theorem actual_epigraph (m : PortMinima v A b c) (C : ℚ) : SourceLower v S (-C : ℚ) ↔
    (∀ w, ((-C : ℚ) : WithTop ℚ) ≤ Switching.entryOrder v (nominal A w)) ∧
      ∃ D : J → ℚ, (∀ j, D j ≤ m.initial j) ∧
      (∀ j k, (D k : WithTop ℚ) ≤ D j + weights ell m.coupling j k) ∧
      ∀ j, -C ≤ D j + (ell j + m.terminal j) := by
  rw [actual_lower_iff v parent A t b c ell ht S small large m, path_epigraph_iff]

theorem bounded_iff (m : PortMinima v A b c) :
    (∃ z : ℚ, SourceLower v S z) ↔ NominalBounded v A ∧ NoNegativeCycle (weights ell m.coupling) := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨hN,hP⟩ := (actual_lower_iff v parent A t b c ell ht S small large m z).1 hz
    exact ⟨⟨z,hN⟩, noNegative_of_lower _ _ _ z hP⟩
  · rintro ⟨⟨q,hq⟩, hn⟩
    obtain ⟨r,hr⟩ := (graph_bounded_iff m.initial (fun k => ell k + m.terminal k) _).2 hn
    refine ⟨min q r, (actual_lower_iff v parent A t b c ell ht S small large m _).2 ⟨?_, ?_⟩⟩
    · exact fun w => (WithTop.coe_le_coe.mpr (min_le_left q r)).trans (hq w)
    · exact fun j s => (WithTop.coe_le_coe.mpr (min_le_right q r)).trans (hr j s)

/-- RS.02 with source acquisition included. In particular an unbounded nominal
system cannot be certified by selecting unrelated graph data. -/
theorem source_bounded_iff [IsPrincipalIdealRing (Switching.integers v)]
    (π : Kˣ) (q : ℚ) (hq : 0 < q) (hπ : v (π : K) = (q : WithTop ℚ))
    (hb : ∀ j, b j ≠ 0) (hc : ∀ j, c j ≠ 0) :
    (∃ z : ℚ, SourceLower v S z) ↔ NominalBounded v A ∧
      ∃ m : PortMinima v A b c, NoNegativeCycle (weights ell m.coupling) := by
  constructor
  · rintro ⟨z,hz⟩
    have raw := (actual_words v parent A t b c S small large z).1 hz
    have H : NominalBounded v A :=
      ⟨z, fun w => (eval_nom A (errorMatrix t b c) w) ▸ raw (w.map Sum.inl)⟩
    obtain ⟨m⟩ := acquire v A π q hq hπ H b c hb hc
    exact ⟨H,m,((bounded_iff v parent A t b c ell ht S small large m).1 ⟨z,hz⟩).2⟩
  · rintro ⟨H,m,hn⟩
    exact (bounded_iff v parent A t b c ell ht S small large m).2 ⟨H,hn⟩

omit ht [Nonempty d] in
private theorem actual_witness (z : ℚ) (hz : SourceLower v S z) (l : List (α ⊕ J))
    (h : Switching.entryOrder v (evaluate A (errorMatrix t b c) l) = z) :
    ∃ u ∈ Switching.products (fun a => Switching.variants (A a) ((restricted parent (errorMatrix t b c)) a)) (l.map (Sum.elim id parent)),
      u ∈ Switching.products S (l.map (Sum.elim id parent)) ∧ Switching.entryOrder v u = z := by
  let w := l.map (Sum.elim id parent)
  obtain ⟨u, hu, _, hG⟩ := Switching.switching_minimum_between v A (restricted parent (errorMatrix t b c)) S small large w
  have mem := Switching.products_mono small w hu
  have low := hz w u mem
  have high := hG.2 ⟨_,eval_mem parent A (errorMatrix t b c) l,rfl⟩
  exact ⟨u,hu,mem,(high.trans_eq h).antisymm low⟩


/-- RS.03's least intercept for the actual source and a nominal-or-single-error
variant that attains it on the same parent word. The bound counts every port
and every intervening nominal letter. -/
theorem sharp_actual [IsPrincipalIdealRing (Switching.integers v)] (m : PortMinima v A b c)
    (π : Kˣ) (q : ℚ) (hq : 0 < q) (hπ : v (π : K) = (q : WithTop ℚ))
    (H : NominalBounded v A) (hn : NoNegativeCycle (weights ell m.coupling)) :
    ∃ C : ℚ, IsLeast {B : ℚ | SourceLower v S (-B : ℚ)} C ∧
      ∃ w : List α, w.length < (Fintype.card J + 1) * Fintype.card d ∧
        ∃ u ∈ Switching.products (fun a => Switching.variants (A a) (restricted parent (errorMatrix t b c) a)) w,
          u ∈ Switching.products S w ∧ Switching.entryOrder v u = (-C : ℚ) := by
  classical
  obtain ⟨n0, h0⟩ := nominal_minimum v A π q hq hπ H
  let F := fun k => ell k + m.terminal k
  let W := weights ell m.coupling
  let Raw (z : ℚ) (l : List (α ⊕ J)) : Prop :=
    l.length < (Fintype.card J + 1) * Fintype.card d ∧
    Switching.entryOrder v (evaluate A (errorMatrix t b c) l) = z ∧
    SourceLower v S z
  have nominalWins (low : ∀ j s, (n0 : WithTop ℚ) ≤ pathCost m.initial F W j s) :
      ∃ z l, Raw z l := by
    obtain ⟨u, hu, hv⟩ := h0.2
    refine ⟨n0, u.map Sum.inl, ?_, ?_, ?_⟩
    · rw [List.length_map]
      exact hu.trans_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · rw [eval_nom]
      exact hv
    · exact (actual_lower_iff v parent A t b c ell ht S small large m n0).2 ⟨h0.1,low⟩
  have found : ∃ z l, Raw z l := by
    cases isEmpty_or_nonempty J with
    | inl empty => exact nominalWins (fun j => isEmptyElim j)
    | inr non =>
      obtain ⟨L,j,ports,distinct,attained,least⟩ := least_path_cost m.initial F W hn
      by_cases h : n0 ≤ L
      · exact nominalWins fun i s => (WithTop.coe_le_coe.mpr h).trans (least i s)
      · have low := (actual_lower_iff v parent A t b c ell ht S small large m L).2
          ⟨fun u => (WithTop.coe_le_coe.mpr (le_of_not_ge h)).trans (h0.1 u), least⟩
        obtain ⟨u, rest, w, shape, hu, hrest, hw, val⟩ := path_attained v A t b c ell ht m j ports
        refine ⟨L, u.map Sum.inl ++ spellTail j rest w, ?_, ?_, low⟩
        · have count := distinct.length_le_card
          have len : rest.length = ports.length := by simpa using congrArg List.length shape
          apply (length_segments _ u j rest w hu hrest hw).trans_le
          apply Nat.mul_le_mul_right
          simp at count
          omega
        · rw [eval_segments]
          exact val.trans attained
  obtain ⟨z,l,len,attained,low⟩ := found
  obtain ⟨u, hu, mem, order⟩ := actual_witness v parent A t b c S small large z low l attained
  refine ⟨-z, ⟨by simpa using low, ?_⟩,l.map (Sum.elim id parent), by simpa using len, u,hu,mem,?_
    ⟩
  · intro B hB
    have test := hB _ u mem
    rw [order] at test
    have h := WithTop.coe_le_coe.mp test
    linarith
  · simpa using order



/-- Formula (6) as an exact epigraph. For nonempty ports the least intercept is
the maximum of the nominal intercept and the finitely many terminal expressions.
For no ports the second conjunct is vacuous. -/
theorem endpoint_formula (m : PortMinima v A b c) (N : ℚ)
    (nom : ShortMinimum (Fintype.card d) (fun w => Switching.entryOrder v (nominal A w)) N)
    (hn : NoNegativeCycle (weights ell m.coupling)) :
    ∃ D : J → ℚ, (∀ k, ∃ j s, (j :: s).Nodup ∧ pathEnd j s = k ∧
        (D k : WithTop ℚ) = m.initial j + edgeSum (weights ell m.coupling) j s) ∧
      ∀ C : ℚ, SourceLower v S (-C : ℚ) ↔ -N ≤ C ∧
        ∀ k, -(D k + (ell k + m.terminal k)) ≤ C := by
  obtain ⟨D, _, _, low, att⟩ := shortest_distances _ hn m.initial
  refine ⟨D, att, ?_⟩
  intro C
  rw [actual_lower_iff v parent A t b c ell ht S small large m]
  constructor
  · rintro ⟨hN,hP⟩
    obtain ⟨w,_,hw⟩ := nom.2
    have base := hN w
    rw [show Switching.entryOrder v (nominal A w) = N from hw] at base
    refine ⟨by have := WithTop.coe_le_coe.mp base; linarith, ?_⟩
    intro k
    obtain ⟨j,s,_,endAt,hD⟩ := att k
    have terminal := hP j s
    rw [pathCost, endAt, ← hD, ← WithTop.coe_add] at terminal
    have := WithTop.coe_le_coe.mp terminal
    linarith
  · rintro ⟨base, each⟩
    refine ⟨fun w => (WithTop.coe_le_coe.mpr (show -C ≤ N by linarith)).trans (nom.1 w), ?_⟩
    intro j s
    have bound := each (pathEnd j s)
    have h := WithTop.coe_le_coe.mpr (show -C ≤ D (pathEnd j s) + (ell (pathEnd j s) + m.terminal (pathEnd j s)) by linarith)
    rw [WithTop.coe_add] at h
    exact h.trans (add_le_add_right (low j s) _)


end Actual

section Cycles

variable {K d α J : Type*} [Field K] [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
private theorem trace_outer (a : K) (x y : d → K) :
    (a • rankOne x y).trace = a * (y ⬝ᵥ x) := by
  rw [Matrix.trace_smul]
  change a * _ = a * _
  congr 1
  simp [Matrix.trace, Matrix.diag, rankOne, dotProduct, mul_comm]

private theorem square_outer (a : K) (x y : d → K) :
    (a • rankOne x y) * (a • rankOne x y) = (a • rankOne x y).trace • (a • rankOne x y) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, outer_pair, trace_outer]
  simp only [smul_smul]
  congr 1
  ring

variable (v : AddValuation K (WithTop ℚ)) (A : α → Matrix d d K)
    (t : J → K) (b c : J → d → K) (ell : J → ℚ) (ht : ∀ j, v (t j) = (ell j : WithTop ℚ))
    (m : PortMinima v A b c)
include ht

/-- A closed port sequence has a chronological augmented word whose trace realizes
its total edge weight. Unlike an arbitrary word, its matrix satisfies X² = tr(X) X. -/
theorem cycle_product (j : J) (s : List J) :
    ∃ l : List (α ⊕ J), l.length ≤ (s.length + 1) * Fintype.card d ∧
      v (evaluate A (errorMatrix t b c) l).trace = edgeSum (weights ell m.coupling) j (s ++ [j]) ∧
      let X := evaluate A (errorMatrix t b c) l; X * X = X.trace • X := by
  obtain ⟨rest, shape, short, value⟩ := scalar_attained v A t b c ell ht m j s
  obtain ⟨w, hw, coupling⟩ := (m.coupling_min (pathEnd j s) j).2
  dsimp only at coupling
  let l := spellTail j rest w
  have factor : evaluate A (errorMatrix t b c) l =
      portScalar A t b c j rest • rankOne (b j) (c (pathEnd j s) ᵥ* nominal A w) := by
    have source := product_factor A t b c j rest 1 (nominal A w)
    rw [one_mul, Matrix.one_mulVec, shape] at source
    exact (eval_tail A t b c j rest w).trans source
  refine ⟨l, ?_, ?_, ?_⟩
  · have len : rest.length = s.length := by simpa using congrArg List.length shape
    simpa [l,len] using length_tail (Fintype.card d) j rest w short hw
  · rw [factor, trace_outer, v.map_mul, value, coupling, cost_append]
    simp [edgeSum, weights, add_assoc]
  · dsimp only
    rw [factor]
    exact square_outer _ _ _

omit [DecidableEq d] ht in
private theorem scale_order [Nonempty d] (z : K) (X : Matrix d d K) :
    Switching.entryOrder v (z • X) = v z + Switching.entryOrder v X := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty : (Finset.univ : Finset (d × d)).Nonempty) (fun ij => v (X ij.1 ij.2))
  rw [Finset.inf'_eq_inf] at hi
  change Switching.entryOrder v X = v (X i.1 i.2) at hi
  apply le_antisymm
  · rw [hi, ← v.map_mul]
    exact (Switching.le_entryOrder_iff v _ _).mp le_rfl i.1 i.2
  · apply (Switching.le_entryOrder_iff v _ _).mpr
    intro j k
    change _ ≤ v (z * X j k)
    rw [v.map_mul]
    exact add_le_add_left ((Switching.le_entryOrder_iff v _ _).mp le_rfl j k) _

/-- Finite negative cycles produce an actual short augmented period with powers
whose order crosses every prescribed rational lower bound. -/
theorem negative_period [Fintype J] [Nonempty d] (neg : ¬NoNegativeCycle (weights ell m.coupling)) :
    ∃ l : List (α ⊕ J), l.length ≤ Fintype.card J * Fintype.card d ∧
      let X := evaluate A (errorMatrix t b c) l
      v X.trace < 0 ∧ (∀ n : ℕ, X ^ (n+1) = X.trace ^ n • X) ∧
        ∀ L : ℚ, ∃ n : ℕ, Switching.entryOrder v (X ^ (n+1)) < L := by
  classical
  have bad : ¬NonnegativeSimpleCycles (weights ell m.coupling) := fun h => neg ((noNegative_iff_simple _).2 h)
  unfold NonnegativeSimpleCycles at bad
  push_neg at bad
  obtain ⟨j,s,hs,cycle⟩ := bad
  obtain ⟨l, len, tr, sq⟩ := cycle_product v A t b c ell ht m j s
  let X := evaluate A (errorMatrix t b c) l
  have negTrace : v X.trace < 0 := tr.trans_lt cycle
  have powers (n : ℕ) : X^(n+1) = X.trace^n • X := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ X (n+1), ih, Matrix.smul_mul, sq, smul_smul, pow_succ]
  refine ⟨l, len.trans (Nat.mul_le_mul_right _ (by simpa using hs.length_le_card)), negTrace, powers, ?_⟩
  intro L
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt negTrace)
  have nq : q < 0 := WithTop.coe_lt_zero.mp (hq ▸ negTrace)
  have nonzero : X ≠ 0 := by
    intro zero
    simp [zero] at negTrace
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (fun h => nonzero ((Switching.entryOrder_eq_top v X).mp h))
  obtain ⟨n, hn⟩ := exists_nat_gt ((r-L) / -q)
  have more := (div_lt_iff₀ (neg_pos.mpr nq)).mp hn
  refine ⟨n, ?_⟩
  rw [powers, scale_order, v.map_pow, ← hq, ← hr, ← WithTop.coe_nsmul, ← WithTop.coe_add]
  apply WithTop.coe_lt_coe.mpr
  rw [nsmul_eq_mul]
  linarith


omit ht in
private theorem eval_repeated (A : α → Matrix d d K) (E : J → Matrix d d K) (l : List (α ⊕ J)) (n : ℕ) :
    evaluate A E (repeatEdges l n) = (evaluate A E l)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatEdges, eval_append, ih, pow_succ']

/-- The short negative augmented period gives an actual changing-perturbation
witness crossing any chosen bound on its repeated parent word. -/
theorem negative_actual [Fintype J] [DecidableEq α] [Nonempty d]
    (parent : J → α) (S : α → Set (Matrix d d K))
    (small : ∀ a, Switching.variants (A a) (restricted parent (errorMatrix t b c) a) ⊆ S a)
    (large : ∀ a, S a ⊆ Switching.actual (Switching.integers v) (A a) (restricted parent (errorMatrix t b c) a))
    (neg : ¬NoNegativeCycle (weights ell m.coupling)) :
    ∃ l : List (α ⊕ J), l.length ≤ Fintype.card J * Fintype.card d ∧
      v (evaluate A (errorMatrix t b c) l).trace < 0 ∧ ∀ L : ℚ, ∃ n : ℕ,
      let w := (repeatEdges l (n+1)).map (Sum.elim id parent)
      ∃ u ∈ Switching.products (fun a => Switching.variants (A a) (restricted parent (errorMatrix t b c) a)) w,
        u ∈ Switching.products S w ∧ Switching.entryOrder v u < L := by
  obtain ⟨l, len, traceNeg, _, unbounded⟩ := negative_period v A t b c ell ht m neg
  refine ⟨l, len, traceNeg, ?_⟩
  intro L
  obtain ⟨n, below⟩ := unbounded L
  let period := repeatEdges l (n+1)
  let w := period.map (Sum.elim id parent)
  obtain ⟨u, hu, _, hG⟩ := Switching.switching_minimum_between v A (restricted parent (errorMatrix t b c))
    S small large w
  have comparison := hG.2 ⟨_, eval_mem parent A (errorMatrix t b c) period, rfl⟩
  rw [show evaluate A (errorMatrix t b c) period = _ from eval_repeated A (errorMatrix t b c) l (n+1)] at comparison
  exact ⟨n,u,hu,Switching.products_mono small w hu, comparison.trans_lt below⟩


end Cycles

section Physical

variable {K d α J R : Type*} [Field K] [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype J] [DecidableEq α] [CommRing R]

def normalizedNominal (π : Kˣ) (n : α → ℤ) (T : α → Matrix d d K) (a : α) :=
  ((π ^ (-(n a)) : Kˣ) : K) • T a

def portScale (π p : Kˣ) (parent : J → α) (n : α → ℤ) (M : J → ℤ) (j : J) : K :=
  ((π ^ (-(n (parent j))) * p ^ M j : Kˣ) : K)

def physicalLetters {v : AddValuation K (WithTop ℚ)} (φ : R →+* Switching.integers v)
    (π p : Kˣ) (parent : J → α) (n : α → ℤ) (M : J → ℤ) (T : α → Matrix d d K)
    (b c : J → d → K) (a : α) : Set (Matrix d d K) :=
  (fun X => ((π ^ (-(n a)) : Kˣ) : K) • X) '' Switching.restrictedActual φ (T a)
    (fun j : {j // parent j = a} => ((p ^ M j.val : Kˣ) : K) • rankOne (b j.val) (c j.val))

variable (v : AddValuation K (WithTop ℚ)) (φ : R →+* Switching.integers v)
    (π p : Kˣ) (parent : J → α) (n : α → ℤ) (M : J → ℤ) (T : α → Matrix d d K)
    (b c : J → d → K)

omit [Nonempty d] in
theorem physical_between (a : α) :
  (Switching.variants (normalizedNominal π n T a) (restricted parent (errorMatrix (portScale π p parent n M) b c) a)
    ⊆ physicalLetters φ π p parent n M T b c a) ∧
  (physicalLetters φ π p parent n M T b c a ⊆ Switching.actual (Switching.integers v)
    (normalizedNominal π n T a) (restricted parent (errorMatrix (portScale π p parent n M) b c) a)) := by
  have equal : physicalLetters φ π p parent n M T b c a =
      Switching.restrictedActual φ (normalizedNominal π n T a)
        (restricted parent (errorMatrix (portScale π p parent n M) b c) a) := by
    unfold physicalLetters
    rw [Switching.scale_restricted]
    apply congrArg (Switching.restrictedActual φ (normalizedNominal π n T a))
    funext j
    simp [restricted, errorMatrix, portScale, j.property, smul_smul]
  rw [equal]
  exact Switching.restricted_between φ _ _

/-- Source-bound physical RS.02. Each integral coefficient may be chosen
independently at its declared occurrence. The weights are exactly M_j-q_parent,
with both fractional powers interpreted in the specified ramified field. -/
theorem physical_bounded_iff [IsPrincipalIdealRing (Switching.integers v)]
    (D : ℕ) (hD : D ≠ 0) (hp : π ^ D = p)
    (hπ : v (π : K) = ((1 / (D : ℚ) : ℚ) : WithTop ℚ))
    (hb : ∀ j, b j ≠ 0) (hc : ∀ j, c j ≠ 0) :
    (∃ z : ℚ, SourceLower v (physicalLetters φ π p parent n M T b c) z) ↔
      NominalBounded v (normalizedNominal π n T) ∧
        ∃ m : PortMinima v (normalizedNominal π n T) b c,
          NoNegativeCycle (weights (fun j => (M j : ℚ) - n (parent j) / (D : ℚ)) m.coupling) := by
  have ht := fun j => (Switching.parent_and_port_values v π p D hD hp hπ (M j) (n (parent j))).2
  have between := physical_between v φ π p parent n M T b c
  apply source_bounded_iff v parent (normalizedNominal π n T) (portScale π p parent n M) b c _
    ht _ (fun a => (between a).1) (fun a => (between a).2) π (1 / (D : ℚ)) _ hπ hb hc
  exact one_div_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hD)


/-- Physical specialization of the attaining least-intercept theorem with the
original coefficient ring, parent rates, port strengths, and source matrices. -/
theorem physical_sharp [IsPrincipalIdealRing (Switching.integers v)]
    (D : ℕ) (hD : D ≠ 0) (hp : π ^ D = p)
    (hπ : v (π : K) = ((1 / (D : ℚ) : ℚ) : WithTop ℚ))
    (m : PortMinima v (normalizedNominal π n T) b c) (H : NominalBounded v (normalizedNominal π n T))
    (hn : NoNegativeCycle (weights (fun j => (M j : ℚ) - n (parent j) / (D : ℚ)) m.coupling)) :
    ∃ C : ℚ, IsLeast {B : ℚ | SourceLower v (physicalLetters φ π p parent n M T b c) (-B : ℚ)} C ∧
      ∃ w : List α, w.length < (Fintype.card J + 1) * Fintype.card d ∧
        ∃ u ∈ Switching.products (fun a => Switching.variants (normalizedNominal π n T a)
            (restricted parent (errorMatrix (portScale π p parent n M) b c) a)) w,
          u ∈ Switching.products (physicalLetters φ π p parent n M T b c) w ∧
          Switching.entryOrder v u = (-C : ℚ) := by
  have ht := fun j => (Switching.parent_and_port_values v π p D hD hp hπ (M j) (n (parent j))).2
  have between := physical_between v φ π p parent n M T b c
  exact sharp_actual v parent (normalizedNominal π n T) (portScale π p parent n M) b c _
    ht _ (fun a => (between a).1) (fun a => (between a).2) m π (1 / (D : ℚ))
    (one_div_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hD)) hπ H hn


end Physical

/-- A genuine rank-two perturbation with every entry a unit and square zero.
A minimum-entry graph for arbitrary ranks loses this complete cancellation. -/
theorem rank_two_cancellation :
    ∃ X : Matrix (Fin 4) (Fin 4) ℚ, X.rank = 2 ∧ X * X = 0 ∧
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      ∀ v : AddValuation ℚ (WithTop ℚ),
        Switching.entryOrder v X = 0 ∧ Switching.entryOrder v (X * X) = ⊤ := by
  let X : Matrix (Fin 4) (Fin 4) ℚ := !![1,1,1,1; 1,-1,1,-1; -1,-1,-1,-1; -1,1,-1,1]
  let U : Matrix (Fin 4) (Fin 2) ℚ := !![1,0; 0,1; -1,0; 0,-1]
  let V : Matrix (Fin 2) (Fin 4) ℚ := !![1,1,1,1; 1,-1,1,-1]
  let L : Matrix (Fin 2) (Fin 4) ℚ := !![1/2,1/2,0,0; 1/2,-1/2,0,0]
  let R : Matrix (Fin 4) (Fin 2) ℚ := !![1,0; 0,1; 0,0; 0,0]
  have factors : U * V = X := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U, V, X, Matrix.mul_apply, Fin.sum_univ_succ]
  have minor : L * X * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L, R, X, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
  have sq : X * X = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, Matrix.mul_apply, Fin.sum_univ_succ]
  have unitEntries : ∀ i j, X i j = 1 ∨ X i j = -1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [X]
  refine ⟨X, ?_,sq,unitEntries,?_⟩
  · apply le_antisymm
    · rw [← factors]
      exact (Matrix.rank_mul_le_left U V).trans U.rank_le_width
    · have bound := (Matrix.rank_mul_le_left (L*X) R).trans (Matrix.rank_mul_le_right L X)
      simpa [minor] using bound
  · intro v
    have zero (i j) : v (X i j) = 0 := by rcases unitEntries i j with h | h <;> simp [h]
    have lo := (Switching.le_entryOrder_iff v 0 X).2 (fun i j => (zero i j).ge)
    have hi := (Switching.le_entryOrder_iff v _ X).1 le_rfl 0 0
    exact ⟨(hi.trans_eq (zero 0 0)).antisymm lo, (Switching.entryOrder_eq_top v _).2 sq⟩








end SpectralCertificates.RankOneGraph

