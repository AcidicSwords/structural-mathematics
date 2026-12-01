import SpectralCertificates.CriticalRate
import SpectralCertificates.ContextualDegree
import Mathlib.Data.ZMod.Basic

namespace SpectralCertificates.InteractionCollapse

open Matrix ContextualInteraction
open scoped Matrix

section Products

variable {r : ℕ} {σ : Type*}

private def entryDiv (m : ℤ) (A : Mat r) := ∀ i j, m ∣ A i j

private theorem mul_div {a b : ℤ} {A B : Mat r} (hA : entryDiv a A) (hB : entryDiv b B) :
    entryDiv (a*b) (A*B) := by
  intro i j
  change a*b ∣ ∑ k, A i k * B k j
  exact Finset.dvd_sum fun k _ => mul_dvd_mul (hA i k) (hB k j)

private theorem discard_tail {m : ℤ} {A : Mat r} (h : entryDiv m A) (B : Mat r) : entryDiv m (A*B) := by
  simpa using mul_div h (show entryDiv 1 B from fun _ _ => one_dvd _)

private theorem block_powers (A : σ → Mat r) (p : ℤ)
    (base : ∀ w : List σ, w.length = r → entryDiv p (w.map A).prod) (e : ℕ) :
    ∀ w : List σ, r*e ≤ w.length → entryDiv (p^e) (w.map A).prod := by
  induction e with
  | zero => exact fun w _ _ _ => by simp
  | succ e ih =>
    intro w hw
    have hr : r ≤ w.length := by rw [Nat.mul_succ] at hw; omega
    have left := base (w.take r) (by simp [List.length_take,hr])
    have right := ih (w.drop r) (by rw [Nat.mul_succ] at hw; simp [List.length_drop]; omega)
    have all := mul_div left right
    rw [← List.prod_append,← List.map_append,List.take_append_drop] at all
    simpa [pow_succ'] using all

private theorem prod_cast {K : Type*} [CommRing K] (ρ : ℤ →+* K) (A : σ → Mat r) (w : List σ) :
    ((w.map A).prod).map ρ = (w.map fun a => (A a).map ρ).prod := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.map_cons,List.prod_cons,Matrix.map_mul,ih]

private theorem reduce_zero (p : ℕ) (A : σ → Mat r) (w : List σ) :
    entryDiv (p:ℤ) (w.map A).prod ↔ (w.map fun a => (A a).map (Int.castRingHom (ZMod p))).prod = 0 := by
  rw [← prod_cast]
  constructor
  · intro h
    ext i j
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h i j)
  · intro h i j
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun (congrFun h i) j)

private theorem exact_zero (A : σ → Mat r) (w : List σ) :
    (w.map A).prod = 0 ↔ (w.map fun a => (A a).map (Int.castRingHom ℚ)).prod = 0 := by
  rw [← prod_cast]
  constructor
  · intro h; simp [h]
  · intro h
    ext i j
    exact_mod_cast (show (((w.map A).prod i j : ℤ) : ℚ) = 0 from congrFun (congrFun h i) j)

private theorem zero_after {K : Type*} [CommRing K] (A : σ → Matrix (Fin r) (Fin r) K) {k : ℕ}
    (hk : ∀ w : List σ, w.length = k → (w.map A).prod = 0) (w : List σ) (long : k ≤ w.length) :
    (w.map A).prod = 0 := by
  have eq := hk (w.take k) (by simp [List.length_take,long])
  rw [← List.take_append_drop k w,List.map_append,List.prod_append,eq,zero_mul]

private theorem survives_each (p : ℕ) [Fact p.Prime] (A : σ → Mat r)
    (no : ¬∀ w : List σ, w.length=r → entryDiv (p:ℤ) (w.map A).prod) (k : ℕ) :
    ∃ w : List σ, w.length=k ∧ ¬entryDiv (p:ℤ) (w.map A).prod := by
  by_contra! dead
  let Z := fun a => (A a).map (Int.castRingHom (ZMod p))
  have hk (w : List σ) (n : w.length=k) : (w.map Z).prod = 0 := (reduce_zero p A w).1 (dead w n)
  have nil := (CriticalRate.eventual_zero_iff_length_d Z).1 ⟨k,zero_after Z hk⟩
  exact no (fun w hw => (reduce_zero p A w).2 (nil w hw))

end Products

section Source

variable {α J : Type*} {r : ℕ}

/-- A one-mark step retains its entire nominal prefix and the actual named relation. -/
def markAction (T : α → Mat r) (left right : J → List α) (a : List α × J) : Mat r :=
  (a.1.map T).prod * defect T left right a.2

private def spelling (l : List (List α × J)) : List (α ⊕ J) :=
  l.flatMap fun a => a.1.map Sum.inl ++ [Sum.inr a.2]

private theorem count_append (w z : List (α ⊕ J)) : Returns.marks (w++z) = Returns.marks w + Returns.marks z := by
  induction w with
  | nil => simp [Returns.marks]
  | cons a w ih => cases a <;> simp [Returns.marks,ih,Nat.add_right_comm]

private theorem spelling_count (l : List (List α × J)) : Returns.marks (spelling l) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Returns.marks ((a.1.map Sum.inl++[Sum.inr a.2])++spelling l) = _
    rw [count_append,Returns.marks_prefix,ih]
    simp [Returns.marks,Nat.add_comm]

private theorem complete_spelling (w : List (α ⊕ J)) : ∃ (l : List (List α × J)) (tail : List α),
    l.length = Returns.marks w ∧ w = spelling l ++ tail.map Sum.inl := by
  generalize eq : Returns.marks w = k
  induction k generalizing w with
  | zero =>
    obtain ⟨tail,w⟩ := Returns.no_mark_split w eq
    exact ⟨[],tail,rfl,w⟩
  | succ k ih =>
    obtain ⟨u,j,v,eq' ,count⟩ := Returns.first_mark_split w k eq
    obtain ⟨l,t,len,rep⟩ := ih v count
    refine ⟨(u,j)::l,t,by simp [len],?_⟩
    rw [eq',rep]
    simp [spelling,List.append_assoc]

private theorem value_append (T : α → Mat r) (left right : J → List α) (w z : List (α ⊕ J)) :
    markedValue T left right (w++z) = markedValue T left right w * markedValue T left right z := by
  simp [markedValue,Returns.wordValue]

private theorem value_spelling (T : α → Mat r) (left right : J → List α) (l : List (List α × J)) :
    markedValue T left right (spelling l) = (l.map (markAction T left right)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change markedValue T left right ((a.1.map Sum.inl++[Sum.inr a.2])++spelling l) = _
    rw [value_append,ih,value_append]
    simp [markedValue,Returns.wordValue,markAction,List.map_map,Function.comp_def]

private theorem marked_row (T : α → Mat r) (left right : J → List α) (c : Fin r → ℤ)
    (w : List (α ⊕ J)) {k : ℕ} (count : Returns.marks w = k) :
    c ᵥ* markedValue T left right w ∈ rowLayer T left right c k :=
  Submodule.subset_span ⟨_,⟨w,count,rfl⟩,rfl⟩

private theorem row_blocks (T : α → Mat r) (left right : J → List α) (c : Fin r → ℤ)
    (reach : rowLayer T left right c 0 = ⊤) (k : ℕ) (m : ℤ) :
    (∀ x ∈ rowLayer T left right c k, ∀ j, m ∣ x j) ↔
      ∀ l : List (List α × J), l.length=k → entryDiv m (l.map (markAction T left right)).prod := by
  constructor
  · intro rows l len i j
    let e : Fin r → ℤ := Pi.single i 1
    have he : e ∈ rowLayer T left right c 0 := by rw [reach]; trivial
    have matrixIn : markedValue T left right (spelling l) ∈ operatorLayer T left right k :=
      Submodule.subset_span ⟨spelling l,(spelling_count l).trans len,rfl⟩
    have v := row_transport T left right c he matrixIn
    rw [zero_add] at v
    have result := rows _ v j
    simpa [e,value_spelling,Matrix.vecMul,dotProduct,Pi.single_apply,ite_mul] using result
  · intro blocks x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨_,⟨w,count,rfl⟩,rfl⟩ := hy
      obtain ⟨l,t,len,rep⟩ := complete_spelling w
      have dh := blocks l (len.trans count)
      rw [rep,value_append,value_spelling]
      have mat := discard_tail dh (markedValue T left right (t.map Sum.inl))
      intro j
      change m ∣ ∑ i, c i * ((l.map (markAction T left right)).prod * markedValue T left right (t.map Sum.inl)) i j
      exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (mat i j) _
    | zero => exact fun i => dvd_zero _
    | add x y _ _ hx hy => exact fun j => dvd_add (hx j) (hy j)
    | smul a x _ hx => exact fun j => dvd_mul_of_dvd_right (hx j) a

/-- Finiteness includes degree minus one when every observation, even order zero, vanishes. -/
def finiteDegree (T : α → Mat r) (left right : J → List α) (c b : Fin r → ℤ) (m : ℕ) :=
  ∃ N : ℕ, ∀ w : List (α ⊕ J), N ≤ Returns.marks w → (m:ℤ) ∣ observation T left right c b w

private theorem row_outputs (T : α → Mat r) (left right : J → List α) (c b : Fin r → ℤ)
    (m : ℤ) (k : ℕ) (divs : ∀ x ∈ rowLayer T left right c k, ∀ i, m ∣ x i) :
    ∀ w : List (α ⊕ J), Returns.marks w=k → m ∣ observation T left right c b w := by
  intro w count
  change m ∣ ∑ i, (c ᵥ* markedValue T left right w) i * b i
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (divs _ (marked_row T left right c w count) i) _

private theorem cleared_rows (T : α → Mat r) (left right : J → List α) (c b : Fin r → ℤ)
    (m t : ℤ) (k : ℕ) (canRead : ∀ i : Fin r, t • Pi.single i (1 : ℤ) ∈ suffixSpan T b)
    (observed : ∀ w : List (α ⊕ J), Returns.marks w=k → m ∣ observation T left right c b w) :
    ∀ x ∈ rowLayer T left right c k, ∀ i, m ∣ t*x i := by
  have embedding : mixedIdeal T left right c b k ≤ Ideal.span {m} := by
    apply Ideal.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact Ideal.mem_span_singleton.mpr (observed w hw)
  exact fun x hx i => Ideal.mem_span_singleton.mp (embedding (suffix_clearing T left right c b k t canRead x hx i))

private theorem strip_multiplier (p : ℕ) [Fact p.Prime] (t : ℤ) (ht : t≠0) {z : ℤ}
    (h : ((p^(t.natAbs.factorization p+1):ℕ):ℤ) ∣ t*z) : (p:ℤ) ∣ z := by
  by_contra hn
  have prime : p.Prime := Fact.out
  have cop := (prime.coprime_iff_not_dvd.mpr (fun d => hn (Int.natCast_dvd.mpr d))).pow_left
    (t.natAbs.factorization p+1)
  have natural : p^(t.natAbs.factorization p+1) ∣ t.natAbs*z.natAbs := by
    simpa [Int.natAbs_mul] using Int.natCast_dvd.mp h
  have impossible := (prime.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ht)).1 (cop.dvd_mul_right.mp natural)
  omega

/-- A submitted detector chart with a scalar right inverse supplies the precise
suffix reconstruction premise. The scale may be its largest Smith invariant. -/
theorem detector_reconstruction (T : α → Mat r) (b : Fin r → ℤ) (O R : Mat r) (t : ℤ)
    (columns : ∀ j, (fun i => O i j) ∈ suffixSpan T b) (inverse : O*R=t • (1:Mat r)) :
    ∀ i : Fin r, t • Pi.single i (1 : ℤ) ∈ suffixSpan T b := by
  intro i
  have combo : (∑ j, R j i • (fun k => O k j)) ∈ suffixSpan T b :=
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (columns j))
  have formula : (∑ j, R j i • (fun k => O k j)) = t • Pi.single i (1:ℤ) := by
    funext k
    have eq := congrFun (congrFun inverse k) i
    simpa [Finset.sum_apply,Matrix.mul_apply,Pi.smul_apply,smul_eq_mul,Matrix.one_apply,Pi.single_apply,
      mul_comm,eq_comm] using eq
  exact formula ▸ combo

private theorem suppress_after_blocks (T : α → Mat r) (left right : J → List α) (c b : Fin r → ℤ)
    (reach : rowLayer T left right c 0=⊤) (p : ℕ)
    (base : ∀ x ∈ rowLayer T left right c r, ∀ i, (p:ℤ) ∣ x i)
    (e : ℕ) (w : List (α ⊕ J)) (long : r*e ≤ Returns.marks w) :
      ((p^e:ℕ):ℤ) ∣ observation T left right c b w := by
  let A := markAction T left right
  have one := (row_blocks T left right c reach r (p:ℤ)).1 base
  have blocks l (len : l.length=Returns.marks w) := block_powers A (p:ℤ) one e l (len ▸ long)
  apply row_outputs T left right c b _ (Returns.marks w) _ w rfl
  apply (row_blocks T left right c reach _ _).2
  intro l len
  simpa using blocks l len

private theorem visible_at_fixed_precision (T : α → Mat r) (left right : J → List α) (c b : Fin r → ℤ)
    (reach : rowLayer T left right c 0=⊤) (p : ℕ) [Fact p.Prime] (t : ℤ) (ht : t≠0)
    (canRead : ∀ i : Fin r, t • Pi.single i (1 : ℤ) ∈ suffixSpan T b)
    (base : ¬∀ x ∈ rowLayer T left right c r, ∀ i, (p:ℤ) ∣ x i) (k : ℕ) :
    ∃ w : List (α ⊕ J), Returns.marks w=k ∧
      ¬((p^(t.natAbs.factorization p+1):ℕ):ℤ) ∣ observation T left right c b w := by
  by_contra! obs
  let A := markAction T left right
  have bad : ¬∀ w : List (List α × J), w.length=r → entryDiv (p:ℤ) (w.map A).prod :=
    fun h => base ((row_blocks T left right c reach r _).2 h)
  obtain ⟨l,len,nonzero⟩ := survives_each p A bad k
  have cleared := cleared_rows T left right c b _ t k canRead obs
  have divisible := (row_blocks T left right c reach k (p:ℤ)).1
    (fun x hx i => strip_multiplier p t ht (cleared x hx i))
  exact nonzero (divisible l len)

/-- The intrinsic row content at any order is also the common divisor criterion for
every entry of actual one-mark prefix/relation products of that order. -/
theorem content_of_mark_products (T : α → Mat r) (left right : J → List α) (c : Fin r → ℤ)
    (reach : rowLayer T left right c 0=⊤) (k m : ℕ) :
    m ∣ rowContent T left right c k ↔ ∀ l : List (List α × J), l.length=k →
      ∀ i j, (m:ℤ) ∣ (l.map (markAction T left right)).prod i j :=
  Int.natCast_dvd_natCast.symm.trans ((row_divisibility T left right c k (m:ℤ)).trans
    (row_blocks T left right c reach k _))

/-- One nonnegative intrinsic integer classifies every prime. Divisibility suppresses
all orders ≥ r·e at precision pᵉ. Failure gives an actual marked witness at every
order at one fixed precision p^(vₚ(t)+1), for the submitted suffix multiplier t. -/
theorem prime_collapse (T : α → Mat r) (left right : J → List α) (c b : Fin r → ℤ)
    (reach : rowLayer T left right c 0=⊤) (p : ℕ) [Fact p.Prime] (t : ℤ) (ht : t≠0)
    (canRead : ∀ i : Fin r, t • Pi.single i (1:ℤ) ∈ suffixSpan T b) :
    (p ∣ rowContent T left right c r ↔ ∀ e : ℕ, 0<e → finiteDegree T left right c b (p^e)) ∧
    (p ∣ rowContent T left right c r → ∀ (e : ℕ) (w : List (α ⊕ J)), r*e≤Returns.marks w →
      ((p^e:ℕ):ℤ) ∣ observation T left right c b w) ∧
    (¬p ∣ rowContent T left right c r → ∀ k : ℕ, ∃ w : List (α ⊕ J), Returns.marks w=k ∧
      ¬((p^(t.natAbs.factorization p+1):ℕ):ℤ) ∣ observation T left right c b w) := by
  have bound (div : p ∣ rowContent T left right c r) :=
    suppress_after_blocks T left right c b reach p
      ((row_divisibility T left right c r _).1 (Int.natCast_dvd_natCast.mpr div))
  have fail (bad : ¬p ∣ rowContent T left right c r) :=
    visible_at_fixed_precision T left right c b reach p t ht canRead (fun h =>
      bad (Int.natCast_dvd_natCast.mp ((row_divisibility T left right c r _).2 h)))
  refine ⟨⟨fun h e _ => ⟨r*e,bound h e⟩,?_⟩,bound,fail⟩
  intro all
  by_contra bad
  obtain ⟨N,vanish⟩ := all (t.natAbs.factorization p+1) (by omega)
  obtain ⟨w,count,mark⟩ := fail bad N
  exact mark (vanish w count.ge)

private theorem zero_criterion (M : Mat r) : entryDiv 0 M ↔ M=0 := by
  constructor
  · intro h; ext i j; exact zero_dvd_iff.mp (h i j)
  · rintro rfl; exact fun _ _ => dvd_zero _

/-- Zero intrinsic content characterizes finite exact degree. In that case every
actual marked observation from order r onwards vanishes as an integer. -/
theorem exact_collapse (T : α → Mat r) (left right : J → List α) (c b : Fin r → ℤ)
    (reach : rowLayer T left right c 0=⊤) (t : ℤ) (ht : t≠0)
    (canRead : ∀ i : Fin r, t • Pi.single i (1:ℤ) ∈ suffixSpan T b) :
    (rowContent T left right c r = 0 ↔ ∃ N : ℕ, ∀ w : List (α ⊕ J), N ≤ Returns.marks w →
      observation T left right c b w=0) ∧
    (rowContent T left right c r = 0 → ∀ w : List (α ⊕ J), r ≤ Returns.marks w → observation T left right c b w=0) := by
  let A := markAction T left right
  have zeros : rowContent T left right c r=0 ↔ ∀ w : List (List α × J), w.length=r → (w.map A).prod=0 := by
    rw [← Nat.zero_dvd,content_of_mark_products T left right c reach r 0]
    exact forall_congr' fun w => forall_congr' fun _ => zero_criterion _
  have all (h : rowContent T left right c r=0) (w : List (α ⊕ J)) (hw : r≤Returns.marks w) :
      observation T left right c b w=0 := by
    have rows := (row_blocks T left right c reach (Returns.marks w) 0).2 fun l len =>
      (zero_criterion _).2 (zero_after A (zeros.1 h) l (len ▸ hw))
    exact zero_dvd_iff.mp (row_outputs T left right c b 0 _ rows w rfl)
  refine ⟨⟨fun h => ⟨r,all h⟩,?_⟩,all⟩
  rintro ⟨N,obs⟩
  let Q := fun a => (A a).map (Int.castRingHom ℚ)
  have eventuallyZero (w : List (List α × J)) (long : N≤w.length) : (w.map Q).prod=0 := by
    have coords := cleared_rows T left right c b 0 t w.length canRead
      (fun z hz => zero_dvd_iff.mpr (obs z (hz ▸ long)))
    have rowZero (x) (hx : x∈rowLayer T left right c w.length) (i) : (0:ℤ) ∣ x i :=
      zero_dvd_iff.mpr ((mul_eq_zero.mp (zero_dvd_iff.mp (coords x hx i))).resolve_left ht)
    exact (exact_zero A w).1 ((zero_criterion _).1 ((row_blocks T left right c reach w.length 0).1 rowZero w rfl))
  have nil := (CriticalRate.eventual_zero_iff_length_d Q).1 ⟨N,eventuallyZero⟩
  exact zeros.2 (fun w hw => (exact_zero A w).2 (nil w hw))

/-- Rank zero gives the zero classifier and zero outputs for every word, including the empty word. -/
theorem rank_zero (T : α → Mat 0) (left right : J → List α) (c b : Fin 0 → ℤ) :
    rowContent T left right c 0=0 ∧ ∀ w : List (α ⊕ J), observation T left right c b w=0 := by
  have h := (row_divisibility T left right c 0 0).2 (fun _ _ i => Fin.elim0 i)
  exact ⟨by simpa using h,fun w => by simp [observation,dotProduct]⟩

/-- At a fixed positive composite modulus the degree is finite exactly when its
finitely many actual prime-power components each have finite observed degree. -/
theorem composite_components (T : α → Mat r) (left right : J → List α) (c b : Fin r → ℤ)
    (m : ℕ) (hm : m≠0) : finiteDegree T left right c b m ↔
      ∀ p ∈ m.primeFactors, finiteDegree T left right c b (p^m.factorization p) := by
  classical
  constructor
  · rintro ⟨N,tail⟩ p _
    exact ⟨N,fun w hw => (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m p)).trans (tail w hw)⟩
  · intro parts
    choose N stable using fun p : {q // q ∈ m.primeFactors} => parts p.val p.property
    refine ⟨Finset.univ.sup N,fun w long => Int.natCast_dvd.mpr ?_⟩
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ m).2
    intro p k prime divides
    rcases k with _|k
    · simp
    have pd : p ∣ m := (dvd_pow_self p (Nat.succ_ne_zero k)).trans divides
    have member := Nat.mem_primeFactors.mpr ⟨prime,pd,hm⟩
    let j : {q // q ∈ m.primeFactors} := ⟨p,member⟩
    have threshold : N j ≤ Returns.marks w := (Finset.le_sup (Finset.mem_univ j)).trans long
    have d := Int.natCast_dvd.mp (stable j w threshold)
    exact (pow_dvd_pow p ((prime.pow_dvd_iff_le_factorization hm).1 divides)).trans d

/-- A reachable source with a full-rank suffix lattice supplies its own Smith detector
basis. One intrinsic integer classifies prime collapse, and the same source's largest
Smith valuation gives the single detecting precision in the noncollapsing case. -/
theorem intrinsic_classification (T : α → Mat r) (left right : J → List α) (c b : Fin r → ℤ)
    (reachable : HankelRealization.reachable (HankelRealization.matrixSystem T c b) = ⊤)
    (full : Module.finrank ℤ (suffixSpan T b) = r) :
    ∃ (B : Basis (Fin r) ℤ (Fin r → ℤ)) (D : Basis (Fin r) ℤ (suffixSpan T b)) (a : Fin r → ℤ),
      (∀ i, (D i : Fin r → ℤ) = a i • B i) ∧ (∀ i, a i≠0) ∧
      (∀ p : ℕ, p.Prime →
        (p ∣ rowContent T left right c r ↔ ∀ e : ℕ, 0<e → finiteDegree T left right c b (p^e)) ∧
        (p ∣ rowContent T left right c r → ∀ (e : ℕ) (w : List (α ⊕ J)), r*e≤Returns.marks w →
          ((p^e:ℕ):ℤ) ∣ observation T left right c b w) ∧
        (¬p ∣ rowContent T left right c r → ∀ k : ℕ, ∃ w : List (α ⊕ J), Returns.marks w=k ∧
          ¬((p^(Finset.univ.sup (fun i => padicValNat p (a i).natAbs)+1):ℕ):ℤ) ∣
            observation T left right c b w)) ∧
      (rowContent T left right c r = 0 ↔ ∃ N : ℕ, ∀ w : List (α ⊕ J), N ≤ Returns.marks w →
        observation T left right c b w=0) ∧
      (rowContent T left right c r = 0 → ∀ w : List (α ⊕ J), r ≤ Returns.marks w → observation T left right c b w=0) := by
  obtain ⟨B,D,a,diag,nz,L,hL,clear,vals,_⟩ := suffix_smith_offset T left right c b full
  have reach := (row_zero_reachable T left right c b).trans reachable
  have nt : (L:ℤ)≠0 := Nat.cast_ne_zero.mpr hL.ne'
  have reads (i : Fin r) := clear (Pi.single i 1)
  refine ⟨B,D,a,diag,nz,?_,exact_collapse T left right c b reach L nt reads⟩
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  have result := prime_collapse T left right c b reach p L nt reads
  simpa only [Int.natAbs_natCast,vals p hp] using result

end Source
end SpectralCertificates.InteractionCollapse

noncomputable section
namespace SpectralCertificates.InteractionCollapse

open Matrix ContextualInteraction HankelRealization Horizon
open scoped Matrix

section Canonical

variable {α J : Type*} {r : ℕ}

def hankelActions (F : List α → ℤ) (B : Basis (Fin r) ℤ (rowSpan F)) (a : α) : Mat r :=
  fun i => B.equivFun ((canonical F).step a (B i))

def hankelInitial (F : List α → ℤ) (B : Basis (Fin r) ℤ (rowSpan F)) : Fin r → ℤ :=
  B.equivFun (canonical F).initial

def hankelDetector (F : List α → ℤ) (B : Basis (Fin r) ℤ (rowSpan F)) : Fin r → ℤ :=
  fun i => (canonical F).output (B i)

private theorem chart_step (F : List α → ℤ) (B : Basis (Fin r) ℤ (rowSpan F))
    (a : α) (x : rowSpan F) : B.equivFun ((canonical F).step a x) = B.equivFun x ᵥ* hankelActions F B a := by
  have sum := congrArg (fun y => B.equivFun ((canonical F).step a y)) (B.sum_repr x)
  dsimp only at sum
  rw [map_sum,map_sum] at sum
  funext j
  have coords := congrFun sum j
  simpa only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecMul,dotProduct,hankelActions,
    Basis.equivFun_apply] using coords.symm

private theorem chart_read (F : List α → ℤ) (B : Basis (Fin r) ℤ (rowSpan F)) (x : rowSpan F) :
    (canonical F).output x = B.equivFun x ⬝ᵥ hankelDetector F B := by
  have sum := congrArg (canonical F).output (B.sum_repr x)
  rw [map_sum] at sum
  simpa [Basis.equivFun_apply,dotProduct,hankelDetector] using sum.symm

private theorem chart_word (F : List α → ℤ) (B : Basis (Fin r) ℤ (rowSpan F)) (w : List α) (x : rowSpan F) :
    B.equivFun (run (canonical F).step x w) = B.equivFun x ᵥ* (w.map (hankelActions F B)).prod := by
  induction w generalizing x with
  | nil => simp [run]
  | cons a w ih => rw [run,ih,chart_step,Matrix.vecMul_vecMul,List.map_cons,List.prod_cons]

open private future_apply matrix_word from SpectralCertificates.HankelRealization in
private theorem chart_facts (F : List α → ℤ) (B : Basis (Fin r) ℤ (rowSpan F)) :
    let A := hankelActions F B
    let c := hankelInitial F B
    let b := hankelDetector F B
    series (matrixSystem A c b) = F ∧ reachable (matrixSystem A c b)=⊤ ∧
      Module.finrank ℤ (suffixSpan A b)=r := by
  let A := hankelActions F B
  let c := hankelInitial F B
  let b := hankelDetector F B
  let P := matrixSystem A c b
  have futureEq (x : rowSpan F) : future P (B.equivFun x) = x.val := by
    rw [← (canonical_exact F).2 x]
    funext w
    rw [matrix_future,Matrix.dotProduct_mulVec,← chart_word,← chart_read,future_apply]
  have seriesEq : series P = F := futureEq (canonical F).initial
  have generated : reachable P = ⊤ := by
    have transfer : (reachable (canonical F)).map B.equivFun.toLinearMap = reachable P := by
      rw [reachable,Submodule.map_span,← Set.range_comp',reachable]
      apply congrArg (Submodule.span ℤ)
      apply congrArg Set.range
      funext w
      rw [matrix_word]
      exact chart_word F B w _
    rw [← transfer,canonical_generated,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr B.equivFun.surjective
  have inj : Function.Injective (pairing A c b) := by
    intro x y h
    have equal : future P x.val = future P y.val := by
      funext w
      let s : suffixSpan A b := ⟨(w.map A).prod *ᵥ b,Submodule.subset_span ⟨w,rfl⟩⟩
      exact (matrix_future A c b x.val w).trans ((congrArg (fun l => l s) h).trans (matrix_future A c b y.val w).symm)
    have fx := futureEq (B.equivFun.symm x.val)
    have fy := futureEq (B.equivFun.symm y.val)
    simp only [LinearEquiv.apply_symm_apply] at fx fy
    have can : B.equivFun.symm x.val = B.equivFun.symm y.val := Subtype.ext (fx.symm.trans (equal.trans fy))
    exact Subtype.ext (B.equivFun.symm.injective can)
  let S := suffixSpan A b
  let β := Module.finBasis ℤ S
  let dual : (Fin (Module.finrank ℤ S) → ℤ) ≃ₗ[ℤ] Module.Dual ℤ S := β.constr ℤ
  letI : Module.Finite ℤ (Module.Dual ℤ S) := Module.Finite.equiv dual
  have lower := LinearMap.finrank_le_finrank_of_injective inj
  change Module.finrank ℤ (reachable P) ≤ Module.finrank ℤ (Module.Dual ℤ S) at lower
  rw [generated,finrank_top,← dual.finrank_eq] at lower
  have upper := Submodule.finrank_le (suffixSpan A b)
  exact ⟨seriesEq,generated,le_antisymm (by simpa using upper) (by simpa using lower)⟩

open private wordLinear from SpectralCertificates.HankelRealization in
private def markedStep (F : List α → ℤ) (left right : J → List α) : α ⊕ J → (rowSpan F →ₗ[ℤ] rowSpan F) :=
  Sum.elim (canonical F).step (fun j => wordLinear (canonical F).step (left j) - wordLinear (canonical F).step (right j))

def markedHankelState (F : List α → ℤ) (left right : J → List α) (w : List (α ⊕ J)) :=
  run (markedStep F left right) (canonical F).initial w

open private word_apply from SpectralCertificates.HankelRealization in
private theorem marked_chart_word (F : List α → ℤ) (B : Basis (Fin r) ℤ (rowSpan F))
    (left right : J → List α) (w : List (α ⊕ J)) (x : rowSpan F) :
    B.equivFun (run (markedStep F left right) x w) =
      B.equivFun x ᵥ* markedValue (hankelActions F B) left right w := by
  induction w generalizing x with
  | nil => simp [run,markedValue,Returns.wordValue]
  | cons a w ih =>
    rw [run,ih]
    cases a with
    | inl a =>
      rw [show markedStep F left right (Sum.inl a) = (canonical F).step a from rfl,chart_step,Matrix.vecMul_vecMul]
      rfl
    | inr j =>
      simp only [markedStep,Sum.elim_inr,LinearMap.sub_apply,word_apply,map_sub,chart_word,← Matrix.vecMul_sub,
        Matrix.vecMul_vecMul]
      rfl

/-- The intrinsic integer is defined on the source's own integral Hankel row span.
It is the nonnegative generator of all integral linear readings of actual marked states. -/
def hankelContent (F : List α → ℤ) (left right : J → List α) (k : ℕ) : ℕ :=
  (Submodule.IsPrincipal.generator (Ideal.span {z : ℤ | ∃ (w : List (α ⊕ J)) (φ : rowSpan F →ₗ[ℤ] ℤ),
    Returns.marks w=k ∧ φ (markedHankelState F left right w)=z})).natAbs

private theorem hankel_divisibility (F : List α → ℤ) (left right : J → List α) (k m : ℕ) :
    m ∣ hankelContent F left right k ↔ ∀ (w : List (α ⊕ J)), Returns.marks w=k →
      ∀ φ : rowSpan F →ₗ[ℤ] ℤ, (m:ℤ) ∣ φ (markedHankelState F left right w) := by
  let V := {z : ℤ | ∃ (w : List (α ⊕ J)) (φ : rowSpan F →ₗ[ℤ] ℤ),
    Returns.marks w=k ∧ φ (markedHankelState F left right w)=z}
  let I := Ideal.span V
  change m ∣ (Submodule.IsPrincipal.generator I).natAbs ↔ _
  rw [← Int.natCast_dvd,← Ideal.mem_span_singleton]
  have iff : Submodule.IsPrincipal.generator I ∈ (Ideal.span {(m:ℤ)} : Ideal ℤ) ↔
      I ≤ Ideal.span {(m:ℤ)} := by
    conv_rhs => rw [← Ideal.span_singleton_generator I]
    exact (Ideal.span_singleton_le_iff_mem _).symm
  rw [iff]
  change Ideal.span V ≤ _ ↔ _
  rw [Ideal.span_le]
  constructor
  · intro h w hw φ
    exact Ideal.mem_span_singleton.mp (h ⟨w,φ,hw,rfl⟩)
  · rintro h _ ⟨w,φ,hw,rfl⟩
    exact Ideal.mem_span_singleton.mpr (h w hw φ)

/-- Every integral basis of the actual Hankel lattice yields the same marked row content. -/
theorem hankel_content_in_basis (F : List α → ℤ) (B : Basis (Fin r) ℤ (rowSpan F))
    (left right : J → List α) (k : ℕ) :
    hankelContent F left right k = rowContent (hankelActions F B) left right (hankelInitial F B) k := by
  let A := hankelActions F B
  let c := hankelInitial F B
  have iff (m : ℕ) : m ∣ hankelContent F left right k ↔ m ∣ rowContent A left right c k := by
    rw [hankel_divisibility,← Int.natCast_dvd_natCast,row_divisibility]
    constructor
    · intro all y hy
      induction hy using Submodule.span_induction with
      | mem y mem =>
        obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := mem
        intro j
        have h := all w hw ((LinearMap.proj j).comp B.equivFun.toLinearMap)
        change (m:ℤ) ∣ B.equivFun (markedHankelState F left right w) j at h
        rw [markedHankelState,marked_chart_word] at h
        exact h
      | zero => exact fun _ => dvd_zero _
      | add _ _ _ _ h g => exact fun j => dvd_add (h j) (g j)
      | smul a _ _ h => exact fun j => dvd_mul_of_dvd_right (h j) a
    · intro divs w hw φ
      let x := markedHankelState F left right w
      have coord (i : Fin r) : (m:ℤ) ∣ B.repr x i := by
        change (m:ℤ) ∣ B.equivFun (run _ _ w) i
        rw [marked_chart_word]
        exact divs _ (Submodule.subset_span ⟨_,⟨w,hw,rfl⟩,rfl⟩) i
      have sum := congrArg φ (B.sum_repr x)
      rw [map_sum] at sum
      change (m:ℤ) ∣ φ x
      rw [← sum]
      exact Finset.dvd_sum fun i _ => by simpa using dvd_mul_of_dvd_left (coord i) (φ (B i))
  exact Nat.dvd_antisymm ((iff _).1 dvd_rfl) ((iff _).2 dvd_rfl)

end Canonical

section RawSource

variable {α J : Type*} {d : ℕ}

/-- Every finite integral matrix presentation realizes its own finite free integral
Hankel chart. The chosen basis provides fully reachable integral coordinates and the
actual suffix lattice has full intrinsic rank. All marked readings are preserved. -/
theorem raw_hankel_chart (T : α → Mat d) (c b : Fin d → ℤ) (left right : J → List α) :
    let F := series (matrixSystem T c b)
    let r := Module.finrank ℤ (rowSpan F)
    ∃ B : Basis (Fin r) ℤ (rowSpan F),
      let A := hankelActions F B
      let c' := hankelInitial F B
      let b' := hankelDetector F B
      series (matrixSystem A c' b') = F ∧ reachable (matrixSystem A c' b') = ⊤ ∧
        Module.finrank ℤ (suffixSpan A b')=r ∧
        ∀ w : List (α ⊕ J), observation T left right c b w = observation A left right c' b' w := by
  let F := series (matrixSystem T c b)
  let H := rowSpan F
  obtain ⟨e,_⟩ := pairing_realizes_rows T c b
  letI : Module.Finite ℤ (LinearMap.range (pairing T c b)) := (finite_free_integral T c b).2.2.2.2.1
  letI : Module.Free ℤ (LinearMap.range (pairing T c b)) := (finite_free_integral T c b).2.2.2.2.2
  letI : Module.Finite ℤ H := Module.Finite.equiv e
  letI : Module.Free ℤ H := Module.Free.of_equiv e
  let B := Module.finBasis ℤ H
  let A := hankelActions F B
  let c' := hankelInitial F B
  let b' := hankelDetector F B
  obtain ⟨seriesEq,reach,full⟩ := chart_facts F B
  refine ⟨B,seriesEq,reach,full,?_⟩
  apply (ContextualDegree.ordinary_eq_iff_marked_eq (RingHom.id ℤ) T A left right c b c' b').1
  intro w
  have eq := congrFun seriesEq.symm w
  change future (matrixSystem T c b) c w = future (matrixSystem A c' b') c' w at eq
  rw [matrix_future,matrix_future,Matrix.dotProduct_mulVec,Matrix.dotProduct_mulVec] at eq
  exact eq

/-- The canonical classifier works on every finite integral raw source, including
unreachable, unobservable and rank-zero presentations. Its integer is defined only
by the ordinary word series and the stated relations. Survival is witnessed by the
original marked observations in their given raw coordinates. -/
theorem raw_prime_classification (T : α → Mat d) (c b : Fin d → ℤ) (left right : J → List α) :
    let F := series (matrixSystem T c b)
    let r := Module.finrank ℤ (rowSpan F)
    let G := hankelContent F left right r
    ∃ (B : Basis (Fin r) ℤ (rowSpan F)) (S : Basis (Fin r) ℤ (Fin r → ℤ))
      (D : Basis (Fin r) ℤ (suffixSpan (hankelActions F B) (hankelDetector F B))) (a : Fin r → ℤ),
      (∀ i, (D i : Fin r → ℤ) = a i • S i) ∧ (∀ i, a i≠0) ∧
      (∀ p : ℕ, p.Prime →
        (p∣G ↔ ∀ e : ℕ, 0<e → finiteDegree T left right c b (p^e)) ∧
        (p∣G → ∀ (e : ℕ) (w : List (α ⊕ J)), r*e≤Returns.marks w → ((p^e:ℕ):ℤ) ∣ observation T left right c b w) ∧
        (¬p∣G → ∀ k : ℕ, ∃ w : List (α ⊕ J), Returns.marks w=k ∧
          ¬((p^(Finset.univ.sup (fun i => padicValNat p (a i).natAbs)+1):ℕ):ℤ) ∣ observation T left right c b w)) ∧
      (G=0 ↔ ∃ N : ℕ, ∀ w : List (α ⊕ J), N ≤ Returns.marks w → observation T left right c b w=0) ∧
      (G=0 → ∀ w : List (α ⊕ J), r ≤ Returns.marks w → observation T left right c b w=0) := by
  let F := series (matrixSystem T c b)
  let r := Module.finrank ℤ (rowSpan F)
  obtain ⟨B,_,reach,full,obs⟩ := raw_hankel_chart T c b left right
  obtain ⟨S,D,a,diag,nz,all,exactDegree,last⟩ := intrinsic_classification
    (hankelActions F B) left right (hankelInitial F B) (hankelDetector F B) reach full
  have same := hankel_content_in_basis F B left right r
  dsimp only [r, F] at same all exactDegree last
  refine ⟨B,S,D,a,diag,nz,?_,?_,?_⟩
  · intro p hp
    simpa only [same,finiteDegree,obs] using all p hp
  · simpa only [same,obs] using exactDegree
  · simpa only [same,obs] using last

/-- In intrinsic rank zero the source's classifier is zero and every marked reading
vanishes, even for a raw presentation of positive dimension. -/
theorem raw_rank_zero (T : α → Mat d) (c b : Fin d → ℤ) (left right : J → List α)
    (h0 : Module.finrank ℤ (rowSpan (series (matrixSystem T c b))) = 0) :
    hankelContent (series (matrixSystem T c b)) left right 0 = 0 ∧
      ∀ w : List (α ⊕ J), observation T left right c b w = 0 := by
  letI : IsEmpty (Fin (Module.finrank ℤ (rowSpan (series (matrixSystem T c b))))) :=
    ⟨fun i => by have hi := i.isLt; omega⟩
  obtain ⟨B,_,_,_,obs⟩ := raw_hankel_chart T c b left right
  have vanish (w : List (α ⊕ J)) : observation T left right c b w = 0 := by
    rw [obs]
    simp [observation, dotProduct]
  obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := raw_prime_classification T c b left right
  have zero := eq.2 ⟨0, fun w _ => vanish w⟩
  rw [h0] at zero
  exact ⟨zero, vanish⟩

open ContextualDegree in
private theorem degree_ne_infinity (T : α → Mat d) (c b : Fin d → ℤ) (left right : J → List α)
    (m : ℕ) : finiteDegree T left right c b m ↔
      interactionDegree (Int.castRingHom (ZMod m)) T left right c b ≠ ⊤ := by
  rw [ne_eq, degree_eq_infinity_iff]
  push_neg
  constructor
  · rintro ⟨N, h⟩
    exact ⟨N, fun w hw => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h w hw.le)⟩
  · rintro ⟨K, h⟩
    exact ⟨K+1, fun w hw => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (h w hw)⟩

open ContextualDegree in
/-- The raw classifier decides the actual Boolean interaction degree at all powers of
a prime. Outside the classifier one fixed power supports nonzero top Möbius
coefficients of every order in cubes of the original nominal and relation words. -/
theorem raw_cube_classification (T : α → Mat d) (c b : Fin d → ℤ) (left right : J → List α)
    (p : ℕ) (hp : p.Prime) :
    let F := series (matrixSystem T c b)
    let G := hankelContent F left right (Module.finrank ℤ (rowSpan F))
    (p ∣ G ↔ ∀ e : ℕ, 0 < e →
      interactionDegree (Int.castRingHom (ZMod (p^e))) T left right c b ≠ ⊤) ∧
    (¬ p ∣ G → ∃ e : ℕ, 0 < e ∧ ∀ k : ℕ, ∃ q : Cube α J, q.arity = k ∧
      mobius (query (Int.castRingHom (ZMod (p^e))) T left right c b q) (Finset.range q.arity) ≠ 0) := by
  obtain ⟨_, _, _, a, _, _, classified, _, _⟩ := raw_prime_classification T c b left right
  obtain ⟨equiv, _, survive⟩ := classified p hp
  refine ⟨?_, ?_⟩
  · simpa only [degree_ne_infinity T c b left right] using equiv
  · intro outside
    let e := Finset.univ.sup (fun i => padicValNat p (a i).natAbs) + 1
    refine ⟨e, Nat.zero_lt_succ _, ?_⟩
    intro k
    obtain ⟨w, hw, hn⟩ := survive outside k
    obtain ⟨q, size, value⟩ := actual_top (Int.castRingHom (ZMod (p^e))) T left right c b w
    refine ⟨q, size.trans hw, ?_⟩
    intro zero
    apply hn
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (value.symm.trans zero)

end RawSource
end SpectralCertificates.InteractionCollapse
