import Mathlib

/-! Fixed integer measurements for low-rank tests over every prime field. -/

namespace SpectralCertificates.IntegralProbes

open Matrix
open scoped BigOperators

/-- On a promised set, a candidate additive observer preserves a required
response exactly when its kernel kills no attained difference with a nonzero
required response. The codomain of the required response may index all contexts. -/
theorem sufficient_observer_iff {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    (candidate : A →+ B) (required : A →+ C) (S : Set A) :
    (∀ x ∈ S, ∀ y ∈ S, candidate x = candidate y → required x = required y) ↔
    (∀ d : A, (∃ x ∈ S, ∃ y ∈ S, x-y = d) → d ∈ candidate.ker → d ∈ required.ker) := by
  constructor
  · rintro h _ ⟨x,hx,y,hy,rfl⟩
    simpa [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] using h x hx y hy
  · intro h x hx y hy
    simpa [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] using
      h (x-y) ⟨x,hx,y,hy,rfl⟩

/-- Lags zero and one are reserved. At each small prime precisely its own
higher lag survives. There is no constraint at primes at least the size. -/
def GoodWeights (n : ℕ) (c : ℕ → ℕ) : Prop :=
  c 0 = 0 ∧ c 1 = 0 ∧ ∀ p, p.Prime → p < n → ∀ d,
    (c d : ZMod p) = if d = p then 1 else 0

theorem weights_exist (n : ℕ) : ∃ c, GoodWeights n c := by
  classical
  let P := (Finset.range n).filter Nat.Prime
  have prime {p : ℕ} (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2
  have pos : ∀ p ∈ P, p ≠ 0 := fun _ hp => (prime hp).ne_zero
  have cop : Set.Pairwise (↑P : Set ℕ) (fun i j => Nat.Coprime i j) := by
    intro i hi j hj h
    exact (Nat.coprime_primes (prime hi) (prime hj)).mpr h
  let choice (d : ℕ) := Nat.chineseRemainderOfFinset
    (fun p => if d = p then 1 else 0) id P pos cop
  let c (d : ℕ) := if d < 2 then 0 else (choice d).val
  refine ⟨c, by simp [c], by simp [c], ?_⟩
  intro p hp hn d
  have hP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hp⟩
  by_cases hd : d < 2
  · have hne : d ≠ p := by have := hp.two_le; omega
    simp [c, hd, hne]
  · have eq := (ZMod.natCast_eq_natCast_iff _ _ p).mpr ((choice d).property p hP)
    simp only [c, if_neg hd]
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using eq

variable {F : Type*} [Field F] {n : ℕ}

/-- A finite column read as a zero-extended sequence. -/
def atIndex (n : ℕ) (j : ℕ) : (Fin n → F) →ₗ[F] F :=
  if h : j < n then LinearMap.proj (⟨j,h⟩ : Fin n) else 0

/-- The coefficient at row i displaced d steps toward the start. -/
def lag (n i d : ℕ) : (Fin n → F) →ₗ[F] F :=
  if d ≤ i then atIndex n (i-d) else 0

/-- Row action of the four-parameter family. -/
noncomputable def op (n : ℕ) (c : ℕ → ℕ) (s u v t : F) :
    (Fin n → F) →ₗ[F] (Fin n → F) := LinearMap.pi fun i =>
  s • atIndex n (i.val+1) + (u + (i.val : F)*v) • atIndex n i.val +
  t • lag n i.val 1 + (t+v) • ∑ d ∈ Finset.range n, (c d : F) • lag n i.val d

noncomputable def code (n : ℕ) (c : ℕ → ℕ) (s u v t : F) :
    Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' (op n c s u v t)

private theorem row_apply (c : ℕ → ℕ) (s u v t : F) (x : Fin n → F) (i : Fin n) :
    op n c s u v t x i =
      s * atIndex n (i.val+1) x + (u+i.val*v)*atIndex n i.val x + t*lag n i.val 1 x +
      (t+v)*∑ d ∈ Finset.range n, (c d : F)*lag n i.val d x := by
  simp only [op, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul]

private def First (x : Fin n → F) (i : ℕ) : Prop :=
  atIndex n i x ≠ 0 ∧ ∀ j < i, atIndex n j x = 0

private theorem first_exists (x : Fin n → F) (hx : x ≠ 0) :
    ∃ i < n, First x i := by
  classical
  have ex : ∃ i, atIndex n i x ≠ 0 := by
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by simpa [funext_iff] using hx
    exact ⟨j.val, by simpa [atIndex, j.isLt] using hj⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex, ?_⟩
  · by_contra! h
    have z := Nat.find_spec ex
    simp [atIndex, Nat.not_lt.mpr h] at z
  · intro j hj
    by_contra h
    exact (Nat.not_le.mpr hj) (Nat.find_min' ex h)

private theorem lag_before {x : Fin n → F} {i j d : ℕ}
    (h : First x i) (hm : j < i+d) : lag n j d x = 0 := by
  unfold lag
  split_ifs with hd
  · exact h.2 _ (by omega)
  · rfl

/-- The product through a complete block of p rows equals minus its free
parameter. This identity uses Fermat and Wilson in the prime field. -/
theorem prime_block_end (p : ℕ) [Fact p.Prime] (t v x y : ZMod p) (hv : v ≠ 0)
    (h : ((p-1).factorial : ZMod p) * v^(p-1) * y = (-t)^(p-1)*x) :
    t*y + (t+v)*x = v*x := by
  have hp := Fact.out (p := p.Prime)
  have hpos : 1 ≤ p := hp.one_le
  have hvp : v^(p-1) = 1 := ZMod.pow_card_sub_one_eq_one hv
  rw [ZMod.wilsons_lemma, hvp] at h
  have powneg : (-t)^p = -t := ZMod.pow_card _
  have powstep : (-t)^(p-1) * (-t) = -t := by
    rw [← pow_succ, show p-1+1 = p by omega, powneg]
  calc
    t*y + (t+v)*x = ((-t) * (-y)) + (t+v)*x := by ring
    _ = ((-t) * ((-t)^(p-1)*x)) + (t+v)*x := by
      have hy : -y = (-t)^(p-1)*x := by simpa using h
      rw [hy]
    _ = v*x := by linear_combination x * powstep

private theorem equation (c : ℕ → ℕ) (s u v t : F) {x : Fin n → F}
    (hx : op n c s u v t x = 0) (j : ℕ) (hj : j < n) :
    s * atIndex n (j+1) x + (u+(j:F)*v)*atIndex n j x + t*lag n j 1 x +
      (t+v)*∑ d ∈ Finset.range n, (c d : F)*lag n j d x = 0 :=
  (row_apply c s u v t x ⟨j,hj⟩).symm.trans (congrFun hx ⟨j,hj⟩)

private theorem early_tail {c : ℕ → ℕ} (hc : GoodWeights n c) {x : Fin n → F} {i j : ℕ}
    (first : First x i) (hj : j < i+2) :
    ∑ d ∈ Finset.range n, (c d : F)*lag n j d x = 0 := by
  apply Finset.sum_eq_zero
  intro d _
  by_cases z : d = 0
  · simp [z, hc.1]
  by_cases o : d = 1
  · simp [o, hc.2.1]
  rw [lag_before first (by omega), mul_zero]

private theorem starts_at_zero {c : ℕ → ℕ} (hc : GoodWeights n c)
    {s u v t : F} (hs : s ≠ 0) {x : Fin n → F} (hx : op n c s u v t x = 0)
    {i : ℕ} (hi : i < n) (first : First x i) : i = 0 := by
  by_contra h
  have eq := equation c s u v t hx (i-1) (by omega)
  rw [show i-1+1 = i by omega, first.2 (i-1) (by omega), lag_before first (by omega),
    early_tail hc first (by omega)] at eq
  simp [hs, first.1] at eq

private theorem first_diagonal {c : ℕ → ℕ} (hc : GoodWeights n c)
    {u v t : F} {x : Fin n → F} (hx : op n c 0 u v t x = 0)
    {i : ℕ} (hi : i < n) (first : First x i) : u + (i:F)*v = 0 := by
  have eq := equation c 0 u v t hx i hi
  rw [lag_before first (by omega), early_tail hc first (by omega)] at eq
  simpa [first.1] using eq

private theorem ends_at_last {c : ℕ → ℕ} (hc : GoodWeights n c)
    {t : F} (ht : t ≠ 0) {x : Fin n → F} (hx : op n c 0 0 0 t x = 0)
    {i : ℕ} (hi : i < n) (first : First x i) : i+1 = n := by
  by_contra h
  have eq := equation c 0 0 0 t hx (i+1) (by omega)
  rw [early_tail hc first (by omega)] at eq
  simp [lag, ht, first.1] at eq

private theorem local_tail {c : ℕ → ℕ} (hc : GoodWeights n c) {p : ℕ}
    [Fact p.Prime] (hp : p < n) (x : Fin n → ZMod p) (j : ℕ) :
    ∑ d ∈ Finset.range n, (c d : ZMod p)*lag n j d x = lag n j p x := by
  simp_rw [hc.2.2 p Fact.out hp]
  simp [ite_mul, Finset.mem_range.mpr hp]

/-- A nonzero kernel column for a zero superdiagonal and nonzero slope can
start only in the final p positions. The first nonzero entry is shared
through all rows of the recurrence. -/
theorem final_period {c : ℕ → ℕ} (hc : GoodWeights n c) {p : ℕ} [Fact p.Prime]
    {u v t : ZMod p} (hv : v ≠ 0) {x : Fin n → ZMod p} (hx : op n c 0 u v t x = 0)
    {i : ℕ} (hi : i < n) (xi : atIndex n i x ≠ 0)
    (before : ∀ j < i, atIndex n j x = 0) : n ≤ i+p := by
  by_contra! room
  have lead : First x i := ⟨xi,before⟩
  have hp := Fact.out (p := p.Prime)
  have hp0 := hp.pos
  have diag := first_diagonal hc hx hi lead
  have row (j : ℕ) (hj : j < n) :
      (u+(j:ZMod p)*v)*atIndex n j x + t*lag n j 1 x + (t+v)*lag n j p x = 0 := by
    simpa [local_tail hc (p := p) (by omega)] using equation c 0 u v t hx j hj
  have walk (h : ℕ) (hh : h < p) :
      (h.factorial : ZMod p)*v^h*atIndex n (i+h) x = (-t)^h*atIndex n i x := by
    induction h with
    | zero => simp
    | succ h ih =>
      have prev := ih (by omega)
      have eq := row (i+(h+1)) (by omega)
      have d : u+((i+(h+1):ℕ):ZMod p)*v = ((h+1:ℕ):ZMod p)*v := by
        push_cast
        linear_combination diag
      have el : lag n (i+(h+1)) 1 x = atIndex n (i+h) x := by
        simp only [lag, if_pos (show 1 ≤ i+(h+1) by omega), show i+(h+1)-1=i+h by omega]
      rw [d, el, lag_before lead (by omega)] at eq
      have step : ((h+1:ℕ):ZMod p)*v*atIndex n (i+(h+1)) x =
          (-t)*atIndex n (i+h) x := by linear_combination eq
      calc
        _ = (h.factorial : ZMod p)*v^h*(((h+1:ℕ):ZMod p)*v*atIndex n (i+(h+1)) x) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring
        _ = (-t)*((h.factorial : ZMod p)*v^h*atIndex n (i+h) x) := by rw [step]; ring
        _ = _ := by rw [prev, pow_succ]; ring
  have eq := row (i+p) room
  have z : u+((i+p:ℕ):ZMod p)*v = 0 := by simpa using diag
  have el : lag n (i+p) 1 x = atIndex n (i+(p-1)) x := by
    simp only [lag, if_pos (show 1 ≤ i+p by omega), show i+p-1=i+(p-1) by omega]
  rw [z, el, show lag n (i+p) p x = atIndex n i x by simp [lag]] at eq
  have endval := prime_block_end p t v (atIndex n i x) (atIndex n (i+(p-1)) x) hv
    (walk (p-1) (by omega))
  have impossible : v * atIndex n i x = 0 := endval.symm.trans (by simpa using eq)
  exact (mul_ne_zero hv xi) impossible

private theorem unique_first {c : ℕ → ℕ} (hc : GoodWeights n c) {p : ℕ} [Fact p.Prime]
    (s u v t : ZMod p) (nz : s ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0 ∨ t ≠ 0)
    {x y : Fin n → ZMod p} (hx : op n c s u v t x = 0) (hy : op n c s u v t y = 0)
    {i j : ℕ} (hi : i < n) (hj : j < n) (xi : First x i) (yj : First y j) : i = j := by
  by_cases hs : s = 0
  · subst s
    have di := first_diagonal hc hx hi xi
    have dj := first_diagonal hc hy hj yj
    by_cases hv : v = 0
    · subst v
      have hu : u = 0 := by simpa using di
      subst u
      have ht : t ≠ 0 := by simpa using nz
      have a := ends_at_last hc ht hx hi xi
      have b := ends_at_last hc ht hy hj yj
      omega
    · have ei := final_period hc hv hx hi xi.1 xi.2
      have ej := final_period hc hv hy hj yj.1 yj.2
      have eq : (i:ZMod p) = (j:ZMod p) := by
        apply (mul_right_cancel₀ hv)
        linear_combination di - dj
      have close (a b : ℕ) (lt : a < b) (cast : (a:ZMod p) = (b:ZMod p)) : p ≤ b-a := by
        have z : ((b-a:ℕ):ZMod p) = 0 := by rw [Nat.cast_sub lt.le, ← cast, sub_self]
        exact Nat.le_of_dvd (by omega) ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp z)
      rcases lt_trichotomy i j with h|h|h
      · have := close i j h eq; omega
      · exact h
      · have := close j i h eq.symm; omega
  · exact (starts_at_zero hc hs hx hi xi).trans (starts_at_zero hc hs hy hj yj).symm

/-- Every nonzero parameter tuple has matrix rank at least n-1 after
reduction modulo every rational prime, for a single choice of weights. -/
theorem rank_all_primes {c : ℕ → ℕ} (hc : GoodWeights n c) (p : ℕ) [Fact p.Prime]
    (s u v t : ZMod p) (nz : s ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0 ∨ t ≠ 0) :
    n ≤ (code n c s u v t).rank + 1 := by
  classical
  let L := op n c s u v t
  have kerBound : Module.finrank (ZMod p) (LinearMap.ker L) ≤ 1 := by
    by_cases bot : LinearMap.ker L = ⊥
    · rw [bot, finrank_bot]; decide
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
    obtain ⟨i,hi,xi⟩ := first_exists x nx
    let val := (atIndex n i (F := ZMod p)).comp (LinearMap.ker L).subtype
    have mono : Function.Injective val := by
      apply (LinearMap.ker_eq_bot).mp
      apply LinearMap.ker_eq_bot'.mpr
      intro y zero
      apply Subtype.ext
      change (y : Fin n → ZMod p) = 0
      apply Classical.byContradiction
      intro nonzero
      obtain ⟨j,hj,yj⟩ := first_exists (y : Fin n → ZMod p) nonzero
      have same := unique_first hc s u v t nz hx y.property hi hj xi yj
      exact yj.1 (same ▸ zero)
    simpa using LinearMap.finrank_le_finrank_of_injective mono
  have dim := L.finrank_range_add_finrank_ker
  have rank : (code n c s u v t).rank = Module.finrank (ZMod p) (LinearMap.range L) := by
    change Module.finrank (ZMod p) (LinearMap.range (LinearMap.toMatrix' L).mulVecLin) = _
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  simp only [Module.finrank_fin_fun] at dim
  omega

/-- The matrix entry is an integer linear expression in the four parameters. -/
def entry {R : Type*} [CommRing R] (c : ℕ → ℕ) (s u v t : R) (i j : ℕ) : R :=
  (if j = i+1 then s else 0) + (if i = j then u+(i:R)*v else 0) +
  (if i = j+1 then t else 0) + (if j ≤ i then (t+v)*(c (i-j):R) else 0)

private theorem index_basis (r : ℕ) (j : Fin n) :
    atIndex n r (fun k => if k = j then (1:F) else 0) = if r = j.val then 1 else 0 := by
  by_cases h : r < n
  · simp [atIndex, h, Fin.ext_iff]
  · have ne : r ≠ j.val := by have := j.isLt; omega
    simp [atIndex, h, ne]

private theorem lag_basis (i d : ℕ) (j : Fin n) :
    lag n i d (fun k => if k = j then (1:F) else 0) = if i = j.val+d then 1 else 0 := by
  by_cases h : d ≤ i
  · simp only [lag, if_pos h, index_basis, show i-d=j.val ↔ i=j.val+d by omega]
  · have ne : i ≠ j.val+d := by omega
    simp [lag,h,ne]

theorem code_entry (c : ℕ → ℕ) (s u v t : F) (i j : Fin n) :
    code n c s u v t i j = entry c s u v t i.val j.val := by
  classical
  rw [code, LinearMap.toMatrix'_apply, row_apply, index_basis, index_basis, lag_basis]
  simp_rw [lag_basis]
  have tail : ∑ d ∈ Finset.range n, (c d : F)*(if i.val=j.val+d then 1 else 0) =
      if j.val ≤ i.val then (c (i.val-j.val) : F) else 0 := by
    by_cases h : j.val ≤ i.val
    · have eq (d : ℕ) : i.val=j.val+d ↔ d=i.val-j.val := by omega
      have lt := i.isLt
      simp [h, eq, mul_ite, Finset.mem_range.mpr (show i.val-j.val < n by omega)]
    · have ne (d : ℕ) : i.val ≠ j.val+d := by omega
      simp [h,ne]
  rw [tail]
  simp only [entry, mul_ite, mul_one, mul_zero, eq_comm (a := i.val+1)]

/-- Every cell outside the upper-left two-by-two block supplies one form. -/
def sensors (n : ℕ) : Finset (Fin (n+2) × Fin (n+2)) :=
  ({(0,0),(0,1),(1,0),(1,1)} : Finset _)ᶜ

theorem sensor_count (n : ℕ) : (sensors n).card = (n+2)^2 - 4 := by
  rw [sensors, Finset.card_compl]
  have four : ({(0,0),(0,1),(1,0),(1,1)} : Finset (Fin (n+2) × Fin (n+2))).card = 4 := rfl
  rw [four]
  simp [pow_two]

def reading {R : Type*} [CommRing R] (n : ℕ) (c : ℕ → ℕ)
    (X : Matrix (Fin (n+2)) (Fin (n+2)) R) (z : Fin (n+2) × Fin (n+2)) : R :=
  X z.1 z.2 - entry c (X 0 1) (X 0 0) (X 1 1-X 0 0) (X 1 0) z.1.val z.2.val

/-- In particular, integer sensor coefficients can be reduced at any prime. -/
theorem reading_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
    (c : ℕ → ℕ) (X : Matrix (Fin (n+2)) (Fin (n+2)) R) (z) :
    φ (reading n c X z) = reading n c (X.map φ) z := by
  simp only [reading, entry, map_sub, map_add, map_mul, map_natCast, map_zero, Matrix.map_apply,
    apply_ite φ]

theorem reading_sub {R : Type*} [CommRing R] (n : ℕ) (c : ℕ → ℕ)
    (X Y : Matrix (Fin (n+2)) (Fin (n+2)) R) (z) :
    reading n c (X-Y) z = reading n c X z - reading n c Y z := by
  simp only [reading, entry, Matrix.sub_apply]
  split_ifs <;> ring

theorem zero_readings_iff (c : ℕ → ℕ) (hc : GoodWeights (n+2) c)
    (X : Matrix (Fin (n+2)) (Fin (n+2)) F) :
    (∀ z ∈ sensors n, reading n c X z = 0) ↔
      X = code (n+2) c (X 0 1) (X 0 0) (X 1 1-X 0 0) (X 1 0) := by
  constructor
  · intro h
    ext i j
    rw [code_entry]
    by_cases hz : (i,j) ∈ sensors n
    · exact sub_eq_zero.mp (h (i,j) hz)
    · simp only [sensors, Finset.mem_compl, not_not, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq] at hz
      rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [entry, hc.1, hc.2.1, Fin.val_one]
  · intro eq z _
    exact sub_eq_zero.mpr ((congrFun (congrFun eq z.1) z.2).trans (code_entry ..))

/-- A common set of exactly (n+2)²-4 integer forms detects every nonzero
matrix of rank at most n at every prime. -/
theorem fixed_measurements (n : ℕ) :
    ∃ c : ℕ → ℕ, GoodWeights (n+2) c ∧ ∀ (p : ℕ) [Fact p.Prime]
      (X : Matrix (Fin (n+2)) (Fin (n+2)) (ZMod p)), X.rank ≤ n →
      (∀ z ∈ sensors n, reading n c X z = 0) → X = 0 := by
  obtain ⟨c,hc⟩ := weights_exist (n+2)
  refine ⟨c,hc,?_⟩
  intro p hp X hr h
  have eq := (zero_readings_iff c hc X).mp h
  by_cases nz : X 0 1 ≠ 0 ∨ X 0 0 ≠ 0 ∨ X 1 1-X 0 0 ≠ 0 ∨ X 1 0 ≠ 0
  · have large := rank_all_primes hc p _ _ _ _ nz
    rw [← eq] at large
    omega
  · push_neg at nz
    ext i j
    have cell := (congrFun (congrFun eq i) j).trans (code_entry ..)
    rw [nz.2.2.1, nz.1, nz.2.1, nz.2.2.2] at cell
    simpa [entry] using cell

/-- Equality of observations decides actual equality whenever the admissible
differences satisfy the rank promise. The same forms work at every prime. -/
theorem separate_differences (n : ℕ) :
    ∃ c : ℕ → ℕ, ∀ (p : ℕ) [Fact p.Prime]
      (X Y : Matrix (Fin (n+2)) (Fin (n+2)) (ZMod p)), (X-Y).rank ≤ n →
      ((∀ z ∈ sensors n, reading n c X z = reading n c Y z) ↔ X = Y) := by
  obtain ⟨c, _, detect⟩ := fixed_measurements n
  refine ⟨c, fun p _ X Y hr => ⟨fun h => ?_, fun h => by simp [h]⟩⟩
  apply sub_eq_zero.mp (detect p (X-Y) hr ?_)
  intro z hz
  rw [reading_sub, h z hz, sub_self]

/-- One extra coefficient gives an everywhere nonzero pencil for every
nonzero seed output polynomial, over any field. -/
theorem shift_pencil (u v : F) (huv : u ≠ 0 ∨ v ≠ 0) (P : Polynomial F) (hP : P ≠ 0) :
    (Polynomial.C u + Polynomial.C v * Polynomial.X) * P ≠ 0 := by
  apply mul_ne_zero _ hP
  intro eq
  have zero := congrArg (fun Q : Polynomial F => Q.coeff 0) eq
  have one := congrArg (fun Q : Polynomial F => Q.coeff 1) eq
  simp [Polynomial.coeff_C_mul_X] at zero one
  exact huv.elim (fun h => h zero) (fun h => h one)

/-- Patch two integer charts for a fixed prime and a fixed protected input.
The rational pencil certificates supply the hypotheses outside divisor B. -/
theorem patch_at_prime {p D b B : ℕ} [Fact p.Prime] (cop : D.Coprime b)
    (strip : p ∣ B → ¬ p ∣ D → p ∣ b)
    {ι : Type*} (A H : ι → ZMod p) (left : ¬ p ∣ D → A ≠ 0) (right : p ∣ D → H ≠ 0)
    (whole : ¬ p ∣ B → ∀ u v : ZMod p, u ≠ 0 ∨ v ≠ 0 → u • A + v • H ≠ 0) :
    (D : ZMod p) • A + (b : ZMod p) • H ≠ 0 := by
  have hp := Fact.out (p := p.Prime)
  have z (d : ℕ) := ZMod.natCast_zmod_eq_zero_iff_dvd d p
  by_cases hD : p ∣ D
  · have hb : ¬ p ∣ b := fun h => (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hD h) cop
    simp [(z D).mpr hD, (z b).not.mpr hb, right hD]
  · by_cases hB : p ∣ B
    · simp [(z b).mpr (strip hB hD), (z D).not.mpr hD, left hD]
    · exact whole hB _ _ (Or.inl ((z D).not.mpr hD))

private theorem unit_of_no_prime_zero (z : ℤ) (h : ∀ p : ℕ, p.Prime → (z : ZMod p) ≠ 0) :
    z = 1 ∨ z = -1 := by
  have unit : z.natAbs = 1 := by
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    exact h p hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hd))
  rcases Int.natAbs_eq z with pos | neg <;> rw [unit] at * <;> omega

/-- The two primitive directions (1,0) and (2,5) admit one sensor at each prime. -/
theorem two_points_local (p : ℕ) [Fact p.Prime] :
    ∃ a b : ZMod p, a ≠ 0 ∧ 2*a+5*b ≠ 0 := by
  by_cases h : p = 2
  · subst p
    exact ⟨1,1,one_ne_zero,by decide +revert⟩
  · have hp := Fact.out (p := p.Prime)
    have two : (2 : ZMod p) ≠ 0 := by
      have z := ZMod.natCast_zmod_eq_zero_iff_dvd 2 p
      have nd : ¬ p ∣ 2 := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      exact_mod_cast z.not.mpr nd
    exact ⟨1,0,one_ne_zero,by simpa using two⟩

/-- Any single integer sensor misses one of these same directions at some prime. -/
theorem two_points_obstruction (a b : ℤ) :
    ∃ p : ℕ, p.Prime ∧ ((a : ZMod p) = 0 ∨ ((2*a+5*b : ℤ) : ZMod p) = 0) := by
  by_contra! all
  have A := unit_of_no_prime_zero a fun p hp => (all p hp).1
  have B := unit_of_no_prime_zero (2*a+5*b) fun p hp => (all p hp).2
  omega

end SpectralCertificates.IntegralProbes
