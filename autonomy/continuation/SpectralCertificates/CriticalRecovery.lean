import SpectralCertificates.SpectralEnvelope

namespace SpectralCertificates.CriticalRecovery

open CriticalRate SpectralEndpoint
variable {s d : ℕ}

/-- One exact membership query at the rational midpoint. An accepted midpoint becomes
the upper endpoint, so equality stays in the half-open bracket. -/
def bisect (member : ℚ → Bool) (lo hi : ℚ) : ℕ → ℚ × ℚ
  | 0 => (lo, hi)
  | k+1 =>
    let b := bisect member lo hi k
    let c := (b.1+b.2)/2
    if member c then (b.1,c) else (c,b.2)

theorem bisection_bracket (member : ℚ → Bool) (f lo hi : ℚ)
    (ray : ∀ t, member t = true ↔ f ≤ t) (rejected : lo < f) (accepted : f ≤ hi) (k : ℕ) :
    let b := bisect member lo hi k
    b.1 < f ∧ f ≤ b.2 ∧ b.2-b.1 = (hi-lo)/2^k := by
  induction k with
  | zero => simpa [bisect] using And.intro rejected accepted
  | succ k ih =>
    dsimp only at ih
    obtain ⟨left,right,width⟩ := ih
    let b := bisect member lo hi k
    let c := (b.1+b.2)/2
    change b.1 < f at left
    change f ≤ b.2 at right
    change b.2-b.1 = _ at width
    change let z := if member c then (b.1,c) else (c,b.2)
           z.1 < f ∧ f ≤ z.2 ∧ z.2-z.1 = _
    by_cases h : member c = true
    · simp only [h,if_true]
      exact ⟨left,(ray c).1 h, by rw [pow_succ,div_mul_eq_div_div,← width]; dsimp [c]; ring⟩
    · simp only [h,if_false]
      exact ⟨lt_of_not_ge (fun hc => h ((ray c).2 hc)),right,by
        rw [pow_succ,div_mul_eq_div_div,← width]; dsimp [c]; ring⟩

private theorem clear_num (a : ℚ) : a * (a.den : ℚ) = a.num := by
  calc
    _ = ((a.num : ℚ) / a.den) * a.den := by rw [Rat.num_div_den]
    _ = _ := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr a.den_nz)

/-- Two distinct bounded-denominator rationals have the uniform Farey spacing. -/
theorem denominator_spacing {a b : ℚ} (lt : a < b) (M : ℕ) (ha : a.den ≤ M) (hb : b.den ≤ M) :
    1/(M : ℚ)^2 ≤ b-a := by
  let u : ℤ := a.num*(b.den : ℤ)
  let v : ℤ := b.num*(a.den : ℤ)
  let grid : ℚ := (a.den : ℚ) * b.den
  have pos : 0 < grid := mul_pos (Nat.cast_pos.mpr a.den_pos) (Nat.cast_pos.mpr b.den_pos)
  have x : a*grid = u := by simp only [grid,u,Int.cast_mul,Int.cast_natCast,← mul_assoc,clear_num]
  have y : b*grid = v := by
    dsimp only [grid,v]
    push_cast
    rw [mul_comm (a.den : ℚ), ← mul_assoc, clear_num]
  have strict := mul_lt_mul_of_pos_right lt pos
  rw [x,y] at strict
  have ints : u < v := by exact_mod_cast strict
  have unit : (u : ℚ)+1 ≤ v := by exact_mod_cast (show u+1 ≤ v by omega)
  have width : 1/grid ≤ b-a := (div_le_iff₀ pos).2 (by nlinarith only [x,y,unit])
  have bound : grid ≤ (M : ℚ)^2 := by
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast ha) (by exact_mod_cast hb) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact (one_div_le_one_div_of_le pos bound).trans width

/-- At manuscript precision the endpoint is the unique bounded-denominator rational
in the interval and is strictly closer to its midpoint than every other candidate. -/
theorem midpoint_recovery {lo hi f : ℚ} (M : ℕ) (small : hi-lo < 1/(2*(M : ℚ)^2))
    (left : lo < f) (right : f ≤ hi) (den : f.den ≤ M) :
    let mid := (lo+hi)/2
    |mid-f| < 1/(4*(M : ℚ)^2) ∧
      (∀ r : ℚ, r.den ≤ M → lo < r → r ≤ hi → r = f) ∧
      (∀ r : ℚ, r.den ≤ M → r ≠ f → |mid-f| < |mid-r|) := by
  dsimp only
  have gap : 0 < 1/(M : ℚ)^2 := by
    have pos : 0 < (M : ℚ) := Nat.cast_pos.mpr (f.den_pos.trans_le den)
    positivity
  have half : 1/(2*(M : ℚ)^2) = (1/(M : ℚ)^2)/2 := by ring
  have quarter : 1/(4*(M : ℚ)^2) = (1/(M : ℚ)^2)/4 := by ring
  rw [half] at small
  rw [quarter]
  have near : |(lo+hi)/2-f| < (1/(M : ℚ)^2)/4 := by
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨near,?_,?_⟩
  · intro r hr rl rr
    rcases lt_trichotomy r f with h | h | h
    · linarith [denominator_spacing h M hr den]
    · exact h
    · linarith [denominator_spacing h M den hr]
  · intro r hr ne
    have sep : 1/(M : ℚ)^2 ≤ |r-f| := by
      rcases lt_or_gt_of_ne ne with h | h
      · rw [abs_of_neg (sub_neg.mpr h)]
        linarith [denominator_spacing h M hr den]
      · rw [abs_of_pos (sub_pos.mpr h)]
        exact denominator_spacing h M den hr
    have tri := abs_sub_le r ((lo+hi)/2) f
    rw [abs_sub_comm r ((lo+hi)/2)] at tri
    linarith

/-- Without sufficient precision a midpoint can be equally close to distinct candidates,
already for the smallest positive denominator cap. -/
theorem smallest_denominator_tie :
    (0 : ℚ).den = 1 ∧ (1 : ℚ).den = 1 ∧
      |(1/2 : ℚ)-0| = |(1/2 : ℚ)-1| ∧ ∀ r : ℚ, r.den ≤ 1 → (1/2 : ℚ) ≤ |1/2-r| := by
  refine ⟨rfl,rfl,by norm_num,?_⟩
  intro r hr
  have hd : r.den = 1 := by have := r.den_pos; omega
  rw [← Rat.coe_int_num_of_den_eq_one hd]
  by_cases h : r.num ≤ 0
  · have h' : (r.num : ℚ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h' : (1 : ℚ) ≤ r.num := by exact_mod_cast (show (1 : ℤ) ≤ r.num by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith


/-- Source membership is a finite comparison of actual nonzero word coefficients. -/
noncomputable def member (A : Fin s → Mat d) (p D : ℕ) (n : Fin s → ℤ) (t : ℚ) : Bool :=
  decide (∀ z ∈ SpectralEnvelope.indices A, 0 ≤
    (padicValRat p (SpectralEnvelope.coefficient A z) : ℚ) + z.2*shift D n t z.1)

theorem source_membership (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime] (hD : 0 < D)
    (n : Fin s → ℤ) (t : ℚ) : member A p D n t = true ↔ Admitted A p D n t := by
  rw [member,decide_eq_true_eq]
  by_cases nil : ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0
  · rw [(SpectralEnvelope.empty_spectral_system A p).2 nil]
    exact iff_of_true (by simp) (nilpotent_all_shifts A p D n nil t)
  obtain ⟨f,_,least,lower,w,k,pos,short,kpos,kbound,nz,zero⟩ :=
    SpectralEnvelope.critical_spectral_attainment A p D hD n nil
  obtain ⟨_,g,_,_,other,ray,_⟩ := source_critical A p D hD n nil
  have same := least.unique other
  subst g
  rw [ray]
  constructor
  · intro h
    have mem := (SpectralEnvelope.mem_indices A (w,k)).2 ⟨⟨pos,short⟩,⟨kpos,kbound⟩,nz⟩
    have val := h (w,k) mem
    change 0 ≤ (padicValRat p ((w.map A).prod.charpoly.coeff (d-k)) : ℚ) + k*shift D n t w at val
    by_contra! strict
    have positive : 0 < (k : ℚ)*(w.length : ℚ) := by positivity
    unfold shift at zero val
    nlinarith [mul_pos positive (sub_pos.mpr strict)]
  · intro bound z hz
    obtain ⟨⟨_,_⟩,⟨_,hd⟩,nz'⟩ := (SpectralEnvelope.mem_indices A z).1 hz
    have l := lower z.1 z.2 hd nz'
    have monotone : (z.2 : ℚ)*shift D n f z.1 ≤ z.2*shift D n t z.1 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)) _
    change 0 ≤ (padicValRat p ((z.1.map A).prod.charpoly.coeff (d-z.2)) : ℚ) + z.2*shift D n t z.1
    linarith

/-- The maximum in the source's upper-bracket formula can be computed over nonzero
letter entries: for a fixed letter, maximizing minus its order takes its least order. -/
def nonzeroEntries (A : Fin s → Mat d) : Finset (Fin s × Fin d × Fin d) :=
  Finset.univ.filter (fun z => A z.1 z.2.1 z.2.2 ≠ 0)

private theorem has_entry (A : Fin s → Mat d)
    (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0) :
    (nonzeroEntries A).Nonempty := by
  by_contra none
  have all (a : Fin s) : A a = 0 := by
    ext i j
    by_contra nz
    exact none ⟨(a,i,j),by simpa [nonzeroEntries] using nz⟩
  apply live
  intro w h
  cases w with
  | nil =>
    simp at h
    subst d
    exact Subsingleton.elim _ _
  | cons a w => simp [all]

noncomputable def entryUpper (A : Fin s → Mat d) (p D : ℕ) (n : Fin s → ℤ)
    (present : (nonzeroEntries A).Nonempty) : ℚ :=
  (nonzeroEntries A).sup' present (fun z => (n z.1 : ℚ)/D - padicValRat p (A z.1 z.2.1 z.2.2))

/-- The source's one-letter upper bound already bounds every actual shifted word, with
common intercept zero. Zero letters and zero off-diagonal entries impose no constraint. -/
theorem initial_upper_admitted (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime] (hD : 0 < D)
    (n : Fin s → ℤ) (present : (nonzeroEntries A).Nonempty) :
    Admitted A p D n (entryUpper A p D n present) := by
  let t := entryUpper A p D n present
  let K := RamifiedValuation.RateField p D t
  let v := RamifiedValuation.valuation p K
  let Y := EndpointChart.normalizedLetter A p D hD n t
  have letter (a : Fin s) (i j : Fin d) : 0 ≤ v (Y a i j) := by
    have eq := EndpointChart.normalized_word_valuation A p D hD n t [a] i j
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at eq
    change 0 ≤ RamifiedValuation.valuation p K (EndpointChart.normalizedLetter A p D hD n t a i j)
    rw [eq]
    have act : actual A [a] i j = A a i j := by simp [actual]
    rw [act]
    by_cases h : A a i j = 0
    · simp [h]
    · have member' : (a,i,j) ∈ nonzeroEntries A := by simpa [nonzeroEntries] using h
      have upper : (n a : ℚ)/D - padicValRat p (A a i j) ≤ t :=
        Finset.le_sup' (s := nonzeroEntries A)
          (fun z : Fin s × Fin d × Fin d => (n z.1 : ℚ)/D - (padicValRat p (A z.1 z.2.1 z.2.2) : ℚ)) member'
      rw [show Switching.rationalOrder p (A a i j) = ((padicValRat p (A a i j) : ℚ) : WithTop ℚ) from if_neg h,
        ← WithTop.coe_add]
      change ((0 : ℚ) : WithTop ℚ) ≤ _
      apply WithTop.coe_le_coe.mpr
      simp [shift,total]
      linarith
  have word (w : List (Fin s)) (i j : Fin d) : 0 ≤ v ((w.map Y).prod i j) := by
    induction w generalizing i with
    | nil =>
      by_cases h : i = j <;> simp [Matrix.one_apply,h]
    | cons a w ih =>
      simp only [List.map_cons,List.prod_cons,Matrix.mul_apply]
      apply v.map_le_sum
      intro k _
      rw [v.map_mul]
      exact add_nonneg (letter a i k) (ih k)
  refine ⟨0,fun w i j => ?_⟩
  rw [← EndpointChart.normalized_word_valuation A p D hD n t w i j]
  exact word w i j


/-- For a given possible denominator, the greatest numerator whose value does not
exceed the upper endpoint is its floor. Reduced denominators are checked explicitly. -/
def candidates (M : ℕ) (lo hi : ℚ) : Finset ℚ :=
  ((Finset.Icc 1 M).image (fun e : ℕ => (⌊hi*(e : ℚ)⌋ : ℚ)/(e : ℚ))).filter
    (fun r => lo < r ∧ r ≤ hi ∧ r.den ≤ M)

/-- Finite exact reference recovery. This scans denominators once. -/
def recover (M : ℕ) (lo hi : ℚ) : Option ℚ :=
  let S := candidates M lo hi
  if h : S.Nonempty then some (S.min' h) else none

theorem recover_exact (M : ℕ) {lo hi f : ℚ} (small : hi-lo < 1/(2*(M : ℚ)^2))
    (left : lo < f) (right : f ≤ hi) (den : f.den ≤ M) : recover M lo hi = some f := by
  have Mpos : 1 ≤ (M : ℚ) := by exact_mod_cast f.den_pos.trans_le den
  have fdpos : 0 < (f.den : ℚ) := by exact_mod_cast f.den_pos
  have fbound : (f.den : ℚ) ≤ M := by exact_mod_cast den
  have bound : (1/(2*(M : ℚ)^2))*(f.den : ℚ) ≤ 1 := by
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg ((M : ℚ)-1)]
  have close : (hi-f)*(f.den : ℚ) < 1 :=
    (mul_lt_mul_of_pos_right (show hi-f < 1/(2*(M : ℚ)^2) by linarith) fdpos).trans_le bound
  have floor : ⌊hi*(f.den : ℚ)⌋ = f.num := by
    apply Int.floor_eq_iff.mpr
    rw [← clear_num]
    exact ⟨mul_le_mul_of_nonneg_right right fdpos.le,by linarith⟩
  have found : (⌊hi*(f.den : ℚ)⌋ : ℚ)/(f.den : ℚ) = f := by rw [floor,Rat.num_div_den]
  have mem : f ∈ candidates M lo hi := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr ⟨f.den,Finset.mem_Icc.mpr ⟨f.den_pos,den⟩,found⟩,left,right,den⟩
  have exists' : (candidates M lo hi).Nonempty := ⟨f,mem⟩
  simp only [recover,dif_pos exists',Option.some.injEq]
  obtain ⟨_,rl,rr,rd⟩ := Finset.mem_filter.mp (Finset.min'_mem _ exists')
  exact (midpoint_recovery M small left right den).2.1 _ rd rl rr

/-- Exact number of bisections required by the strict historical stopping test after
the downward search has produced a bracket of width 2^j. -/
theorem precision_at_step (M j k : ℕ) (hM : 0 < M) :
    (2 : ℚ)^j/2^k < 1/(2*(M : ℚ)^2) ↔ j + Nat.log 2 (2*M^2) + 1 ≤ k := by
  let K := 2*M^2
  have hp : 0 < (M : ℚ) := by exact_mod_cast hM
  have nz : K ≠ 0 := by dsimp [K]; positivity
  have arith : 2^j*K < 2^k ↔ j + Nat.log 2 K + 1 ≤ k := by
    constructor
    · intro narrow
      by_contra! short
      have l : 2^k ≤ 2^(j+Nat.log 2 K) := pow_le_pow_right₀ (by decide) (by omega)
      rw [pow_add] at l
      exact (not_lt_of_ge (l.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 nz)))) narrow
    · intro hk
      have l : 2^j*K < 2^j*2^(Nat.log 2 K+1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) K) (by positivity)
      rw [←pow_add] at l
      exact l.trans_le (pow_le_pow_right₀ (by decide) (by omega))
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  dsimp [K] at arith
  exact_mod_cast arith

/-- Any actual nonzero short coefficient below its supporting affine cut rejects the
candidate shift. In particular a downward-doubling search stops as soon as one such
word gives a lower bound above its trial. -/
theorem short_word_rejection (A : Fin s → Mat d) (p D : ℕ) (n : Fin s → ℤ)
    (z : SpectralEnvelope.WordIndex s) (valid : z ∈ SpectralEnvelope.indices A) (t : ℚ)
    (below : t < (((total n z.1 : ℚ)/D - (padicValRat p (SpectralEnvelope.coefficient A z) : ℚ)/z.2)/z.1.length)) :
    member A p D n t = false := by
  obtain ⟨⟨len,_⟩,⟨ord,_⟩,_⟩ := (SpectralEnvelope.mem_indices A z).1 valid
  have length : 0 < (z.1.length : ℚ) := by exact_mod_cast len
  have kpos : 0 < (z.2 : ℚ) := by exact_mod_cast ord
  have cmp := (lt_div_iff₀ length).1 below
  have scaled := mul_lt_mul_of_pos_right cmp kpos
  rw [sub_mul,div_mul_cancel₀ _ kpos.ne'] at scaled
  apply Bool.eq_false_iff.mpr
  intro yes
  have h := (of_decide_eq_true yes) z valid
  unfold shift at h
  nlinarith

/-- On an actual nonnilpotent rational matrix source, downward doubling finds its
first rejected shift. Repeated membership bisections from those endpoints eventually
determine the unique nearest bounded-denominator rational and recover the admitted
source endpoint exactly. The bound may be the sharper D*d or any larger budget. -/
theorem source_critical_recovery (A : Fin s → Mat d) (p D : ℕ) [Fact p.Prime] (hD : 0 < D)
    (n : Fin s → ℤ) (live : ¬ ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0)
    (M : ℕ) (budget : D*d ≤ M) :
    let hi := entryUpper A p D n (has_entry A live)
    ∃ (f : ℚ) (j : ℕ), f.den ≤ D*d ∧ IsLeast {t | Admitted A p D n t} f ∧
      member A p D n hi = true ∧ member A p D n (hi-2^j) = false ∧
      (∀ k < j, member A p D n (hi-2^k) = true) ∧
      ∀ k ≥ j + Nat.log 2 (2*M^2) + 1, let b := bisect (member A p D n) (hi-2^j) hi k
        b.1 < f ∧ f ≤ b.2 ∧ b.2-b.1 = 2^j/2^k ∧ b.2-b.1 < 1/(2*(M : ℚ)^2) ∧
        recover M b.1 b.2 = some f ∧ member A p D n f = true ∧
        (∀ r : ℚ, r.den ≤ M → b.1 < r → r ≤ b.2 → r = f) ∧
        (∀ r : ℚ, r.den ≤ M → r ≠ f → |(b.1+b.2)/2-f| < |(b.1+b.2)/2-r|) := by
  classical
  intro hi
  obtain ⟨_,f,_,den,least,ray,_⟩ := source_critical A p D hD n live
  have test (t : ℚ) : member A p D n t = true ↔ f ≤ t :=
    (source_membership A p D hD n t).trans (ray t)
  have upper := initial_upper_admitted A p D hD n (has_entry A live)
  have top : f ≤ hi := least.2 upper
  have find : ∃ j : ℕ, hi-(2 : ℚ)^j < f := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (hi-f) (by norm_num : (1 : ℚ)<2)
    exact ⟨j,by linarith⟩
  let j := Nat.find find
  have low : hi-(2 : ℚ)^j < f := Nat.find_spec find
  refine ⟨f,j,den,least,(test hi).2 top,?_,?_,?_⟩
  · exact Bool.eq_false_iff.mpr (fun h => (not_le_of_gt low) ((test _).1 h))
  · intro k hk
    apply (test _).2
    exact le_of_not_gt (Nat.find_min find hk)
  · have positive : 0 < M := (f.den_pos.trans_le den).trans_le budget
    intro k hk
    dsimp only
    let b := bisect (member A p D n) (hi-2^j) hi k
    obtain ⟨left,right,width⟩ := bisection_bracket (member A p D n) f _ hi test low top k
    change b.1 < f at left
    change f ≤ b.2 at right
    change b.2-b.1 = _ at width
    have correct : b.2-b.1 = 2^j/2^k := by simpa only [sub_sub_cancel] using width
    have narrow : b.2-b.1 < 1/(2*(M : ℚ)^2) := by
      rw [correct]
      exact (precision_at_step M j k positive).2 hk
    have nearest := midpoint_recovery M narrow left right (den.trans budget)
    exact ⟨left,right,correct,narrow,recover_exact M narrow left right (den.trans budget),
      (test f).2 le_rfl,nearest.2.1,nearest.2.2⟩


/-- Clearing the denominators of the submitted rational letter weights gives the exact
matrix-vector membership query used by the finite comparison, at every rational shift. -/
theorem rational_query (A : Fin s → Mat d) (p : ℕ) [Fact p.Prime] (q : Fin s → ℚ) :
    let D := Finset.univ.lcm (fun a => (q a).den)
    ∃ n : Fin s → ℤ, 0 < D ∧ (∀ a, q a = (n a : ℚ)/D) ∧
      ∀ t : ℚ, member A p D n t = true ↔ VectorAdmitted A p (fun a => (q a : ℝ) - t) := by
  intro D
  have hD : 0 < D := by
    apply Nat.pos_of_ne_zero
    intro bad
    obtain ⟨a,_,zero⟩ := Finset.lcm_eq_zero_iff.mp bad
    exact (q a).den_nz zero
  have dv (a : Fin s) : (q a).den ∣ D := Finset.dvd_lcm (f := fun a => (q a).den) (Finset.mem_univ a)
  choose k hk using dv
  let n (a : Fin s) := (q a).num * (k a : ℤ)
  have rep (a : Fin s) : q a = (n a : ℚ)/D := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr hD.ne')).2
    rw [hk a]
    simp only [n,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,← mul_assoc,clear_num]
  refine ⟨n,hD,rep,fun t => ?_⟩
  rw [source_membership A p D hD n t]
  by_cases nil : ∀ w : List (Fin s), w.length = d → (w.map A).prod = 0
  · exact iff_of_true (nilpotent_all_shifts A p D n nil t) ((all_rates_iff_nilpotent A p).2 nil _)
  obtain ⟨_,f,_,_,_,ray,realRay,_⟩ := source_critical A p D hD n nil
  have weights : (fun a => (q a : ℝ)-(t : ℝ)) = (fun a => (n a : ℝ)/D-(t : ℝ)) := by
    funext a
    simp [rep a]
  rw [weights,shifted_vector_iff,realRay,ray]
  exact_mod_cast Iff.rfl

/-- Any implementation returning a nearest rational of denominator at most M,
irrespective of its rule for ties, returns the true endpoint at this precision. -/
theorem nearest_iff_endpoint {lo hi f r : ℚ} (M : ℕ) (small : hi-lo < 1/(2*(M : ℚ)^2))
    (left : lo < f) (right : f ≤ hi) (den : f.den ≤ M) (rden : r.den ≤ M) :
    (∀ z : ℚ, z.den ≤ M → |(lo+hi)/2-r| ≤ |(lo+hi)/2-z|) ↔ r = f := by
  have unique := (midpoint_recovery M small left right den).2.2
  constructor
  · intro h
    by_contra ne
    exact (not_le_of_gt (unique r rden ne)) (h _ den)
  · intro eqr
    subst r
    intro z hz
    by_cases eq : z = f
    · rw [eq]
    · exact (unique z hz eq).le

/-- For the two-dimensional slope example the first midpoint is the endpoint and is
accepted. Eleven bisections match the original reference's denominator budget 24.
The sharp bound 6 suffices, whereas budget 5 contains no rational in the final bracket. -/
theorem sharp_source_replay :
    (∃ h, entryUpper halfSlope 2 3 (fun _ => 1) h = 1/3) ∧
    let b := bisect (member halfSlope 2 3 (fun _ => 1)) (1/3-1) (1/3) 11
    b = (-(1027/6144 : ℚ),-(1/6 : ℚ)) ∧ recover 24 b.1 b.2 = some (-(1/6 : ℚ)) ∧
      recover 6 b.1 b.2 = some (-(1/6 : ℚ)) ∧ recover 5 b.1 b.2 = none ∧
      member halfSlope 2 3 (fun _ => 1) (-(1/6 : ℚ)) = true := by
  constructor
  · have entry : (0,0,1) ∈ nonzeroEntries halfSlope := by norm_num [nonzeroEntries,halfSlope]
    refine ⟨⟨_,entry⟩,le_antisymm ?_ ?_⟩
    · apply Finset.sup'_le
      rintro ⟨a,i,j⟩ hz
      have nz := (Finset.mem_filter.mp hz).2
      have two : padicValRat 2 2 = 1 := padicValRat.self (by decide)
      fin_cases a
      all_goals fin_cases i <;> fin_cases j <;> norm_num [halfSlope,two] at nz ⊢
    · calc
        (1/3 : ℚ) = 1/3 - (padicValRat 2 (halfSlope 0 0 1) : ℚ) := by norm_num [halfSlope]
        _ ≤ _ := Finset.le_sup' (s := nonzeroEntries halfSlope)
          (fun z : Fin 1 × Fin 2 × Fin 2 => (1 : ℚ)/3 - (padicValRat 2 (halfSlope z.1 z.2.1 z.2.2) : ℚ)) entry
  · have oracle : member halfSlope 2 3 (fun _ => 1) = fun t => decide (-(1/6 : ℚ) ≤ t) := by
      funext t
      have check := (source_membership halfSlope 2 3 (by decide) (fun _ => 1) t).trans
        (sharp_denominator_example.1 t)
      by_cases h : -(1/6 : ℚ) ≤ t
      · rw [check.2 h,decide_eq_true h]
      · rw [Bool.eq_false_iff.mpr (fun yes => h (check.1 yes)),decide_eq_false h]
    rw [oracle]
    decide +kernel

end SpectralCertificates.CriticalRecovery
