import SignedMatchingEscape
import SignedClauseGadgets
import PinnedBasisObstruction
import Mathlib.Tactic

/-!
# Exact readout discriminators for the concrete signed gadgets

These are finite algebraic obstructions to a Pfaffian/matchgate readout of
the supplied signatures. They do not exclude other algorithms, alternate
global representations, or context-dependent basis choices.
-/

namespace SignedReadoutDiscriminator

open SignedMatchingEscape PinnedBasisObstruction

/-- Four-by-four Pfaffian, given the six upper-triangular entries. -/
def pf4 {K : Type*} [CommRing K] (a01 a02 a03 a12 a13 a23 : K) : K :=
  a01 * a23 - a02 * a13 + a03 * a12

/-- Six-by-six Pfaffian by its first-row expansion. -/
def pf6 {K : Type*} [CommRing K]
    (a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 : K) : K :=
  a01 * pf4 a23 a24 a25 a34 a35 a45 -
  a02 * pf4 a13 a14 a15 a34 a35 a45 +
  a03 * pf4 a12 a14 a15 a24 a25 a45 -
  a04 * pf4 a12 a13 a15 a23 a25 a35 +
  a05 * pf4 a12 a13 a14 a23 a24 a34

/-- The exact four-boundary minor identity with vertices four and five internal. -/
theorem six_vertex_pfaffian_identity {K : Type*} [CommRing K]
    (a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 : K) :
    pf6 a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 * a45 =
      pf4 a23 a24 a25 a34 a35 a45 * pf4 a01 a04 a05 a14 a15 a45 -
      pf4 a13 a14 a15 a34 a35 a45 * pf4 a02 a04 a05 a24 a25 a45 +
      pf4 a12 a14 a15 a24 a25 a45 * pf4 a03 a04 a05 a34 a35 a45 := by
  unfold pf6 pf4
  ring

/-- No assignment to the fifteen matrix entries has nonzero extreme minors
and all six middle minors zero. This also permits arbitrary nonzero signs or
scales on the extreme values. -/
theorem no_six_vertex_pfaffian_eq4_support {K : Type*} [Field K]
    (a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 : K)
    (hfull : pf6 a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 ≠ 0)
    (hinternal : a45 ≠ 0)
    (h01 : pf4 a01 a04 a05 a14 a15 a45 = 0)
    (h02 : pf4 a02 a04 a05 a24 a25 a45 = 0)
    (h03 : pf4 a03 a04 a05 a34 a35 a45 = 0)
    (h12 : pf4 a12 a14 a15 a24 a25 a45 = 0)
    (h13 : pf4 a13 a14 a15 a34 a35 a45 = 0)
    (h23 : pf4 a23 a24 a25 a34 a35 a45 = 0) : False := by
  have h := six_vertex_pfaffian_identity
    a01 a02 a03 a04 a05 a12 a13 a14 a15 a23 a24 a25 a34 a35 a45
  simp only [h01, h02, h03, h12, h13, h23, mul_zero,
    sub_zero, add_zero] at h
  exact (mul_ne_zero hfull hinternal) h

def Quadric4 (f : Bool → Bool → Bool → Bool → ℚ) : Prop :=
  f false false false false * f true true true true =
    f true true false false * f false false true true -
    f true false true false * f false true false true +
    f true false false true * f false true true false

/-- The supplied rational signed EQ4 table violates the necessary quadric. -/
theorem normalized_eq4_violates_quadric : ¬ Quadric4 normalizedSignature := by
  norm_num [Quadric4, normalized_signature_is_eq4]

theorem normalizedWeight_nonzero_iff_distinct (a b : Nat) :
    normalizedWeight a b ≠ 0 ↔ a ≠ b := by
  by_cases hab : a = b
  · simp [normalizedWeight, weight, hab]
  · by_cases hbound : a < 4 ∧ b < 4 <;>
      by_cases hzero : a = 0 ∨ b = 0 <;>
      norm_num [normalizedWeight, weight, hab, hbound, hzero]

def orientationSign (b : Bool) : Int := if b then -1 else 1

/-- Coherence of the six determinant coefficients on a three-by-three
bipartite subgraph. The corresponding six Pfaffian coefficients differ
from these by one common sign, which does not change coherence. -/
def BipartiteOrientationCoherent
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool) : Prop :=
  let s00 := orientationSign a00
  let s01 := orientationSign a01
  let s02 := orientationSign a02
  let s10 := orientationSign a10
  let s11 := orientationSign a11
  let s12 := orientationSign a12
  let s20 := orientationSign a20
  let s21 := orientationSign a21
  let s22 := orientationSign a22
  let base := s00 * s11 * s22
  base = -(s00 * s12 * s21) ∧
  base = -(s01 * s10 * s22) ∧
  base = s01 * s12 * s20 ∧
  base = s02 * s10 * s21 ∧
  base = -(s02 * s11 * s20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- All 512 edge-sign assignments fail to align the six matching terms.
These matchings are already present in the complete six-vertex graph. -/
theorem no_bipartite_orientation_signing :
    ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool,
      ¬ BipartiteOrientationCoherent a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  unfold BipartiteOrientationCoherent
  decide

section CommonBasis

variable {K : Type*} [Field K]

def SymmetricEvenQuadric (f0 f2 f4 : K) : Prop := f0 * f4 = f2 * f2

/-- Tensor-square parity for a paired pin: either its two odd entries vanish,
or both even entries vanish. The odd entries are both x*y. -/
def pairedPinParity (x y : K) : Prop := x * y = 0 ∨ (x ^ 2 = 0 ∧ y ^ 2 = 0)

theorem pairedPinParity_iff_pinParity (x y : K) :
    pairedPinParity x y ↔ pinParity x y := by
  constructor
  · intro h
    rcases h with hxy | ⟨hx, _⟩
    · exact mul_eq_zero.mp hxy
    · exact Or.inl (by simpa using hx)
  · intro h
    left
    exact mul_eq_zero.mpr h

/-- The actual paired pin encoding imposes the same monomial restriction when
one common basis acts on both physical ports and admits both paired pins. -/
theorem paired_pins_force_monomial (a b c d : K)
    (hinv : det2 a b c d ≠ 0)
    (hp0 : pairedPinParity a c) (hp1 : pairedPinParity b d) :
    (b = 0 ∧ c = 0 ∧ a ≠ 0 ∧ d ≠ 0) ∨
    (a = 0 ∧ d = 0 ∧ b ≠ 0 ∧ c ≠ 0) :=
  pins_force_monomial a b c d hinv
    ((pairedPinParity_iff_pinParity a c).mp hp0)
    ((pairedPinParity_iff_pinParity b d).mp hp1)

/-- A common basis preserving the two paired pins cannot make EQ4 obey even
the four-boundary Pfaffian quadric. This needs no support-faithfulness premise. -/
theorem paired_pins_obstruct_dual_eq4_quadric (a b c d : K)
    (hinv : det2 a b c d ≠ 0)
    (hp0 : pairedPinParity a c) (hp1 : pairedPinParity b d) :
    ¬ SymmetricEvenQuadric (dualEq4 a b c d 0)
      (dualEq4 a b c d 2) (dualEq4 a b c d 4) := by
  obtain ⟨h0, _, h2, _, h4⟩ := pins_preserve_dual_eq4_support a b c d hinv
    ((pairedPinParity_iff_pinParity a c).mp hp0)
    ((pairedPinParity_iff_pinParity b d).mp hp1)
  intro h
  unfold SymmetricEvenQuadric at h
  rw [h2, mul_zero] at h
  exact (mul_ne_zero h0 h4) h

/-- The common-basis EQ4 quadric has a concrete factorization. -/
theorem dual_eq4_quadric_factorization (a b c d : K) :
    dualEq4 a b c d 0 * dualEq4 a b c d 4 - (dualEq4 a b c d 2) ^ 2 =
      (det2 a b c d) ^ 2 * (a * d + b * c) ^ 2 := by
  norm_num [dualEq4, det2]
  ring

theorem invertible_eq4_quadric_forces_sum_zero (a b c d : K)
    (hinv : det2 a b c d ≠ 0)
    (hq : SymmetricEvenQuadric (dualEq4 a b c d 0)
      (dualEq4 a b c d 2) (dualEq4 a b c d 4)) :
    a * d + b * c = 0 := by
  have h := dual_eq4_quadric_factorization a b c d
  have hz : (det2 a b c d) ^ 2 * (a * d + b * c) ^ 2 = 0 := by
    rw [← h]
    exact sub_eq_zero.mpr (by simpa [SymmetricEvenQuadric, pow_two] using hq)
  have hs := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hinv)
  simpa using hs

end CommonBasis

open SignedClauseGadgets

def fullOr3Signature (x0 x1 x2 x3 x4 x5 : Bool) : ℚ :=
  partition or3Weight
    (port 0 x0 ++ port 1 x1 ++ port 2 x2 ++ port 3 x3 ++ port 4 x4 ++ port 5 x5)

def sumBool (f : Bool → ℚ) : ℚ := f false + f true

def basisEntry (a b c d : ℚ) (y x : Bool) : ℚ :=
  if y then (if x then d else c) else (if x then b else a)

/-- Apply one common basis to every physical port of the full six-port clause
signature. The sum includes all 64 boundary states, not just paired states. -/
def transformedOr3 (a b c d : ℚ) (y0 y1 y2 y3 y4 y5 : Bool) : ℚ :=
  sumBool fun x0 => sumBool fun x1 => sumBool fun x2 =>
  sumBool fun x3 => sumBool fun x4 => sumBool fun x5 =>
    basisEntry a b c d y0 x0 * basisEntry a b c d y1 x1 *
    basisEntry a b c d y2 x2 * basisEntry a b c d y3 x3 *
    basisEntry a b c d y4 x4 * basisEntry a b c d y5 x5 *
    fullOr3Signature x0 x1 x2 x3 x4 x5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Hadamard fixes the EQ4 quadric but the actual full OR3 signature then has
a nonzero even entry and a nonzero odd entry, violating matchgate parity. -/
theorem hadamard_or3_mixed_parity_values :
    transformedOr3 1 1 1 (-1) false false false false false false = 8 ∧
    transformedOr3 1 1 1 (-1) true false false false false false = -8 := by
  norm_num [transformedOr3, sumBool, basisEntry, fullOr3Signature,
    port, partition, or3Weight, edge, List.erase]

def Eq4Parity (a b c d : ℚ) : Prop :=
  (dualEq4 a b c d 1 = 0 ∧ dualEq4 a b c d 3 = 0) ∨
  (dualEq4 a b c d 0 = 0 ∧ dualEq4 a b c d 2 = 0 ∧ dualEq4 a b c d 4 = 0)

theorem rational_invertible_eq4_parity_is_even (a b c d : ℚ)
    (hinv : det2 a b c d ≠ 0) (hp : Eq4Parity a b c d) :
    dualEq4 a b c d 1 = 0 ∧ dualEq4 a b c d 3 = 0 := by
  rcases hp with hp | ⟨h0, _, _⟩
  · exact hp
  · have hz : d ^ 4 + c ^ 4 = 0 := by
      norm_num [dualEq4, neg_pow] at h0
      exact h0
    have hd4 : 0 ≤ d ^ 4 := by positivity
    have hc4 : 0 ≤ c ^ 4 := by positivity
    have hd : d = 0 := by
      have h : d ^ 4 = 0 := by linarith
      simpa using h
    have hc : c = 0 := by
      have h : c ^ 4 = 0 := by linarith
      simpa using h
    exact (hinv (by simp [det2, hd, hc])).elim

/-- Over the rationals, even parity and the EQ4 quadric force one of two
row-scaled Hadamard forms. This is a classification of this common-basis
candidate, not a classification of all SAT representations. -/
theorem rational_eq4_common_basis_classification (a b c d : ℚ)
    (hinv : det2 a b c d ≠ 0)
    (h1 : dualEq4 a b c d 1 = 0)
    (hq : SymmetricEvenQuadric (dualEq4 a b c d 0)
      (dualEq4 a b c d 2) (dualEq4 a b c d 4)) :
    a ≠ 0 ∧ c ≠ 0 ∧ ((b = a ∧ d = -c) ∨ (b = -a ∧ d = c)) := by
  have hs := invertible_eq4_quadric_forces_sum_zero a b c d hinv hq
  have ha : a ≠ 0 := by
    intro hz
    apply hinv
    unfold det2
    rw [hz] at hs ⊢
    nlinarith
  have hb : b ≠ 0 := by
    intro hz
    apply hinv
    unfold det2
    rw [hz] at hs ⊢
    nlinarith
  have hc : c ≠ 0 := by
    intro hz
    apply hinv
    unfold det2
    rw [hz] at hs ⊢
    nlinarith
  have hlinear : d ^ 3 * b + c ^ 3 * a = 0 := by
    norm_num [dualEq4] at h1
    linear_combination -h1
  have hmul : b * (d ^ 4 - c ^ 4) = 0 := by
    calc
      _ = d * (d ^ 3 * b + c ^ 3 * a) - c ^ 3 * (a * d + b * c) := by ring
      _ = 0 := by rw [hlinear, hs]; ring
  have hfour := (mul_eq_zero.mp hmul).resolve_left hb
  have hfactor : ((d - c) * (d + c)) * (d ^ 2 + c ^ 2) = 0 := by
    linear_combination hfour
  have hpositive : 0 < d ^ 2 + c ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg d) (sq_pos_of_ne_zero hc)
  have hsplit := (mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hpositive)
  refine ⟨ha, hc, ?_⟩
  rcases mul_eq_zero.mp hsplit with hminus | hplus
  · right
    have hd : d = c := by linarith
    have hab : (a + b) * c = 0 := by rw [hd] at hs; nlinarith [hs]
    have hz := (mul_eq_zero.mp hab).resolve_right hc
    exact ⟨by linarith, hd⟩
  · left
    have hd : d = -c := by linarith
    have hab : (b - a) * c = 0 := by rw [hd] at hs; nlinarith [hs]
    have hz := (mul_eq_zero.mp hab).resolve_right hc
    exact ⟨by linarith, hd⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem scaled_hadamard_or3_values (a c : ℚ) :
    transformedOr3 a a c (-c) false false false false false false = 8 * a ^ 6 ∧
    transformedOr3 a a c (-c) true false false false false false = -8 * a ^ 5 * c ∧
    transformedOr3 a (-a) c c false false false false false false = 8 * a ^ 6 ∧
    transformedOr3 a (-a) c c true false false false false false = -8 * a ^ 5 * c := by
  repeat' constructor
  all_goals norm_num [transformedOr3, sumBool, basisEntry, fullOr3Signature,
    port, partition, or3Weight, edge, List.erase]
  all_goals ring

/-- Any pure-parity six-port signature must vanish at either this even probe
or this odd probe. Only this necessary two-entry condition is needed. -/
def Or3ParityProbe (a b c d : ℚ) : Prop :=
  transformedOr3 a b c d false false false false false false = 0 ∨
  transformedOr3 a b c d true false false false false false = 0

/-- The full EQ4/OR3 dictionary has no invertible common rational basis
satisfying these necessary matchgate parity and quadric conditions, even
without any pin-preservation hypothesis. Equality uses the dual basis;
the full six-port clause signature uses the primal basis. -/
theorem no_common_rational_eq4_or3_basis (a b c d : ℚ)
    (hinv : det2 a b c d ≠ 0)
    (hp : Eq4Parity a b c d)
    (hq : SymmetricEvenQuadric (dualEq4 a b c d 0)
      (dualEq4 a b c d 2) (dualEq4 a b c d 4)) :
    ¬ Or3ParityProbe a b c d := by
  have h1 := (rational_invertible_eq4_parity_is_even a b c d hinv hp).1
  obtain ⟨ha, hc, hs | hs⟩ := rational_eq4_common_basis_classification a b c d hinv h1 hq
  · obtain ⟨hb, hd⟩ := hs
    obtain ⟨h0, h1, _, _⟩ := scaled_hadamard_or3_values a c
    rw [Or3ParityProbe, hb, hd, h0, h1]
    exact not_or.mpr ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ ha),
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hc⟩
  · obtain ⟨hb, hd⟩ := hs
    obtain ⟨_, _, h0, h1⟩ := scaled_hadamard_or3_values a c
    rw [Or3ParityProbe, hb, hd, h0, h1]
    exact not_or.mpr ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ ha),
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hc⟩

end SignedReadoutDiscriminator
