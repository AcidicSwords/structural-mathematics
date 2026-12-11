import SourceProfileDistinction
import Mathlib.Data.ZMod.Basic

/-!
Exact coefficient-ring transfer for the actual matching recurrence. Integer
clearing and modular evaluation do not shorten the recurrence or establish
polynomial time. The final theorem retains a proved graph-to-count equality
and invertibility of the common denominator modulo the selected modulus.
-/
namespace ResolutionNext.MatchingModularArithmetic

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

def partitionR (weight : Nat → Nat → R) (vertices : List Nat) : R :=
  match vertices with
  | [] => 1
  | a :: rest =>
      (rest.map fun b => weight a b * partitionR weight (rest.erase b)).sum
termination_by vertices.length
decreasing_by exact Nat.lt_succ_of_le List.length_erase_le

/-- Every coefficient-ring homomorphism commutes with the full recurrence. -/
theorem map_partition (φ : R →+* S) (w : Nat → Nat → R) (V : List Nat) :
    φ (partitionR w V) = partitionR (fun a b => φ (w a b)) V := by
  induction V using WellFounded.induction (measure List.length).wf with
  | h V ih =>
    cases V with
    | nil => simp [partitionR]
    | cons a rest =>
      simp only [partitionR, map_list_sum, List.map_map, Function.comp_def, map_mul]
      congr 1
      apply List.map_congr_left
      intro b hb
      rw [ih (rest.erase b) (Nat.lt_succ_of_le List.length_erase_le)]

/-- The generic recurrence agrees with the existing rational partition;
this bridge is proved, rather than replacing the previous definition. -/
theorem rational_partition_agrees (w : Nat → Nat → ℚ) (V : List Nat) :
    partitionR w V = SignedMatchingEscape.partition w V := by
  induction V using WellFounded.induction (measure List.length).wf with
  | h V ih =>
    cases V with
    | nil => simp [partitionR, SignedMatchingEscape.partition]
    | cons a rest =>
      rw [partitionR, SignedMatchingEscape.partition]
      congr 1
      apply List.map_congr_left
      intro b hb
      rw [ih (rest.erase b) (Nat.lt_succ_of_le List.length_erase_le)]

/-- Scaling every edge multiplies every full matching by one scale factor
per pair. Odd vertex lists automatically have zero partition; no even-length
or nonzero-scale assumption is needed for this identity. -/
theorem partition_scale (c : R) (w : Nat → Nat → R) (V : List Nat) :
    partitionR (fun a b => c * w a b) V =
      c ^ (V.length / 2) * partitionR w V := by
  induction V using WellFounded.induction (measure List.length).wf with
  | h V ih =>
    cases V with
    | nil => simp [partitionR]
    | cons a rest =>
      rw [partitionR, partitionR]
      calc
        _ = (rest.map fun b => c ^ ((a :: rest).length / 2) *
            (w a b * partitionR w (rest.erase b))).sum := by
          congr 1
          apply List.map_congr_left
          intro b hb
          rw [ih (rest.erase b) (Nat.lt_succ_of_le List.length_erase_le)]
          have hl := List.length_erase_add_one hb
          have he : (a :: rest).length / 2 = (rest.erase b).length / 2 + 1 := by
            simp only [List.length_cons]
            omega
          rw [he, pow_succ]
          ring
        _ = _ := List.sum_map_mul_left _ _ _

/-- A supplied common denominator is cleared uniformly, including signs. -/
theorem integer_clear (d : Nat) (W : Nat → Nat → ℤ) (w : Nat → Nat → ℚ)
    (hclear : ∀ a b, (W a b : ℚ) = (d : ℚ) * w a b) (V : List Nat) :
    ((partitionR W V : ℤ) : ℚ) = (d : ℚ) ^ (V.length / 2) *
      SignedMatchingEscape.partition w V := by
  have hm := map_partition (Int.castRingHom ℚ) W V
  change ((partitionR W V : ℤ) : ℚ) = partitionR (fun a b => (W a b : ℚ)) V at hm
  rw [hm]
  simp only [hclear]
  rw [partition_scale, rational_partition_agrees]

/-- Reducing integer edge weights before evaluation is exactly reducing the
integer matching partition afterwards. -/
theorem integer_modular_evaluation (M : Nat) (W : Nat → Nat → ℤ) (V : List Nat) :
    partitionR (fun a b => (W a b : ZMod M)) V = ((partitionR W V : ℤ) : ZMod M) := by
  exact (map_partition (Int.castRingHom (ZMod M)) W V).symm

/-- If the rational graph partition is the natural count N, the integer
partition is exactly the stated scaled integer, with no rounding. -/
theorem cleared_partition_eq_count (d : Nat) (W : Nat → Nat → ℤ)
    (w : Nat → Nat → ℚ) (hclear : ∀ a b, (W a b : ℚ) = (d : ℚ) * w a b)
    (V : List Nat) (N : Nat) (hcount : SignedMatchingEscape.partition w V = (N : ℚ)) :
    partitionR W V = (d : ℤ) ^ (V.length / 2) * (N : ℤ) := by
  have h := integer_clear d W w hclear V
  rw [hcount] at h
  exact_mod_cast h

/-- The common-denominator factor cannot create a modular zero if it is a
unit. The modulus may be composite; no prime-field hypothesis is hidden. -/
theorem modular_zero_iff_count_dvd (d M : Nat) (hcoprime : d.Coprime M)
    (W : Nat → Nat → ℤ) (w : Nat → Nat → ℚ)
    (hclear : ∀ a b, (W a b : ℚ) = (d : ℚ) * w a b)
    (V : List Nat) (N : Nat) (hcount : SignedMatchingEscape.partition w V = (N : ℚ)) :
    partitionR (fun a b => (W a b : ZMod M)) V = 0 ↔ M ∣ N := by
  rw [integer_modular_evaluation, cleared_partition_eq_count d W w hclear V N hcount]
  have hu : IsUnit ((d : ZMod M) ^ (V.length / 2)) :=
    ((ZMod.isUnit_iff_coprime d M).mpr hcoprime).pow _
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [hu.mul_right_eq_zero, ZMod.natCast_eq_zero_iff]

/-- With a modulus exceeding the count, modular graph evaluation preserves
exact zero. Evaluation complexity is not asserted. -/
theorem modular_zero_iff_count_zero (d M : Nat) (hcoprime : d.Coprime M)
    (W : Nat → Nat → ℤ) (w : Nat → Nat → ℚ)
    (hclear : ∀ a b, (W a b : ℚ) = (d : ℚ) * w a b)
    (V : List Nat) (N : Nat) (hcount : SignedMatchingEscape.partition w V = (N : ℚ))
    (hbound : N < M) :
    partitionR (fun a b => (W a b : ZMod M)) V = 0 ↔ N = 0 := by
  rw [modular_zero_iff_count_dvd d M hcoprime W w hclear V N hcount]
  exact Nat.dvd_iff_mod_eq_zero.trans (by rw [Nat.mod_eq_of_lt hbound])

/-- A constructive common-denominator condition, stable under wire addition. -/
def Integral12 (q : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = 12 * q

def scaledInteger (q : ℚ) : ℤ := (12 * q).num

theorem scaledInteger_correct (q : ℚ) (h : Integral12 q) :
    (scaledInteger q : ℚ) = 12 * q := by
  obtain ⟨z, hz⟩ := h
  unfold scaledInteger
  rw [← hz]
  simp

theorem integral12_integer (z : ℤ) : Integral12 (z : ℚ) := by
  refine ⟨12*z, ?_⟩
  push_cast
  rfl

theorem integral12_add (a b : ℚ) (ha : Integral12 a) (hb : Integral12 b) :
    Integral12 (a+b) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨u+v, ?_⟩
  push_cast
  rw [hu, hv]
  ring

theorem integral12_edge (u v : Nat) (q : ℚ) (hq : Integral12 q) (a b : Nat) :
    Integral12 (SignedClauseGadgets.edge u v q a b) := by
  unfold SignedClauseGadgets.edge
  split
  · exact hq
  · exact integral12_integer 0

theorem normalized_eq4_integral12 (a b : Nat) :
    Integral12 (SignedMatchingEscape.normalizedWeight a b) := by
  have h : (scaledInteger (SignedMatchingEscape.normalizedWeight a b) : ℚ) =
      12 * SignedMatchingEscape.normalizedWeight a b := by
    unfold SignedMatchingEscape.normalizedWeight SignedMatchingEscape.weight
    split_ifs <;> norm_num [scaledInteger]
  exact ⟨_, h⟩

theorem or2_integral12 (a b : Nat) : Integral12 (SignedClauseGadgets.or2Weight a b) := by
  unfold SignedClauseGadgets.or2Weight
  repeat' first | apply integral12_add | apply integral12_edge
  all_goals first | exact integral12_integer 1 | exact integral12_integer (-1)

theorem or3_integral12 (a b : Nat) : Integral12 (SignedClauseGadgets.or3Weight a b) := by
  unfold SignedClauseGadgets.or3Weight
  repeat' first | apply integral12_add | apply integral12_edge
  all_goals first | exact integral12_integer 1 | exact integral12_integer (-1)

/-- The actual compiled rational dictionary can be evaluated after integer
clearing and modular reduction, with a composite modulus coprime to 12.
The graph-to-count equality and count bound remain explicit hypotheses. -/
theorem dictionary_modular_zero_iff (M : Nat) (hcoprime : Nat.Coprime 12 M)
    (w : Nat → Nat → ℚ) (hw : ∀ a b, Integral12 (w a b))
    (V : List Nat) (N : Nat) (hcount : SignedMatchingEscape.partition w V = (N : ℚ))
    (hbound : N < M) :
    partitionR (fun a b => (scaledInteger (w a b) : ZMod M)) V = 0 ↔ N = 0 := by
  exact modular_zero_iff_count_zero 12 M hcoprime (fun a b => scaledInteger (w a b))
    w (fun a b => scaledInteger_correct (w a b) (hw a b)) V N hcount hbound

/-- Dropping invertibility is invalid even for a single matching edge:
clearing a rational weight 1 by 12 gives a zero edge modulo 12. -/
theorem noncoprime_clearing_alias :
    partitionR (fun _ _ => (12 : ZMod 12)) [0,1] = 0 ∧
    SignedMatchingEscape.partition (fun _ _ => (1 : ℚ)) [0,1] = 1 := by
  norm_num [partitionR, SignedMatchingEscape.partition, List.erase]
  decide

end ResolutionNext.MatchingModularArithmetic
