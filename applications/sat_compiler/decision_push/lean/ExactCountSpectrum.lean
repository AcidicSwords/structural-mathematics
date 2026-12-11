import SATFormal

/-!
# Compact CNFs realize every bounded model count

The construction is a binary threshold decision chain, expanded into CNF.
It uses at most n+1 clauses and n(n+1) literal occurrences for any count
between zero and 2^n.  Its purpose is an exact discriminator for modular
readouts, not an algorithm for counting arbitrary CNFs.
-/

namespace ResolutionNext.ExactCountSpectrum

set_option linter.unusedSimpArgs false

open SignedTensorAssembly
open SignedCNFTensorNetwork
open scoped BigOperators

def shiftLiteral {n : Nat} (l : Literal n) : Literal (n + 1) :=
  ⟨l.var.succ, l.negated⟩

def shift {n : Nat} (f : CNF n) : CNF (n + 1) :=
  f.map (List.map shiftLiteral)

def pinFalse {n : Nat} (f : CNF n) : CNF (n + 1) :=
  [⟨0, true⟩] :: shift f

def guardTrue {n : Nat} (f : CNF n) : CNF (n + 1) :=
  (shift f).map (fun c => ⟨0, true⟩ :: c)

def threshold : (n : Nat) → Nat → CNF n
  | 0, m => if m = 0 then [[]] else []
  | n + 1, m =>
      if m ≤ 2 ^ n then pinFalse (threshold n m)
      else guardTrue (threshold n (m - 2 ^ n))

theorem shift_eval {n : Nat} (f : CNF n) (b : Bool) (a : Assignment n) :
    evalCNF (Fin.cons b a) (shift f) = evalCNF a f := by
  simp only [evalCNF, shift, List.all_map, Function.comp_def]
  congr 1
  funext c
  simp [evalClause, evalLiteral, shiftLiteral, List.map_map, Function.comp_def]
  rfl

theorem pinFalse_eval {n : Nat} (f : CNF n) (b : Bool) (a : Assignment n) :
    evalCNF (Fin.cons b a) (pinFalse f) = (!b && evalCNF a f) := by
  change (evalClause (Fin.cons b a) [⟨0, true⟩] &&
    evalCNF (Fin.cons b a) (shift f)) = _
  rw [shift_eval]
  simp [evalClause, evalLiteral, literalValue]

theorem guardTrue_eval {n : Nat} (f : CNF n) (b : Bool) (a : Assignment n) :
    evalCNF (Fin.cons b a) (guardTrue f) = (!b || evalCNF a f) := by
  have hc (c : Clause (n + 1)) :
      evalClause (Fin.cons b a) (⟨0, true⟩ :: c) =
        (!b || evalClause (Fin.cons b a) c) := by
    simp [evalClause, evalLiteral, literalValue]
  change ((shift f).map (fun c => ⟨0, true⟩ :: c)).all
    (evalClause (Fin.cons b a)) = _
  simp only [List.all_map, Function.comp_def, hc]
  cases b
  · simp
  · simpa [evalCNF] using shift_eval f true a

def headTailEquiv (n : Nat) : (Bool × Assignment n) ≃ Assignment (n + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun a := (a 0, Fin.tail a)
  left_inv p := by cases p; simp
  right_inv a := Fin.cons_self_tail a

theorem modelCount_sum {n : Nat} (f : CNF n) :
    modelCount f = ∑ a : Assignment n, if evalCNF a f then 1 else 0 := by
  simp [modelCount]

theorem modelCount_head {n : Nat} (f : CNF (n + 1)) :
    modelCount f =
      (∑ a : Assignment n, if evalCNF (Fin.cons false a) f then 1 else 0) +
      (∑ a : Assignment n, if evalCNF (Fin.cons true a) f then 1 else 0) := by
  rw [modelCount_sum, ← (headTailEquiv n).sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [headTailEquiv, Equiv.coe_fn_mk]
  exact Nat.add_comm _ _

theorem pinFalse_count {n : Nat} (f : CNF n) :
    modelCount (pinFalse f) = modelCount f := by
  rw [modelCount_head, modelCount_sum]
  simp [pinFalse_eval]

theorem guardTrue_count {n : Nat} (f : CNF n) :
    modelCount (guardTrue f) = 2 ^ n + modelCount f := by
  rw [modelCount_head, modelCount_sum]
  simp [guardTrue_eval, Assignment, Fintype.card_fun]

/-- Every integer between zero and 2^n is a model count of the explicit CNF. -/
theorem threshold_count (n m : Nat) (hm : m ≤ 2 ^ n) :
    modelCount (threshold n m) = m := by
  induction n generalizing m with
  | zero =>
      have : m = 0 ∨ m = 1 := by norm_num at hm; omega
      rcases this with rfl | rfl <;> simp [threshold, modelCount, evalCNF, evalClause]
  | succ n ih =>
      by_cases h : m ≤ 2 ^ n
      · simp only [threshold, ite_eq_left h, pinFalse_count, ih m h]
      · simp only [threshold, ite_eq_right h, guardTrue_count]
        have hm' : m - 2 ^ n ≤ 2 ^ n := by
          rw [pow_succ] at hm
          omega
        rw [ih _ hm']
        omega

theorem shift_length {n : Nat} (f : CNF n) : (shift f).length = f.length := by
  simp [shift]

theorem shift_occurrences {n : Nat} (f : CNF n) :
    literalOccurrences (shift f) = literalOccurrences f := by
  simp [literalOccurrences, shift, List.map_map, Function.comp_def]

theorem guardTrue_occurrences {n : Nat} (f : CNF n) :
    literalOccurrences (guardTrue f) = literalOccurrences f + f.length := by
  simp only [literalOccurrences, guardTrue, List.map_map,
    Function.comp_def, List.length_cons]
  induction f with
  | nil => simp [shift]
  | cons c rest ih =>
      simp only [shift, List.map_cons, List.sum_cons, List.length_map,
        List.length_cons] at *
      omega

theorem threshold_clause_bound (n m : Nat) : (threshold n m).length ≤ n + 1 := by
  induction n generalizing m with
  | zero => by_cases h : m = 0 <;> simp [threshold, h]
  | succ n ih =>
      by_cases h : m ≤ 2 ^ n
      · simpa [threshold, h, pinFalse, shift] using Nat.add_le_add_right (ih m) 1
      · simpa [threshold, h, guardTrue, shift] using
          (Nat.le_trans (ih (m - 2 ^ n)) (by omega : n + 1 ≤ n + 1 + 1))

theorem threshold_literal_bound (n m : Nat) :
    literalOccurrences (threshold n m) ≤ n * (n + 1) := by
  induction n generalizing m with
  | zero => by_cases h : m = 0 <;> simp [threshold, h, literalOccurrences]
  | succ n ih =>
      by_cases h : m ≤ 2 ^ n
      · simp only [threshold, ite_eq_left h, pinFalse, literalOccurrences,
          List.map_cons, List.length_cons, List.length_nil, List.sum_cons]
        change 1 + literalOccurrences (shift (threshold n m)) ≤ _
        rw [shift_occurrences]
        have := ih m
        nlinarith
      · simp only [threshold, ite_eq_right h, guardTrue_occurrences]
        have := ih (m - 2 ^ n)
        have := threshold_clause_bound n (m - 2 ^ n)
        nlinarith

theorem threshold_network (n m : Nat) (hm : m ≤ 2 ^ n) :
    fullCNFNetwork (threshold n m) = (m : ℚ) := by
  rw [fullCNFNetwork_eq_modelCount, threshold_count n m hm]

/-- A fixed modular zero test misses a positive translated instance.
The counterexample has the displayed quadratic source-size bound. -/
theorem fixed_modulus_counterexample (n q : Nat) (hq : 0 < q) (hn : q ≤ 2 ^ n) :
    ∃ f : CNF n,
      f.length ≤ n + 1 ∧ literalOccurrences f ≤ n * (n + 1) ∧
      fullCNFNetwork f ≠ 0 ∧ modelCount f % q = 0 := by
  refine ⟨threshold n q, threshold_clause_bound n q,
    threshold_literal_bound n q, ?_, ?_⟩
  · rw [threshold_network n q hn]
    exact_mod_cast (Nat.ne_of_gt hq)
  · rw [threshold_count n q hn, Nat.mod_self]

end ResolutionNext.ExactCountSpectrum

#print axioms ResolutionNext.ExactCountSpectrum.threshold_count
#print axioms ResolutionNext.ExactCountSpectrum.threshold_literal_bound
#print axioms ResolutionNext.ExactCountSpectrum.fixed_modulus_counterexample
