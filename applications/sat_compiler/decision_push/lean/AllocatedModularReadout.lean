import MatchingWordReadout
import AllocatedGraphNetwork

/-! Canonical denominator discharge for actual allocated unit-wire programs.
The source-to-program tensor correspondence and efficient residue evaluation
remain separate; graph correctness and all denominator premises are proved
from the actual program's finite dictionary and wire conditions. -/
namespace ResolutionNext.AllocatedModularReadout

open AllocatedGraphNetwork
open SignedGraphGluing SignedClauseGadgets
open ResolutionNext.MatchingModularArithmetic
open ResolutionNext.ModularReadout

/-- The dictionary has denominator dividing twelve at all Nat addresses,
including addresses outside its declared local vertex list. -/
theorem primitive_integral12 (g : Primitive) (a b : Nat) :
    Integral12 (g.gadget.weight a b) := by
  cases g with
  | zero => exact integral12_integer 0
  | eq2 => exact integral12_edge 0 1 1 (integral12_integer 1) a b
  | neq2 =>
      exact integral12_add _ _ (integral12_edge 0 2 1 (integral12_integer 1) a b)
        (integral12_edge 1 2 1 (integral12_integer 1) a b)
  | eq4 => exact normalized_eq4_integral12 a b
  | or1 => exact integral12_integer 0
  | or2 => exact or2_integral12 a b
  | or3 => exact or3_integral12 a b

theorem baseWeight_integral12 (C : Nat → Gadget)
    (hC : ∀ i a b, Integral12 ((C i).weight a b)) (a b : Nat) :
    Integral12 (baseWeight C a b) := by
  unfold baseWeight
  split
  · exact hC _ _ _
  · exact integral12_integer 0

theorem applyWires_integral12 (w : Nat → Nat → ℚ) (W : List Wire)
    (hw : ∀ a b, Integral12 (w a b))
    (hW : ∀ e ∈ W, Integral12 e.coefficient) (a b : Nat) :
    Integral12 (applyWires w W a b) := by
  induction W with
  | nil => exact hw a b
  | cons e W ih =>
      change Integral12 (applyWires w W a b +
        if (a = e.left ∧ b = e.right) ∨ (a = e.right ∧ b = e.left) then e.coefficient else 0)
      apply integral12_add
      · exact ih (fun e' he' => hW e' (by simp [he']))
      · split
        · exact hW e (by simp)
        · exact integral12_integer 0

/-- A unit-wire program automatically satisfies every local coefficient
hypothesis needed for modular graph evaluation. No source semantics is used. -/
theorem program_unit_integral12 (p : Program) (hunit : p.UnitWires) (a b : Nat) :
    Integral12 (p.weight a b) := by
  apply applyWires_integral12
  · intro u v
    apply baseWeight_integral12
    intro i x y
    exact primitive_integral12 _ x y
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    change Integral12 e'.coefficient
    rw [hunit e' he']
    exact integral12_integer 1

/-- Exact modular readout of an actual allocated program representing a source
word. The only semantic correspondence premise is the explicitly stated
source-to-program equality. Allocation and denominator clearing are derived. -/
theorem program_residue_nonzero_iff_CNFSAT (source : PvsNP.BinaryWord)
    (p : Program) (hunit : p.UnitWires)
    (hsource : p.tensor = SignedSourceAdapter.wordNetwork source) :
    partitionR (fun a b => (scaledInteger (p.weight a b) : ZMod (readModulus source.length)))
      p.vertexList ≠ 0 ↔ source ∈ PvsNP.CNFSAT := by
  apply MatchingWordReadout.graph_residue_nonzero_iff_CNFSAT
  · exact program_unit_integral12 p hunit
  · exact p.compile_correct.trans hsource

end ResolutionNext.AllocatedModularReadout
