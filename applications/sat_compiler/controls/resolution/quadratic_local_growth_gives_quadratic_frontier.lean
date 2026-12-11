import WitnessTransportAcquisition
import BalancedCNFComposition

namespace ResolutionPush.SemanticFalseControls
open PvsNP.CNF
open ResolutionPush.BalancedClosureGrowth
open ResolutionPush.BalancedCNFComposition
open ResolutionPush.WitnessTransportAcquisition

def evalLiteral {V : Type} (x : V → Bool) : Literal V → Bool
  | .pos v => x v
  | .neg v => !(x v)

def evalFormula {V : Type} (x : V → Bool) (F : Formula V) : Bool :=
  F.all fun c => c.any (evalLiteral x)

example :
    (fullAssignmentTable 4).length ≤ (2 ^ 4) ^ 2 := by
  rw [fullAssignmentTable_length]
  decide

end ResolutionPush.SemanticFalseControls
