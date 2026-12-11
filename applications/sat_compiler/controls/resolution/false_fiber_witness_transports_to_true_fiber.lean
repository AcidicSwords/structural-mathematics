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
    evalFormula (Binary.extendNat false (fun _ => false)) (Binary.source [[]]) = true →
      evalFormula (Binary.extendNat true (fun _ => false)) (Binary.source [[]]) = true := by decide

end ResolutionPush.SemanticFalseControls
