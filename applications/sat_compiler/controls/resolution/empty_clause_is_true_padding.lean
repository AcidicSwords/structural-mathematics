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
    compile (fun _ : Option (Fin 0) => true) (fun a b => a && b)
      (sourceTree ([] : Formula Unit)) =
      evalFormula (fun _ : Unit => false) [[]] := by decide

end ResolutionPush.SemanticFalseControls
