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
    (evalFormula (fun _ : Nat => true) [[.pos 0]] &&
      evalFormula (fun _ : Nat => false) [[.neg 0]]) =
      [false, true].any (fun b => evalFormula (fun _ : Nat => b) [[.pos 0], [.neg 0]]) := by decide

end ResolutionPush.SemanticFalseControls
