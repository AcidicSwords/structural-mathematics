import ExtensionCompiler
import ClusterControls
open PvsNP.CNF CompatibilityPush.ExtensionCompiler
example : Sat (fun _ : Fin 1 => true)
    (protectedSource [] [Literal.neg (0 : Fin 1)]) := by decide
