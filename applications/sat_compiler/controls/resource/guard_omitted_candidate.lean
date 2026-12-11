import GuardAlgebra
open ResourcePush.Guards

-- Deliberately false: one arbitrary atom cannot replace the complete cell scan.
example :
    Available ({({0} : Finset (Fin 2)), {1}} : Family 2) {0} →
      Available ({({0} : Finset (Fin 2))} : Family 2) {0} := by decide
