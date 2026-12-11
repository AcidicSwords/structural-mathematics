import GuardAlgebra
open ResourcePush.Guards

-- Deliberately false: present availability does not determine future incidence.
example :
    (Available ({({0} : Finset (Fin 2))} : Family 2) ∅ ↔
      Available ({({1} : Finset (Fin 2))} : Family 2) ∅) →
    (Available ({({0} : Finset (Fin 2))} : Family 2) {0} ↔
      Available ({({1} : Finset (Fin 2))} : Family 2) {0}) := by decide
