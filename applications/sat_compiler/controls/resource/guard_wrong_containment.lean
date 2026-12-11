import GuardAlgebra
open ResourcePush.Guards

-- Deliberately false: replacing a guard by a superset reverses the safe order.
example :
    Refines ({({0, 1} : Finset (Fin 2))} : Family 2) {({0} : Finset (Fin 2))} := by decide
