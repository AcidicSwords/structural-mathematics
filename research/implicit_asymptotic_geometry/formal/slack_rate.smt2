(set-logic QF_NRA)
(declare-const s Real)(declare-const w Real)
(assert (and (>= s 0) (>= w 1))) (assert (< (* s w) s))(check-sat)
