(set-logic QF_NRA)
(declare-const m Real)(declare-const a Real)(declare-const b Real)(declare-const h Real)
(assert (and (>= m 0) (<= h (+ a b))))
(assert (> (* m h) (+ (* m a) (* m b))))(check-sat)
