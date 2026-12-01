(set-logic QF_NRA)
(declare-const a Real)(declare-const b Real)(declare-const r Real)(declare-const s Real)
(assert (and (> a 0) (> b 0) (>= r 0) (>= s 0)))
(assert (< (+ (* r b) (* (+ a r) s)) 0))(check-sat)
