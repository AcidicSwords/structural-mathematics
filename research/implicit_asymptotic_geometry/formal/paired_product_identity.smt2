(set-logic QF_NRA)
(declare-const a Real)(declare-const b Real)(declare-const r Real)(declare-const s Real)
(assert (not (= (- (* (+ a r) (+ b s)) (* a b)) (+ (* r b) (* (+ a r) s))))) (check-sat)
