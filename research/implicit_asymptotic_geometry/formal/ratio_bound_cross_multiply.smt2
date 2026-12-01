(set-logic QF_NRA)
(declare-const p Real)(declare-const q Real)(declare-const r Real)(declare-const c Real)
(assert (and (> q 0) (>= r 0) (>= p 0) (>= c 0) (<= p (* q c)) (= (* q r) p)))
(assert (> r c))(check-sat)
