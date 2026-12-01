(set-logic QF_LRA)
(declare-const p Real)(declare-const n Real)(declare-const q Real)(declare-const m Real)
(assert (not (= (+ (- p n) (- q m)) (- (+ p q) (+ n m))))) (check-sat)
