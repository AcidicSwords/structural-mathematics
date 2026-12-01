"""Optional independent SMT checks using the system Z3 C API (no Python package).
Z3 is a trusted solver here, not a small independently replayed proof kernel.
"""
import ctypes as ct
import ctypes.util
from fractions import Fraction as F


def run_smt(script):
    path=ctypes.util.find_library('z3') or 'libz3.so.4';z=ct.CDLL(path)
    z.Z3_mk_config.restype=ct.c_void_p
    z.Z3_mk_context.argtypes=[ct.c_void_p];z.Z3_mk_context.restype=ct.c_void_p
    z.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p];z.Z3_eval_smtlib2_string.restype=ct.c_char_p
    z.Z3_del_context.argtypes=[ct.c_void_p];z.Z3_del_config.argtypes=[ct.c_void_p]
    cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg)
    try:return z.Z3_eval_smtlib2_string(ctx,script.encode()).decode().strip()
    finally:z.Z3_del_context(ctx);z.Z3_del_config(cfg)


def rat(v):
    v=F(v);s=str(abs(v.numerator)) if v.denominator==1 else f'(/ {abs(v.numerator)} {v.denominator})'
    return f'(- {s})' if v<0 else s


def summands(xs):
    xs=list(xs);return '0' if not xs else xs[0] if len(xs)==1 else '(+ '+' '.join(xs)+')'


def linear(e,names):return summands(f'(* {rat(k)} {n})' for k,n in zip(e,names) if k)


def rate_smt(Q,alpha,delta):
    """For a FIXED source Q, universally prove alpha.w - m_Q(w)>=delta.
    All w>=1, all gate hypograph variables; UNSAT proves no counterexample.
    No explicit polynomial expansion or candidate primal flow in this check.
    """
    names=[f'w{i}' for i in range(Q.d)];h=[f'h{i}' for i in range(len(Q.gates))]
    s=['(set-option :timeout 20000)','(set-logic QF_LRA)']
    s += [f'(declare-const {x} Real)' for x in names+h]
    s += [f'(assert (>= {x} 1))' for x in names]
    for i,(op,a,b) in enumerate(Q.gates):
        if op=='leaf':s.append(f'(assert (<= {h[i]} {linear(b,names)}))')
        elif op=='+':s.extend(f'(assert (<= {h[i]} {h[j]}))' for j in (a,b))
        else:s.append(f'(assert (<= {h[i]} (+ {h[a]} {h[b]})))')
    s.append(f'(assert (< (- {linear(alpha,names)} {h[Q.root]}) {rat(delta)}))');s.append('(check-sat)')
    return '\n'.join(s)+'\n'


LOCAL={
 'sum_gate_inequality': '''(set-logic QF_NRA)
(declare-const m Real)(declare-const p Real)(declare-const q Real)
(declare-const a Real)(declare-const b Real)(declare-const h Real)
(assert (and (>= p 0) (>= q 0) (= m (+ p q)) (<= h a) (<= h b)))
(assert (> (* m h) (+ (* p a) (* q b))))(check-sat)''',
 'product_gate_inequality': '''(set-logic QF_NRA)
(declare-const m Real)(declare-const a Real)(declare-const b Real)(declare-const h Real)
(assert (and (>= m 0) (<= h (+ a b))))
(assert (> (* m h) (+ (* m a) (* m b))))(check-sat)''',
 'slack_rate': '''(set-logic QF_NRA)
(declare-const s Real)(declare-const w Real)
(assert (and (>= s 0) (>= w 1))) (assert (< (* s w) s))(check-sat)''',
 'paired_product_identity': '''(set-logic QF_NRA)
(declare-const a Real)(declare-const b Real)(declare-const r Real)(declare-const s Real)
(assert (not (= (- (* (+ a r) (+ b s)) (* a b)) (+ (* r b) (* (+ a r) s))))) (check-sat)''',
 'paired_product_nonnegative': '''(set-logic QF_NRA)
(declare-const a Real)(declare-const b Real)(declare-const r Real)(declare-const s Real)
(assert (and (> a 0) (> b 0) (>= r 0) (>= s 0)))
(assert (< (+ (* r b) (* (+ a r) s)) 0))(check-sat)''',
 'signed_product_identity': '''(set-logic QF_NRA)
(declare-const p Real)(declare-const n Real)(declare-const q Real)(declare-const m Real)
(assert (not (= (* (- p n) (- q m)) (- (+ (* p q) (* n m)) (+ (* p m) (* n q)))))) (check-sat)''',
 'signed_sum_identity': '''(set-logic QF_LRA)
(declare-const p Real)(declare-const n Real)(declare-const q Real)(declare-const m Real)
(assert (not (= (+ (- p n) (- q m)) (- (+ p q) (+ n m))))) (check-sat)''',
 'ratio_bound_cross_multiply': '''(set-logic QF_NRA)
(declare-const p Real)(declare-const q Real)(declare-const r Real)(declare-const c Real)
(assert (and (> q 0) (>= r 0) (>= p 0) (>= c 0) (<= p (* q c)) (= (* q r) p)))
(assert (> r c))(check-sat)'''
}
