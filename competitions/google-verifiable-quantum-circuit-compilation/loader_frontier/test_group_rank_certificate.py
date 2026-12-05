from fractions import Fraction as Q
from group_rank_certificate import certify, psd


def main():
    # Strict coordinatewise minimum of the rank-1+rank-1 PSD fit:
    # T=diag(3,1), both group contributions diag(3/2,0).
    # Each individual residual has eigenvalues 3/2 and 1, so its best
    # PSD rank-1 approximation is uniquely unchanged. Yet diag(3,0)
    # plus diag(0,1) fits T exactly.
    t = (Q(3), Q(1))
    g = (Q(3,2), Q(0))
    residual = tuple(a-b for a,b in zip(t,g))
    assert residual[0] > residual[1] > 0
    assert (residual[0],0) == g
    assert sum((a-2*b)**2 for a,b in zip(t,g)) == 1
    assert tuple(a+b for a,b in zip((3,0),(0,1))) == t
    # The coordinatewise failure persists with a full-row-rank stacked
    # dictionary, not just the repeated-group example above.
    from group_rank_certificate import mul, transpose
    c, s = Q(99, 101), Q(20, 101)
    A = [[Q(1),0,0,0],[0,Q(1),0,0]]
    B = [[c,0,s,0],[0,c,0,s]]
    assert c*c+s*s == 1 and s != 0
    def outer(v):
        return [[x*y for y in v] for x in v]
    P, R, S = outer(A[0]), outer(A[1]), outer(B[0])
    T = [[2*p+r+2*q for p,r,q in zip(i,j,k)] for i,j,k in zip(P,R,S)]
    R1 = [[t-2*q for t,q in zip(i,j)] for i,j in zip(T,S)]
    R2 = [[t-2*p for t,p in zip(i,j)] for i,j in zip(T,P)]
    assert mul(mul(A,R1),transpose(A)) == [[2,0],[0,1]]
    assert mul(mul(B,R2),transpose(B)) == [[2,0],[0,c*c]]
    assert sum(x*x for row in R for x in row) == 1
    assert sum((2*p-2*q)**2 for i,j in zip(P,S) for p,q in zip(i,j)) == Q(3200,10201) < 1
    # Total rank <=2 can fit exactly, but one rank per disjoint group cannot.
    p = [[[1,0,0,0],[0,1,0,0]], [[0,0,1,0],[0,0,0,1]]]
    t = [[3,0,0,0],[0,2,0,0],[0,0,0,0],[0,0,0,0]]
    assert certify(t,p,[1,1],p,[2,0],1) == 4
    t[0][2] = t[2][0] = 1
    assert certify(t,p,[1,1],p,[2,0],1) == 6
    l = [[[2*x for x in row] for row in block] for block in p]
    assert certify(t,p,[1,1],l,[8,0],4) == 6
    for receivers, delta, beta in [(p,[3,0],1), (p,[2,0],Q(1,2)),
                                   ([p[1],p[1]],[2,0],1)]:
        try:
            certify(t,p,[1,1],receivers,delta,beta)
        except ValueError:
            pass
        else:
            raise AssertionError('invalid certificate accepted')
    assert psd([[Q(0),Q(0)],[Q(0),Q(1)]])
    assert not psd([[Q(0),Q(1)],[Q(1),Q(1)]])
    print('PASS: strict coordinate-descent counterexample, exact rank and cross-block bounds, rescaling, invalid certificate rejection')


if __name__ == '__main__':
    main()
