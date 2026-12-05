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
