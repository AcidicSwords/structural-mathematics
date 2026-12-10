"""Independent source-level checks for the adjacent cubic and gauge chapters."""
from pathlib import Path
import sys,json,math
from fractions import Fraction as Q
from itertools import combinations
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import two_loops as G
import cubic_ports as C


def Cg(n,l,x):
    # Gegenbauer coefficient expansion, not the tridiagonal update.
    return sum((-1)**j*Q(math.factorial(l+n-j-1),math.factorial(l-1)*math.factorial(j)*math.factorial(n-2*j))*x**(n-2*j) for j in range(n//2+1))


def legendre(n,t):
    return sum(Q(math.comb(n,k)**2,2**n)*(t-1)**(n-k)*(t+1)**k for k in range(n+1))


def test_moves():
    points=[(Q(6,5),Q(8,5),Q(8,5),Q(6,5),Q(3,5)),(Q(-10,13),Q(24,13),Q(14,25),Q(48,25),Q(-2,7))]
    p,q=G.sets(70)
    checks=0
    for x,rx,y,ry,t in points:
        assert x*x+rx*rx==y*y+ry*ry==4
        def evaluate(s):
            m,n,l=s
            return (rx*ry)**l*Cg(m-l,l+1,x)*Cg(n-l,l+1,y)*legendre(l,t)
        vals={s:evaluate(s) for s in p+q}
        for g in (0,10,20):
            potential=10*(4-x-y)+g*(2-(x*y+rx*ry*t)/2)
            for s in p:
                assert sum(c*vals[w] for w,c in G.moves(s,10,g))==(G.T(s)+potential)*vals[s]
                checks+=1
    return checks


def test_endpoint():
    checks=0
    for a,b,d,v in G.TRIALS:
        for g in sorted({a,b}):
            r=G.check(g,70,v,d)
            assert Q(r['excess_over_claim'])>0
            assert r['even']['positive_pivots']+r['odd']['positive_pivots']==r['retained']
            checks+=1
    return checks


def test_graphs():
    edges=list(combinations(range(4),2));checked=0
    for graph in range(1<<len(edges)):
        selected=[(a,b) for j,(a,b) in enumerate(edges) if graph>>j&1]
        vertex_cover=min(w.bit_count() for w in range(16) if all((w>>a&1) or (w>>b&1) for a,b in selected))
        n=4+len(selected)
        cubic={(1<<a)|(1<<b)|(1<<(4+j)) for j,(a,b) in enumerate(selected)}
        exact=C.exact_slice(cubic,n,vertex_cover)
        assert exact is not None and len(exact)==n-vertex_cover
        if vertex_cover:assert C.exact_slice(cubic,n,vertex_cover-1) is None
        result=C.acquire(cubic,n,vertex_cover)
        assert C.verify(cubic,n,vertex_cover,result) and 'basis' in result
        isets=sum(all(not ((w>>a&1) and (w>>b&1)) for a,b in selected) for w in range(16))
        assert C.signed_sum(cubic,n,exact)==isets*(1<<len(selected))
        checked+=1
    return checked

if __name__=='__main__':
    evidence={'pointwise_move_identities':test_moves(),'endpoint_tests':test_endpoint(),'all_graphs_on_four_vertices':test_graphs()}
    print(evidence)
    Path(__file__).with_name('review_checks.json').write_text(json.dumps(evidence,indent=2)+'\n')
