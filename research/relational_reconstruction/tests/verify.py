from pathlib import Path
import sys,random,itertools,math,json
from fractions import Fraction as F
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from reconstruct import *
ROOT=Path(__file__).resolve().parents[1];rng=random.Random(991421);count={}
def ck(ok,k):
    assert ok,k;count[k]=count.get(k,0)+1
def words(a,n):return [w for k in range(n+1) for w in itertools.product(range(a),repeat=k)]
def explicit(C,m,K):
    def mul(r,A):return tuple(int(x)%m for x in Matrix([r])*A)
    def cl(R):
        S=set(R);Q=list(S)
        for v in Q:
            for A in C.T:
                u=mul(v,A)
                if u not in S:S.add(u);Q.append(u)
        return S
    S=cl([tuple(int(x)%m for x in C.c)]);out=[];D=[word(C.T,a,C.d)-word(C.T,b,C.d) for a,b in C.relations]
    for _ in range(K+1):
        out.append(any(sum(x*int(y) for x,y in zip(v,C.b))%m for v in S));S=cl(mul(v,A) for v in S for A in D)
    return out

def vol_oracle(L,q,p):
    X=[(r,i) for i,B in enumerate(L) for r in B.tolist()];v=[]
    for S in combinations(X,L[0].cols):
        d=int(Matrix([r for r,i in S]).det())
        if d:v.append(vp(d,p)-q*sum(i for r,i in S))
    return min(v)

def brute(T):
    T=list(map(Matrix,T));d=T[0].rows;R=zeros(d)
    for w in itertools.permutations(range(len(T))):R+=word(T,w,d)
    return R/math.factorial(len(T))

def main():
    for trial in range(16):
        C=Chart([[[rng.randint(-2,3) for _ in range(2)] for _ in range(2)] for _ in range(2)],[rng.randint(-2,2) for _ in range(2)],[rng.randint(-2,2) for _ in range(2)])
        for w in words(2,4):ck(C.evaluate(w)==int((C.c*word(C.T,w,2)*C.b)[0]),'source_reconstruction')
        L=C.layers(3)
        for k in range(4):
            g=0
            for w in itertools.product(words(2,1),repeat=k+1):g=gcd(g,abs(C.mixed(w,C.relations*k)))
            ck(g==content(L[k]*C.O),'all_context_gcd')
        for m in (2,3,4,6):
            E=explicit(C,m,2*m.bit_length());d=next((i-1 for i,v in enumerate(E) if not v),None)
            ck(C.degree(m)==fast_degree(C,m)[0]==d,'finite_degree_direct')
            for k in range(3):
                W=C.witness(k,m);ck(bool(W)==E[k],'witness_existence')
                if W:ck(len(W[1])==k and W[2]%m!=0 and all(len(x)<2 for x in W[0]),'witness_replay')
        if C.r:
            L=C.layers(C.r)
            for p in (2,3,5):
                for q in (F(0),F(1,2),F(7,3)):ck(scaled_volume(L,q,p)==vol_oracle(L,q,p),'volume_by_minors')
                R=C.rate(p);mu=R['slope']
                if mu is None:ck(C.prime_code()==0,'termination')
                else:
                    ck((mu>0)==(C.prime_code()%p==0),'all_prime_classifier')
                    for k,(a,b) in enumerate(C.profile(9)):
                        x,y=vp(a,p),vp(b,p);ck(mu*k-R['constant']<=x<=mu*k and x<=y<=x+R['observation_offset'],'uniform_rate_bounds')
    for r in range(2,6):
        for a in (1,7,63):
            A=zeros(r);A[r-1,0]=2**a
            for i in range(r-1):A[i,i+1]=1
            ck(Family([A]).rate(2)['slope']==F(a,r),'exact_cyclic_rate')
    ck(Family([[[1,1],[-1,-1]]]).rate(2)['slope'] is None,'cancellation_breaker')
    ck(Family([[[0,1],[0,0]],[[0,0],[1,0]]]).rate(2)['slope']==0,'switching_breaker')
    ck(rational_rate([[[F(1,2)]]],2)['original_slope']==-1,'rational_scaling')
    C=Chart([[[0,1],[1,0]],[[1,0],[0,0]]],[1,0],[2,0]);ck(C.prime_code()==1 and C.degree(2)==-1 and C.degree(4) is None,'hidden_precision_breaker')
    for S in ([[[2,1],[0,2]]],[[[0,1],[8,0]]],[[[1,1],[0,2]]]):
        A=Family(S);Z=period(A,2);ck(Z['status']=='closed','period_state_repetition')
        for k,B in enumerate(A.layers(35)):ck(period_value(Z,k)==vp(content(B),2),'period_exact_profile')
    Z=period(Family([[[2,1],[0,2]]]),2);ck(period_value(Z,10**100+1)==10**100,'astronomical_index')
    C=Chart([[[1,2,1],[0,1,0],[0,0,1]],[[1,0,3],[0,1,4],[0,0,1]],[[1,1,-2],[0,1,5],[0,0,1]]],[1,0,0],[0,0,1]);ck(C.layers(2)[-1].rows==0,'second_defect_zero')
    for w in words(3,5):ck(sum(n*C.mixed(runs,[((a,b),(b,a)) for a,b in marks]) for (runs,marks),n in straighten(w,1).items())==C.evaluate(w),'word_normal_form')
    for _ in range(4):
        pairs=[tuple(rng.sample(range(3),2)) for _ in range(7)]
        def f(S):return C.evaluate([a for i,p in enumerate(pairs) for a in (p[::-1] if i in S else p)])
        base=f(set());D=[f({i})-base for i in range(7)]
        for b in itertools.product(range(2),repeat=7):ck(f({i for i,v in enumerate(b) if v})==base+sum(x*v for x,v in zip(D,b)),'cube_reconstruction')
    n=6;C=Chart([[[n+1,i],[0,1]] for i in range(1,n+1)],[1,0],[0,1]);ck(C.layers(2)[-1].rows==0 and len({C.evaluate(w) for w in itertools.permutations(range(n))})==math.factorial(n),'injective_permutation_breaker')
    for trial in range(20):
        d=rng.choice([2,3,4]);n=rng.choice([3,4,5]);T=[]
        for _ in range(n):
            a=rng.randint(-1,2);T.append([[rng.randint(-2,3) if j>i else a if j==i else 0 for j in range(d)] for i in range(d)])
        ck(average(T)[0]==brute(T),'all_permutation_mean')
        if d<=3 and trial<10:
            c=[1]+[0]*(d-1);b=[0]*(d-1)+[1];E=sum(int((Matrix([c])*word(list(map(Matrix,T)),w,d)*Matrix(b))[0])**2 for w in itertools.permutations(range(n)))
            ck(moment(T,c,b,2)[0]==F(E,math.factorial(n)),'all_permutation_second_moment')
    # Joint rate polyhedron: two alternating edges, sharp intercept at a short word.
    S=[[[0,1],[0,0]],[[0,0],[8,0]]]
    for x in range(-2,6):
        for y in range(-2,6):
            q=[F(x,2),F(y,2)];z=weighted_rates(S,q,2);ck(z['admitted']==(sum(q)<=3),'weighted_rate_polyhedron')
            if z['admitted']:
                ck(z['constant']==max(F(0),q[0],q[1]-3),'weighted_sharp_constant')
                for w in words(2,4):
                    g=content(word(list(map(Matrix,S)),w,2));ck(g==0 or vp(g,2)>=sum(q[i] for i in w)-z['constant'],'weighted_all_word_bound')
    # Independent exact uniform-rate comparison (equal weight per action).
    for trial in range(12):
        S=[[[rng.randint(-3,4) for _ in range(2)] for _ in range(2)] for _ in range(2)];z=Family(S).rate(2);mu=z['slope']
        for q in (F(0),F(1,2),F(3,2)):
            R=weighted_rates(S,[q,q],2);ck(R['admitted']==(mu is None or q<=mu),'weighted_scalar_rate_agreement')
    # Negative rates and rational matrices are legal after weighted normalization.
    z=weighted_rates([[[F(1,2)]]],[-1],2);ck(z['admitted'] and z['constant']==0,'weighted_rational_source')
    out={'status':'PASS','counts':count};(ROOT/'evidence/results.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
