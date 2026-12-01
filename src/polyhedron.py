"""Exact homogenized epigraph reconstruction from an active-affine oracle.
The oracle must return a globally essential active affine piece (unique optimizer
at some nearby point), with nonnegative simplex slopes of bounded denominator.
The fixed-dimension algorithm uses explicit rational vertex enumeration; it is
not a general polynomial-time high-dimensional vertex enumerator.
"""
from robust import F, Matrix, eye, zeros, need, source, qcost, orbit, checked_orbit, canonical, vp, word
from math import lcm
from itertools import combinations
from spectral import CriticalOracle, critical_word


def dot(a,b):return sum((x*y for x,y in zip(a,b)),F(0))


def vertices(H,n):
    """H = (row,rhs) list, row*x<=rhs. Bounded full-dimensional input.
    Enumerates all vertices, with exact rational arithmetic.
    """
    V=set()
    for J in combinations(range(len(H)),n):
        A=Matrix([H[i][0] for i in J]);b=Matrix([H[i][1] for i in J])
        if not A.det():continue
        x=tuple(map(F,A.inv()*b))
        if all(dot(a,x)<=c for a,c in H):V.add(x)
    return sorted(V)


def initial(s,B):
    U=F(B)+2;n=s+2;H=[]
    for j in range(n):
        a=tuple(F(i==j) for i in range(n));lo,hi=(-1,1) if j<s else ((0,1) if j==s else (-U,U))
        H.extend([(a,F(hi)),(tuple(-x for x in a),F(-lo))])
    return H


def lift(a,b):return tuple(a)+(-b,F(-1)),F(0)


def active_at(oracle,x,t,H,B):
    """Returns an essential active affine form at (x,t), including t=0.
    H bounds the common denominator of each slope (not a bit width).
    """
    x=tuple(map(F,x));t=F(t);B=F(B)
    if t==0:
        E=lcm(*range(1,H+1));D=lcm(*(a.denominator for a in x));eps=F(1,4*E*D*(B+1))
        q=tuple(a/eps for a in x)
    else:q=tuple(a/t for a in x)
    a,b=oracle(q);a=tuple(map(F,a));b=F(b)
    need(len(a)==len(x) and sum(a)==1 and min(a)>=0 and lcm(*(z.denominator for z in a))<=H and abs(b)<=B,'oracle arithmetic bounds')
    return a,b,dot(a,x)-b*t,q


def reconstruct(oracle,s,H,B,cap=10000):
    """Outer epigraph cuts; every strict violation introduces a new essential
    affine form. Cap returns UNRESOLVED, never an incomplete exact geometry.
    """
    need(type(s)==int and s>=1 and type(H)==int and H>=1 and F(B)>=0,'domain schema')
    Hs=initial(s,B);forms=[];queries=[];cache={};calls=0;rounds=0;vertex_tests=0
    while True:
        rounds+=1;V=vertices(Hs,s+2);need(V,'empty outer epigraph')
        for v in V:
            vertex_tests+=1;x,t,y=v[:s],v[s],v[-1];key=(x,t)
            if key not in cache:
                if calls>=cap:return {'status':'UNRESOLVED','forms':forms,'oracle_calls':calls,'rounds':rounds,'vertex_tests':vertex_tests}
                cache[key]=active_at(oracle,x,t,H,B);calls+=1
            a,b,h,q=cache[key]
            if h>y:
                need((a,b) not in forms,'duplicate violated cut');forms.append((a,b));queries.append(q);Hs.append(lift(a,b));break
        else:return {'status':'CLOSED','forms':forms,'queries':queries,'vertices':V,'oracle_calls':calls,'rounds':rounds,'vertex_tests':vertex_tests}


def spectral_bound(T):
    T,d=source(T);D=lcm(*(int(x.q) for A in T for x in A));L=max(1,*(abs(int(x*D)) for A in T for x in A))
    return D.bit_length()+(d*L).bit_length()+d.bit_length()+1


def spectral_geometry(T,p,cap=10000):
    T,d=source(T,p);O=CriticalOracle(T,p)
    if O.nil:return {'status':'CLOSED','nilpotent':True,'forms':[],'oracle_calls':0}
    def oracle(q):
        z=O.facet(q);return z['normal'],z['rhs']
    r=reconstruct(oracle,len(T),d*d,spectral_bound(T),cap)
    r['membership_calls']=O.calls;r['intercept_bound']=spectral_bound(T)
    return r


def vertex_rate(v,s,H,B):
    x=v[:s];t=v[s];y=v[-1]
    if t:return tuple((a-y)/t for a in x)
    E=lcm(*range(1,H+1));D=lcm(*(a.denominator for a in (*x,y)))
    eps=F(1,4*E*D*(B+1))
    return tuple((a-y-B*eps)/eps for a in x)


def certify_geometry(T,p,result):
    """Acquire independent proof data for every cut and every final vertex.
    Source witness acquisition can fail at its finite-field resource cap.
    Such failure is not a certificate of completeness.
    """
    T,d=source(T,p);s=len(T);H=d*d;B=spectral_bound(T);need(result['status']=='CLOSED' and not result.get('nilpotent'),'nontrivial closed geometry required')
    words=[]
    for (a,b),q in zip(result['forms'],result['queries']):
        D=lcm(*(x.denominator for x in q));M=D*d*H;E=lcm(*range(1,H+1));eta=F(1,4*M*M)
        qp=tuple(x+eta/F((E+1)**(i+1)) for i,x in enumerate(q));z=critical_word(T,qp,p);w=z['word']
        need(tuple(F(x,len(w)) for x in z['counts'])==a and z['rhs']/len(w)==b,'cut word mismatch')
        words.append(w)
    V=vertices(initial(s,B)+[lift(a,b) for a,b in result['forms']],s+2);seed=[eye(d)[i,:] for i in range(d)]
    return {'forms':result['forms'],'words':words,'vertices':[(v,orbit(T,vertex_rate(v,s,H,B),p,seed)) for v in V]}


def replay_geometry(T,p,cert):
    T,d=source(T,p);s=len(T);H=d*d;B=spectral_bound(T);forms=[(tuple(map(F,a)),F(b)) for a,b in cert['forms']]
    need(bool(forms) and len(set(forms))==len(forms)==len(cert['words']),'cut count')
    for (a,b),w in zip(forms,cert['words']):
        need(1<=len(w)<=H and all(type(j)==int and 0<=j<s for j in w),'cut word')
        co=word(T,w).charpoly().all_coeffs();lam=min((F(vp(z,p),k) for k,z in enumerate(co) if k and z),default=None)
        need(lam is not None and a==tuple(F(w.count(j),len(w)) for j in range(s)) and b==lam/len(w),'invalid spectral inequality')
    V=vertices(initial(s,B)+[lift(a,b) for a,b in forms],s+2)
    need([tuple(map(F,v)) for v,z in cert['vertices']]==V,'incomplete vertex list')
    seed=[eye(d)[i,:] for i in range(d)]
    for v,(_,z) in zip(V,cert['vertices']):checked_orbit(T,vertex_rate(v,s,H,B),p,seed,z)
    return True
