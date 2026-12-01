"""Certified logarithmic constants, using only exact rational operations.
For general optimum discovery use a convex solver externally; these functions
verify feasible flows and provide upper/lower bounds on the optimal log constant.
"""
from fractions import Fraction as F
from geometry import need,dot,flow_projection,log2_floor,log2_ceil


def dyad_floor(q,bits):
    q=F(q);s=1<<bits;return F(q.numerator*s//q.denominator,s)


def dyad_ceil(q,bits):return -dyad_floor(-F(q),bits)


def round_out(lo,hi,bits):return dyad_floor(lo,bits),dyad_ceil(hi,bits)


def ln_interval_1_2(q,N):
    """Exact atanh series and geometric tail for 1<=q<=2."""
    q=F(q);need(1<=q<=2 and type(N) is int and N>=1,'ln interval domain')
    z=(q-1)/(q+1);z2=z*z;p=z;s=F(0)
    for k in range(N):s+=p/(2*k+1);p*=z2
    lo=2*s;hi=lo+2*p/((2*N+1)*(1-z2));return lo,hi


def log2_interval(q,bits=32):
    q=F(q);need(q>0 and type(bits) is int and 2<=bits<=512,'log domain/precision')
    k=log2_floor(q);l=log2_ceil(q)
    if k==l:return F(k),F(k)
    scaled=q/F(2)**k;N=bits//3+6
    a,b=ln_interval_1_2(scaled,N);c,d=ln_interval_1_2(F(2),N)
    return round_out(k+a/d,k+b/c,bits)


def exp_minus_interval(q,bits):
    """Alternating Taylor brackets for exp(-q), 0<=q<=1."""
    q=F(q);need(0<=q<=1,'exp interval domain');n=bits//2+8
    if n%2:n+=1
    p=F(1);s=p
    for k in range(1,n+1):p=-p*q/k;s+=p
    return max(F(0),s-p*q/(n+1)),s


def exp2_minus_interval(d,bits):
    """2^(-d), d>=0; avoid any shift proportional to a huge d."""
    d=F(d);need(d>=0,'negative distance')
    if d>=bits+4:return F(0),F(1,1<<(bits+4))
    k=d.numerator//d.denominator;r=d-k
    if not r:return F(1,1<<k),F(1,1<<k)
    a,b=ln_interval_1_2(F(2),bits//3+8);a,b=round_out(a,b,bits+8)
    lo,_=exp_minus_interval(r*b,bits+8);_,hi=exp_minus_interval(r*a,bits+8)
    return round_out(lo/(1<<k),hi/(1<<k),bits+4)


def logadd_interval(a,b,bits):
    """Bounds log2(2^a+2^b) for rational a,b without materializing them."""
    a,b=F(a),F(b);m=max(a,b);d=abs(a-b)
    if not d:return m+1,m+1
    lo,hi=exp2_minus_interval(d,bits+4)
    L,_=log2_interval(1+lo,bits+4);_,U=log2_interval(1+hi,bits+4)
    return round_out(m+L,m+U,bits)


def circuit_log_interval(Q,u,bits=32):
    """Bounds log2 Q(2^(-u)), u rational >=0; huge exponents remain symbolic."""
    u=tuple(map(F,u));need(len(u)==Q.d and all(v>=0 for v in u),'log coordinates')
    need(type(bits) is int and 2<=bits<=500,'working precision');vals=[]
    for op,a,b in Q.gates:
        if op=='leaf':
            lo,hi=log2_interval(a,bits);v=dot(b,u);vals.append(round_out(lo-v,hi-v,bits))
        elif op=='*':vals.append((vals[a][0]+vals[b][0],vals[a][1]+vals[b][1]))
        else:
            l,_=logadd_interval(vals[a][0],vals[b][0],bits);_,h=logadd_interval(vals[a][1],vals[b][1],bits);vals.append((l,h))
    return vals[Q.root]


def entropy_interval(Q,masses,edges,bits=32):
    """Bound K(f) after exact flow validation. Also use rational entropy chord."""
    flow_projection(Q,masses,edges);m=tuple(map(F,masses));e=tuple(tuple(map(F,v)) for v in edges)
    lo=hi=chord=F(0)
    for i,(op,a,b) in enumerate(Q.gates):
        if not m[i]:continue
        if op=='leaf':
            l,h=log2_interval(a,bits);lo+=m[i]*l;hi+=m[i]*h;chord+=m[i]*log2_floor(a)
        elif op=='+':
            chord+=2*min(e[i])
            for v in e[i]:
                if v:
                    l,h=log2_interval(m[i]/v,bits);lo+=v*l;hi+=v*h
    return max(lo,chord),hi


def constant_certificate(Q,alpha,delta,masses,edges,u,bits=32):
    """K_lo<=K_delta<=K_hi, where best coefficient C*=2^(-K_delta).
    No optimizer trusted. Caller may refine f,u or precision to shrink gap.
    """
    alpha=tuple(map(F,alpha));delta=F(delta);u=tuple(map(F,u));need(len(alpha)==Q.d and all(a>=0 and a.denominator==1 for a in alpha) and delta>=0,'rate/alpha')
    v=flow_projection(Q,masses,edges);s=tuple(a-b for a,b in zip(alpha,v));need(all(x>=0 for x in s) and sum(s)>=delta,'rate infeasible')
    lo,_=entropy_interval(Q,masses,edges,bits);_,hi=circuit_log_interval(Q,u,bits);hi+=dot(alpha,u)-delta*min(u)
    need(lo<=hi,'inconsistent constant interval');return lo,hi
