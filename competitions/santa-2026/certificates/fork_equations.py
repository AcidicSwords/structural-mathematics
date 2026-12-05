"""Acquire shared unary ancestors by the actual merge equation.

Rational maps describe propagation, never free arithmetic instructions.
Exact integral root isolation uses sign blocks of finite differences; it
requires neither enumerating [1,L] nor factoring a large constant.
"""
from dataclasses import dataclass
from itertools import combinations_with_replacement
from math import comb,isqrt
from return_tree import eval_op


def poly(p):
    p=list(p)
    while len(p)>1 and not p[-1]:p.pop()
    return tuple(p) if p else (0,)


def add(a,b,scale=1):
    c=list(a)+[0]*max(0,len(b)-len(a))
    for i,v in enumerate(b):c[i]+=scale*v
    return poly(c)


def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return poly(c)


def ev(p,x):
    v=0
    for c in reversed(p):v=v*x+c
    return v


def delta(p):
    q=[0]*max(1,len(p)-1)
    for i,c in enumerate(p):
        for j in range(i):q[j]+=comb(i,j)*c
    return poly(q)


def sign(x):return (x>0)-(x<0)


def sign_blocks(p,lo,hi):
    """Maximal constant-sign intervals on integer points [lo,hi].

    The sign of Delta p on [a,b] makes p monotone on [a,b+1].
    Recurse on degree, partition into monotone blocks, then binary-search
    the two sign transitions of each block. Exact integer arithmetic.
    """
    p=poly(p)
    if lo>hi:return []
    if len(p)==1:return [(lo,hi,sign(p[0]))]
    if lo==hi:return [(lo,hi,sign(ev(p,lo)))]
    out=[]
    def push(a,b,s):
        if a>b:return
        if out and out[-1][1]+1==a and out[-1][2]==s:out[-1]=(out[-1][0],b,s)
        else:out.append((a,b,s))
    for a,b,s in sign_blocks(delta(p),lo,hi-1):
        if s==0:push(a,b,sign(ev(p,a)));continue
        # q=s*p is nondecreasing on the block.
        def first(strict):
            l,r=a,b+1
            while l<r:
                mid=(l+r)//2;v=s*ev(p,mid)
                if v>0 or (not strict and v==0):r=mid
                else:l=mid+1
            return l
        j=first(False);k=first(True)
        push(a,j-1,-s);push(j,k-1,0);push(k,b,s)
    push(hi,hi,sign(ev(p,hi)))
    return out


def roots(p,lo,hi):
    """Integer zeros; None is the identity constraint, not no solutions."""
    p=poly(p)
    if len(p)==1:return None if p[0]==0 else ()
    if len(p)==2:
        c,b=p
        return (-c//b,) if c%b==0 and lo<=-c//b<=hi else ()
    if len(p)==3:
        c,b,a=p;D=b*b-4*a*c
        if D<0:return ()
        r=isqrt(D)
        if r*r!=D:return ()
        return tuple(sorted({n//(2*a) for n in (-b-r,-b+r) if n%(2*a)==0 and lo<=n//(2*a)<=hi}))
    # Zero runs have length <= degree for a nonzero polynomial.
    return tuple(x for a,b,s in sign_blocks(p,lo,hi) if s==0 for x in range(a,b+1))


@dataclass(frozen=True)
class Map:
    num: tuple
    den: tuple
    op: str
    base: int=0
    # An actual recipe on x and a fixed base operand, or on x twice.
    def at(self,x,L):
        if self.op=='id':return x
        if self.op=='square':return eval_op('*',x,x,L)
        if self.op=='double':return eval_op('+',x,x,L)
        if self.op=='rsub':return eval_op('-',self.base,x,L)
        if self.op=='rdiv':return eval_op('/',self.base,x,L)
        return eval_op(self.op,x,self.base,L)


ID=Map((0,1),(1,),'id')


def maps(B):
    out=[Map((0,0,1),(1,),'square'),Map((0,2),(1,),'double')]
    for a in sorted(B):
        out += [Map((a,1),(1,),'+',a),Map((-a,1),(1,),'-',a),Map((a,-1),(1,),'rsub',a),
                Map((0,a),(1,),'*',a),Map((0,1),(a,),'/',a),Map((a,),(0,1),'rdiv',a)]
    # Only distinct rational maps are needed: all are actual unary writes.
    return out


def compose(f,g):
    """g after f as a rational function, preserving powers and denominators.

    Caller must replay the entire path for exact divisibility/bounds.
    """
    k=max(len(g.num),len(g.den))-1
    nn=[(1,)];dd=[(1,)]
    for _ in range(k):nn.append(mul(nn[-1],f.num));dd.append(mul(dd[-1],f.den))
    def sub(p):
        out=(0,)
        for i,c in enumerate(p):out=add(out,mul(nn[i],dd[k-i]),c)
        return out
    return sub(g.num),sub(g.den)


def equations(f,g):
    """P(x)-t Q(x)=0 for each of the six ordered merge operations."""
    n,d=f.num,f.den;u,v=g.num,g.den
    a=mul(n,v);b=mul(u,d);den=mul(d,v)
    yield '+',False,add(a,b),den
    yield '-',False,add(a,b,-1),den
    yield '-',True,add(b,a,-1),den
    yield '*',False,mul(n,u),den
    yield '/',False,a,b
    yield '/',True,b,a


def fork_candidates(B,targets,L,entry,can_reach_two,tick):
    """All non-entry pair shapes with at most three paid prefix helpers.

    Two non-entry operands, both helpers, in a zero-merge prefix with
    <=3 helper writes must use one shared first helper x. Either the
    operands form two one-edge arms from x, or the later operand is a
    unary successor of the earlier. In the latter case the merge equation
    solves for the earlier operand itself. Target anchors are granted for
    discovery only; all candidates still require an actual prefix proof.
    """
    B=set(B);T=set(targets);entry=set(entry)-T-B;M=maps(B)
    # If there is no first helper, neither shape can be attained.
    if not entry:return {},dict(equations=0,identity=0,roots=0)
    result={};n=ident=nr=0
    # Avoid repeating polynomial construction for each target.
    for kind,fs in [('fork',combinations_with_replacement(M,2)),('chain',((ID,g) for g in M))]:
        for f,g in fs:
            if f==g:continue # identical operands do not constitute a merge
            for op,flip,P,Q in equations(f,g):
                for t in T:
                    tick();n+=1;r=roots(add(P,Q,-t),1,L)
                    if r is None:
                        # True identities are possible (e.g. x+a-x). The
                        # caller handles their free-root entry condition.
                        ident+=1
                        if kind=='fork':r=entry
                        else:
                            # Identity serial merge: a may be any one-edge
                            # successor of a first entry. This fallback is
                            # genuinely free and is explicitly budgeted.
                            from interaction_core import unary_successors
                            r=set()
                            for x in entry:
                                for v,_ in unary_successors(x,B,L):
                                    tick();r.add(v)
                    for x in r:
                        tick();nr+=1
                        if kind=='fork':
                            if x not in entry:continue
                        elif not can_reach_two(x):continue
                        a,b=f.at(x,L),g.at(x,L)
                        if a is None or b is None or a==b or a in B|T|entry or b in B|T|entry or t in (a,b):continue
                        a0,b0=(b,a) if flip else (a,b)
                        if eval_op(op,a0,b0,L)!=t:continue
                        result.setdefault((t,min(a,b),max(a,b)),(op,a0,b0))
    return result,dict(equations=n,identity=ident,roots=nr)
