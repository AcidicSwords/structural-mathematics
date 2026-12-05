"""Exact Boolean receiver compilation over F_2; bit-packed row coordinates.

A train is an ordered binary linear branching program, not a truth table.
The rank cap is a resource refusal, never an UNSAT certificate. No counting
modulo two is used as an existence test.
"""
from dataclasses import dataclass
from operator import index


def bits(x):
    while x:
        b=x & -x; yield b.bit_length()-1; x^=b


def action(x,rows):
    z=0
    for i in bits(x): z^=rows[i]
    return z


class Basis:
    def __init__(self): self.raw=[]; self.tags=[]; self.piv={}
    def insert(self,x,tag=None):
        z=x;c=0
        while z:
            j=z.bit_length()-1
            if j not in self.piv:
                b=1<<len(self.raw);self.piv[j]=(z,c^b)
                self.raw.append(x);self.tags.append(tag);return b
            v,a=self.piv[j];z^=v;c^=a
        return c


@dataclass(frozen=True)
class Train:
    widths: tuple
    cores: tuple
    start: int=1
    def __post_init__(self):
        assert len(self.widths)==len(self.cores)+1 and self.widths[0]==self.widths[-1]==1
        assert self.start in (0,1)
        for i,(a,b) in enumerate(self.cores):
            assert len(a)==len(b)==self.widths[i]
            assert all(0<=v<1<<self.widths[i+1] for v in a+b)
    @property
    def n(self):return len(self.cores)
    @property
    def width(self):return max(self.widths)
    def eval(self,w):
        if len(w)!=self.n or any(b not in (0,1) for b in w):raise ValueError('assignment')
        x=self.start
        for core,b in zip(self.cores,w):x=action(x,core[b])
        return x


def constant(n,c):return Train((1,)*(n+1),(((1,),(1,)),)*n,index(c))


def minimize(F):
    """Exact reachable then observable sweep. Nonzero train attains all cut ranks."""
    if not F.start:return constant(F.n,0)
    X=[1];fw=[];ws=[1]
    for core in F.cores:
        B=Basis();T=[]
        for A in core:T.append(tuple(B.insert(action(x,A)) for x in X))
        X=B.raw;ws.append(len(X));fw.append(tuple(T))
    if not X:return constant(F.n,0)
    Y=[1];rev=[];rs=[1]
    for core in reversed(fw):
        B=Basis();cols=[]
        for A in core:
            cols.append(tuple(B.insert(sum(((r&y).bit_count()%2)<<j for j,r in enumerate(A))) for y in Y))
        Y=B.raw;rs.append(len(Y))
        rev.append(tuple(tuple(sum(((c>>i)&1)<<j for j,c in enumerate(C)) for i in range(len(Y))) for C in cols))
    return Train(tuple(reversed(rs)),tuple(reversed(rev)))


def clause(n,literals):
    # Literal j means x_(j-1)=1; -j means x_(j-1)=0.
    L=tuple(index(x) for x in literals)
    if any(x==0 or abs(x)>n for x in L):raise ValueError('literal')
    if not n:return constant(0,0)
    cores=[]
    for i in range(n):
        core=[]
        for b in (0,1):
            sat=(i+1 if b else -i-1) in L
            states=(0,) if i==0 else (0,1)
            core.append(tuple(int(bool(s or sat)) if i==n-1 else 1<<int(bool(s or sat)) for s in states))
        cores.append(tuple(core))
    return Train((1,)+(2,)*(n-1)+(1,),tuple(cores))


def product(A,B):
    if A.n!=B.n:raise ValueError('different variable order')
    if not A.start or not B.start:return constant(A.n,0)
    widths=tuple(a*b for a,b in zip(A.widths,B.widths));cores=[]
    for i,(a,b) in enumerate(zip(A.cores,B.cores)):
        r=B.widths[i+1]
        cores.append(tuple(tuple(sum(y<<(j*r) for j in bits(x)) for x in xrows for y in yrows) for xrows,yrows in zip(a,b)))
    return Train(widths,tuple(cores))


def xor(A,B):
    if A.n!=B.n:raise ValueError('different variable order')
    if not A.start:return B
    if not B.start:return A
    if not A.n:return constant(0,A.start^B.start)
    if A.n==1:return Train((1,1),(tuple((a[0]^b[0],) for a,b in zip(A.cores[0],B.cores[0])),))
    C=[]
    for i,(a,b) in enumerate(zip(A.cores,B.cores)):
        s=A.widths[i+1]
        if i==0:C.append(tuple((x[0] | (y[0]<<s),) for x,y in zip(a,b)))
        elif i==A.n-1:C.append(tuple(x+y for x,y in zip(a,b)))
        else:C.append(tuple(x+tuple(t<<s for t in y) for x,y in zip(a,b)))
    return Train((1,)+tuple(x+y for x,y in zip(A.widths[1:-1],B.widths[1:-1]))+(1,),tuple(C))


def restrict(F,i,b):
    if not 0<=i<F.n or b not in (0,1):raise ValueError('restriction')
    C=list(F.cores);C[i]=(C[i][b],)*2
    return Train(F.widths,tuple(C),F.start)


def exists_one(F,i):
    if F.cores[i][0]==F.cores[i][1]:return F
    a,b=restrict(F,i,0),restrict(F,i,1)
    # Boolean OR, not sum of possible paths. Keep the same variable order.
    return minimize(xor(xor(a,b),product(a,b)))


def possibilities(F,pattern):
    """Actual witnesses for either scalar result; None at a free input.

    Augment one constant coordinate to preserve both f and 1+f. The basis
    contains actual word states, not fictitious superpositions.
    """
    if len(pattern)!=F.n or any(b not in (0,1,None) for b in pattern):raise ValueError('pattern')
    B=Basis();B.insert(F.start|2,())
    for i,(core,b) in enumerate(zip(F.cores,pattern)):
        C=Basis();mask=(1<<F.widths[i])-1
        for x,w in zip(B.raw,B.tags):
            for a in ((0,1) if b is None else (b,)):
                z=action(x&mask,core[a]) | (1<<F.widths[i+1])
                C.insert(z,w+(a,))
        B=C
    out={}
    for x,w in zip(B.raw,B.tags):out.setdefault(x&1,w)
    return out


class RankLimit(Exception):pass


def solve(n,clauses,*,forget=True,cap=None):
    """Incremental clause products with optional last-use existential deletion.

    Returns a checked YES witness or exact NO on completion. On resource cap
    returns UNRESOLVED. Widths count stored minimal trains; temporary product
    widths are accounted for by the theorem, not this report.
    """
    C=[tuple(c) for c in clauses];fs=[clause(n,c) for c in C]
    last={abs(x)-1:j for j,c in enumerate(C) for x in c}
    F=constant(n,1);peak=1;steps=[];receipts=[]
    def retain(G,kind,i):
        nonlocal peak
        peak=max(peak,G.width);steps.append((kind,i,G.width))
        if cap is not None and G.width>cap:raise RankLimit
        return G
    try:
        for j,G in enumerate(fs):
            F=retain(minimize(product(F,G)),'and',j)
            if not F.start:return {'status':'UNSAT','peak':peak,'steps':steps}
            if forget:
                for i in sorted(k for k,v in last.items() if v==j):
                    receipts.append((i,F));F=retain(exists_one(F,i),'exists',i)
        out=possibilities(F,(None,)*n)
        if 1 not in out:return {'status':'UNSAT','peak':peak,'steps':steps}
        w=list(out[1])
        for i,G in reversed(receipts):
            w[i]=0
            if not G.eval(w):w[i]=1
            assert G.eval(w)
        assert all(any(w[abs(x)-1]==int(x>0) for x in c) for c in C)
        return {'status':'SAT','witness':tuple(w),'peak':peak,'steps':steps}
    except RankLimit:
        return {'status':'UNRESOLVED','peak':peak,'steps':steps}


def tensor_row_chart(vectors,widths):
    """Evaluation-row span of a list of factored tensors, in list coordinates.

    vectors[j][a] is a bit vector in factor a. The ambient tensor is never
    expanded. The returned independent rows span every coordinate evaluation.
    """
    h=len(vectors)
    if any(len(v)!=len(widths) or any(x<0 or x>=1<<w for x,w in zip(v,widths)) for v in vectors):raise ValueError('tensor factors')
    if not h:return []
    B=Basis();B.insert((1<<h)-1)
    for a,w in enumerate(widths):
        F=Basis()
        for t in range(w):F.insert(sum(((v[a]>>t)&1)<<j for j,v in enumerate(vectors)))
        C=Basis()
        for x in B.raw:
            for y in F.raw:C.insert(x&y)
        B=C
        if not B.raw:break
    return B.raw


def synchronized(factors,pattern=None,cap=None,certificate=False):
    """Source-tagged existence test for a product of same-word Boolean trains.

    Keeps only independent actual decomposable prefix tensors. Membership is
    decided by the small Schur-product row chart, never a product-width array.
    The retained reachable rank may exceed the final observable rank.
    """
    from math import prod
    fs=tuple(factors)
    if not fs:raise ValueError('nonempty factors required')
    n=fs[0].n
    if any(f.n!=n for f in fs):raise ValueError('different orders')
    pattern=(None,)*n if pattern is None else tuple(pattern)
    if len(pattern)!=n or any(b not in (0,1,None) for b in pattern):raise ValueError('pattern')
    initial=tuple(f.start for f in fs)
    rows=[(initial,())] if all(initial) else []
    peak=len(rows);tests=0;product_peak=max(prod(f.widths[i] for f in fs) for i in range(n+1))
    prefixes=[tuple(w for _,w in rows)] if certificate else None
    for i,b in enumerate(pattern):
        widths=tuple(f.widths[i+1] for f in fs);nextrows=[]
        for x,w in rows:
            for a in ((0,1) if b is None else (b,)):
                y=tuple(action(v,f.cores[i][a]) for v,f in zip(x,fs))
                if not all(y):continue
                cand=[z for z,_ in nextrows]+[y];tests+=1
                if len(tensor_row_chart(cand,widths))==len(cand):
                    nextrows.append((y,w+(a,)))
                    if cap is not None and len(nextrows)>cap:
                        return {'status':'UNRESOLVED','peak':max(peak,len(nextrows)),'tests':tests,'product_peak':product_peak}
        rows=nextrows;peak=max(peak,len(rows))
        if certificate:prefixes.append(tuple(w for _,w in rows))
        if not rows:break
    result={'status':'SAT' if rows else 'UNSAT','peak':peak,'tests':tests,'product_peak':product_peak}
    if certificate:
        prefixes.extend([()]*(n+1-len(prefixes)));result['prefixes']=tuple(prefixes)
    if rows:
        w=rows[0][1];assert all(f.eval(w) for f in fs);result['witness']=w
    return result



def verify_synchronized(factors,pattern,prefixes):
    """Independent exact certificate check; actual prefix words only.

    Checks provenance and all one-step coverage relations by the Schur chart.
    A complete empty final span certifies UNSAT; a capped discovery is not a
    complete certificate. No tensor expansion or guessed completion is used.
    """
    fs=tuple(factors);pattern=tuple(pattern);prefixes=tuple(prefixes)
    if not fs:raise ValueError('nonempty factors required')
    n=fs[0].n
    if any(f.n!=n for f in fs) or len(pattern)!=n or any(b not in (0,1,None) for b in pattern) or len(prefixes)!=n+1:
        raise ValueError('certificate carrier')
    initial=tuple(f.start for f in fs)
    expected=((),) if all(initial) else ()
    if tuple(prefixes[0])!=expected:raise ValueError('initial span')
    def state(f,w):
        x=f.start
        for a,b in enumerate(w):x=action(x,f.cores[a][b])
        return x
    old=[initial] if expected else []
    for i,b in enumerate(pattern):
        widths=tuple(f.widths[i+1] for f in fs);new=[]
        for w in prefixes[i+1]:
            if len(w)!=i+1 or any(x not in (0,1) or (p is not None and x!=p) for x,p in zip(w,pattern)):
                raise ValueError('illegal prefix')
            new.append(tuple(state(f,w) for f in fs))
        if len(tensor_row_chart(new,widths))!=len(new):raise ValueError('dependent prefix list')
        for x in old:
            for a in ((0,1) if b is None else (b,)):
                y=tuple(action(v,f.cores[i][a]) for v,f in zip(x,fs))
                if len(tensor_row_chart(new+[y],widths))!=len(new):raise ValueError('incomplete next span')
        old=new
    return 'SAT' if old else 'UNSAT'


def parity(n,variables,charge):
    """Boolean indicator of an affine parity equation, in supplied bit order."""
    S=set(index(i) for i in variables)
    if charge not in (0,1) or any(i<0 or i>=n for i in S):raise ValueError('parity equation')
    if not n:return constant(0,int(charge==0))
    cores=[]
    for i in range(n):
        core=[]
        for b in (0,1):
            states=(0,) if i==0 else (0,1)
            dest=[s^(b if i in S else 0) for s in states]
            core.append(tuple(int(t==charge) if i==n-1 else 1<<t for t in dest))
        cores.append(tuple(core))
    return minimize(Train((1,)+(2,)*(n-1)+(1,),tuple(cores)))


def nullspace(rows,n):
    """Basis of vectors annihilated by the given binary rows."""
    B=Basis()
    for v in rows:B.insert(v)
    piv={i:z for i,(z,_) in B.piv.items()}
    out=[]
    for j in range(n):
        if j in piv:continue
        x=1<<j
        for i,row in sorted(piv.items()):
            if (x&row).bit_count()%2:x^=1<<i
        out.append(x)
    return out


class Affine:
    def __init__(self,n):self.n=n;self.piv={};self.bad=False
    def insert(self,row,b):
        while row:
            i=row.bit_length()-1
            if i not in self.piv:self.piv[i]=(row,b);return True
            r,c=self.piv[i];row^=r;b^=c
        if b:self.bad=True
        return False
    def chart(self):
        if self.bad:raise ValueError('inconsistent affine system')
        x=0
        for i,(row,b) in sorted(self.piv.items()):
            if ((x&row).bit_count()%2)^b:x^=1<<i
        return x,nullspace([row for row,_ in self.piv.values()],self.n)


def project(x,indices):return sum(((x>>j)&1)<<i for i,j in enumerate(indices))


def affine_residual(n,tables,cap=None):
    """Acquire local affine consequences, then enumerate only the joint
    nonlinear residual port. Each local table is (ordered indices, allowed
    local bit masks). Tables must describe the actual input constraints.
    The cap is on final residual rank, not a claim of global impossibility.
    """
    if n<0:raise ValueError('dimension')
    T=[]
    for ids,S in tables:
        ids=tuple(index(i) for i in ids);S=frozenset(index(x) for x in S)
        if len(set(ids))!=len(ids) or any(not 0<=i<n for i in ids) or any(not 0<=x<1<<len(ids) for x in S):raise ValueError('table')
        T.append((ids,S))
    A=Affine(n);rounds=0;checks=0
    while True:
        x,K=A.chart();before=len(A.piv);residual=[];rounds+=1
        for ids,S in T:
            b=project(x,ids);P=Basis()
            for v in K:P.insert(project(v,ids))
            feasible=[]
            for s in S:
                # Membership without changing P.
                z=s^b
                while z and z.bit_length()-1 in P.piv:z^=P.piv[z.bit_length()-1][0]
                if not z:feasible.append(s)
                checks+=1
            if not feasible:return {'status':'UNSAT','rounds':rounds,'affine_rank':len(A.piv),'checks':checks,'residual_rank':None}
            a=feasible[0]
            for f in nullspace([y^a for y in feasible],len(ids)):
                row=sum(1<<j for i,j in enumerate(ids) if f>>i&1)
                A.insert(row,(f&a).bit_count()%2)
                if A.bad:return {'status':'UNSAT','rounds':rounds,'affine_rank':len(A.piv),'checks':checks,'residual_rank':None}
            if len(feasible)!=1<<len(P.raw):residual.append((ids,S))
        if len(A.piv)==before:break
    ids=tuple(sorted({j for I,_ in residual for j in I}));B=Basis()
    for v in K:B.insert(project(v,ids),v)
    r=len(B.raw);info={'rounds':rounds,'affine_rank':len(A.piv),'checks':checks,'residual_rank':r}
    if cap is not None and r>cap:return dict(info,status='UNRESOLVED')
    for c in range(1<<r):
        y=x
        for i in bits(c):y^=B.tags[i]
        if all(project(y,I) in S for I,S in residual):
            assert all(project(y,I) in S for I,S in T)
            return dict(info,status='SAT',witness=tuple((y>>j)&1 for j in range(n)))
    return dict(info,status='UNSAT')
