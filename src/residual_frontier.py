"""CR.07: source-tagged incremental closure over a prime field.

The prior maximal proper-subset modules must already be certified for this
same source. verify() independently checks actual tags and full invariance;
that replay cost is deliberately separate from acquisition query counts.
"""
from collections import deque
from dataclasses import dataclass
from math import isqrt
from operator import index

@dataclass(frozen=True)
class Tag:
    vector: tuple
    seed: int
    word: tuple = ()

class Basis:
    def __init__(self, p, d):
        self.p, self.d, self.rows, self.tags = p, d, [], []

    def reduce(self, v):
        if len(v) != self.d:
            raise ValueError('vector dimension')
        x = [index(t) % self.p for t in v]
        for k, r in self.rows:
            a = x[k]
            if a:
                x = [(b-a*c) % self.p for b,c in zip(x,r)]
        return x

    def contains(self, v):
        return not any(self.reduce(v))

    def add(self, t):
        x = self.reduce(t.vector)
        if not any(x):
            return False
        k = next(i for i,a in enumerate(x) if a)
        a = pow(x[k], -1, self.p)
        self.rows.append((k, tuple(a*b % self.p for b in x)))
        self.tags.append(t)
        return True


def mv(A, x, p):
    if any(len(row)!=len(x) for row in A):
        raise ValueError('matrix/vector dimension')
    x=tuple(index(b) for b in x)
    return tuple(sum(index(a)*b for a,b in zip(row,x)) % p for row in A)


def basis(tags, p, d):
    B = Basis(p,d)
    for t in tags:
        B.add(t)
    return B


def close(seeds, actions, allowed, p, d):
    B = basis((Tag(tuple(x), i) for i,x in enumerate(seeds)), p, d)
    q = deque(B.tags)
    while q:
        t = q.popleft()
        for a in allowed:
            u = Tag(mv(actions[a],t.vector,p), t.seed, t.word+(a,))
            if B.add(u):
                q.append(u)
    return B.tags


def verify(seeds, actions, allowed, tags, p, d):
    allowed = set(allowed)
    for t in tags:
        if not 0 <= t.seed < len(seeds) or any(a not in allowed for a in t.word):
            return False
        x = tuple(v % p for v in seeds[t.seed])
        for a in t.word:
            x = mv(actions[a],x,p)
        if x != tuple(v % p for v in t.vector):
            return False
    B = basis(tags,p,d)
    return (all(B.contains(s) for s in seeds) and
            all(B.contains(mv(actions[a],t.vector,p)) for a in allowed for t in B.tags))


def frontier(actions, baseline, colours, prior, p, d, factors=None):
    """prior[i] is a certified actual basis for the grammar omitting colour i.
    factors[a]=(B,C) may be supplied for a marked action a=B*C. The binding
    is a source premise; replay with the actual matrix catches wrong output.
    Returns actual tags and distinct A/C/B application counts.
    """
    if p < 2 or any(p % q == 0 for q in range(2,isqrt(p)+1)):
        raise ValueError('prime field required')
    if not colours or len(prior)!=len(colours):
        raise ValueError('one maximal proper module per colour')
    all_ids = tuple(baseline)+tuple(a for group in colours for a in group)
    if len(set(all_ids))!=len(all_ids):
        raise ValueError('action labels must be disjoint')
    factors = factors or {}
    marked = set(all_ids)-set(baseline)
    if not set(factors) <= marked:
        raise ValueError('only marked factors allowed')
    if any(len(actions[a])!=d or any(len(row)!=d for row in actions[a]) for a in all_ids):
        raise ValueError('source action dimension')
    for B,C in factors.values():
        r=len(C)
        if not r or len(B)!=d or any(len(row)!=r for row in B) or any(len(row)!=d for row in C):
            raise ValueError('port factor dimension')
    L = basis((t for part in prior for t in part),p,d)
    M = basis(L.tags,p,d)
    queue = deque()
    counts = {a:{'ambient':0,'C':0,'B':0} for a in all_ids}
    P = {a:Basis(p,len(C)) for a,(B,C) in factors.items()}
    widths=[]
    def apply(a,t):
        if a in factors:
            B,C = factors[a]
            counts[a]['C']+=1
            z=mv(C,t.vector,p)
            if not P[a].add(Tag(z,t.seed,t.word)):
                return
            counts[a]['B']+=1
            v=mv(B,z,p)
        else:
            counts[a]['ambient']+=1
            v=mv(actions[a],t.vector,p)
        u=Tag(v,t.seed,t.word+(a,))
        if M.add(u):
            queue.append(u)
    for i, group in enumerate(colours):
        K=basis((t for j,part in enumerate(prior) if j!=i for t in part),p,d)
        reps=[]
        for t in L.tags:
            if K.add(t):
                reps.append(t)
        widths.append(len(reps))
        for a in group:
            for t in reps:
                apply(a,t)
    while queue:
        t=queue.popleft()
        for a in all_ids:
            apply(a,t)
    return M.tags, {'delta':len(M.tags)-len(L.tags),'widths':widths,'counts':counts}



def reconstruct(active, mask, p, d):
    """Only active birth generators are stored, not all subset modules."""
    return basis((t for J,part in active.items() if J & mask == J for t in part),p,d).tags


def acquire_interactions(actions, baseline, colours, baseline_tags, p, d, factors=None):
    """Acquire all nonzero support residuals by extending active predecessors.

    The baseline chart must already be source-certified. A missing subset
    is reconstructed from the active birth generators supported inside it.
    Full independent replay is separate from these acquisition counts.
    """
    k=len(colours)
    active={0:basis(baseline_tags,p,d).tags}
    reports={}
    if not active[0]: return active,reports
    for order in range(1,k+1):
        candidates=sorted({J|(1<<i) for J,part in active.items()
                           if J.bit_count()==order-1 and part
                           for i in range(k) if not J>>i&1})
        if not candidates: break
        for I in candidates:
            indices=[i for i in range(k) if I>>i&1]
            groups=[colours[i] for i in indices]
            prior=[reconstruct(active,I^(1<<i),p,d) for i in indices]
            relevant={a for group in groups for a in group}
            local_factors={a:f for a,f in (factors or {}).items() if a in relevant}
            tags,meta=frontier(actions,baseline,groups,prior,p,d,local_factors)
            reports[I]=meta
            if meta['delta']:
                active[I]=tags[-meta['delta']:]
    return active,reports
