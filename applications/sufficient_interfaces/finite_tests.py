"""Finite question games, Wilson incidences, and a continuous SAT obstruction."""
from collections import defaultdict, deque, Counter
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from verifier import count
import json

def ranks(table,terminal):
    rev=defaultdict(list)
    for s,actions in enumerate(table):
        for a,pair in enumerate(actions):
            assert len(pair)==2
            for t in pair:
                rev[t].append((s,a))
    rank={s:0 for s in terminal}
    queue=deque(rank)
    seen=Counter()
    policy={}
    while queue:
        child=queue.popleft()
        for s,a in rev[child]:
            seen[s,a]+=1
            if s not in rank and seen[s,a]==2:
                policy[s]=a
                rank[s]=1+rank[child]
                queue.append(s)
    for s,actions in enumerate(table):
        if s in terminal:
            continue
        legal=[max(rank[u],rank[v])+1 for u,v in actions if u in rank and v in rank]
        if s in rank:
            assert rank[s]==min(legal)
            assert rank[s]==1+max(rank[x] for x in actions[policy[s]])
        else:
            assert not legal
    return rank,policy

def game():
    tab=[[],[],[(2,3),(0,1)],[(0,2),(3,5)],[(0,4),(4,5)],[(2,4),(5,1)],[(2,3),(4,5)]]
    r,p=ranks(tab,{0,1})
    assert r=={0:0,1:0,2:1,3:2,6:3}
    clone=[[(2*u+t,2*v+1-t) for u,v in row] for row in tab for t in (0,1)]
    assert ranks(clone,{0,1,2,3})[0]=={2*s+t:k for s,k in r.items() for t in (0,1)}
    return dict(rank=r,policy=p,trap=sorted(set(range(len(tab)))-r.keys()))

def lattice(L,N):
    neighbors=defaultdict(Counter)
    def sh(x,d):
        v=list(x)
        v[d]=(v[d]+1)%L if d<3 else v[d]+1
        return tuple(v)
    for x in product(range(L),range(L),range(L),range(N+1)):
        for i,j in combinations(range(4),2):
            if j==3 and x[3]==N:
                continue
            face=[(x,i),(sh(x,i),j),(sh(x,j),i),(x,j)]
            for a in face:
                neighbors[a].update(b for b in face if a!=b)
    def w(a):
        x,d=a
        return F(15 if d==3 else 26,26*3**x[-1])
    rows=[set(),set()]
    for a,neighbors_of_a in neighbors.items():
        x,d=a
        if x[-1]==0 and d!=3:
            continue
        ratio=sum(w(b)*n for b,n in neighbors_of_a.items())/w(a)
        assert ratio<20
        rows[int(d==3)].add(ratio)
    assert [max(row) for row in rows]==[F(778,39),F(298,15)]
    return dict(L=L,N=N,links=len(neighbors),maxima=[str(max(row)) for row in rows])

def squeeze(n,edges):
    # Disguise each literal as the parity of a triple, permute columns.
    rng=Random(219)
    columns=list(range(3*n))
    rng.shuffle(columns)
    blocks=[sum(1<<i for i in columns[3*j:3*j+3]) for j in range(n)]
    groups=defaultdict(set)
    def parity(v):return v.bit_count()&1
    def bits(mask):return [i for i in range(3*n) if mask>>i&1]
    for i,j,a,b in edges:
        mask=blocks[i]|blocks[j]
        for row in product((0,1),repeat=6):
            z=sum(c<<index for c,index in zip(row,bits(mask)))
            if (parity(z&blocks[i]),parity(z&blocks[j]))==(a,b):
                groups[mask].add(z)
    # Recovery below uses only groups and the ambient size.
    seen=set()
    pairs=[]
    for scope,forbidden in groups.items():
        col=bits(scope)
        assert len(forbidden)==16
        for deg in (1,2):
            for subset in combinations(col,deg):
                u=sum(1<<i for i in subset)
                assert sum(1-2*parity(z&u) for z in forbidden)==0
        checks=[]
        for I in combinations(col,3):
            u=sum(1<<i for i in I)
            values={parity(z&u) for z in forbidden}
            if len(values)==1:
                checks.append((u,values.pop()))
                seen.add(u)
        assert len(checks)==2 and (checks[0][0]^checks[1][0])==scope
        pairs.append(checks)
    assert sum(x.bit_count() for x in seen)==3*n and sum(seen)==2**(3*n)-1
    assert all(not x&y for x,y in combinations(seen,2))
    names={x:i for i,x in enumerate(sorted(seen))}
    decoded=[(names[u],names[v],a,b) for (u,a),(v,b) in pairs]
    solved,_,stats=count(n,decoded)
    raw=sum(all((x>>i&1,x>>j&1)!=(a,b) for i,j,a,b in edges) for x in range(1<<n))
    assert raw==solved
    if n<=4:
        assert raw*4**n==sum(all((z&m) not in Z for m,Z in groups.items())
                              for z in range(1<<(3*n)))
    return dict(axes=n*3,clauses=16*len(edges),answers=solved*4**n,quotient=solved,
                leaves=stats['terminal'])

def run():
    examples=[]
    for n in [4,6,10]:
        edges=[(i,j,1,1) for i,j in combinations(range(n),2) if i//2!=j//2]
        examples.append(squeeze(n,edges))
        rng=Random(31*n)
        examples.append(squeeze(n,[(i,j,rng.randrange(2),rng.randrange(2))
                                   for i,j,_,_ in edges]))
    return dict(decision=game(),wilson=[lattice(L,N) for L,N in [(3,3),(4,5),(5,4)]],
                parity=examples)
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
