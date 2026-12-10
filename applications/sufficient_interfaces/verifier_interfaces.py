"""Explicit one-pass ordered interfaces for CNF verifiers.

Counts and one witness are computed through the unsatisfied live-clause
frontier. The representation can be exponentially large. A corresponding
grid cut produces a concrete induced-matching lower-bound certificate.
"""


def compile_frontier(order,clauses):
    order=tuple(order)
    clauses=[tuple(c) for c in clauses]
    if len(order)!=len(set(order)) or any(x<=0 for x in order):
        raise ValueError('Require distinct positive variable labels')
    if any(not c for c in clauses):
        return {'count':0,'witness':None,'max_live':0,'max_width':1,'widths':[1],
                'reason':'empty clause'}
    pos={x:i for i,x in enumerate(order)}
    start=[min(pos[abs(x)] for x in c) for c in clauses]
    end=[max(pos[abs(x)] for x in c) for c in clauses]
    states={frozenset():(1,())}
    widths=[1]
    max_live=0
    transitions=0
    for i,var in enumerate(order):
        opening={j for j in range(len(clauses)) if start[j]==i}
        closing={j for j in range(len(clauses)) if end[j]==i}
        live={j for j in range(len(clauses)) if start[j]<=i<end[j]}
        max_live=max(max_live,len(live))
        nxt={}
        for state,(count,path) in states.items():
            waiting=state|opening
            for bit in (0,1):
                transitions+=1
                literal=var if bit else -var
                remaining=frozenset(j for j in waiting if literal not in clauses[j])
                if remaining&closing:
                    continue
                assert remaining<=live
                old=nxt.get(remaining)
                nxt[remaining]=(count,path+(bit,)) if old is None else (old[0]+count,old[1])
        states=nxt
        widths.append(len(states))
        assert len(states)<=2**len(live)
    count,w=states.get(frozenset(),(0,None))
    witness=None if w is None else dict(zip(order,w))
    if witness is not None:
        assert all(any(witness[abs(z)]==(z>0) for z in c) for c in clauses)
    return {'count':count,'witness':witness,'max_live':max_live,'max_width':max(widths),
            'widths':widths,'transitions':transitions}


def grid(k):
    edges=[]
    for i in range(k):
        for j in range(k):
            v=k*i+j+1
            if i+1<k:edges.append((v,v+k))
            if j+1<k:edges.append((v,v+1))
    return tuple(range(1,k*k+1)),tuple(edges)


def grid_cut_certificate(k,order):
    if k<2 or k%2:
        raise ValueError('Require an even side length at least 2')
    vertices,edges=grid(k)
    assert sorted(order)==list(vertices)
    left=set(order[:len(order)//2])
    crossing=[(x,y) if x in left else (y,x) for x,y in edges if (x in left)!=(y in left)]
    assert 2*len(crossing)>=k
    neighbors={v:{v} for v in vertices}
    for x,y in edges:
        neighbors[x].add(y);neighbors[y].add(x)
    remaining=crossing[:]
    chosen=[]
    while remaining:
        x,y=remaining[0]
        chosen.append((x,y))
        forbidden=neighbors[x]|neighbors[y]
        old=len(remaining)
        remaining=[(u,v) for u,v in remaining if u not in forbidden and v not in forbidden]
        assert old-len(remaining)<=32
    endpoints={v for e in chosen for v in e}
    induced={frozenset((x,y)) for x,y in edges if x in endpoints and y in endpoints}
    assert induced=={frozenset(e) for e in chosen}
    assert 64*len(chosen)>=k
    return {'k':k,'crossing_edges':len(crossing),'induced_matching':chosen,
            'forced_ordered_width':2**len(chosen)}
