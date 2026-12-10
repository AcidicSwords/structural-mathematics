from verifier import *
import json

def check(Q,n,brute=True):
    result=signed(Q,n)
    assert result
    B,labels,E,d,z=result
    sizes=sorted(labels.count(i) for i in set(labels))
    assert d==sum(a*a for a in sizes) and z==len(sizes)
    c,leaves,stats=count(n,E)
    D=dual(B)
    # Lift each cube. Its origin, all translated basis vectors and their
    # pair sums suffice to check the original quadratic rows on the cube.
    for m,v in leaves:
        X=act(D,v)
        free=[D[i] for i in range(n) if not (m>>i)&1]
        points=[X]+[X^d for d in free]+[X^a^b for a,b in combinations(free,2)]
        for t in points:
            feature=t|(1<<n)|(sum(1<<k for k,(i,j) in enumerate(prs(n))
                       if (t>>i)&(t>>j)&1)<<(n+1))
            assert not any(dot(f,feature) for f in Q)
    assert all(m&m1&(v^v1) for (m,v),(m1,v1) in combinations(leaves,2))
    if brute:
        good=[]
        for x in range(1<<n):
            y=sum(dot(x,b)<<i for i,b in enumerate(B))
            sat=all(evaluate(f,x,n)==0 for f in Q)
            assert sat==any(y&m==v for m,v in leaves)
            if sat: good.append(x)
        assert len(good)==c
    return dict(n=n,sizes=sizes,edges=len(E),raw_kappa=n-max(sizes),
                count=c,nonempty_leaves=len(leaves),dim_D=d,dim_Z=z,**stats)

if __name__=='__main__':
    data={}
    rng=Random(918)
    for s in range(256):
        B=mix(units(4),rng)
        Q=[]
        for i,(j,k) in enumerate([(0,2),(0,3),(1,2),(1,3)]):
            a,b=s>>(2*i)&1,s>>(2*i+1)&1
            Q.append(mul(B[j],B[k],4)^b*B[j]^a*B[k]^((a*b)<<4))
        check(mix(Q,rng),4)
    data['all_K22_signings']=256
    flags={'signed':0,'shift':0,'broken':0}
    for sizes in [[2,2,2],[2,3],[3,3],[3,4],[2,3,4],[3,3,3],[2,2,2,2,2]]:
        n=sum(sizes)
        for seed in range(7):
            examples={mode:source(sizes,seed,mode) for mode in flags}
            assert [x>>(n+1) for x in examples['broken']]==[x>>(n+1) for x in examples['shift']]
            for mode,Q in examples.items():
                flags[mode]+=1
                if mode=='broken':
                    assert signed(Q,n) is None
                    assert sum(all(not evaluate(f,x,n) for f in Q) for x in range(1<<n))==1
                else:
                    out=check(Q,n)
                    if mode=='shift': assert out['count']==1+sum((1<<s)-1 for s in sizes)
    data['mixed_tests']=flags
    data['larger']=[]
    for sizes,mode in [([5,5,5],'signed'),([6,6,6],'shift'),([8,8,8],'shift')]:
        out=check(source(sizes,44,mode),sum(sizes),False)
        if mode=='shift': assert out['count']==1+sum((1<<s)-1 for s in sizes)
        data['larger'].append(dict(mode=mode,seed=44,**out))
    print(json.dumps(data,indent=2))
