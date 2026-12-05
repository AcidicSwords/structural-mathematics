from itertools import combinations
from random import Random
from implicit_boundary import solve, check_regions, master, private_signatures, Limit


def oracle(S,T,L):
    helpers=set(range(1,L+1))-set(S)-set(T)
    for k in range(len(helpers)+1):
        for H in combinations(helpers,k):
            R=set(S);A=set(H)|set(T)|R
            while True:
                B=set(R)
                for x in R:
                    for y in R:
                        for z in (x+y,x-y,x*y,x//y if x%y==0 else 0):
                            if 1<=z<=L and z in A:B.add(z)
                if B==R:break
                R=B
            if set(T)<=R:return k
    return None


def physical_replay(S,T,L,result):
    """Independent physical witness; retain every value in its own register."""
    g=result['graph'];registers=list(S);program=[]
    assert len(S)+len(g)<=48
    for z,(op,a,b) in g.items():
        i,j=registers.index(a),registers.index(b)
        x,y=registers[i],registers[j]
        if op=='+':v=x+y
        elif op=='-':v=x-y
        elif op=='*':v=x*y
        elif op=='/':assert x%y==0;v=x//y
        else:raise AssertionError(op)
        assert v==z and 1<=v<=L
        program.append([op,i,j,len(registers)]);registers.append(v)
    assert set(T)<=set(registers)
    assert len(program)==len(set(T)-set(S))+result['lower']
    return program


def run():
    rng=Random(1205);n=0
    for L in range(3,12):
        for _ in range(20):
            S=rng.sample(range(1,L+1),rng.randint(1,min(3,L)))
            T=rng.sample(range(1,L+1),rng.randint(1,min(5,L)))
            r=solve(S,T,L,max_iterations=2000,seconds=5,layer_cap=5)
            want=oracle(S,T,L)
            assert (r['status']=='IMPOSSIBLE' if want is None else r['status']=='OPTIMAL_PERSISTENT' and r['lower']==want),(S,T,L,want,r)
            assert check_regions(S,T,L,r)
            if want is not None:physical_replay(S,T,L,r)
            n+=1
    print('PASS:',n,'independent exhaustive optimum comparisons, finite-region cut checks and physical witness replays')
    for ident,S,T,L,want in [('scored_0676',[11],[3,4,6,7],14,6),('scored_0883',[10],[6,9,11,13],13,7)]:
        r=solve(S,T,L,max_iterations=100,seconds=5,layer_cap=80)
        assert r['status']=='OPTIMAL_PERSISTENT' and check_regions(S,T,L,r)
        assert len(physical_replay(S,T,L,r))==want
        cuts=r['cuts'];h=want-len(T)
        # Independent exhaustive cut-master certificate, not the producer.
        U=set().union(*map(set,cuts))
        assert not any(all(set(H)&set(c) for c in cuts) for k in range(h) for H in combinations(U,k))
        print(ident,'unrestricted physical optimum',want,'cut count',len(cuts),'cuts',cuts)
        bad=dict(r,cuts=[[]]+r['cuts'][1:])
        try:check_regions(S,T,L,bad)
        except ValueError:pass
        else:raise AssertionError('corrupted cut accepted')
    S=[11,14];T=[1247,4131,10338,86536,158760,295704];L=838842
    H=[3,9,81,1134,10206,11340,12,132,17424,7218,24642,11349,1261,73926,75187]
    p=private_signatures(S,T,H,L)
    assert p==dict(old_helpers=15,dispensable=[],private_cuts=15,new_values=492,multiple=489,max_coverage=15)
    print('scored_0711 private boundary statistics:',p)
    # A bounded search is not a proof of optimality or infeasibility.
    r=solve(S,T,L,H,max_iterations=300,seconds=20,layer_cap=80)
    assert check_regions(S,T,L,r) and r['lower']<=15
    print('scored_0711',r['status'],'certified helper lower',r['lower'],'iterations',len(r['log']))
    if r['status']=='OPTIMAL_PERSISTENT':physical_replay(S,T,L,r)


if __name__=='__main__':run()
