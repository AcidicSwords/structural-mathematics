"""Independent table and emitted value/record simulation."""
import random
from joint_banked import plan,eval_plan,emit


def simulate(ops,state):
    phase=0; record_coeff=None
    for line in ops:
        op,*parts=line.split(); qs=[int(x[1:]) for x in parts if x.startswith('q')]
        if op=='X': state ^= 1<<qs[0]
        elif op=='CX': state ^= ((state>>qs[0])&1)<<qs[1]
        elif op=='CCX': state ^= ((state>>qs[0])&(state>>qs[1])&1)<<qs[2]
        elif op=='HMR':
            assert record_coeff is None
            record_coeff=(state>>qs[0])&1; state &= ~(1<<qs[0])
        elif op=='CZ':
            assert record_coeff is not None
            # coefficient of the arbitrary measurement bit, not sampled value
            phase |= record_coeff ^ ((state>>qs[0])&(state>>qs[1])&1)
            record_coeff=None
        else: raise AssertionError(op)
    assert record_coeff is None and phase==0
    return state


def check(table,m,columns):
    p=plan(table,m,columns); assert len(p.products)<=p.independent_products
    a=(len(table)-1).bit_length(); selection=list(range(a)); targets=list(range(a,a+m)); free=list(range(a+m,128))
    # selection width for a partial bank is the actual low width + high width.
    width=(columns-1).bit_length()+(p.banks-1).bit_length()
    if a<width: selection=list(range(width)); targets=list(range(width,width+m)); free=list(range(width+m,128)); a=width
    ops,r=emit(p,selection,targets,free)
    for i,v in enumerate(table):
        assert eval_plan(p,i)==v
        for t in (0,*(1<<j for j in range(m)),(1<<m)-1):
            assert simulate(ops,i|(t<<a))==i|((t^v)<<a)
    assert sum(x.startswith('CCX ') for x in ops)==r['paid_CCX']
    return p,r,len(table)*(m+2)


def run():
    # Three disjoint rank-two blocks A,B,C. All nonzero output combinations
    # A+B,A+C,B+C have rank four. One shared feature is outside output span.
    table=[0]*64
    for i in range(1,7): table[i*8+i]=(3 if i<=2 else 1 if i<=4 else 2)
    p,r,count=check(table,2,8)
    assert p.independent_products==4 and len(p.products)==3
    rng=random.Random(1205); checks=count
    for _ in range(100):
        columns=rng.choice((2,4,8)); n=rng.randrange(1,columns*8+1); m=rng.randrange(1,7)
        t=[rng.randrange(1<<m) for i in range(n)]
        _,_,c=check(t,m,columns); checks+=c
    print('joint mixed fixture independent=4 shared=3; complete emitted CCX',r['paid_CCX'],'workspace',r['clean_workspace'])
    print('exact value/record simulation contexts',checks)

if __name__=='__main__': run()
