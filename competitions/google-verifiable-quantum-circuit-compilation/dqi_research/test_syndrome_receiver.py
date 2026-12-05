"""Independent support, mask and phase checks in the organizer-sized field."""
from random import Random
from syndrome_receiver import Field,ORDER,carryless,poly_mul,remainder,covers,phase,acquire_locator


def run():
    F=Field();rng=Random(20261205)
    # Check field multiplication independently, not just the log table's self-consistency.
    for _ in range(10000):
        a,b=rng.randrange(4096),rng.randrange(4096)
        assert F.mul(a,b)==carryless(a,b)
    masks=[rng.randrange(4096) for _ in range(ORDER)]
    M=F.mask_polynomial(masks); dual=F.mask_duals()
    assert F.dft(M)==[F.mul(dual[m],F.inv(F.ex[j])) for j,m in enumerate(masks)]
    for j in rng.sample(range(ORDER),40):
        assert F.eval(M,F.ex[j])==F.mul(dual[masks[j]],F.inv(F.ex[j]))
    cases=padding=reject=0
    for w in range(36):
        for rep in range(2):
            pos=rng.sample(range(ORDER),w);a=[F.ex[j] for j in pos]
            e=[rng.randrange(1,4096) for _ in a]
            # Force cancellation of the first syndrome in one weight-two case.
            if w==2 and rep==0:e[1]=F.mul(F.mul(e[0],a[0]),F.inv(a[1]))
            S=[0]*70;B=[1]
            for x,y in zip(a,e):
                B=poly_mul(F,B,[x,1]);z=F.mul(x,y)
                for k in range(70):S[k]^=z;z=F.mul(z,x)
            expected=sum((masks[j]&y).bit_count() for j,y in zip(pos,e))&1
            assert acquire_locator(F,S)==B and covers(F,S,B)
            assert phase(F,S,B,M)==expected
            cases+=1
            # Arbitrary monic padding, including repeated roots, remains exact.
            if w<35:
                P=poly_mul(F,B,[rng.randrange(4096),1])
                assert covers(F,S,P) and phase(F,S,P,M)==expected;padding+=1
            if w:
                bad=B.copy();bad[0]^=1
                assert not covers(F,S,bad)
                try:phase(F,S,bad,M)
                except ValueError:reject+=1
                else:raise AssertionError('bad locator accepted')
            # Two masks represented by polynomials differing by a locator multiple.
            Q=poly_mul(F,B,[3,7,11]);N=M.copy()
            for i,v in enumerate(Q):N[i]^=v
            assert remainder(F,M,B)==remainder(F,N,B)
    print('field products=10000; full mask points=4095; direct Horner checks=40')
    print(f'all weights: {cases} exact locator/phase cases; {padding} padded locators; {reject} rejected wrong locators')

if __name__=='__main__':run()
