import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from random import Random
from itertools import product
from math import lcm
from sympy import Matrix, eye, diag, Rational
from scalar_envelope import scalar_envelope
rng=Random(1729)

def val(c,A,b,w):
    for i in w: c=c*A[i]
    return (c*b)[0]
def vp(x,p):
    x=Rational(x)
    if not x:return float('inf')
    u,v=abs(int(x.p)),int(x.q); k=0
    while u%p==0:u//=p;k+=1
    while v%p==0:v//=p;k-=1
    return k

def mval(A,p):return min(vp(x,p) for x in A)
examples=[(Matrix([[1,0]]),[Matrix([[1,Rational(1,3)],[0,1]])],Matrix([0,1]),2,3),
          (Matrix([[1,0]]),[diag(1,Rational(1,3))],Matrix([1,0]),1,1),
          (Matrix([[1,0]]),[diag(1,Rational(1,3))],Matrix([0,1]),0,1),
          (Matrix([[1]]),[Matrix([[Rational(1,3)]])],Matrix([1]),1,None),
          (Matrix([[Rational(1,7)]]),[],Matrix([Rational(1,3)]),1,21)]
for c,A,b,r,D in examples:
    E=scalar_envelope(c,A,b);assert E['rank']==r and E['denominator']==D and E['stable']==(D is not None)
    if D is None: assert len({val(c,A,b,(0,)*i).q for i in range(8)})==8
print('boundary_fixtures',len(examples))
checks=0; short=0; cases=0
for rep in range(30):
    d=1+rep%4
    S=eye(d)
    for j in range(d-1):S[j,j+1]=Rational(rng.randrange(-4,5),rng.choice([2,3,5]))
    A=[S.inv()*Matrix(d,d,lambda i,j:rng.randrange(-2,3))*S for _ in range(2)]
    c=Matrix(1,d,lambda i,j:Rational(rng.randrange(-3,4),rng.choice([1,2,3])))
    b=Matrix(d,1,lambda i,j:Rational(rng.randrange(-3,4),rng.choice([1,2,3])))
    E=scalar_envelope(c,A,b);assert E['stable'];D=E['denominator'];r=E['rank']
    q=1
    for n in range(r):
        for w in product(range(len(A)),repeat=n):
            q=lcm(q,int(val(c,A,b,w).q));short+=1
    assert q==D
    for j in range(40):
        w=tuple(rng.randrange(2) for _ in range(rng.randrange(12)))
        actual=val(c,A,b,w)
        assert D%int(actual.q)==0
        if E['chart'] is None: assert not actual
        else:
            c0,B,b0,_,_=E['chart'];assert val(c0,B,b0,w)==actual
        checks+=1
    cases+=1
print('bounded_scalar',{'systems':cases,'short_word_checks':short,'future_words':checks})
# A parallel lasso with rational eigenvalues: every repetition n has a
# distinguishing context, although individual scalar entries can vanish.
checks=0
for p in (2,3,5):
    W=Matrix([[0,Rational(1,p)],[Rational(1,p),0]])
    X=Matrix([[1,Rational(1,p)],[0,1]])
    Y=Matrix([[1,0],[Rational(1,p),1]])
    K=-mval(X.inv(),p)-mval(Y.inv(),p)
    for n in range(30):
        assert mval(X*(W**n)*Y,p)<=-n+K; checks+=1
print('parallel_lasso_windows',checks)
# Actual source contexts, not merely arbitrary invertible test matrices.
checks=0
for p in (2,3,5):
    W=Matrix([[0,Rational(1,p)],[Rational(1,p),0]])
    c=Matrix([[1,0]]); b=Matrix([1,0])
    X=Matrix.vstack(c,c*W);Y=Matrix.hstack(b,W*b)
    K=-mval(X.inv(),p)-mval(Y.inv(),p)
    assert not scalar_envelope(c,[W],b)['stable']
    for n in range(30):
        values=[val(c,[W],b,(0,)*(n+i+j)) for i,j in product(range(2),repeat=2)]
        assert min(vp(z,p) for z in values)<=-n+K;checks+=1
print('actual_word_lasso_windows',checks)
