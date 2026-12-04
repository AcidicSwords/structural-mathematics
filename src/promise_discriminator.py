"""Promise-relative discriminator discovery over an exact Z/m observation quotient.

The source operator and receiver grammar are certified by discriminator_compiler.
This module discovers which canonical states are ATTAINABLE, then learns
unit-projective zero-test behavior and a finite monomial operator normal form.
An unsuccessful monomial translation returns a concrete generator/action breaker.
"""
from collections import deque
from itertools import combinations, product
from math import gcd
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form


def units(m):
    return tuple(u for u in range(m) if gcd(u, m) == 1)


def profile(cert, state):
    return tuple(sum(a*b for a,b in zip(d,state)) % cert.modulus
                 for d in cert.witness_rows)


def reachable(cert, initial_vectors):
    """Least invariant subset of certified code states; witnesses are real words."""
    init = tuple(cert.encode(v) for v in initial_vectors)
    if not init:
        raise ValueError("need at least one source-admitted initial state")
    access = {}
    queue = deque()
    for i,z in enumerate(init):
        if z not in access:
            access[z] = (i, ())
            queue.append(z)
    edges = {}
    while queue:
        z = queue.popleft()
        edges[z] = tuple(cert.step(z,a) for a in range(len(cert.operators)))
        for a,nxt in enumerate(edges[z]):
            if nxt not in access:
                i,word = access[z]
                access[nxt] = (i, word+(a,))
                queue.append(nxt)
    assert all(z in access for outputs in edges.values() for z in outputs)
    assert all(_replay(cert, init[i], word)==z for z,(i,word) in access.items())
    return {"initial":init, "access":access, "edges":edges,
            "states":tuple(sorted(access))}


def _replay(cert, state, word):
    for a in word:
        state=cert.step(state,a)
    return state


def projective(cert, attained):
    """Unit orbits; correct for ZERO tests of all linear word-output sums."""
    classes = {}
    gauge = units(cert.modulus)
    for z in attained["states"]:
        p=profile(cert,z)
        key=min(tuple(u*v % cert.modulus for v in p) for u in gauge)
        classes.setdefault(key, []).append(z)
    classes={k:tuple(sorted(v)) for k,v in sorted(classes.items())}
    keys=tuple(classes)
    reps=tuple(classes[k][0] for k in keys)
    mapping={z:i for i,k in enumerate(keys) for z in classes[k]}
    transitions=[]
    for i,rep in enumerate(reps):
        row=tuple(mapping[cert.step(rep,a)] for a in range(len(cert.operators)))
        for z in classes[keys[i]]:
            assert row==tuple(mapping[cert.step(z,a)]
                              for a in range(len(cert.operators)))
        transitions.append(row)
    return {"classes":classes,"reps":reps,"mapping":mapping,
            "transitions":tuple(transitions)}


def zero_questions(cert, projective_state, max_tests=100000):
    """All lawful coefficient questions, deduplicated on the attained classes."""
    g=len(cert.witness_rows)
    if cert.modulus**g>max_tests:
        raise ValueError("explicit question alphabet too large")
    reps=projective_state["reps"]
    by_mask={}
    for coeff in product(range(cert.modulus),repeat=g):
        mask=sum(1<<i for i,z in enumerate(reps)
                 if sum(a*b for a,b in zip(coeff,profile(cert,z)))%cert.modulus==0)
        score=lambda t:(sum(v!=0 for v in t),sum(t),t)
        if mask not in by_mask or score(coeff)<score(by_mask[mask]):
            by_mask[mask]=coeff
    return by_mask


def optimal_questions(menu,n):
    """Both minimum nonadaptive suite and minimum worst-case adaptive tree."""
    if n>12 or len(menu)>100:
        raise ValueError("explicit optimal-test search is only for small class sets")
    masks=tuple(k for k in sorted(menu) if 0<k<(1<<n)-1)
    fixed=None
    for j in range(n):
        for subset in combinations(masks,j):
            if len({tuple((t>>i)&1 for t in subset) for i in range(n)})==n:
                fixed=subset
                break
        if fixed is not None:break
    from functools import lru_cache
    @lru_cache(None)
    def solve(s):
        if s.bit_count()==1:return 0,None
        candidates=[]
        for t in masks:
            left=s&t
            right=s&~t
            if not left or not right:continue
            a,_=solve(left)
            b,_=solve(right)
            candidates.append((1+max(a,b),abs(left.bit_count()-right.bit_count()),
                               sum(menu[t]),t))
        if not candidates:return 100,None
        r=min(candidates)
        return r[0],r[-1]
    def tree(s):
        depth,t=solve(s)
        if t is None:return {"class":s.bit_length()-1}
        return {"test":list(menu[t]),"zero":tree(s&t),"nonzero":tree(s&~t)}
    depth,_=solve((1<<n)-1)
    assert fixed is not None and depth<100
    return {"fixed_masks":fixed,"fixed_tests":[menu[t] for t in fixed],
            "adaptive_depth":depth,"tree":tree((1<<n)-1)}


def ask(tree, numerical_profile, modulus):
    while "test" in tree:
        val=sum(a*b for a,b in zip(tree["test"],numerical_profile))%modulus
        tree=tree["zero" if val==0 else "nonzero"]
    return tree["class"]


def compose(g,h,m):
    """Apply monomial operator g then h, chronological order."""
    target,weights=g
    nxt,coeff=h
    return (tuple(nxt[target[y]] for y in range(len(target))),
            tuple(weights[y]*coeff[target[y]]%m for y in range(len(target))))


def monomial_grammar(cert, generator_vectors, limit=1024):
    """Find projective monomial actions from the actual whole-letter source.

    An integral HNF check first proves the proposed vectors generate the
    ENTIRE numerical quotient, so equalities checked on them are universal.
    """
    basis=tuple(cert.encode(v) for v in generator_vectors)
    n=cert.n
    assert len(basis)==n
    lifted=Matrix.hstack(cert.kernel_basis,*[Matrix(list(z)) for z in basis])
    if abs(int(hermite_normal_form(lifted).det()))!=1:
        raise ValueError("test generators do not span the complete quotient")
    actions=[]
    for a in range(len(cert.operators)):
        target=[];weight=[]
        for y,z in enumerate(basis):
            result=cert.step(z,a)
            matches=[(j,u) for j,v in enumerate(basis) for u in units(cert.modulus)
                     if result==cert.encode([u*t for t in v])]
            if len(matches)!=1:
                return {"success":False,"action":a,"source_generator":y,
                        "actual":result,"matches":matches}
            j,u=matches[0]
            target.append(j);weight.append(u)
        if sorted(target)!=list(range(n)):
            return {"success":False,"action":a,"targets":target,
                    "reason":"projective map is not a permutation"}
        actions.append((tuple(target),tuple(weight)))
    identity=(tuple(range(n)),(1,)*n)
    seen={identity:()}
    todo=deque([identity])
    while todo:
        x=todo.popleft()
        for a,act in enumerate(actions):
            y=compose(x,act,cert.modulus)
            if y not in seen:
                seen[y]=seen[x]+(a,)
                todo.append(y)
                if len(seen)>limit:raise ValueError("operator group too large")
    for elem,word in seen.items():
        test=identity
        for a in word:test=compose(test,actions[a],cert.modulus)
        assert elem==test
        assert all(compose(elem,act,cert.modulus) in seen for act in actions)
    return {"success":True,"actions":tuple(actions),
            "group":seen,"identity":identity}


def commuting_breaker(cert,left,right):
    """Return a legal future detector and source generator separating words."""
    for y in range(cert.n):
        z=cert.encode([int(i==y) for i in range(cert.n)])
        a=_replay(cert,z,left)
        b=_replay(cert,z,right)
        if a!=b:
            for row,word in zip(cert.witness_rows,cert.witness_words):
                diff=(sum(t*x for t,x in zip(row,a))-
                      sum(t*x for t,x in zip(row,b)))%cert.modulus
                if diff:return {"generator":y,"left_word":list(left),
                                "right_word":list(right),
                                "distinguishing_future":list(word),
                                "difference":diff}
            raise ArithmeticError("inconsistent certified quotient")
    return {"equal":True}
