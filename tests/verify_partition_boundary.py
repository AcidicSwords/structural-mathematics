"""Independent exact proof-obligation tests for the partition boundary translation.
Run from any CWD. SymPy is optional but used for independent Smith checks.
"""
from __future__ import annotations
import json, random, sys
from collections import Counter
from math import comb, factorial, gcd, prod, log2
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
import partition_boundary as p


def mat_rank_mod2(A):
    rows=[sum((int(x)&1)<<i for i,x in enumerate(row)) for row in A]
    pivots={}
    for v in rows:
        while v:
            k=v.bit_length()-1
            if k in pivots: v^=pivots[k]
            else: pivots[k]=v; break
    return len(pivots)


def is_conn_bipartite(t,edges):
    adj=[[] for _ in range(t)]
    for u,v in edges:adj[u].append(v);adj[v].append(u)
    colors=[None]*t;components=0;ok=True
    for i in range(t):
        if colors[i] is not None:continue
        components+=1;colors[i]=0;todo=[i]
        while todo:
            x=todo.pop()
            for y in adj[x]:
                if colors[y] is None:colors[y]=colors[x]^1;todo.append(y)
                elif colors[y]==colors[x]:ok=False
    return components==1 and ok


def brute_connected_subgraphs(t,edges):
    count=0
    for mask in range(1<<len(edges)):
        parent=list(range(t))
        def root(i):
            while i!=parent[i]:parent[i]=parent[parent[i]];i=parent[i]
            return i
        for j,(u,v) in enumerate(edges):
            if (mask>>j)&1: parent[root(u)]=root(v)
        count+=len({root(i) for i in range(t)})==1
    return count


def zeta_on_cuts(f,t):
    pts=p.partitions(t)
    cutlabels=[(0,)+tuple((mask>>j)&1 for j in range(t-1)) for mask in range(1<<(t-1))]
    return tuple(sum(f[i] for i,x in enumerate(pts) if p.refines(x,cut))%2 for cut in cutlabels)


def test_all():
    rng=random.Random(20261204)
    evidence={};ncheck=0
    expected_bell={2:2,3:5,4:15,5:52,6:203,7:877}
    for t in range(2,8):
        assert len(p.partitions(t))==expected_bell[t]
        ps=p.partitions(t)
        assert len(set(ps))==len(ps)
        assert ps[0]==p.bottom(t)
        assert ps[-1]==p.all_connected(t)
        assert sum(p.stirling_second(t))==len(ps)
        for a in ps:
            assert p.join(a,a)==a
        ncheck+=len(ps)
    evidence['bells']=expected_bell

    # Basic semilattice law and exact incidence-algebra diagonalization.
    for t in range(2,6):
        pts,idx,Z,J=p.geometry(t); n=len(pts)
        assert p.factor_matrix(t)==p.connectivity_matrix(t)
        for i,a in enumerate(pts):
            for j,b in enumerate(pts):
                assert p.join(a,b)==p.join(b,a)
                assert p.refines(a,p.join(a,b)) and p.refines(b,p.join(a,b))
        for x in range(25):
            f=[rng.randint(-5,5) for _ in pts];g=[rng.randint(-5,5) for _ in pts]
            assert p.unzeta(p.zeta(f,t),t)==f
            assert p.join_conv_direct(f,g,t)==p.join_conv_zeta(f,g,t)
            for m in (2,4,6,16,25,48,121):
                d=p.typed_code(f,t,m)
                assert p.profile_from_code(d,t,m)==p.observable_profile(f,t,m)
                assert p.join_conv_direct(f,g,t,m)==p.join_conv_zeta(f,g,t,m)
                ncheck+=1
        ncheck+=n*n
    evidence['joint_vs_transform_checks']=ncheck

    # Independent Smith normal form oracle for the full integer matrix.
    from sympy import Matrix,ZZ
    from sympy.matrices.normalforms import smith_normal_form
    smith={}
    for t in (2,3,4,5):
        A=Matrix(p.connectivity_matrix(t))
        D=smith_normal_form(A,domain=ZZ)
        observed=sorted(abs(D[i,i]) for i in range(D.rows))
        desired=sorted(factorial(p.num_blocks(q)-1) for q in p.partitions(t))
        assert observed==desired,(t,observed,desired)
        smith[str(t)]={'rank_over_2':p.code_size(t,2).bit_length()-1,
                       'smith_factor_multiset':dict(sorted(Counter(desired).items())),
                       'dimension':len(desired)}
        ncheck+=1
    evidence['smith_oracle']=smith

    # Independent cut-factorization proof (no Möbius used) and full column rank.
    for t in range(2,7):
        A=p.connectivity_matrix(t); C=p.cut_matrix(t)
        s=len(C[0]); d=len(C)
        for i in range(d):
            for j in range(d):
                x=sum(C[i][k]*C[j][k] for k in range(s))&1
                assert x==A[i][j],(t,i,j)
        assert mat_rank_mod2(C)==s
        assert mat_rank_mod2(A)==s
        ncheck+=d*d
    evidence['cut_ranks']={str(t):{'Bell':len(p.partitions(t)),'rank_mod2':1<<(t-1)} for t in range(2,7)}

    # Exhaustive semantic quotient, independent of factorization-based cardinality.
    exhaustive_profiles={}
    for t,m in ((3,4),(4,2)):
        from itertools import product
        seen=set(); allcodes=set(); profile_to_code={}
        for f in product(range(m),repeat=len(p.partitions(t))):
            pf=tuple(p.observable_profile(f,t,m))
            cf=p.typed_code(f,t,m)
            seen.add(pf); allcodes.add(cf)
            assert pf not in profile_to_code or profile_to_code[pf]==cf
            profile_to_code[pf]=cf
        expected=p.code_size(t,m)
        assert len(seen)==len(allcodes)==expected
        exhaustive_profiles[f'{t}:{m}']={
            'ambient_vectors':m**len(p.partitions(t)),
            'attained_behavior_classes':len(seen),
            'vectors_per_class':(m**len(p.partitions(t)))//len(seen)}
    evidence['exhaustive_behavioral_quotients']=exhaustive_profiles

    # Negative-information breaker: a nonzero state all connected observations miss.
    t=4
    g=[0]*len(p.partitions(t));g[0]=1 # bottom-mode in Z^T f
    hidden=p.unzeta(g,t,2)
    assert hidden[0]==1 and any(hidden)
    assert all(x==0 for x in p.observable_profile(hidden,t,2))
    assert any(x!=0 for x in p.observable_profile(hidden,t,16))
    evidence['hidden_parity_boundary']={'t':4,'nonzero_coefficients':sum(bool(x) for x in hidden),
            'hidden_vector_bits':hidden,'all_context_responses_mod2':[0]*len(hidden),
            'visible_mod16_example':p.observable_profile(hidden,t,16)[0]}

    # A proposed quotient may fail after a NEW terminal-forgetting operator.
    # This is a semantic breaker, not a program error.
    ps=p.partitions(3)
    mode=[0]*len(ps);mode[0]=1
    f=p.unzeta(mode,3,2)
    assert f==[1,1,1,1,0]
    assert not any(p.observable_profile(f,3,2))
    after=p.forget_terminal(f,3,2,1,2)
    assert after==[1,1] and p.observable_profile(after,2,2)==[1,0]
    evidence['forget_breaker']={
        'old_partition_response_mod2':f,
        'every_old_all_connected_wiring_observation':[0]*len(ps),
        'new_response_after_forgetting_last_terminal':after,
        'new_all_context_observations':p.observable_profile(after,2,2)}
    # The forgetting map itself is exact on graph-generated responses.
    forget_graph_cases=0
    for t in (3,4):
        for q in (0,1,2,3):
            for case in range(25):
                n=t+2
                terms=[(rng.randrange(n),rng.randrange(n),rng.randint(-2,3)) for _ in range(5)]
                old=p.graph_response(t,n,terms,q)
                reduced=p.forget_terminal(old,t,t-1,q)
                direct=p.graph_response(t-1,n,terms,q)
                assert reduced==direct
                forget_graph_cases+=1
    evidence['exact_forget_graph_cases']=forget_graph_cases

    # Under the different promise "input is exactly one terminal partition",
    # every partition has a distinct complete Boolean future response. The
    # optimal code is therefore ceil(log2 Bell(t)), NOT the additive span rank.
    promised_partition={}
    for t in range(2,8):
        B=p.cut_matrix(t)
        assert len(set(tuple(row) for row in B))==len(p.partitions(t))
        promised_partition[str(t)]={
            'attained_partitions':len(B),
            'minimal_binary_bits':(len(B)-1).bit_length(),
            'unrestricted_binary_linear_code_bits':1<<(t-1)}
    evidence['deterministic_partition_promise']=promised_partition

    # A zeta transform over a Boolean (OR/AND) semiring is not invertible.
    # The same transformed data can fail the original all-connected receiver.
    f_bool=(True,False)  # t=2: disconnected is possible, connected impossible
    g_bool=(True,True)   # both are possible
    ps2=p.partitions(2)
    zeta_bool=lambda vec:tuple(any(vec[i] for i,x in enumerate(ps2)
                                     if p.refines(x,sigma)) for sigma in ps2)
    assert zeta_bool(f_bool)==zeta_bool(g_bool)==(True,True)
    assert f_bool[-1] is False and g_bool[-1] is True
    evidence['boolean_semiring_breaker']={
       'f':f_bool,'g':g_bool,'same_boolean_zeta':zeta_bool(f_bool),
       'all_connected_outputs_differ':True}

    # Exact modular codomain cardinalities: not just rank over a field.
    codomain={}
    for t in range(2,8):
        codomain[str(t)]={}
        for m in (2,4,16,24,25,48,121):
            periods=p.code_periods(t,m)
            N=p.code_size(t,m)
            assert N==prod(periods)
            if m==2:assert N==2**(2**(t-1))
            codomain[str(t)][str(m)]={'minimum_states':str(N),'log2_bits':round(log2(N),5),
               'nontrivial_coordinates':sum(x>1 for x in periods)}
    evidence['exact_information_by_modulus']=codomain

    # Boundary gluing on disjoint interiors: exact closed component factors q.
    glues=0
    for t in (2,3):
        for q in (0,1,2,3):
            for x in range(15):
                n1=t+1;n2=t+2
                e1=[(rng.randrange(n1),rng.randrange(n1),rng.randint(1,3)) for _ in range(3)]
                e2=[(rng.randrange(n2),rng.randrange(n2),rng.randint(1,3)) for _ in range(3)]
                f=p.graph_response(t,n1,e1,q)
                g=p.graph_response(t,n2,e2,q)
                mapped=[(u if u<t else u+(n1-t), v if v<t else v+(n1-t), w) for u,v,w in e2]
                h=p.graph_response(t,n1+(n2-t),e1+mapped,q)
                assert p.join_conv_direct(f,g,t)==h, (t,q,e1,e2,f,g,h)
                assert p.join_conv_zeta(f,g,t)==h
                glues+=1
    evidence['independently_checked_glue_cases']=glues

    # A source-compiled 72-edge exponential puzzle. Analytic zeta vs independent recurrence.
    huge={}
    for t in range(2,8):
        for L in (1,4,12):
            for m in (2,4,16,25):
                got=p.connected_count_mod_via_partition(t,L,m)
                expected=p.connected_count_exact_independent(t,L)%m
                assert got==expected,(t,L,m,got,expected)
                ncheck+=1
        huge[str(t)]={'terminals':t,'copies_per_pair':12,
            'edges':12*comb(t,2),'nominal_subsets':str(1<<(12*comb(t,2))),
            'exact_connected_subsets':str(p.connected_count_exact_independent(t,12)),
            'answer_mod16':p.connected_count_mod_via_partition(t,12,16),
            'mobius_factor':p.mobius_to_top(p.bottom(t))}
        if t>=4: assert huge[str(t)]['answer_mod16']==p.mobius_to_top(p.bottom(t))%16
    evidence['massively_parallel_puzzle']=huge

    # Parity of connected spanning subgraphs becomes graph bipartiteness + connectivity.
    bip=0
    for t in range(2,6):
        complete=[(i,j) for i in range(t) for j in range(i)]
        for mask in range(1<<len(complete)):
            edges=[e for j,e in enumerate(complete) if mask>>j & 1]
            if len(edges)>10:continue
            direct=brute_connected_subgraphs(t,edges)
            oracle=int(is_conn_bipartite(t,edges))
            assert direct%2==oracle,(t,edges,direct,oracle)
            # Independent cut procedure: consistent cuts with no interior edges.
            cuts=0
            for m in range(1<<(t-1)):
                side=lambda i: 0 if i==0 else (m>>(i-1))&1
                cuts+=all(side(u)!=side(v) for u,v in edges)
            assert cuts%2==oracle
            bip+=1
    evidence['exact_exhaustive_graph_bipartiteness_cases']=bip

    # A third source-independent check: the O(V+E) solver returns proof witnesses.
    rng2=random.Random(20261204123)
    for t in range(2,7):
        universe=[(i,j) for i in range(t) for j in range(i)]
        for case in range(100):
            edges=[rng2.choice(universe) for _ in range(rng2.randint(0,12))]
            val, cert=p.fast_parity_certificate(t,edges)
            assert val==brute_connected_subgraphs(t,edges)%2
            if cert['type']=='proper_2_colouring':
                assert val==1 and all(cert['colours'][a]!=cert['colours'][b] for a,b in edges)
            elif cert['type']=='disconnected':
                sub=set(cert['separated_set'])
                assert sub and len(sub)<t and all((a in sub)==(b in sub) for a,b in edges)
            elif cert['type']=='odd_cycle':
                cycle=cert['vertices']
                assert len(cycle)>1 and cycle[0]==cycle[-1] and (len(cycle)-1)%2==1
                assert all((a,b) in edges or (b,a) in edges for a,b in zip(cycle,cycle[1:]))
            else:raise AssertionError(cert)
            bip+=1
    evidence['exact_exhaustive_and_random_bipartite_certificates']=bip

    # The source-to-interface compiler must equal independent subset enumeration.
    edge_source_cases=0
    for t in (2,3,4):
        E=[(i,j) for i in range(t) for j in range(i)]
        for case in range(40):
            terms=[(*rng.choice(E),rng.randint(-3,4)) for _ in range(rng.randint(0,8))]
            for m in (2,4,16,25):
                g=p.graph_zeta_from_edges(t,terms,m)
                f=p.graph_response(t,t,terms,1,m)
                assert list(g)==p.zeta(f,t,m)
                assert p.connected_from_zeta(t,g,m)==f[p.geometry(t)[1][p.all_connected(t)]]
                edge_source_cases+=1
    evidence['source_compiler_exact_cases']=edge_source_cases

    # A huge signed-cancellation puzzle: 2^252 nominal edge subsets, yet zero mod 16.
    for t in (4,5,6,7):
        edges=[(i,j,1) for i in range(t) for j in range(i) for _ in range(12)]
        z=p.graph_zeta_from_edges(t,edges,16)
        assert p.connected_from_zeta(t,z,16)==p.connected_count_exact_independent(t,12)%16
        assert z[0]==1 and all(a==0 for a in z[1:])

    evidence['checks_minimum']=ncheck
    (ROOT/'evidence'/'partition_boundary.json').write_text(json.dumps(evidence,indent=2,sort_keys=True),encoding='utf8')
    print(json.dumps({
        'passed':True,'checks':ncheck,'gluing':glues,'exhaustive_bipartite_graphs':bip,
        'rank_4_mod2':evidence['cut_ranks']['4'],
        'puzzle_4':huge['4']['answer_mod16'],
        'puzzle_7':huge['7']['answer_mod16']},indent=2))

if __name__=='__main__':test_all()