#!/usr/bin/env python3
"""Independent exact tests of reflection-Schur gluing against combinatorial and integer oracles."""
from __future__ import annotations
import json,random,sys,time
from fractions import Fraction
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from reflection_interface import (
    grid_edges,source_edges,brute_cofactor_count,weighted_cofactor_count,
    weighted_exact_counts,exact_counts,grid_prime_certificate,
    direct_bruteforce_count,components,rank_mod,det_mod,
    primes_with_roots,root_of_order,path_modes,
    learn_terminal_signature,predict_from_terminal_signature)


def rational_transfer(a,b,F):
    N=a*b;L=sp.zeros(N)
    for x,y in grid_edges(a,b):
        L[x,x]+=1;L[y,y]+=1;L[x,y]-=1;L[y,x]-=1
    G=L[:N-1,:N-1].inv()
    B=sp.zeros(N-1,len(F))
    for j,(u,v) in enumerate(F):
        if u!=N-1:B[u,j]=1
        if v!=N-1:B[v,j]=-1
    return B.T*G*B


def dense_modular_cofactor(a,b,mods,p):
    """Independent mod-p Laplacian cofactor with NO Fourier/wave formulas."""
    n=a*b
    weights={e:1 for e in grid_edges(a,b)}
    for u,v,w in mods:
        e=tuple(sorted((u,v)))
        weights[e]=weights.get(e,0)+w
    L=[[0]*(n-1) for _ in range(n-1)]
    for (u,v),w in weights.items():
        for i,delta in ((u,w),(v,w)):
            if i<n-1:L[i][i]=(L[i][i]+delta)%p
        if u<n-1 and v<n-1:
            L[u][v]=(L[u][v]-w)%p
            L[v][u]=(L[v][u]-w)%p
    return det_mod(L,p)


def verify_reflection(a,b,p):
    from math import lcm
    q=lcm(4*a,4*b)
    if (p-1)%q:return False
    z=root_of_order(p,q)
    # Orthogonality with normalizers; exact restriction of 2a-cyclic even waves.
    for n in (a,b):
        zr=pow(z,q//(4*n),p)
        phi,lam,norm=path_modes(n,p,zr)
        for i in range(n):
            for j in range(n):
                s=sum(phi[i][x]*phi[j][x] for x in range(n))%p
                assert s==(norm[i] if i==j else 0)
            for x in range(n):
                left=phi[i][x-1] if x>0 else phi[i][0]
                right=phi[i][x+1] if x<n-1 else phi[i][n-1]
                assert (2*phi[i][x]-left-right-lam[i]*phi[i][x])%p==0
    return True


def main():
    start=time.perf_counter();rng=random.Random(100352)
    evidence={'proof_scope':'integer CRT and exact independent oracles; no new Lean kernel proofs in this script',
              'combinatorial':[], 'randomized':{'cases':0,'brute_tree_subcases':0},
              'interactions':{},'disconnections':{},'large':{},'reflection':{}}
    for a,b in [(1,5),(2,2),(2,3),(3,3),(3,4),(4,4),(5,5),(6,6)]:
        E=grid_edges(a,b)
        sets=[[],E[:1],E[:2],E[-2:]]
        if a==b==4:
            sets += [[(5,6),(6,10),(9,10),(5,9)],[(1,5),(4,5),(5,6),(5,9)]]
        for s in sets:
            s=list(dict.fromkeys(s))
            mod=[(u,v,-1) for u,v in s]
            got=exact_counts(a,b,s);wr=weighted_exact_counts(a,b,mod)
            ref=brute_cofactor_count(a,b,s)
            assert got['tau_modified']==wr['modified']==ref
            assert got['tau_base']==wr['base']==brute_cofactor_count(a,b)
            assert (ref==0)==(components(a,b,s)>1)
            evidence['combinatorial'].append({'grid':[a,b],'removed':[list(e) for e in s],
                                              'tau':ref,'primes':len(got['primes'])})
        if a*b<=12:
            # Distinct combinatorial oracle: enumerate edge subsets, not determinants.
            E=grid_edges(a,b)
            for s in [[],E[:1],E[:2]]:
                assert direct_bruteforce_count(a,b,s)==brute_cofactor_count(a,b,s)
                evidence['randomized']['brute_tree_subcases']+=1
    for _ in range(60):
        a=rng.choice([2,3,4]);b=rng.choice([2,3,4]);n=a*b
        E=grid_edges(a,b);s=rng.sample(E,min(len(E),rng.randrange(0,5)))
        # Choose arbitrary chord additions and edge deletions, condition on nonnegative final weights.
        mods=[(*e,-1) for e in s]
        for _ in range(rng.randrange(0,3)):
            x,y=rng.sample(range(n),2);mods.append((x,y,rng.randrange(1,4)))
        got=weighted_exact_counts(a,b,mods)
        independent=weighted_cofactor_count(a,b,mods)
        assert got['modified']==independent
        evidence['randomized']['cases']+=1
    Fcycle=[(5,6),(6,10),(9,10),(5,9)]
    Fstar=[(1,5),(4,5),(5,6),(5,9)]
    Kcycle=rational_transfer(4,4,Fcycle);Kstar=rational_transfer(4,4,Fstar)
    assert Kcycle.rank()==3 and Kcycle.det()==0
    assert (sp.eye(4)-Kcycle).det()==sp.Rational(1,49)
    assert (sp.eye(4)-Kstar).det()==0 and Kstar.rank()==4
    assert (sp.eye(4)-Kstar).nullspace()!=[]
    assert brute_cofactor_count(4,4,Fcycle)==2048
    assert brute_cofactor_count(4,4,Fstar)==0
    # Geometric cut/cycle duality as ranks over Q.
    assert (Kcycle.nullspace()!=[]) and not (sp.eye(4)-Kcycle).nullspace()
    assert not Kstar.nullspace() and (sp.eye(4)-Kstar).nullspace()
    evidence['disconnections']={
      'cycle':{'edges':[list(e) for e in Fcycle],'K_rank':Kcycle.rank(),'det_K':str(Kcycle.det()),
               'det_I_minus_K':str((sp.eye(4)-Kcycle).det()),'trees_after_removal':2048},
      'star_cut':{'edges':[list(e) for e in Fstar],'K_rank':Kstar.rank(),'det_K':str(Kstar.det()),
              'det_I_minus_K':str((sp.eye(4)-Kstar).det()),'trees_after_removal':0}}
    # Full presence/absence Boolean truth table and highest-order interaction.
    for F,K in [(Fcycle,Kcycle),(Fstar,Kstar)]:
        r=len(F)
        inclusion={};exclusion={}
        for mask in range(1<<r):
            idx=[i for i in range(r) if (mask>>i)&1]
            sub=K.extract(idx,idx) if idx else sp.zeros(0)
            inclusion[mask]=sub.det()
            exclusion[mask]=(sp.eye(len(idx))-sub).det()
            chosen=[F[i] for i in idx]
            assert exclusion[mask]*brute_cofactor_count(4,4)==brute_cofactor_count(4,4,chosen)
        for mask in range(1<<r):
            subs=[t for t in range(1<<r) if (t & mask)==t]
            assert exclusion[mask]==sum(((-1)**t.bit_count())*inclusion[t] for t in subs)
            assert inclusion[mask]==sum(((-1)**t.bit_count())*exclusion[t] for t in subs)
        full_mixed=sum(((-1)**(r-t.bit_count()))*
            weighted_cofactor_count(4,4,[(*F[i],1) for i in range(r) if (t>>i)&1])
            for t in range(1<<r))
        assert full_mixed==brute_cofactor_count(4,4)*K.det()
        evidence['disconnections']['cycle' if F==Fcycle else 'star_cut']['top_mixed_count']=str(full_mixed)
    old=brute_cofactor_count(4,4)
    corners=[(0,15),(3,12)]
    interacting=[(0,15),(0,3)]
    Korth=rational_transfer(4,4,corners)
    Kint=rational_transfer(4,4,interacting)
    assert Korth[0,1]==0 and Korth[0,0]==Korth[1,1]==sp.Rational(13,7)
    assert Kint[0,1]==sp.Rational(13,14)
    def plus(F):return weighted_cofactor_count(4,4,[(*f,1) for f in F])
    assert plus(corners)==819200
    assert plus(interacting)==663552
    assert plus(interacting)==sp.Rational(plus(interacting[:1])*plus(interacting[1:]),old)-old*Kint[0,1]**2
    evidence['interactions']={
        'base_grid_trees':old,
        'orthogonal_shortcuts':{'edges':corners,'transfer_K':[[str(x) for x in row] for row in Korth.tolist()],
             'trees_with_both':plus(corners),'trees_independent_prediction':str(sp.Rational(plus(corners[:1])*plus(corners[1:]),old))},
        'interfering_shortcuts':{'edges':interacting,'transfer_K':[[str(x) for x in row] for row in Kint.tolist()],
             'trees_with_both':plus(interacting),'independent_prediction':str(sp.Rational(plus(interacting[:1])*plus(interacting[1:]),old)),
             'cross_correction':str(old*Kint[0,1]**2)}
       }
    # A source-level, terminal-only rank certificate: six possible changes
    # among the four corners have degree at most three, before looking inside
    # the grid. Low-order Boolean samples recover every higher interaction.
    terminals=[0,3,12,15]
    candidate=list(__import__('itertools').combinations(terminals,2))
    assert len(candidate)==6
    portK=rational_transfer(4,4,candidate)
    assert portK.rank()==3
    N=1<<len(candidate); samples={}; coefficients={}
    for mask in range(N):
        subset=[candidate[i] for i in range(6) if (mask>>i)&1]
        idx=[i for i in range(6) if (mask>>i)&1]
        minor=portK.extract(idx,idx) if idx else sp.zeros(0)
        if mask.bit_count()<=3:
            samples[mask]=sp.Rational(weighted_cofactor_count(4,4,[(*e,1) for e in subset]),old)
            coefficients[mask]=sum((-1)**(mask.bit_count()-sub.bit_count())*samples[sub]
                                   for sub in range(N) if (sub&mask)==sub)
            assert coefficients[mask]==minor.det()
        else:
            assert minor.det()==0
    assert len(samples)==42
    for mask in range(N):
        selected=[(*candidate[i],1) for i in range(6) if (mask>>i)&1]
        predicted=old*sum(val for sub,val in coefficients.items() if (sub&mask)==sub)
        assert predicted==weighted_cofactor_count(4,4,selected)
    for _ in range(25):
        weights=[rng.randrange(5) for i in range(6)]
        predicted=old*sum(val*__import__('math').prod(weights[i] for i in range(6)
                            if (sub>>i)&1) for sub,val in coefficients.items())
        assert predicted==weighted_cofactor_count(4,4,[(*e,w) for e,w in zip(candidate,weights)])
    evidence['low_degree_acquisition']={
        'terminals':terminals,'candidate_edges':[list(e) for e in candidate],
        'interface_rank':3,'maximum_interaction_degree':3,
        'observations_required':42,'binary_edit_combinations':64,
        'all_binary_combinations_verified':64,'random_weighted_cases_verified':25,
        'top_degree_coefficients':{str(mask):str(val) for mask,val in coefficients.items()
                                   if mask.bit_count()==3}}

    # Stronger: six singleton additions and the baseline fully determine the
    # pairwise resistance metric, and polarize to EVERY cross-edge interaction.
    calls={}
    def single_addition(u,v):
        pair=tuple(sorted((u,v)))
        assert pair not in calls
        out=weighted_cofactor_count(4,4,[(pair[0],pair[1],1)])
        calls[pair]=out
        return out
    signature=learn_terminal_signature(terminals,old,single_addition)
    assert signature['query_count']==7 and len(calls)==6
    assert len(signature['gram'])==3
    R=signature['resistances']
    for i,(u,v) in enumerate(candidate):
        assert R[u,v]==portK[i,i]
    for i,(a,b) in enumerate(candidate):
        for j,(c,d) in enumerate(candidate):
            assert (R[a,d]+R[b,c]-R[a,c]-R[b,d])/2==portK[i,j]
    for mask in range(64):
        edits=[(*candidate[i],1) for i in range(6) if (mask>>i)&1]
        assert predict_from_terminal_signature(signature,edits)==weighted_cofactor_count(4,4,edits)
    for _ in range(25):
        edits=[(*e,rng.randrange(5)) for e in candidate]
        assert predict_from_terminal_signature(signature,edits)==weighted_cofactor_count(4,4,edits)
    evidence['terminal_signature']={
        'terminals':terminals,'pairwise_single_edge_measurements':6,
        'total_source_measurements':7,'symmetric_gram_dimension':3,
        'all_binary_edit_combinations_verified':64,'random_weighted_edits_verified':25,
        'resistances':{f'{u},{v}':str(R[u,v]) for u,v in candidate},
        'gram':[[str(x) for x in row] for row in signature['gram']]}

    # A fixed original reference chart remains valid through a disconnected
    # graph and a subsequent reconnecting edit, without dividing by τ=0.
    star_terminals=[1,4,5,6,9]
    star_signature=learn_terminal_signature(star_terminals,old,
        lambda u,v:weighted_cofactor_count(4,4,[(u,v,1)]))
    operations=[(*e,-1) for e in Fstar]+[(*Fstar[-1],1)]
    accumulated=[];prefix_counts=[]
    for edit in operations:
        accumulated.append(edit)
        got=predict_from_terminal_signature(star_signature,accumulated)
        assert got==weighted_cofactor_count(4,4,accumulated)
        prefix_counts.append(got)
    assert prefix_counts==[43456,16080,5100,0,5100]
    evidence['singular_prefix_reconstruction']={
        'terminal_count':5,'interface_matrix_dimension':4,
        'operations':[list(e) for e in operations],
        'prefix_tree_counts':prefix_counts,'disconnects_then_reconnects':True,
        'source_measurements':star_signature['query_count']}
    # Independent non-isomorphism fixture: one extra pendant vertex and edge.
    # Every spanning tree contains the pendant edge; all terminal responses
    # must match despite the literal graph having a different vertex count.
    def leaf_augmented_count(changes):
        n=17; L=sp.zeros(n)
        edges={tuple(sorted(e)):1 for e in grid_edges(4,4)}
        edges[(5,16)]=1
        for u,v,w in changes:
            e=tuple(sorted((u,v)))
            edges[e]=edges.get(e,0)+w
        for (u,v),cnd in edges.items():
            L[u,u]+=cnd;L[v,v]+=cnd
            L[u,v]-=cnd;L[v,u]-=cnd
        return L[:n-1,:n-1].det(method='domain-ge')
    for mask in range(64):
        edits=[(*candidate[i],1) for i in range(6) if (mask>>i)&1]
        assert leaf_augmented_count(edits)==weighted_cofactor_count(4,4,edits)
    evidence['physical_enlargement_invariance']={
        'original_vertex_count':16,'augmented_vertex_count':17,
        'added_pendant_edge':[5,16],
        'all_terminal_edit_combinations_verified':64,
        'same_baseline_tree_count':old}

    # On prime fields, verify character orthogonality and the path endpoint reflection law.
    for a,b in [(1,7),(3,4),(4,4),(6,6),(10,11)]:
        p=next(primes_with_roots(__import__('math').lcm(4*a,4*b)))
        assert verify_reflection(a,b,p)
        evidence['reflection'][f'{a}x{b}']=p
    # Compare modular K from reflected waves to exact rational Green on a small source.
    for a,b,F in [(3,3,grid_edges(3,3)[:3]),(4,4,Fcycle),(4,4,Fstar)]:
        p=next(primes_with_roots(__import__('math').lcm(4*a,4*b)))
        cert=grid_prime_certificate(a,b,F,p)
        K=rational_transfer(a,b,F)
        for i in range(len(F)):
            for j in range(len(F)):
                x=K[i,j];assert cert.transfer[i][j]==int(x.p)*pow(int(x.q),-1,p)%p
    # Actual non-enumerative large computation; we can prove exactness by the
    # modular spectral formula and the Hadamard+CRT uniqueness bound.
    for a,b,mods in [(20,20,[(0,399,1),(19,380,1),(0,1,-1),(11,31,-1)]),
                     (30,30,[(0,899,1),(29,870,1),(0,1,-1),(17,47,-1)])]:
        t=time.perf_counter();ans=weighted_exact_counts(a,b,mods)
        assert ans['modified']>0 and ans['base']>0
        assert ans['modified']<ans['bound'] and ans['base']<ans['bound']
        from math import prod
        assert prod(ans['primes'])>ans['bound']
        assert ans['CRT_modulus']==prod(ans['primes'])
        # Independently verify the large source with a direct dense modular
        # cofactor; this oracle never uses the reflected spectral matrix.
        prime0=ans['primes'][0]
        assert dense_modular_cofactor(a,b,mods,prime0)==ans['modified']%prime0
        assert dense_modular_cofactor(a,b,[],prime0)==ans['base']%prime0
        for p,(b0,b1) in zip(ans['primes'],ans['residues']):
            assert ans['base']%p==b0 and ans['modified']%p==b1
            # A separately recalculated finite-field wave is the replay oracle.
            base_res,mod_res,_=__import__('reflection_interface').weighted_prime_certificate(a,b,mods,p)
            assert (base_res,mod_res)==(b0,b1)
        evidence['large'][f'{a}x{b}']={'vertex_count':a*b,'base_trees':str(ans['base']),
          'modified_trees':str(ans['modified']),'prime_count':len(ans['primes']),
          'primes':ans['primes'],'residues':ans['residues'],'modifications':ans['modifications'],
          'bound_digits':len(str(ans['bound'])),'seconds':round(time.perf_counter()-t,4)}
    evidence['seconds']=round(time.perf_counter()-start,3)
    target=ROOT/'evidence'/'reflection_interface.json'
    target.write_text(json.dumps(evidence,indent=2,sort_keys=True),encoding='utf8')
    print('PASS',len(evidence['combinatorial']),'grid cases,',evidence['randomized']['cases'],'random modifications,',
          evidence['randomized']['brute_tree_subcases'],'brute-force tree counts',
          len(evidence['large']),'large exact CRT cases; seconds',evidence['seconds'])
    for key,val in evidence['large'].items():print(key,'vertices',val['vertex_count'],'digits',len(val['modified_trees']),'primes',val['prime_count'])

if __name__=='__main__':main()