from pathlib import Path
import sys,random,json,itertools,copy
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from robust import *
ROOT=Path(__file__).resolve().parents[1];rng=random.Random(940561);counts=Counter()
def ck(x,k):
    if not x:raise AssertionError(k)
    counts[k]+=1

def test_case(T,q,p,errors,exhaustive=True):
    T,d=source(T,p);q=tuple(map(F,q));z=produce(T,q,p,errors)
    U=T+tuple(F(p)**M*Matrix(b)*Matrix([c]) for a,M,b,c in errors);r=q+tuple(q[a] for a,M,b,c in errors)
    base=weighted_rates(T,q,p);target=weighted_rates(U,r,p)
    ck((z['status']=='BOUNDED')==target['admitted'],'augmented_generic_lattice_comparisons')
    if not base['admitted']:
        ck(z['status']=='BASE_REJECTED','nominal_refusal');return
    ck(replay(T,q,p,errors,z),'independent_source_replays')
    if z['status']=='BOUNDED':
        ck(z['constant']==target['constant'],'sharp_intercept_comparisons')
        ck(len(z['word'])<=(len(errors)+1)*d-1,'short_graph_transient')
        w=z['word']
    else:
        ck(z['cycle_weight']<0 and len(z['word'])<=len(errors)*d,'short_negative_cycle')
        w=z['word']*3
    choices,X,excess=actual_variant(T,q,p,errors,w)
    v=val(word(U,w),p)
    ck(excess>=qcost(r,w)-v,'actual_uncertainty_variant_replay')
    if exhaustive:
        # For a fixed parent word the minimum over nominal+error choices equals
        # the minimum over actual variants. Compare directly, including cancellations.
        for _ in range(3):
            parent=tuple(rng.randrange(len(T)) for _ in range(3))
            opts=[[T[a]]+[A for A,(i,M,b,c) in zip(U[len(T):],errors) if i==a] for a in parent]
            edits=[[T[a]]+[T[a]+A for A,(i,M,b,c) in zip(U[len(T):],errors) if i==a] for a in parent]
            def mn(opts):
                out=[]
                for xs in itertools.product(*opts):
                    Y=eye(d)
                    for A in xs:Y=Y*A
                    v=val(Y,p)
                    if v is not None:out.append(v)
                return min(out,default=None)
            ck(mn(opts)==mn(edits),'exact_finite_word_uncertainty_equivalence')
    return z

def main():
    for p in (2,3,5):
        for d in (1,2,3):
            for _ in range(12):
                # Nilpotent nominal graph (arbitrary cancellation signs); admits positive q.
                T=[Matrix(d,d,lambda i,j:rng.randrange(-3,4) if j>i else 0) for _ in range(2)]
                q=[F(rng.randrange(-3,5),rng.choice([1,2,3])) for _ in T]
                es=[]
                for j in range(3):
                    b=[rng.randrange(-3,4) for _ in range(d)];c=[rng.randrange(-3,4) for _ in range(d)]
                    if not any(b):b[0]=1
                    if not any(c):c[0]=1
                    es.append((j%2,rng.randrange(-2,5),b,c))
                test_case(T,q,p,es)
            for _ in range(6):
                T=[Matrix(d,d,[rng.randrange(-3,4) for _ in range(d*d)]) for a in range(2)]
                q=[F(0),F(0)];es=[(0,rng.randrange(-2,3),[1]+[0]*(d-1),[1]*d)]
                test_case(T,q,p,es)
    # A graph without errors and a nominal rejection are separate states.
    test_case([eye(2)],[0],2,[])
    test_case([eye(2)],[1],2,[])
    # All-entry sharp threshold independently compared with general augmented lattice.
    for d in range(1,6):
        T=[Matrix(d,d,lambda i,j:1 if j==i+1 else 0)]
        q=[F(3,2)]
        for M in (0,d,2*d):
            es=[(0,M,[int(k==i) for k in range(d)],[int(k==j) for k in range(d)]) for i in range(d) for j in range(d)]
            z=full_entry(T,q,2,[M]);target=weighted_rates(T+[F(2)**M*Matrix(b)*Matrix([c]) for a,M,b,c in es],q*(1+len(es)),2)
            ck((z['status']=='BOUNDED')==target['admitted'],'full_entry_robust_margin')
    # Exact robust critical value compared with the written finite formula and
    # independent enumerated short spectral words on small instances.
    from spectral import CriticalOracle
    for _ in range(20):
        d=2;T=[Matrix(d,d,[rng.randrange(-3,4) for _ in range(d*d)]) for a in range(2)];p=rng.choice([2,3,5]);q=[F(rng.randrange(-2,4),rng.choice([1,2,3])) for a in T];M=[rng.randrange(-2,5) for a in T]
        c=CriticalOracle(T,p).value(q);v=[c] if c is not None else []
        for h in range(d):
            for w in itertools.product(range(len(T)),repeat=h):
                a=val(word(T,w),p)
                if a is not None:v.extend((q[i]+qcost(q,w)-M[i]-a)/(h+1) for i in range(len(T)))
        z=full_entry_critical(T,q,p,M);ck(z['value']==max(v),'full_entry_critical_values')
    # Sharp linear worst-case radius. At equality transfer; one digit below produces a cycle.
    for d in range(1,9):
        for m,Q in [(-1,2),(0,1),(2,4),(3,1)]:
            T=[Matrix(d,d,lambda i,j:F(2)**m if j==i+1 else 0)]
            if d==1:T=[Matrix([[F(2)**m]])] if m<=Q else [Matrix([[0]])]
            # use zero action when d=1 and m<Q, to retain admission at Q
            if d==1:T=[zeros(1)]
            m0=min((vp(x,2) for A in T for x in A if x),default=0)
            threshold=Q+(d-1)*max(0,Q-m0)
            for M in (threshold,threshold-1):
                U=[T[0]+F(2)**M*Matrix(d,d,lambda i,j:int(i==d-1 and j==0))]
                if M==threshold:
                    ck(uniform_region_transfer(T,U,2,Q)['transferred'],'sharp_threshold_admission')
                    for v in (Q-1,Q,F(2*Q-1,2)):
                        ck(weighted_rates(T,[v],2)['admitted']==weighted_rates(U,[v],2)['admitted'],'linear_radius_region_comparisons')
                elif Q>=m0:
                    ck(weighted_rates(T,[Q],2)['admitted'] and not weighted_rates(U,[Q],2)['admitted'],'one_digit_sharp_breakers')
    # Q below the nominal entry lower bound: equality at Q suffices even with M<m.
    ck(uniform_region_transfer([Matrix([[8]])],[Matrix([[10]])],2,1)['transferred'],'below_base_order')
    # Same ports queried repeatedly at varying M, independent replay.
    T=[Matrix([[0,1],[0,0]])];q=[F(1)];ports=[(0,[0,1],[1,0]),(0,[1,0],[1,0])]
    chart=PortChart(T,q,2,ports);checker=CheckedPortChart(T,q,2,ports,chart.cert);records=[]
    for M in itertools.product(range(0,4),repeat=2):
        errors=[(a,m,b,c) for m,(a,b,c) in zip(M,ports)];z=chart.query(M)
        ck(replay(T,q,2,errors,z),'retained_chart_replays');ck(checker.check(M,z),'cached_independent_chart_checks')
        ck(z['status']==produce(T,q,2,errors)['status'],'retained_chart_comparisons')
        records.append(canonical({'T':[[[str(x) for x in row] for row in A.tolist()] for A in T],'q':q,'prime':2,'errors':errors,'record':z}))
    for r in records:ck(replay(r['T'],r['q'],r['prime'],r['errors'],r['record']),'serialized_replays')
    z=chart.query((2,2));E=[(a,2,b,c) for a,b,c in ports]
    for key,value in [('constant','-100'),('word',[999]),('potential',['99','99']),('weights',[])]:
        bad=copy.deepcopy(z);bad[key]=value
        try:replay(T,q,2,E,bad);raise AssertionError('accepted corruption')
        except ValueError:counts['corrupted_certificate_refusals']+=1
    bad=copy.deepcopy(z);bad['certificate']['base']=[]
    try:checker.check((2,2),bad);raise AssertionError('cached checker accepted changed basis')
    except ValueError:counts['corrupted_certificate_refusals']+=1
    try:replay(T,q,2,E,bad);raise AssertionError('accepted missing basis')
    except ValueError:counts['corrupted_certificate_refusals']+=1
    (ROOT/'evidence'/'certificates.json').write_text(json.dumps(records,indent=2)+'\n')
    result={'status':'PASS','counts':dict(counts),'scope':'new robust reference; historical full suites not implied; no Lean kernel execution'}
    (ROOT/'evidence'/'results.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
