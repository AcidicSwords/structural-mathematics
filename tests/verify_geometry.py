from pathlib import Path
import sys,itertools,json,random,copy,time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from polyhedron import *
ROOT=Path(__file__).resolve().parents[1];rng=random.Random(90212);counts={}
def ck(x,k):
    if not x:raise AssertionError(k)
    counts[k]=counts.get(k,0)+1

def finite_forms(T,p):
    d=T[0].rows;s=len(T);A=set()
    for k in range(1,d*d+1):
        for w in itertools.product(range(s),repeat=k):
            c=word(T,w).charpoly().all_coeffs();b=min((F(vp(x,p),i*k) for i,x in enumerate(c) if i and x),default=None)
            if b is not None:A.add((tuple(F(w.count(i),k) for i in range(s)),b))
    return A

def run():
    # Compactification covers huge finite q and exactly handles t=0.
    fixtures=[{((F(1),F(0)),F(1)),((F(0),F(1)),F(1)),((F(1,2),F(1,2)),F(3,4))},
              {((F(i,5),F(5-i,5)),F(i*i,10)) for i in range(6)},
              {((F(1),F(0)),F(0)),((F(0),F(1)),F(10**12)),((F(1,2),F(1,2)),F(10**12))}]
    for A in fixtures:
        def oracle(q):return max(A,key=lambda v:(dot(v[0],q)-v[1],v[0]))
        B=max(abs(b) for a,b in A);r=reconstruct(oracle,2,5,B);ck(r['status']=='CLOSED','finite_affine_closure')
        for x,t,y in [(tuple(v[:2]),v[2],v[3]) for v in r['vertices']]:ck(max(dot(a,x)-b*t for a,b in A)<=y,'independent_all_piece_vertex_checks')
        for _ in range(40):
            q=[F(rng.randrange(-20,21))*10**rng.randrange(0,18) for _ in range(2)]
            ck(max(dot(a,q)-b for a,b in r['forms'])==max(dot(a,q)-b for a,b in A),'global_affine_reconstruction')
    records=[];stats=[]
    for T,p in [([Matrix([[0,1],[0,0]]),Matrix([[0,0],[8,0]])],2),([Matrix([[2,0],[0,1]]),Matrix([[1,0],[0,4]])],5),([Matrix([[0,1],[0,0]]),Matrix([[0,0],[5,0]]),eye(2)*5],5)]:
        start=time.perf_counter();z=spectral_geometry(T,p);t0=time.perf_counter();ck(z['status']=='CLOSED','spectral_reconstruction');c=certify_geometry(T,p,z);t1=time.perf_counter();ck(replay_geometry(T,p,c),'independent_geometry_replay');t2=time.perf_counter();A=finite_forms(T,p)
        for v in z['vertices']:
            x=v[:len(T)];t=v[len(T)];y=v[-1];ck(max(dot(a,x)-b*t for a,b in A)<=y,'spectral_enumerated_vertex_checks')
        for _ in range(30):
            q=[F(rng.randrange(-20,21),rng.randrange(1,8)) for _ in T];ck(max(dot(a,q)-b for a,b in A)==max(dot(a,q)-b for a,b in z['forms']),'spectral_global_value_comparisons')
        rec=canonical({'T':[[[str(x) for x in row] for row in M.tolist()] for M in T],'prime':p,'certificate':c});ck(replay_geometry(rec['T'],p,rec['certificate']),'serialized_geometry_replay');records.append(rec)
        stats.append({'dimension':T[0].rows,'letters':len(T),'all_distinct_short_word_forms':len(A),'essential_forms':len(z['forms']),'oracle_calls':z['oracle_calls'],'membership_calls':z['membership_calls'],'acquisition_s':t0-start,'certificate_s':t1-t0,'replay_s':t2-t1})
    rec=records[0];bad=copy.deepcopy(rec['certificate']);bad['vertices'].pop()
    try:replay_geometry(rec['T'],rec['prime'],bad);raise AssertionError('missing vertex accepted')
    except ValueError:counts['corrupted_geometry_refusals']=1
    bad=copy.deepcopy(rec['certificate']);bad['forms'][0][1]='0'
    try:replay_geometry(rec['T'],rec['prime'],bad);raise AssertionError('false cut accepted')
    except ValueError:counts['corrupted_geometry_refusals']+=1
    ck(spectral_geometry([zeros(2)],2)['nilpotent'],'nilpotent_geometry')
    ck(reconstruct(lambda q:((F(1),),F(0)),1,1,1,cap=0)['status']=='UNRESOLVED','budget_refusal')
    (ROOT/'evidence'/'geometry_certificates.json').write_text(json.dumps(records,indent=2)+'\n')
    out={'status':'PASS','counts':counts,'fixtures':stats,'scope':'exact rational reference and fixed-source checks; no Lean kernel execution'};(ROOT/'evidence'/'geometry_results.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':run()
