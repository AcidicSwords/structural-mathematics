import sys,random,itertools,time,json,platform
from pathlib import Path
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from geometry import *
from discover import discover
from cancellation import lift,signed_pair,kronecker_bound,rational_pair,signed_uniform_vanish
from verify_smt import run_smt,rate_smt,LOCAL
from entropy import *
from replay import serialize,plain,replay


def ensure(v,msg='test failed'):
    if not v:raise AssertionError(msg)


def random_circuit(rng,d,n):
    B=Builder(d)
    for _ in range(4):B.leaf([rng.randrange(3) for _ in range(d)],F(rng.randint(1,4),rng.randint(1,3)))
    for _ in range(n):B.op(rng.choice(['+','*']),rng.randrange(len(B.g)),rng.randrange(len(B.g)))
    return B.finish(len(B.g)-1)


def explicit_rate(Q,alpha):
    # Independent LP on explicit monomial barycentric weights, not circuit flow.
    import numpy as np
    from scipy.optimize import linprog
    V=list(expansion(Q));d=Q.d;k=len(V)
    A=np.zeros((d+1,k+d));A[0,:k]=1;A[1:,:k]=np.array(V).T;A[1:,k:]=np.eye(d)
    r=linprog(np.r_[np.zeros(k),-np.ones(d)],A_eq=A,b_eq=[1,*alpha],bounds=(0,None),method='highs')
    if r.status==2:return None
    ensure(r.success,'explicit oracle failed');return -r.fun


def balanced(n):
    B=Builder(2*n+1);f=[B.add(B.var(2*i,2),B.var(2*i+1,2)) for i in range(n)];Q=B.finish(B.fold('*',f));alpha=tuple([1]*(2*n)+[1]);return Q,alpha


def eval_small(poly,x):return sum(c*prod(v**k for v,k in zip(x,e)) for e,c in poly.items())


def main():
    rng=random.Random(439157);counts={};results={};certs=[];smt=[];artifacts=[]
    def tick(key,n=1):counts[key]=counts.get(key,0)+n
    for _ in range(120):
        Q=random_circuit(rng,3,7);P=expansion(Q)
        for _ in range(5):
            w=tuple(F(rng.randrange(-4,5),rng.randrange(1,5)) for _ in range(3));amp=tuple(F(rng.randint(1,3),rng.randint(1,3)) for _ in range(3));m=min(dot(e,w) for e in P)
            ensure(Q.order(w)==m);ensure(Q.leading(w,amp)==(m,sum(c*prod(a**k for a,k in zip(amp,e)) for e,c in P.items() if dot(e,w)==m)));tick('expanded_order_and_coefficient')
        L,U=Q.dyadic_bounds();ensure(all(c>=F(2)**L for c in P.values()) and sum(P.values())<=F(2)**U);tick('dyadic_bound_checks')
        for _ in range(2):
            alpha=tuple(rng.randrange(10) for _ in range(3));r=discover(Q,alpha);ensure(r is not None,'LP failed to reconstruct small exact certificate');z=check(Q,alpha,r);ref=explicit_rate(Q,alpha)
            if ref is None:ensure(z['status']=='UNBOUNDED')
            else:
                ensure(z['status']!='UNBOUNDED' and abs(float(z['delta'])-ref)<1e-7)
                # Numerical validation of inequality is supplemental, exact rational certificate is authoritative.
                for t in (F(1,2),F(1,10)):
                    x=tuple(t**rng.randint(1,4) for _ in range(3));ratio=float(prod(v**k for v,k in zip(x,alpha))/eval_small(P,x));bound=float(F(2)**(-L))*float(max(x))**float(z['delta']);ensure(ratio<=bound*(1+1e-9));tick('finite_scale_checks')
            tick('independent_explicit_lp_comparisons');tick(z['status'])
            if ref is not None and len(certs)<12:certs.append((Q,alpha,z['delta']))
            if len(artifacts)<20:artifacts.append({'name':f'rate_{len(artifacts)}','type':'rate','source':serialize(Q),'alpha':alpha,'certificate':r,'expected':z})
    # Exact rational fractional exponent optimal (not only integer slack).
    B=Builder(2);Q=B.finish(B.add(B.var(0,3),B.var(1,2)));a=(2,1)
    r=discover(Q,a);ensure(r is not None);z=check(Q,a,r);ensure(z['delta']==F(1,2));tick('fractional_rate_fixture');certs.append((Q,a,z['delta']))
    results['fractional_rate']={'delta':str(z['delta']),'direction':list(map(str,z['direction']))}
    # Shared duplicate-child gate slots must both contribute.
    B=Builder(2);g=B.add(B.var(0),B.var(1));g=B.mul(g,g);Q=B.finish(g)
    m,e=policy_flow(Q,{});ensure(flow_projection(Q,m,e)==(1,1));tick('shared_gate_checks')
    # Tamper with source-bound certificate and ensure rejection.
    r=discover(Q,(1,1));ensure(r is not None)
    for bad in [{**r,'w':[0,1]}, {**r,'masses':[0]*len(Q.gates)}, {**r,'w':[1,2]}]:
        try:check(Q,(1,1),bad)
        except ValueError:tick('rejection_checks')
        else:raise AssertionError('accepted tampered certificate')
    try:check(Q,(1,1),{'kind':'outside','w':[1,1]})
    except ValueError:tick('rejection_checks')
    else:raise AssertionError('accepted false outside')
    # 2^100 degree, compact exact certificate (float discovery intentionally not used).
    B=Builder(2);g=B.add(B.var(0),B.var(1))
    for _ in range(100):g=B.mul(g,g)
    Q=B.finish(g);alpha=(2**99,2**99+1);m,e=policy_flow(Q,{})
    r={'kind':'optimal','masses':m,'edges':e,'w':(1,1)};z=check(Q,alpha,r);ensure(z['delta']==1);tick('huge_degree_exact_certificate')
    results['huge_degree']={'degree':str(2**100),'gates':len(Q.gates),'rate':str(z['delta']),'coefficient_dyadic_bounds':list(map(str,Q.dyadic_bounds()))};certs.append((Q,alpha,F(1)))
    artifacts.append({'name':'huge_degree','type':'rate','source':serialize(Q),'alpha':alpha,'certificate':r,'expected':z})
    constant=constant_certificate(Q,alpha,1,m,e,(0,0),40);ensure(constant==(F(2**100),)*2);tick('sharp_huge_log_constant')
    results['huge_degree']['optimal_constant_log2']=str(-constant[0])
    artifacts.append({'name':'huge_degree_constant','type':'constant','source':serialize(Q),'alpha':alpha,'certificate':{'delta':1,'masses':m,'edges':e,'u':(0,0),'bits':40},'expected':constant})
    # SAT reduction: exhaust truth assignments of random CNFs, compare actual
    # positive-ray exponent gaps for each assignment and support membership.
    for n in range(1,6):
        for _ in range(25):
            cls=[tuple(rng.choice([-1,1])*rng.randint(1,n) for j in range(rng.randint(1,3))) for i in range(rng.randint(1,8))]
            cls=[c for c in cls if not any(-k in c for k in c)]
            if not cls:continue
            P,Q,Z,D=sat_circuits(n,cls);ps=expansion(P);qs=expansion(Q)
            any_sat=False
            for truth in itertools.product((False,True),repeat=n):
                sat=all(any(truth[abs(k)-1]==(k>0) for k in c) for c in cls);any_sat |= sat
                alpha=tuple(v for t in truth for v in (int(t),int(not t)))+(0,)
                w=tuple(v for t in truth for v in ((2,4) if t else (4,2)))+(1,)
                ensure((alpha not in qs)==sat and alpha in ps)
                ensure((P.order(w)<Q.order(w))==sat);ensure((Z.order(w)==D.order(w))==sat);tick('sat_assignment_reduction_checks')
            ensure((set(ps)<=set(qs))==(not any_sat));tick('sat_formula_reduction_checks')
    # Signed common-structure differences: independent expansion of both roots.
    for _ in range(80):
        Q=random_circuit(rng,2,6);inc={i:(F(rng.randint(1,3),2),tuple(rng.randrange(4) for _ in range(2))) for i,g in enumerate(Q.gates) if g[0]=='leaf' and rng.randrange(2)}
        B,a,b,r=lift(Q,inc);old=expansion(B.finish(a));new=expansion(B.finish(b));R={} if r is None else expansion(B.finish(r));actual={e:new.get(e,0)-old.get(e,0) for e in set(new)|set(old)};actual={e:c for e,c in actual.items() if c};ensure(actual==R);tick('paired_residual_exact_expansion')
    B=Builder(1);g=B.constant();i=g
    for _ in range(50):g=B.mul(g,g)
    Q=B.finish(g);M=10**30;B,a,b,r=lift(Q,{i:(F(1),(M,))});ensure(r is not None);ensure(B.finish(r).leading((1,))==(M,F(2**50)));tick('deep_cancellation_fixture')
    results['deep_cancellation']={'first_order':str(M),'leading_coefficient':str(2**50),'old_circuit_gates':len(Q.gates),'shared_lift_gates':len(B.g)}
    # General signed split: compare independent expanded signed recurrence.
    for _ in range(60):
        d=2;g=[('leaf',rng.randrange(-3,4),(rng.randrange(3),rng.randrange(3))) for i in range(4)]
        for _ in range(7):g.append((rng.choice(['+','-','*']),rng.randrange(len(g)),rng.randrange(len(g))))
        B,p,n=signed_pair(g,d);D,base,weights=kronecker_bound(g,d)
        vals=[];x=(F(2,3),F(3,5))
        for op,a,b in g:vals.append(a*prod(v**k for v,k in zip(x,b)) if op=='leaf' else vals[a]+vals[b] if op=='+' else vals[a]-vals[b] if op=='-' else vals[a]*vals[b])
        ensure(vals[-1]==(eval_small(expansion(B.finish(p)),x) if p is not None else 0)-(eval_small(expansion(B.finish(n)),x) if n is not None else 0));tick('signed_split_exact_evaluations')
        # Check digit encoding injectivity on finite degree box, when small.
        if D<30:
            keys={dot(a,weights) for a in itertools.product(range(D+1),repeat=d)};ensure(len(keys)==(D+1)**d);tick('kronecker_injectivity_checks')
    # Unit-amplitude monomial paths do NOT determine arbitrary signed cancellation.
    B=Builder(2);a=B.var(0,3);b=B.var(1,3);P=B.finish(B.fold('+',[a,b,B.leaf((2,1))]));Q=B.finish(B.fold('+',[a,b,B.leaf((1,2))]));
    for w in itertools.product(range(1,9),repeat=2):ensure(P.leading(w)==Q.leading(w));tick('unit_amplitude_counterexample_rays')
    ensure(P.leading((1,1),(2,1))[1]/Q.leading((1,1),(2,1))[1]==F(13,11));tick('amplitude_breaker')
    R={(2,1):1,(1,2):-1};z=signed_uniform_vanish(R,Q);ensure(z['status']=='NONVANISHING_WITNESS' and z['order']==0 and z['leading']!=0);tick('signed_limit_amplitude_witness')
    z=signed_uniform_vanish({(3,1):1,(1,3):-1},Q);ensure(z['status']=='VANISHES' and z['delta']==1);tick('signed_limit_vanishing')
    for _ in range(60):
        g=[('leaf',F(rng.randint(1,4),rng.randint(1,4)),(rng.randrange(3),rng.randrange(3))) for i in range(4)]
        for _ in range(5):g.append((rng.choice(['+','*','/']),rng.randrange(len(g)),rng.randrange(len(g))))
        P,Q=rational_pair(g,2);x=(F(2,3),F(3,5));vals=[]
        for op,a,b in g:vals.append(a*prod(v**k for v,k in zip(x,b)) if op=='leaf' else vals[a]+vals[b] if op=='+' else vals[a]*vals[b] if op=='*' else vals[a]/vals[b])
        ensure(vals[-1]==eval_small(expansion(P),x)/eval_small(expansion(Q),x));tick('rational_dag_exact_evaluations')
    # Logarithmic interval routines: compare with high-precision independent values.
    import mpmath as mp
    mp.mp.dps=100
    def mpr(x):x=F(x);return mp.mpf(x.numerator)/x.denominator
    def in_interval(v,lo,hi):return mpr(lo)-mp.mpf('1e-80')<=v<=mpr(hi)+mp.mpf('1e-80')
    for _ in range(100):
        q=F(rng.randint(1,100000),rng.randint(1,100000))*F(2)**rng.randint(-100,100)
        lo,hi=log2_interval(q,40);ensure(in_interval(mp.log(mpr(q),2),lo,hi) and hi-lo<=F(1,2**37));tick('rational_log_intervals')
        d=F(rng.randint(0,10000),rng.randint(1,100));lo,hi=exp2_minus_interval(d,40);ensure(in_interval(mp.power(2,-mpr(d)),lo,hi));tick('rational_exp_intervals')
        Q=random_circuit(rng,3,5);u=tuple(F(rng.randint(0,20),rng.randint(1,5)) for _ in range(3));lo,hi=circuit_log_interval(Q,u,40)
        value=sum(mpr(c)*mp.power(2,-mpr(dot(e,u))) for e,c in expansion(Q).items());ensure(in_interval(mp.log(value,2),lo,hi));tick('circuit_log_intervals')
        m,e=policy_flow(Q,{i:F(rng.randint(0,5),5) for i,g in enumerate(Q.gates) if g[0]=='+'});lo,hi=entropy_interval(Q,m,e,40)
        value=mp.mpf(0)
        for i,(op,a,b) in enumerate(Q.gates):
            if m[i] and op=='leaf':value+=mpr(m[i])*mp.log(mpr(a),2)
            elif m[i] and op=='+':value+=sum(mpr(v)*mp.log(mpr(m[i]/v),2) for v in e[i] if v)
        ensure(in_interval(value,lo,hi));tick('flow_entropy_intervals')
    # Exact finite-scale constant, with optimum in the interior of the domain.
    B=Builder(1);Q=B.finish(B.add(B.constant(),B.leaf((2,),4)));m,e=policy_flow(Q,{})
    z=constant_certificate(Q,(1,),0,m,e,(1,),40);ensure(z==(2,2));tick('sharp_constant_examples')
    artifacts.append({'name':'interior_exact_constant','type':'constant','source':serialize(Q),'alpha':[1],'certificate':{'delta':0,'masses':m,'edges':e,'u':[1],'bits':40},'expected':z})
    B=Builder(1);Q=B.finish(B.add(B.constant(),B.var(0,3)));m,e=policy_flow(Q,{Q.root:F(2,3)})
    z=constant_certificate(Q,(1,),0,m,e,(F(1,3),),40);H=mp.log(3,2)-mp.mpf(2)/3;ensure(in_interval(H,*z) and z[1]-z[0]<F(1,2**36));tick('sharp_constant_examples')
    results['non_dyadic_optimal_log_constant']={'lower':str(z[0]),'upper':str(z[1]),'width':float(z[1]-z[0])}
    artifacts.append({'name':'non_dyadic_constant','type':'constant','source':serialize(Q),'alpha':[1],'certificate':{'delta':0,'masses':m,'edges':e,'u':[F(1,3)],'bits':40},'expected':z})
    # Aligned positive pair: both sides have exponential support.
    n=128;P=Builder(2*n+1);Q=Builder(2*n+1);p=[];q=[]
    for i in range(n):
        a=[0]*(2*n+1);b=[0]*(2*n+1);a[2*i]=2;b[2*i+1]=2
        q.append(Q.add(Q.leaf(a),Q.leaf(b)));a[-1]=1;b[-1]=2;p.append(P.add(P.leaf(a),P.leaf(b)))
    P=P.finish(P.fold('*',p));Q=Q.finish(Q.fold('*',q));z=paired_shape_bound(P,Q,[1]*P.d);ensure(z['rate']==128 and z['coefficient_log2_upper']==0 and z['sharp_rate']);tick('aligned_exponential_pair')
    results['aligned_pair']={'factors':n,'support_each':str(2**n),'gates_each':len(P.gates),'sharp_rate':z['rate'],'coefficient_upper':1}
    # Syntactic alignment is sufficient, not necessary: swapped add operands.
    B=Builder(2);P=B.finish(B.add(B.var(0),B.var(1)));B=Builder(2);Q=B.finish(B.add(B.var(1),B.var(0)));ensure(paired_shape_bound(P,Q) is None);tick('aligned_route_breaker')
    # Bench: real LP discovery followed by exact checks, no expansion.
    bench=[]
    for n in (8,32,128,256):
        Q,alpha=balanced(n);times=[];checks=[]
        for _ in range(3):
            start=time.perf_counter();r=discover(Q,alpha);times.append(time.perf_counter()-start);ensure(r is not None);start=time.perf_counter();z=check(Q,alpha,r);checks.append(time.perf_counter()-start);ensure(z['delta']==1)
        import statistics
        bench.append({'n':n,'gates':len(Q.gates),'dimension':Q.d,'implicit_terms':str(2**n),'discovery_median_seconds':statistics.median(times),'exact_recheck_median_seconds':statistics.median(checks),'rate':str(z['delta'])})
        if n in (8,32,128):certs.append((Q,alpha,z['delta']))
        K=constant_certificate(Q,alpha,1,r['masses'],r['edges'],[0]*Q.d,32);ensure(K==(n,n));bench[-1]['optimal_log2_constant']=-n;tick('sharp_exponential_constants')
        if n in (8,128,256):artifacts.append({'name':f'balanced_{n}','type':'rate','source':serialize(Q),'alpha':alpha,'certificate':r,'expected':z})
    # SMT: universally quantified local arithmetic implications and fixed-source
    # global support inequalities. No pointwise sampling in these checks.
    formal=ROOT/'formal';formal.mkdir(exist_ok=True)
    for name,script in LOCAL.items():
        out=run_smt(script);ensure(out=='unsat',(name,out));(formal/(name+'.smt2')).write_text(script+'\n');smt.append({'name':name,'result':out});tick('smt_local_universal_checks')
    for i,(Q,alpha,delta) in enumerate(certs):
        script=rate_smt(Q,alpha,delta);out=run_smt(script);ensure(out=='unsat',(i,out));name=f'global_rate_{i:02d}';(formal/(name+'.smt2')).write_text(script);smt.append({'name':name,'result':out,'gates':len(Q.gates),'dimension':Q.d,'delta':str(delta)});tick('smt_fixed_source_universal_checks')
    data=plain(artifacts);ensure(replay(data)==len(data));tick('serialized_exact_certificate_replays',len(data));(ROOT/'evidence'/'certificates.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    results.update(counts=counts,benchmarks=bench,smt=smt,environment={'python':sys.version,'platform':platform.platform()},status='PASS')
    (ROOT/'evidence'/'results.json').write_text(json.dumps(results,indent=2)+'\n');print(json.dumps(results,indent=2))
if __name__=='__main__':main()
