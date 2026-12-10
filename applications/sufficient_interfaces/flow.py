"""Exact directed flow and contact tests. Python 3.10+, standard library."""
from collections import defaultdict
from fractions import Fraction as F
import json


def check(ok):
    if not ok:
        raise ValueError("failed identity")


def move(x,s):
    w=3*x+s
    return w//(w&-w)


def box(b):
    """Ordered Schur updates, verified against original two-sign equations."""
    rows={1:{1:F(1)}}
    for n in range(3,b+1,2):
        u,h=sorted([move(n,-1),move(n,1)],reverse=True)
        v=dict(rows[h])
        denom=2-v.pop(n,F(0))
        check(denom>=1 and u not in v)
        v[u]=F(1)
        v={x:p/denom for x,p in v.items()}
        for old in rows.values():
            p=old.pop(n,0)
            if p:
                for y,w in v.items():
                    old[y]=old.get(y,0)+p*w
        rows[n]=v
    for x in range(3,b+1,2):
        t=defaultdict(F)
        for s in (-1,1):
            y=move(x,s)
            for a,p in rows.get(y,{y:F(1)}).items():
                t[a]+=p/2
        check(t==rows[x] and sum(t.values())==1)
    return rows


def layer(a,T):
    p={x:sum(T[x].values()) for x in a}
    check(all(0<t<1 for t in p.values()))
    c={(x,y):a[x]*v for x in a for y,v in T[x].items()}
    b=defaultdict(F)
    for (x,y),v in c.items():
        b[y]+=v
    K={x:{y:t/p[x] for y,t in T[x].items()} for x in a}
    g={x:a[x]*p[x]/(1-p[x]) for x in a}
    G=sum(g.values())
    d={x:v/G for x,v in g.items()}
    return dict(a=a,T=T,p=p,c=c,b=dict(b),K=K,g=g,G=G,d=d)


def avg(p,v):
    return sum(t*v[x] for x,t in p.items())


def var(p,v):
    m=avg(p,v)
    return sum(t*(v[x]-m)**2 for x,t in p.items())


def pull(M,f):
    return {x:avg(row,f) for x,row in M.items()}


def moment(L,M,f):
    check(L['b']==M['a'])
    kf=pull(L['K'],f)
    delta=avg(M['d'],f)-avg(L['d'],kf)
    den=M['G']*var(M['d'],f)+L['G']*var(L['d'],kf)
    den+=sum(c*(f[y]-kf[x])**2 for (x,y),c in L['c'].items())
    check(den>0 or delta==0)
    return delta,den


def defect(L,M,f):
    delta,den=moment(L,M,f)
    return delta**2/den if den>0 else F(0)


def best_probe(L,M):
    """Polarize the variance on indicator vectors, solve Bf=m including nullspace."""
    pts=list(M['a'])
    n=len(pts)
    def at(i,j):
        return moment(L,M,{x:F(k==i)+F(k==j) for k,x in enumerate(pts)})
    m,d=zip(*(at(i,-1) for i in range(n)))
    aug=[[(at(i,j)[1]-d[i]-d[j])/2 for j in range(n)]+[m[i]] for i in range(n)]
    pivots=[]
    for j in range(n):
        p=len(pivots)
        r=next((r for r in range(p,n) if aug[r][j]),None)
        if r is None:
            continue
        aug[p],aug[r]=aug[r],aug[p]
        aug[p]=[x/aug[p][j] for x in aug[p]]
        for r in range(n):
            if r!=p and aug[r][j]:
                aug[r]=[x-aug[r][j]*y for x,y in zip(aug[r],aug[p])]
        pivots.append(j)
    f={x:F(0) for x in pts}
    for r,j in enumerate(pivots):
        f[pts[j]]=aug[r][-1]
    v,w=moment(L,M,f)
    check(v==w and all(not row[-1] for row in aug[len(pivots):]))
    for j,y in enumerate(pts):
        bump=dict(f)
        bump[y]+=1
        check(moment(L,M,bump)[1]-w-d[j]==2*m[j])
    return v


def current(layer,J,Q):
    a,p,c,b,K,d,g,G=[layer[k] for k in ('a','p','c','b','K','d','g','G')]
    edge={(x,y):J[x]*Q[x][y] for x,y in c}
    Y=defaultdict(F)
    for (x,y),w in edge.items():
        Y[y]+=w
    check(sum(Y.values())==1)
    energy=sum((edge[x,y]-J[x]*layer['T'][x][y])**2/w for (x,y),w in c.items())
    energy+=sum((1-p[x])*J[x]**2/a[x] for x in a)
    reverse=sum((edge[x,y]-Y[y]*w/b[y])**2/w for (x,y),w in c.items())
    check(energy==reverse+sum(Y[y]**2/b[y] for y in b)-sum(J[x]**2/a[x] for x in a))
    local=1/G+sum((J[x]-d[x])**2/g[x] for x in a)
    local+=sum((edge[x,y]-J[x]*K[x][y])**2/w for (x,y),w in c.items())
    check(local==energy)
    return dict(Y),energy,reverse


def validate(layers):
    b=layers[-1]['b']
    h=[{y:F(1) for y in b}]
    for L in reversed(layers):
        h.append(pull(L['T'],h[-1]))
    h.reverse()
    e=sum(b.values())
    check(avg(layers[0]['a'],h[0])==e)
    total=[]
    for optimal in [False,True]:
        J=layers[0]['a']
        E=R=F(0)
        for i,L in enumerate(layers):
            Q=L['K']
            if optimal:
                Q={x:{y:t*h[i+1][y]/h[i][x] for y,t in row.items()} for x,row in L['T'].items()}
            J,energy,reverse=current(L,J,Q)
            E+=energy
            R+=reverse
        terminal=sum((J[y]-b[y]/e)**2/b[y] for y in b)
        check(E==1/e-1+terminal+R)
        if optimal:
            check(E==1/e-1 and not terminal and not R)
        total.append(E)
    low=sum(1/L['G'] for L in layers)
    probes=[]
    older,newer=F(0),F(0)
    for L,M in zip(layers,layers[1:]):
        probes.append(max(defect(L,M,{y:F(y==z) for y in M['a']}) for z in M['a']))
        best=best_probe(L,M)
        check(best>=probes[-1])
        older,newer=newer,max(newer,older+best)
    extra=max(sum(probes[::2]),sum(probes[1::2]))
    check(extra<=newer and low+newer<=1/e-1)
    return {'survival':e,'full_optimum':total[1],'local_normalization_cost':total[0],
            'independent_floor':low,'disjoint_correction':extra,'sharpened_floor':low+extra,
            'optimized_disjoint_floor':low+newer}


def experiment():
    starts={3:F(1)}
    caps=[3,5,7,11,17,25,37,55,83,125]
    layers=[]
    rec={}
    for b in caps:
        rows=box(b)
        check(max(starts)<=b)
        T={x:{y:t for y,t in rows[x].items() if y!=1} for x in starts}
        L=layer(starts,T)
        starts=L['b']
        check(starts=={y:t for y,t in rows[3].items() if y!=1})
        if b in [37,55]:
            rec[b]={x:t/sum(starts.values()) for x,t in starts.items()}
            if b==55:
                check(T[43]=={65:F(1,2)})
                rec['43_above_55']=T[43]
        layers.append(L)
    check(rec[37]=={43:F(1,2),55:F(1,2)} and rec[55][65]==F(43,115))
    rec['Hall_deficit']=rec[37][43]-rec[55][65]
    rec['mandatory_loss_fraction']=rec['Hall_deficit']/(1-rec[55][65])
    source=validate(layers)
    # An isolated two-lane obstruction. Root survives at rate 1/2, then splits fairly.
    lanes=[layer({2:F(1)},{2:{0:F(1,4),1:F(1,4)}})]
    a=lanes[0]['b']
    for j in range(1,17):
        T={x:{x:(1-F(1,4**j)) if x==j%2 else F(1,2)} for x in a}
        L=layer(a,T)
        lanes.append(L)
        a=L['b']
    model=validate(lanes)
    check(model['sharpened_floor']>model['independent_floor']*100)
    return {'caps':caps,'source_3':source,'incompatible_optima':rec,'alternating_16':model}


if __name__=='__main__':
    print(json.dumps(experiment(),indent=2,default=str))
