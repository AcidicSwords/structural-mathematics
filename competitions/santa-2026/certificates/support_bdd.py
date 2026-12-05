"""Exact least-fixed-point helper support functions, not circular recipe choices."""
from collections import defaultdict
from functools import lru_cache

class ResourceLimit(Exception):pass
class BDD:
    def __init__(self,n,cap=500000):
        self.n=n;self.cap=cap;self.nodes=[(n,0,0),(n,1,1)];self.unique={};self.cache={}
    def node(self,i,l,h):
        if l==h:return l
        k=(i,l,h)
        if k not in self.unique:
            if len(self.nodes)>=self.cap:raise ResourceLimit('BDD node cap')
            self.unique[k]=len(self.nodes);self.nodes.append(k)
        return self.unique[k]
    def var(self,i):return self.node(i,0,1)
    def apply(self,op,a,b):
        if a==b:return a
        if a>b:a,b=b,a
        if op=='and':
            if a==0:return 0
            if a==1:return b
        else:
            if a==0:return b
            if a==1:return 1
        k=(op,a,b)
        if k not in self.cache:
            x,l,h=self.nodes[a];y,p,q=self.nodes[b];v=min(x,y)
            if x!=v:l=h=a
            if y!=v:p=q=b
            self.cache[k]=self.node(v,self.apply(op,l,p),self.apply(op,h,q))
        return self.cache[k]
    def minimum(self,root):
        inf=self.n+1
        @lru_cache(None)
        def cost(a):
            if a<2:return inf if a==0 else 0
            i,l,h=self.nodes[a]
            return min(cost(l),1+cost(h))
        if cost(root)>=inf:return None
        out=[];a=root
        while a>=2:
            i,l,h=self.nodes[a]
            if cost(l)<=1+cost(h):a=l
            else:out.append(i);a=h
        return cost(root),out
    def evaluate(self,root,selected):
        while root>=2:
            i,l,h=self.nodes[root];root=h if i in selected else l
        return bool(root)

def mandatory_vertices(starts,targets,recipes):
    """Every variable's deletion in a single bit-parallel reachability replay."""
    V=sorted(recipes);allbits=(1<<len(V))-1
    B={s:allbits for s in starts};B.update({v:0 for v in V});mask={v:allbits^(1<<i) for i,v in enumerate(V)}
    while True:
        change=False
        for v in V:
            x=B[v]
            for _,a,b in recipes[v]:x|=B[a]&B[b]&mask[v]
            if x!=B[v]:B[v]=x;change=True
        if not change:break
    ok=allbits
    for t in targets:ok&=B[t]
    return {v for i,v in enumerate(V) if not(ok>>i&1)}

def acquire(starts,targets,recipes,order=None,node_cap=500000,verbose=False,prefer=(),state_cap=200000):
    """Compute the least fixed point of exact reachability functions.
    All values in recipes have unit cost; starts are free. Returns actual
    minimum support on the supplied grammar, not the physical register optimum.
    """
    S=set(starts);T=set(targets);V=set(recipes);mandatory=mandatory_vertices(S,T,recipes)
    variables=[v for v in (order or sorted(V)) if v in V-mandatory]
    if len(variables)!=len(V-mandatory) or set(variables)!=V-mandatory:raise ValueError('bad variable order')
    mgr=BDD(len(variables),node_cap);allow={v:mgr.var(i) for i,v in enumerate(variables)}
    allow.update({v:1 for v in mandatory});F={s:1 for s in S};F.update({v:0 for v in V})
    scan=list(order or sorted(V));rounds=0
    while True:
        change=False
        for v in scan:
            if v not in V:continue
            root=F[v]
            for _,a,b in recipes[v]:
                if not F[a] or not F[b]:continue
                q=mgr.apply('and',F[a],F[b]);q=mgr.apply('and',q,allow[v]);root=mgr.apply('or',root,q)
                if root==allow[v]:break
            if root!=F[v]:F[v]=root;change=True
        rounds+=1
        if verbose:print('round',rounds,'nodes',len(mgr.nodes),'mandatory',len(mandatory),flush=True)
        if not change:break
        if rounds>len(V)+1:raise AssertionError('fixed point did not stabilize')
    result,stats=joint_minimum(mgr,[F[t] for t in sorted(T)],state_cap=state_cap,preferred=sum(1<<i for i,v in enumerate(variables) if v in prefer))
    if result is None:return None,(rounds,len(mgr.nodes),len(mandatory),stats),mgr,F,variables
    cost,mask=result;support=mandatory|{v for i,v in enumerate(variables) if mask>>i&1}
    assert all(mgr.evaluate(F[t],{i for i in range(len(variables)) if mask>>i&1}) for t in T)
    return support,(rounds,len(mgr.nodes),len(mandatory),stats),mgr,F,variables

def joint_minimum(mgr,roots,state_cap=200000,preferred=0):
    """Optimize a conjunction without materializing its product BDD.
    Factor independent residual coordinate sets at every decision.
    Returns a mask of selected variable coordinates and the exact cost.
    """
    INF=mgr.n+1
    def choose(a,b):
        return min((a,b),key=lambda t:(t[0],-(t[1]&preferred).bit_count(),t[1]))
    @lru_cache(None)
    def support(a):
        if a<2:return 0
        i,l,h=mgr.nodes[a];return (1<<i)|support(l)|support(h)
    @lru_cache(None)
    def single(a):
        if a<2:return (INF,0) if a==0 else (0,0)
        i,l,h=mgr.nodes[a];lc,lm=single(l);hc,hm=single(h)
        return choose((lc,lm),(hc+1,hm|(1<<i)))
    def norm(roots):return tuple(sorted(set(roots)-{1}))
    states=0;factors=0
    @lru_cache(None)
    def solve(rs):
        nonlocal states,factors
        states+=1
        if states>state_cap:raise ResourceLimit('joint residual state cap')
        if not rs:return (0,0)
        if rs[0]==0:return (INF,0)
        if len(rs)==1:return single(rs[0])
        # Disjoint support components compose additively.
        components=[]
        for r in rs:
            m=support(r);rr=[r];keep=[]
            for x,ys in components:
                if x&m:m|=x;rr.extend(ys)
                else:keep.append((x,ys))
            keep.append((m,rr));components=keep
        if len(components)>1:
            factors+=1;c=mask=0
            for _,rr in components:
                z,k=solve(norm(rr));c+=z;mask|=k
            return (c,mask)
        v=min(mgr.nodes[r][0] for r in rs)
        L=norm(mgr.nodes[r][1] if mgr.nodes[r][0]==v else r for r in rs)
        H=norm(mgr.nodes[r][2] if mgr.nodes[r][0]==v else r for r in rs)
        lc,lm=solve(L);hc,hm=solve(H)
        return choose((lc,lm),(hc+1,hm|(1<<v)))
    c,m=solve(norm(roots));return (None if c>=INF else (c,m)),(states,factors)
