"""Joint arithmetic-coordinate acquisition for Santa.

The candidate grammar comes from actual inverse demands, not a supplied
optimal helper set. Fixed-point support functions share the cost of all
new values across all outputs. Caps limit discovery, never imply infeasibility.
Only a shorter independently replayed physical program replaces an incumbent.
"""
from __future__ import annotations
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from pathlib import Path
import argparse
import csv
import hashlib
import json
import random
from concurrent.futures import ProcessPoolExecutor
from tempfile import TemporaryDirectory

from support_bdd import acquire, ResourceLimit


def value(op, a, b, limit):
    if op == '+': v = a+b
    elif op == '-': v = a-b
    elif op == '*': v = a*b
    elif op == '/' and a%b == 0: v = a//b
    else: return None
    return v if 1 <= v <= limit else None


def results(a, b, limit):
    a,b = sorted((a,b))
    for op,x,y in (('+',a,b),('*',a,b),('-',b,a),('/',b,a)):
        v = value(op,x,y,limit)
        if v is not None: yield v,(op,x,y)


def partners(t, a, limit):
    """All legal one-operation partners of a at the demanded output t."""
    for b,op,x,y in ((t-a,'+',a,t-a),(a-t,'-',a,a-t),
                     (t+a,'-',t+a,a),(t*a,'/',t*a,a)):
        if 1 <= b <= limit: yield b,(op,x,y)
    if t%a == 0: yield t//a,('*',a,t//a)
    if a%t == 0: yield a//t,('/',a,a//t)


def replay(starts, targets, limit, capacity, program):
    if (not 1 <= len(starts) <= capacity <= 48 or limit < 1 or
        any(type(v) is not int or not 1 <= v <= limit for v in (*starts,*targets))):
        raise ValueError('invalid puzzle')
    if len(program)>4096 or len(json.dumps(program,separators=(',',':')).encode())>131072:
        raise ValueError('program size limit')
    slots=list(starts)+[None]*(capacity-len(starts));seen=set(starts);graph={}
    for op,i,j,d in program:
        if any(type(k) is not int or not 0 <= k < capacity for k in (i,j,d)):
            raise ValueError('register index')
        a,b=slots[i],slots[j]
        if a is None or b is None:raise ValueError('undefined operand')
        v=value(op,a,b,limit)
        if v is None:raise ValueError('illegal arithmetic')
        if v not in seen:graph[v]=(op,a,b);seen.add(v)
        slots[d]=v
    if not set(targets)<=seen:raise ValueError('missing target')
    return graph


def needed(graph, targets, stop=()):
    stop=set(stop);seen=set();pending=list(targets)
    while pending:
        v=pending.pop()
        if v in seen or v not in graph:continue
        seen.add(v)
        if v not in stop:pending.extend(graph[v][1:])
    return seen


def prune(graph, targets):
    keep=needed(graph,targets)
    return {v:r for v,r in graph.items() if v in keep}


def ancestors(starts, graph):
    """Exact support of the actual acyclic incumbent derivation."""
    index={v:1<<i for i,v in enumerate(graph)};masks={v:0 for v in starts}
    for v,r in graph.items():masks[v]=index[v]|masks[r[1]]|masks[r[2]]
    return masks,index


def closure(starts, recipes, support, priority):
    """Actual forward witness; merely selecting a cyclic recipe is not enough."""
    live=set(starts);graph={};pending=set(support)-live
    while pending:
        change=False
        for v in sorted(pending,key=lambda x:(priority.get(x,len(priority)),x)):
            choices=[r for r in recipes[v] if set(r[1:])<=live]
            if choices:
                graph[v]=min(choices,key=lambda r:(max(priority.get(x,-1) for x in r[1:]),r))
                live.add(v);pending.remove(v);change=True
        if not change:break
    return live,graph


def source_pool(starts, targets, limit, graph, group_cap=512, path_cap=4, max_helpers=128):
    """Demand-side multioutput discovery. Returns a bounded grammar, not a global bound.

    h is acquired by reversing v=a op h for all incumbent values v and a.
    The joint cut removes the incoming definitions of ALL possible receivers
    of h before estimating deletable support. Then h must have a legal
    one- or two-write derivation from the actual incumbent dictionary.
    """
    graph=prune(graph,targets);D=set(starts)|set(graph);M,I=ancestors(starts,graph);n=len(graph)
    pool={v:{r} for v,r in graph.items()};one=defaultdict(set)
    for a,b in combinations_with_replacement(sorted(D),2):
        for v,r in results(a,b,limit):
            if v not in D:one[v].add(r)
    demands=defaultdict(list)
    for v in graph:
        for a in sorted(D):
            if M[a]&I[v]:continue
            for h,r in partners(v,a,limit):
                if h not in D and h not in (a,v):demands[h].append((v,a,r))
    # Retain individually cost-neutral (or better) one-write charts as
    # coordinate exchanges, not only isolated strict savings.
    single=[];rest_by_v={v:sum(I[x] for x in needed(graph,targets,{v})) for v in graph}
    for h,ds in demands.items():
        if h not in one:continue
        for v,a,r in ds:
            base=rest_by_v[v]|M[a]
            if n-base.bit_count()<1:continue
            for rh in sorted(one[h]):
                mask=M[rh[1]]|M[rh[2]]
                if mask&I[v]:continue
                gain=n-(base|mask).bit_count()-1
                if gain>=0:single.append((gain,1,h,((h,rh),),((v,r),)))
    groups=[]
    for h,ds in demands.items():
        vs={v for v,*_ in ds}
        if len(vs)<2:continue
        gap=n-len(needed(graph,targets,vs))
        if gap>=1:groups.append((gap,len(vs),h,ds))
    groups.sort(key=lambda q:(-q[0],-q[1],q[2]));found=list(single);scanned=0
    for gap,_,h,ds in groups[:group_cap]:
        scanned+=1
        ways=[(M[r[1]]|M[r[2]],((h,r),)) for r in sorted(one.get(h,()))]
        for a in sorted(D):
            for b,r in partners(h,a,limit):
                if b in D or b not in one or b==h:continue
                for rb in sorted(one[b]):ways.append((M[a]|M[rb[1]]|M[rb[2]],((b,rb),(h,r))))
        chart=[]
        for mask,add in ways:
            # This conservative screen uses incumbent dependencies. Actual
            # closure, not this score, is the acceptance authority.
            usable=defaultdict(list)
            for v,a,r in ds:
                if not (mask&I[v]):usable[v].append((a,r))
            if len(usable)<2:continue
            rest=needed(graph,targets,usable);base=sum(I[v] for v in rest)|mask
            if n-base.bit_count()<len(add):continue
            changed=[]
            for v,rr in sorted(usable.items()):
                a,r=min(rr,key=lambda ar:((M[ar[0]]&~base).bit_count(),ar))
                changed.append((v,r));base|=M[a]
            gain=n-base.bit_count()-len(add)
            if gain>=0:chart.append((gain,len(usable),h,add,tuple(changed)))
        chart.sort(key=lambda q:(-q[0],-q[1],q[3],q[4]));found.extend(chart[:path_cap])
    found.sort(key=lambda q:(-q[0],-q[1],q[2],q[3],q[4]))
    selected=set();used=[]
    for item in found:
        new={v for v,r in item[3]}-set(pool)
        if len(selected|new)>max_helpers:continue
        selected|=new;used.append(item)
        for v,r in item[3]:pool.setdefault(v,set()).add(r)
        for v,r in item[4]:pool[v].add(r)
    return pool,used,dict(one_step_values=len(one),demand_groups=len(groups),
                          scanned_groups=scanned,shared_charts=sum(x[1]>1 for x in used),neutral_single_charts=sum(x[1]==1 for x in used),new_values=len(selected))


def order_graph(graph, starts, reference):
    done=set(starts);active=set();order=[]
    def visit(v):
        if v in done:return
        if v in active or v not in graph:raise ValueError('cyclic or missing dependency')
        active.add(v)
        for u in graph[v][1:]:visit(u)
        active.remove(v);done.add(v);order.append(v)
    for v in reference:
        if v in graph:visit(v)
    for v in graph:visit(v)
    return order


def profile(graph, starts, order):
    birth={v:i for i,v in enumerate(order)};birth.update({v:-1 for v in starts})
    last={v:-1 for v in birth}
    for i,v in enumerate(order):
        for u in graph[v][1:]:last[u]=i
    diff=[0]*(len(order)+1)
    for v,j in last.items():
        if birth[v]+1<j:diff[birth[v]+1]+=1;diff[j]-=1
    cur=1;out=[]
    for d in diff[:-1]:cur+=d;out.append(cur)
    return out


def allocate(graph,starts,targets,limit,capacity,order):
    uses=Counter(u for v in order for u in set(graph[v][1:]))
    slots=list(starts)+[None]*(capacity-len(starts));ids={v:i for i,v in enumerate(starts)};program=[]
    for i,v in enumerate(slots):
        if v is not None and ids[v]!=i:slots[i]=None
    for v in order:
        op,a,b=graph[v];i,j=ids[a],ids[b]
        for u in set((a,b)):uses[u]-=1
        for u in list(ids):
            if not uses[u]:slots[ids.pop(u)]=None
        if None not in slots:return None
        d=slots.index(None);slots[d]=v;ids[v]=d;program.append([op,i,j,d])
    replay(starts,targets,limit,capacity,program)
    return program


def schedule(graph,starts,targets,limit,capacity,reference,trials=32):
    """Heuristic topological search, exact final width and physical replay."""
    graph=prune(graph,targets);base=order_graph(graph,starts,reference)
    if max([len(starts),*profile(graph,starts,base)])<=capacity:
        return allocate(graph,starts,targets,limit,capacity,base)
    rng=random.Random(1205);rank={v:i for i,v in enumerate(base)};children=defaultdict(list)
    for v,r in graph.items():
        for a in set(r[1:]):children[a].append(v)
    for k in range(trials):
        deps={v:set(r[1:])-set(starts) for v,r in graph.items()};ready={v for v in graph if not deps[v]}
        uses={v:len(children[v]) for v in set(graph)|set(starts)};order=[]
        pressure=(k%8)/10
        while ready:
            v=min(sorted(ready),key=lambda x:(pressure*(bool(uses[x])-sum(uses[a]==1 for a in set(graph[x][1:])))+rank[x]/max(1,len(graph))+rng.random()*.08,x))
            ready.remove(v);order.append(v)
            for a in set(graph[v][1:]):uses[a]-=1
            for u in children[v]:
                deps[u].remove(v)
                if not deps[u]:ready.add(u)
        if len(order)==len(graph) and max([len(starts),*profile(graph,starts,order)])<=capacity:
            return allocate(graph,starts,targets,limit,capacity,order)
    return None


def coordinate_pass(starts,targets,limit,graph,group_cap=512,node_cap=400000):
    graph=prune(graph,targets);pool,charts,stats=source_pool(starts,targets,limit,graph,group_cap=group_cap)
    rank={v:i for i,v in enumerate(graph)}
    first_use={v:min([rank[w] for w in graph if any(v in r[1:] for r in pool[w])]+[len(rank)]) for v in pool if v not in rank}
    order=sorted(pool,key=lambda v:(rank.get(v,first_use.get(v,len(rank))),v not in rank,v))
    candidates=[graph]
    for _,_,_,add,changed in charts:
        candidate=dict(graph);candidate.update(add);candidate.update(changed);candidate=prune(candidate,targets)
        try:o=order_graph(candidate,starts,graph)
        except (ValueError,RecursionError):continue
        if all(value(*candidate[v],limit)==v for v in o):
            candidates.append({v:candidate[v] for v in o})
    try:
        support,info,_,_,_=acquire(starts,targets,pool,order,node_cap=node_cap,prefer=set(pool)-set(graph))
        stats.update(support_status='COMPLETE_SUPPLIED_GRAMMAR',support_size=None if support is None else len(support),support_statistics=info)
        if support is not None:
            live,g=closure(starts,pool,support,rank)
            if not set(targets)<=live:raise AssertionError('support failed exact replay')
            candidates.append(prune(g,targets))
    except (ResourceLimit,RecursionError):stats.update(support_status='UNKNOWN_RESOURCE_LIMIT')
    # Every proposed graph is an actual source-rooted derivation, irrespective
    # of whether it can yet be scheduled on 48 physical registers.
    candidates.sort(key=lambda g:(len(g),-len(set(g)-set(graph)),tuple(sorted(g))))
    return candidates,stats


def optimize(starts,targets,limit,capacity,incumbent,group_cap=512,node_cap=400000,passes=3,affine_charts=0,multiport_charts=0,slice_states=1000,entry_cap=100000,implicit_iterations=0,implicit_seconds=10,return_cuts=0,return_helpers=3,return_seconds=20,return_merges=0,return_joint=False,receiver_exchange_seconds=0):
    original=replay(starts,targets,limit,capacity,incumbent);graph=prune(original,targets)
    best=incumbent;seen={frozenset(graph)};records=[]
    def attempt(g):
        nonlocal best
        if len(g)>=len(best):return
        try:p=schedule(g,starts,targets,limit,capacity,list(original))
        except (ValueError,RecursionError):return
        if p is not None and len(p)<len(best):best=p
    attempt(graph)
    for i in range(passes):
        candidates,stats=coordinate_pass(starts,targets,limit,graph,group_cap,node_cap)
        stats['pass']=i;stats['best_graph']=len(candidates[0]);records.append(stats)
        for g in candidates[:32]:attempt(g)
        nxt=next((g for g in candidates if len(g)<=len(graph) and frozenset(g) not in seen),None)
        if nxt is None:break
        graph=nxt;seen.add(frozenset(graph))
    affine_stats=None
    if affine_charts:
        from affine_fibers import search
        chart_graph=prune(replay(starts,targets,limit,capacity,best),targets)
        candidate,affine_stats=search(starts,targets,limit,capacity,chart_graph,
                                     chart_cap=affine_charts,node_cap=node_cap)
        if candidate is not None and len(candidate)<len(best):best=candidate
    multiport_stats=None
    if multiport_charts:
        from lattice_fibers import paired_entries, search
        chart_graph=prune(replay(starts,targets,limit,capacity,best),targets)
        candidate,joined=paired_entries(starts,targets,limit,capacity,chart_graph,state_cap=entry_cap)
        if candidate is not None and len(candidate)<len(best):best=candidate
        chart_graph=prune(replay(starts,targets,limit,capacity,best),targets)
        candidate,strata=search(starts,targets,limit,capacity,chart_graph,chart_cap=multiport_charts,state_cap=slice_states)
        if candidate is not None and len(candidate)<len(best):best=candidate
        multiport_stats=dict(joined=joined,strata=strata)
    return_stats=None
    if return_cuts:
        from return_tree import exchange
        chart_graph=prune(replay(starts,targets,limit,capacity,best),targets)
        candidates,return_stats=exchange(starts,targets,limit,chart_graph,
                                         cut_cap=return_cuts,helper_cap=return_helpers,
                                         seconds=return_seconds,node_cap=node_cap,merge_cap=return_merges,joint=return_joint)
        for g in candidates:attempt(g)
    exchange_stats=None
    if receiver_exchange_seconds:
        from neutral_exchange import exchanges
        chart_graph=prune(replay(starts,targets,limit,capacity,best),targets)
        exchange_stats={};tried=0;before=len(best)
        for h,v,g,info in exchanges(starts,targets,[*starts,*chart_graph],limit,
                                    seconds=receiver_exchange_seconds,report=exchange_stats):
            tried+=1;attempt(g)
        exchange_stats.update(physical_candidates=tried,saved=before-len(best))
    implicit_stats=None
    if implicit_iterations:
        from implicit_boundary import solve as solve_boundary, check_regions
        preferred=set(replay(starts,targets,limit,capacity,best))-set(targets)
        implicit_stats=solve_boundary(starts,targets,limit,preferred,
                                      max_iterations=implicit_iterations,
                                      node_cap=node_cap,seconds=implicit_seconds)
        check_regions(starts,targets,limit,implicit_stats)
        if implicit_stats['status']=='OPTIMAL_PERSISTENT':
            attempt(implicit_stats['graph'])
    replay(starts,targets,limit,capacity,best)
    return best,dict(passes=records,affine=affine_stats,multiport=multiport_stats,implicit=implicit_stats,return_tree=return_stats,receiver_exchange=exchange_stats,old=len(incumbent),new=len(best),saved=len(incumbent)-len(best))

def run_job(job):
    row,puzzle,selected,group_cap,node_cap,passes,affine_charts,multiport_charts,slice_states,entry_cap,implicit_iterations,implicit_seconds,return_cuts,return_helpers,return_seconds,return_merges,return_joint,receiver_exchange_seconds=job
    s=json.loads(puzzle['starting_values']);t=json.loads(puzzle['targets'])
    L=int(puzzle['value_limit']);C=int(puzzle['registers']);program=json.loads(row['program'])
    if selected:
        best,stats=optimize(s,t,L,C,program,group_cap,node_cap,passes,affine_charts,multiport_charts,slice_states,entry_cap,implicit_iterations,implicit_seconds,return_cuts,return_helpers,return_seconds,return_merges,return_joint,receiver_exchange_seconds)
    else:
        best=program;replay(s,t,L,C,best);stats=dict(old=len(program),new=len(program),saved=0,passes=[])
    return {'id':row['id'],'program':json.dumps(best,separators=(',',':'))},dict(id=row['id'],**stats)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('puzzles',type=Path);p.add_argument('portfolio',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--group-cap',type=int,default=512);p.add_argument('--node-cap',type=int,default=400000)
    p.add_argument('--passes',type=int,default=3);p.add_argument('--affine-charts',type=int,default=0);p.add_argument('--multiport-charts',type=int,default=0);p.add_argument('--slice-states',type=int,default=1000);p.add_argument('--entry-cap',type=int,default=100000);p.add_argument('--implicit-iterations',type=int,default=0);p.add_argument('--implicit-seconds',type=float,default=10);p.add_argument('--return-cuts',type=int,default=0);p.add_argument('--return-helpers',type=int,default=3);p.add_argument('--return-seconds',type=float,default=20);p.add_argument('--return-merges',type=int,default=0);p.add_argument('--return-joint',action='store_true');p.add_argument('--receiver-exchange-seconds',type=float,default=0);p.add_argument('--workers',type=int,default=1);p.add_argument('--ids',nargs='*')
    a=p.parse_args();receipt=a.output.with_suffix('.json')
    if a.output.suffix.lower()!='.csv' or a.output.exists() or receipt.exists():p.error('choose fresh CSV/JSON paths')
    if min(a.group_cap,a.node_cap,a.passes,a.workers,a.slice_states,a.entry_cap)<1 or min(a.affine_charts,a.multiport_charts,a.implicit_iterations,a.return_cuts,a.return_helpers,a.return_merges)<0 or min(a.implicit_seconds,a.return_seconds)<=0:p.error('budgets and workers must be positive')
    if a.receiver_exchange_seconds<0:p.error('negative exchange budget')
    if a.return_joint and a.return_merges:p.error('--return-joint is unrestricted; omit --return-merges')
    def rows(path):
        with path.open(encoding='utf-8-sig',newline='') as f:return list(csv.DictReader(f))
    def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
    puzzle_hash,parent_hash=digest(a.puzzles),digest(a.portfolio)
    puzzle_rows=rows(a.puzzles);puzzles={r['id']:r for r in puzzle_rows};old=rows(a.portfolio)
    if len(puzzles)!=len(puzzle_rows) or len(old)!=len({r['id'] for r in old}):raise ValueError('duplicate puzzle or portfolio ID')
    expected={k for k in puzzles if k.startswith('scored_')} or set(puzzles)
    if {r['id'] for r in old}!=expected:raise ValueError('portfolio does not cover the input scored rows')
    if a.ids is not None and not set(a.ids)<=expected:raise ValueError('unknown selected ID')
    jobs=[(r,puzzles[r['id']],a.ids is None or r['id'] in a.ids,a.group_cap,a.node_cap,a.passes,a.affine_charts,a.multiport_charts,a.slice_states,a.entry_cap,a.implicit_iterations,a.implicit_seconds,a.return_cuts,a.return_helpers,a.return_seconds,a.return_merges,a.return_joint,a.receiver_exchange_seconds) for r in old]
    records=[];out=[]
    def collect(iterator):
        for row,record in iterator:
            out.append(row);records.append(record);print(record['id'],record['old'],record['new'],record['saved'],flush=True)
    if a.workers==1:collect(map(run_job,jobs))
    else:
        with ProcessPoolExecutor(max_workers=a.workers) as workers:collect(workers.map(run_job,jobs))
    if digest(a.puzzles)!=puzzle_hash or digest(a.portfolio)!=parent_hash:raise ValueError('input changed during run')
    with TemporaryDirectory(dir=a.output.resolve().parent) as tmp:
        pending=Path(tmp)/'candidate.csv';proof=Path(tmp)/'candidate.json'
        with pending.open('x',encoding='utf-8',newline='') as f:
            w=csv.DictWriter(f,fieldnames=['id','program']);w.writeheader();w.writerows(out)
        report=dict(status='INDEPENDENT_PHYSICAL_REPLAY_NOT_ORGANIZER',puzzles_sha256=puzzle_hash,parent_sha256=parent_hash,candidate_sha256=digest(pending),rows=records,old=sum(r['old'] for r in records),new=sum(r['new'] for r in records))
        proof.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
        a.output.hardlink_to(pending)
        try:receipt.hardlink_to(proof)
        except BaseException:a.output.unlink();raise

if __name__=='__main__':main()
