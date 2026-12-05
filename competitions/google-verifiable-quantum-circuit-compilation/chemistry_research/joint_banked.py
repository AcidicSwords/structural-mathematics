"""Shared mixed-product compiler for exact ANGLE XOR tables.

Pure bank/column functions use the existing Boolean monomial grammar.
One rank-at-most-two mixed matrix is one paid product, broadcast by a
reversible target change of coordinates. No target bit is a nonlinear
control. Absent addresses are deliberately unconstrained.
"""
from dataclasses import dataclass
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "src"))
from receiver_span import packed_span


def parity(x):
    return x.bit_count() & 1


def indices(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def factor(matrix, h, l):
    """Rank-one outer factors of a packed h-by-l matrix, row-major."""
    high, low, pivots = [], [], {}
    for j in range(l):
        c = sum(((matrix >> (i*l+j)) & 1) << i for i in range(h))
        while c:
            p = c.bit_length()-1
            if p not in pivots:
                pivots[p] = len(high)
                high.append(c); low.append(0)
            k = pivots[p]
            low[k] ^= 1 << j
            c ^= high[k]
    return tuple(zip(high, low))


def outer(a, b, l):
    return sum(b << (i*l) for i in indices(a))


def mixed_generators(planes, h, l):
    """Source-generated shared dictionary, including original and pair sums.

    Retain actual rank<=2 generators with provenance. Return the subset used
    by a replayed linear combination for every output. The separate-plane
    dictionary is tried as a fallback, so the product count cannot increase.
    Neither the greedy chart nor the pair pool is a global optimum claim.
    """
    def candidates(rows):
        out = {}
        for m in rows:
            f = factor(m, h, l)
            for k in range(0, len(f), 2):
                part = f[k:k+2]
                v = 0
                for a,b in part:
                    v ^= outer(a,b,l)
                if v:
                    out.setdefault(v, part)
        return out

    def acquire(items):
        chart, keep = packed_span(), []
        for v, f in items:
            if chart.add(v):
                keep.append((v,f))
        directions = [0]*len(keep)
        for j,m in enumerate(planes):
            r, tag = chart.reduce(m)
            if r:
                return None
            for k in indices(tag):
                directions[k] |= 1 << j
        result = tuple((f,d) for (_,f),d in zip(keep,directions) if d)
        for j,m in enumerate(planes):
            v = 0
            for f,d in result:
                if d >> j & 1:
                    for a,b in f:
                        v ^= outer(a,b,l)
            assert v == m
        return result

    base = candidates(planes)
    best = acquire(base.items())
    pool = candidates([*planes, *(a^b for i,a in enumerate(planes) for b in planes[i+1:])])
    # Prefer generators with more membership in separate-plane decompositions.
    freq = {v:0 for v in pool}
    for m in planes:
        for v in candidates([m]):
            freq[v] += 1
    for items in (pool.items(), sorted(pool.items(), key=lambda item: (-freq[item[0]],item[0]))):
        new = acquire(items)
        if new is not None and len(new) < len(best):
            best = new
    return best


@dataclass(frozen=True)
class Plan:
    banks: int
    columns: int
    outputs: int
    pure: tuple
    products: tuple
    independent_products: int


def plan(table, outputs, columns=16, receiver_fiber=False):
    """Packed vector-valued table on an initial interval of addresses."""
    table = list(map(int, table))
    if not table or outputs < 1 or columns < 1 or columns & (columns-1):
        raise ValueError('invalid table shape')
    if any(v < 0 or v >= 1 << outputs for v in table):
        raise ValueError('invalid output word')
    valid = table.copy()
    h = (len(table)+columns-1)//columns
    # Choose a zero-mixed completion outside the valid address interval.
    while len(table) < h*columns:
        j = len(table)%columns
        if j == 0:
            raise AssertionError('unexpected empty bank')
        table.append(table[-j] ^ table[j] ^ table[0] if j < len(table) else 0)
    pure, planes = [], []
    for o in range(outputs):
        a = sum(((table[i*columns]>>o)&1)<<i for i in range(h))
        b = sum((((table[j]^table[0])>>o)&1)<<j for j in range(columns))
        m = sum((((table[i*columns+j]>>o)&1)^((a>>i)&1)^((b>>j)&1))<<(i*columns+j)
                for i in range(h) for j in range(columns))
        pure.append((a,b)); planes.append(m)
    products = mixed_generators(planes,h,columns)
    p = Plan(h,columns,outputs,tuple(pure),products,
             sum((len(factor(m,h,columns))+1)//2 for m in planes))
    if receiver_fiber:
        from rank_tight import improve_plan
        return improve_plan(valid,p)
    return p


def eval_plan(p, address):
    i,j = divmod(address,p.columns)
    result = sum((((a>>i)^(b>>j))&1)<<o for o,(a,b) in enumerate(p.pure))
    for fs,d in p.products:
        if sum(((a>>i)&(b>>j)&1) for a,b in fs)&1:
            result ^= d
    return result


def mobius(truth,size):
    a = [(truth>>i)&1 for i in range(size)]
    for j in range((size-1).bit_length()):
        for i in range(size):
            if i>>j&1:
                a[i] ^= a[i^(1<<j)]
    return [i for i,v in enumerate(a) if v]


def emit(p, selection, targets, free, record=0):
    """Emit native KMX instructions with clean return and exact HMR phases.

    All address monomials are computed once and uncomputed by the standard
    X-basis measurement/conditional-CZ identity. Two clean control wires
    are reused. The caller binds selection/target layout, free wires and a
    disposable record. The result is not a complete host-verified circuit.
    """
    selection,targets,free = list(selection),list(targets),list(free)
    if len(targets)!=p.outputs or len(set(selection+targets+free))!=len(selection+targets+free):
        raise ValueError('invalid disjoint register layout')
    low_bits=(p.columns-1).bit_length(); high_bits=(p.banks-1).bit_length()
    if len(selection)<low_bits+high_bits:
        raise ValueError('selection too short')
    ops,anc=[],[]; available=iter(free)
    def alloc():
        q=next(available,None)
        if q is None: raise ValueError('workspace cap exceeded')
        return q
    def basis(bits,size):
        wires={1<<i:q for i,q in enumerate(bits)}
        for m in range(1,size):
            if m in wires: continue
            b=m&-m; a,c=wires[m^b],wires[b]; q=alloc()
            ops.append(f'CCX q{a} q{c} q{q}'); anc.append((q,a,c)); wires[m]=q
        return wires
    lo=basis(selection[:low_bits],p.columns)
    hi=basis(selection[low_bits:low_bits+high_bits],p.banks)
    u,v=(alloc(),alloc()) if p.products else (None,None)
    def form(a,b,q):
        out=[]; const=0
        for truth,size,wires in ((a,p.banks,hi),(b,p.columns,lo)):
            for m in mobius(truth,size):
                if m: out.append(f'CX q{wires[m]} q{q}')
                else: const^=1
        if const: out.append(f'X q{q}')
        return out
    for q,(a,b) in zip(targets,p.pure): ops.extend(form(a,b,q))
    for fs,d in p.products:
        if len(fs)==1:
            (a,b),=fs; c=e=0
        elif len(fs)==2:
            (a,b),(c,e)=fs
        else: raise ValueError('invalid product rank')
        # (a+e)(c+b) = a*b+c*e + a*c + b*e.
        # Broadcast to arbitrary target contents by conjugating a single CCX.
        qs=[targets[j] for j in indices(d)]; q=qs[0]
        for other in qs: ops.extend(form(a&c,b&e,other))
        controls=form(a,e,u)+form(c,b,v)
        fan=[f'CX q{q} q{t}' for t in qs[1:]]
        ops.extend(controls+fan+[f'CCX q{u} q{v} q{q}']+fan[::-1]+controls[::-1])
    for q,a,b in reversed(anc):
        ops.extend((f'HMR q{q} b{record}',f'CZ q{a} q{b} if b{record}'))
    return ops, {'basis_products':len(anc),'mixed_products':len(p.products),
                 'paid_CCX':len(anc)+len(p.products),'clean_workspace':len(anc)+(2 if p.products else 0)}
