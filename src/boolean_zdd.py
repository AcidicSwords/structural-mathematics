"""Canonical zero-suppressed support DAG for the Boolean GF(2) ring.

Terminals 0 and 1 represent empty support and {empty monomial}; a node
(v,l,h) represents l + x_v*h with all variables below the node > v.
Never enumerate the monomial support for arithmetic, leading terms or counts.
"""
from dataclasses import dataclass
from functools import cache


class Manager:
    def __init__(self, n):
        self.n = n
        self.nodes = [None, None]
        self.unique = {}
        self.add_cache = {}
        self.mul_cache = {}
        self.restrict_cache = {}
        self.count_cache = {0: 0, 1: 1}
        self.lead_cache = {0: None, 1: 0}

    def top(self, a):
        return self.n if a < 2 else self.nodes[a][0]

    def node(self, v, lo, hi):
        if not hi:
            return lo
        assert v < self.top(lo) and v < self.top(hi)
        k = (v, lo, hi)
        if k not in self.unique:
            self.unique[k] = len(self.nodes)
            self.nodes.append(k)
        return self.unique[k]

    def split(self, a, v):
        if self.top(a) == v:
            _, lo, hi = self.nodes[a]
            return lo, hi
        return a, 0

    def add(self, a, b):
        if a == b:
            return 0
        if a == 0 or b == 0:
            return a or b
        k = tuple(sorted((a,b)))
        if k not in self.add_cache:
            v = min(self.top(a), self.top(b))
            l,h = self.split(a,v); r,s = self.split(b,v)
            self.add_cache[k] = self.node(v,self.add(l,r),self.add(h,s))
        return self.add_cache[k]

    def multiply(self, a, b):
        if not a or not b:
            return 0
        if a == b:
            return a  # every element of this Boolean ring is idempotent
        if a == 1 or b == 1:
            return b if a == 1 else a
        k = tuple(sorted((a,b)))
        if k not in self.mul_cache:
            v = min(self.top(a),self.top(b))
            l,h = self.split(a,v); r,s = self.split(b,v)
            low = self.multiply(l,r)
            high = self.add(self.add(self.multiply(l,s),self.multiply(h,r)),self.multiply(h,s))
            self.mul_cache[k] = self.node(v,low,high)
        return self.mul_cache[k]

    def restrict(self, a, v, value):
        if self.top(a) > v:
            return a
        k = (a,v,value)
        if k not in self.restrict_cache:
            t,l,h = self.nodes[a]
            self.restrict_cache[k] = (self.add(l,h) if value else l) if t==v else self.node(
                t,self.restrict(l,v,value),self.restrict(h,v,value))
        return self.restrict_cache[k]

    def count(self, a):
        if a not in self.count_cache:
            _,l,h = self.nodes[a]
            self.count_cache[a] = self.count(l)+self.count(h)
        return self.count_cache[a]

    def leading(self, a):
        if a not in self.lead_cache:
            v,l,h = self.nodes[a]
            p,q = self.leading(l), self.leading(h) | (1<<v)
            self.lead_cache[a] = q if p is None else max((p,q),key=lambda m:(m.bit_count(),m))
        return self.lead_cache[a]

    def contains(self, a, m):
        while a >= 2:
            v,l,h = self.nodes[a]
            if m & ((1<<v)-1):
                return False
            if m & (1<<v):
                a,m = h,m^(1<<v)
            else:
                a = l
        return a == 1 and m == 0

    def value(self, a, bits):
        @cache
        def ev(a):
            if a < 2:
                return a
            v,l,h = self.nodes[a]
            return ev(l) ^ (ev(h) if bits & (1<<v) else 0)
        return ev(a)

    def from_terms(self, terms):
        def build(t):
            if not t:
                return 0
            if t == {0}:
                return 1
            v = min((m&-m).bit_length()-1 for m in t if m)
            b = 1<<v
            return self.node(v,build({m for m in t if not m&b}),build({m^b for m in t if m&b}))
        t = set(terms)
        if any(type(m) is not int or not 0 <= m < 1<<self.n for m in t):
            raise ValueError('monomial outside manager domain')
        return ZPoly(self,build(t))

    def live_nodes(self, rows):
        seen = set()
        pending = [p.root for p in rows]
        while pending:
            a = pending.pop()
            if a < 2 or a in seen:
                continue
            seen.add(a)
            _,l,h = self.nodes[a]
            pending.extend((l,h))
        return len(seen)


@dataclass(frozen=True)
class ZPoly:
    manager: Manager
    root: int

    def __bool__(self):
        return bool(self.root)

    def __contains__(self, mask):
        return self.manager.contains(self.root,mask)

    def __xor__(self, other):
        if not isinstance(other,ZPoly) or self.manager is not other.manager:
            raise ValueError('different polynomial domains')
        return ZPoly(self.manager,self.manager.add(self.root,other.root))

    def multiply(self, other):
        if not isinstance(other,ZPoly) or self.manager is not other.manager:
            raise ValueError('different polynomial domains')
        return ZPoly(self.manager,self.manager.multiply(self.root,other.root))

    def restrict(self, bit, value):
        return ZPoly(self.manager,self.manager.restrict(self.root,bit.bit_length()-1,value))

    def value(self, bits):
        return self.manager.value(self.root,bits)

    def count(self):
        return self.manager.count(self.root)

    def leading(self):
        return self.manager.leading(self.root)
