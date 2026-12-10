"""Strict-record calculus for the fair odd(3n+/-1) chain. Python >=3.10, stdlib.
All accept/reject checks use integers or rational numbers. No convergence oracle.
"""
from __future__ import annotations
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
import json


def require(ok, marker):
    if not ok:
        raise AssertionError(marker)


def odd(x):
    return x // (x & -x)


def edges(n):
    """Construct from original signs, then classify by actual exponent."""
    require(n > 1 and n & 1, n)
    outcomes = [odd(3*n-1), odd(3*n+1)]
    down, up = sorted(outcomes)
    require(down < n < up and up == (3*n-(1 if n%4 == 1 else -1))//2, n)
    return up, down


def center(n):
    e = 1 if n % 4 == 1 else -1
    return e, ((n-e) & -(n-e)).bit_length()-1


def merge(base, coefficient, row):
    if coefficient:
        for m, p in row.items():
            base[m] = base.get(m, F(0)) + coefficient*p


def records(cap):
    """Add one largest state at a time. Port 1 is death; other exits exceed cap.
    D(x) is expected time to leave the current box or hit 1.
    """
    Fbox, D = {1: {1: F(1)}}, {1: F(0)}
    H, times, returns = {}, {}, {}
    for n in range(3, cap+1, 2):
        up, h = edges(n)
        before = Fbox[h].copy()
        r = before.pop(n, F(0))
        require(0 <= r <= 1 and up not in before, (n, before))
        before[up] = F(1)
        row = {m: p/(2-r) for m, p in before.items()}
        dur = (2 + D[h])/(2-r)
        H[n], times[n], returns[n] = row, dur, r
        require(sum(row.values()) == 1 and 0 < row[1] <= F(1,2), n)
        require(row[up] == 1/(2-r), n)
        for x, old in Fbox.items():
            v = old.pop(n, F(0))
            merge(old, v, row)
            D[x] += v*dur
        Fbox[n], D[n] = row.copy(), dur
        # Independent verification from the two ORIGINAL sign equations, for
        # every internal source, all exit ports together, and the time port.
        for x in range(3, n+1, 2):
            check, elapsed = {}, F(1)
            for sign in [-1,1]:
                y = odd(3*x+sign)
                merge(check, F(1,2), Fbox.get(y, {y:F(1)}))
                elapsed += D.get(y, F(0))/2
            require(Fbox[x] == check and D[x] == elapsed, (n,x))
    return H, times, returns, Fbox


@lru_cache(None)
def gate(k):
    """Frozen first-ascent DP; cut labels (t,A) include both terminal overshoots.
    All multiplicities are counted before dividing by the number of fair words.
    """
    if k < 2:
        raise ValueError(k)
    good, unpaid = {}, {}
    if k == 2:
        return {}, {(0,0): F(1)}
    active, three = {0: 1}, 1
    for t in range(1,k-1):
        three *= 3
        nxt = defaultdict(int)
        for A, count in active.items():
            for increment in (1,2):
                a = A + increment
                if three > (1 << a):
                    out = good
                elif a >= k-2:
                    out = unpaid
                else:
                    nxt[a] += count
                    continue
                label = (t,a)
                out[label] = out.get(label, F(0)) + F(count,1 << t)
        active = nxt
        if not active:
            break
    require(not active and sum(good.values()) + sum(unpaid.values()) == 1, k)
    return good, unpaid


def gate_at(n):
    e, k = center(n)
    def push(labels):
        row = {}
        for (t,A), weight in labels.items():
            y, rem = divmod((n-e)*3**t, 1 << A)
            require(rem == 0, n)
            row[y+e] = row.get(y+e,F(0)) + weight
        return row
    crossed, residual = map(push, gate(k))
    require(all(y > n for y in crossed) and all(1 < y <= n for y in residual), n)
    return crossed, residual


def safe_window(n, x):
    """Integer-only, one-shot interior gate for the old record n."""
    e, k = center(x)
    j, s = n.bit_length()-1, (k-1)//2
    return s if s and j**4*(n-e)*35**s <= (x-e)*36**s else None


def window_at(n,x,s):
    """First frozen ascent above n, not necessarily above x alone."""
    e,k = center(x)
    require(1 <= s <= (k-1)//2, (n,x,s))
    active, passed, power = {0:1}, defaultdict(F), x-e
    for t in range(1,s+1):
        nxt = defaultdict(int)
        power *= 3
        first_nonexit = ((power-1)//(n-e)).bit_length()
        for A,count in active.items():
            for a in (A+1,A+2):
                if a < first_nonexit:
                    z,rem = divmod(power,1<<a)
                    require(not rem and z+e>n, 'old-centered displacement')
                    passed[z+e] += F(count,1<<t)
                else:
                    nxt[a]+=count
        active = nxt
    left = F(sum(active.values()),1<<s)
    require(sum(passed.values())+left == 1,'window normalization')
    require(left*left <= F(n-e,x-e)*F(35,36)**s,'window cost')
    return dict(passed), left


def brute_gate(n):
    """Independent original sign-word traversal. No use of frozen coordinates."""
    _, k = center(n)
    crossed, residual = defaultdict(F), defaultdict(F)
    def walk(x, A, p):
        if x > n:
            crossed[x] += p
        elif A >= k-2:
            residual[x] += p
        else:
            for sign in (-1,1):
                w = 3*x+sign
                walk(odd(w), A+(w & -w).bit_length()-1, p/2)
    walk(n, 0, F(1))
    return dict(crossed), dict(residual)


def check():
    cap = 127
    H, times, ret, box = records(cap)
    # First strict ascent: embed each frozen crossing port into the actual row.
    for n, row in H.items():
        crossed, residual = gate_at(n)
        require(all(row.get(y,0) >= p for y,p in crossed.items()), n)
        require(row[1] <= sum(residual.values()), n)
    sample = {}
    for n in [3,5,7,13,17,27,31,63,65,97,127]:
        sample[n] = {'hazard':str(H[n][1]),'lower_return':str(ret[n]),
            'record_duration':str(times[n]),'gate_mass':str(sum(gate_at(n)[1].values())),
            'absorb_before_exceeding_127':str(box[n][1]),
            'exit_port_count':len(H[n])-1}
    families = 0
    for k in range(2,17):
        for u in (1,3,5):
            for e in (-1,1):
                n = (1 << k)*u + e
                require(center(n) == (e,k) and gate_at(n) == brute_gate(n), (k,u,e))
                families += 1
    # Source family exposing the limitation of the depth-only receiver.
    for r in range(1,81):
        m = (1 << (6*r))+1
        n = (8*m-1)//3
        require(n % 3 == 2 and center(n)==(1,2) and edges(n)[1]==m, r)
        require(3*n+1 == 8*m and center(m)==(1,6*r), r)
        require(n-1 <= 3*(m-1), r)
        window_at(n,m,3*r-1)
    # Large case: verify the integer-only safe cutoff, independent of the
    # finite-box solver; no enumeration of the 2**(6*r) possible lower integers.
    r = 512
    m = (1 << (6*r))+1
    n = (8*m-1)//3
    s = safe_window(n,m)
    require(s == 1535,'large crossing cutoff')
    # The actual universal bound is certified by the rational comparison
    # in safe_window; these numbers are printed only as compact metadata.
    require(center(n)[1] == 2 and edges(n)[1]==m,'old ceiling retained')
    ports, remainder = window_at(n,m,s)
    require(remainder <= F(1,(n.bit_length()-1)**2),'large gate execution')
    require(len(ports) == 897 and edges(n)[0] not in ports, 'large exit labels')
    require(remainder/2 < F(1,3668346092914),'large exact response error')
    tiny = {}
    for k in [2,3,4,5,6,8,16,32,64,128,256,512]:
        good, left = gate(k)
        tiny[k]={'residual':str(sum(left.values())), 'ascent_labels':len(good),
                 'residual_labels':len(left)}
    require(H[17][1] == F(5,23), '17')
    require(sum(gate(5)[1].values()) == F(1,4), '5')
    return {'scope':'finite exact checks only; no universal divergence inferred',
        'box_cap':cap, 'box_sources_verified':sum(range(1,64)),
        'records_checked':len(H),'frozen_vs_original_sign_families':families,
        'shallow_family_checks':80,'sample':sample, 'gate':tiny,
        'large_window':{'r':r,'record_bits':n.bit_length(),'initial_depth':center(n)[1],
                        'child_depth':center(m)[1],'window':s,
                        'row_cost_at_most':str(F(1,2*(n.bit_length()-1)**2)),
                        'high_branch_exit_ports':len(ports),
                        'actual_discarded_fair_mass':str(remainder/2)}}


if __name__ == '__main__':
    from pathlib import Path
    data = check()
    (Path(__file__).resolve().parent/'evidence/record_gate_checks.json').write_text(json.dumps(data,indent=2)+'\n')
    print('PASS: strict records, fair-sign boxes, and large old-ceiling gate')
