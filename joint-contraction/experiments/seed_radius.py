"""Exact finite checks for seed-radius.md. Python 3, no packages."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]


def packet_law():
    # Four prefix levels, repeated symbols, unequal padding between branches.
    completed, real = Counter(), Counter()
    for m in range(3):
        for z in product(range(2), repeat=4):
            x,y = [],[]
            for i,t in enumerate(z):
                a = (m + sum(z[:i])) % 2
                pair = (a,a if i == m and m else 1-a)
                x.append(pair[t])
                y.append(pair[1-t])
            k = (tuple(x),tuple(y))
            completed[k] += 1
            if (3*z[0]+z[1]+5*z[2]+z[3]+m)%5:
                real[k] += 1
    return completed, real


def sub(word,S):
    return tuple(word[i] for i in S)


def test_transport():
    completed, real = packet_law()
    I = tuple(range(4))
    checks = Counter()
    @lru_cache(None)
    def predictor(side,S,i):
        own, other = Counter(), Counter()
        prefix = tuple(j for j in S if j<i)
        for w,m in completed.items():
            h = sub(w[side],prefix)
            own[h,w[side][i]] += m
            other[h,w[1-side][i]] += m
        assert own == other
        checks["flip"] += 1
        return {h: tuple(F(own[h,t],2*(own[h,0]+own[h,1]))+F(1,4)
                         if own[h,0]+own[h,1] else F(1,2) for t in (0,1))
                for h in product(range(2),repeat=len(prefix))}

    @lru_cache(None)
    def kernel(side,S,T):
        table = {}
        for x in product(range(2),repeat=len(S)):
            row = {}
            for y in product(range(2),repeat=len(T)):
                row[y] = prod(predictor(side,S,i)[x[:S.index(i)]][t] for i,t in zip(T,y))
            assert sum(row.values())==1
            table[x] = row
        return table

    # Verify the bounded loss step (8) in multiplicative form with actual
    # marginal mismatch rather than the upper bound from Pinsker.
    for side in (0,1):
        for keep in product((0,1),repeat=4):
            S = tuple(i for i in I if keep[i])
            table = kernel(side,S,S)
            actual = Counter()
            own = F(1)
            neighbor = F(1)
            mismatch = 0
            for w,m in real.items():
                x,y = sub(w[side],S),sub(w[1-side],S)
                actual[x] += m
                own *= table[x][x]**m
                neighbor *= table[x][y]**m
            for i in S:
                counts = Counter()
                for w,m in real.items():
                    h = sub(w[side],tuple(j for j in S if j<i))
                    counts[h] += (w[side][i]-w[1-side][i])*m
                mismatch += sum(map(abs,counts.values()))
            # The table predicts using the input prefix in either comparison.
            ml = prod(F(v,real.total())**v for v in actual.values())
            assert own*(F(completed.total(),real.total())*2**len(S))**real.total() >= ml
            assert neighbor*4**mismatch >= own
            checks["smoothed_bound"] += 1
    for depth in product(range(4),repeat=4):
        s0,s1,s2,s3 = [tuple(i for i in I if depth[i]>=j) for j in range(4)]
        k1,k2,k3 = kernel(0,s0,s1),kernel(1,s1,s2),kernel(0,s2,s3)
        for x,first in k1.items():
            k = Counter()
            for a,w in first.items():
                for b,v in k2[a].items():
                    for z,r in k3[b].items():
                        k[z] += w*v*r
                        checks["paths"] += 1
            assert sum(k.values())==1
            for a,w in first.items():
                for b,v in k2[a].items():
                    for z,r in k3[b].items():
                        assert k[z]>=w*v*r
            # Independent terminal and starting words. Nonuniform distribution.
            pi = {z:F(2**sum(z),3**len(z)) for z in k}
            assert sum(pi.values())==1
            assert sum(pi[z]*(k[z]/pi[z]) for z in k)==1
            checks["composed_rows"] += 1
    return dict(real=real.total(), slots=completed.total(), **checks)


def paths():
    # Heawood graph via cyclic difference set, then subdivide. Girth 12.
    adj = {i:[] for i in range(35)}
    for i in range(7):
        for j,s in enumerate((0,1,3)):
            a,b,c = i,7+(i+s)%7,14+3*i+j
            adj[a].append(c)
            adj[b].append(c)
            adj[c].extend((a,b))
    def ball(x,r):
        S = {x}
        for _ in range(r):
            S |= {z for y in S for z in adj[y]}
        return S
    walks = [(i,) for i in range(14)]
    for d in range(1,5):
        walks = [w+(z,) for w in walks for z in adj[w[-1]] if len(w)==1 or w[-2]!=z]
        assert all(w[-1] not in ball(w[0],d-1) for w in walks)
        for j in range(d):
            counter = Counter((w[j],w[j+1]) for w in walks)
            assert len(counter)==42 and len(set(counter.values()))==1
    colors = []
    for w in walks:
        l,r = ball(w[0],1), ball(w[-1],1)
        assert not l&r
        support = l|r
        for group in colors:
            if not group&support:
                group |= support
                break
        else:
            colors.append(support)
    assert sum(map(len,colors))==8*len(walks)
    return dict(walks=len(walks),colors=len(colors),radius=1,d=4)


def mask_test():
    # Check the exponential moment version of (11) by charging each
    # occupied leaf the reciprocal probability of its branching path.
    hist = Counter()
    for mask in range(1,1<<16):
        leaves = [x for x in range(16) if mask>>x&1]
        U = {x:0 for x in leaves}
        for j in range(4):
            pref = {x % (2<<j) for x in leaves}
            for x in leaves:
                U[x] += ((x % (2<<j))^(1<<j)) not in pref
        assert sum(1<<v for v in U.values())==16
        hist[max(U.values())]+=1
    return dict(sorted(hist.items()))


def main():
    src = [Path(__file__).resolve(), ROOT/'paper/seed-radius.md',
           ROOT/'paper/column-bridge.md']
    out = dict(transport=test_transport(),geometry=paths(),mask_hist=mask_test(),sha256={
        p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in src})
    (ROOT/'results/seed_radius.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)


if __name__=='__main__':
    main()
