"""Integer certificates for Sections 6-8 of signed-balance.md."""
from collections import Counter
from itertools import product
from hashlib import sha256
from math import comb, prod
from pathlib import Path
import json
from joint_scalar import channel, residue

ROOT = Path(__file__).resolve().parents[1]
MOD = 1 << 112


def check_intervals():
    intervals = [(a,b) for a in range(4) for b in range(a+1,5)]
    hits = [sum(1 << j for j,(a,b) in enumerate(intervals)
                if any(mask >> i & 1 for i in range(a,b))) for mask in range(16)]
    loads = [sorted(((mask & hits[1<<i]).bit_count() for i in range(4)),reverse=True)
             for mask in range(1024)]
    count = 0
    for mask in range(1024):
        subsets = [0]
        sub = mask
        while sub:
            subsets.append(sub)
            sub = (sub-1) & mask
        for b,c in product(range(5),(1,2)):
            cost = min((mask ^ x).bit_count()+c*sum(loads[x][:b]) for x in subsets)
            dual = max((mask & h).bit_count() for i,h in enumerate(hits) if i.bit_count() <= b*c)
            assert cost == dual
            count += 1
    return count


def check_signs():
    data = {}
    for m in range(3,8):
        n = 2*m
        # Each phase selects exactly one row per matching transposition.
        hist = Counter()
        for q in range(1<<n):
            # Direct enumeration of stationary pin consistency.
            valid = 0
            for phase in range(1<<m):
                if all(((q >> ((2*k+(phase>>k&1)+2)%n)) & 1)
                       == (((phase>>k)^(phase>>((k+1)%m)))&1) for k in range(m)):
                    valid += 1
            hist[valid] += 1
        assert hist == {0:1<<(m-1), 1:(1<<n)-(1<<m), 2:1<<(m-1)}
        data[m] = dict(sorted(hist.items()))
    return data


def wiring(g,m):
    sites = list(product(range(g),range(m),range(2),range(g)))
    ids = {x:i for i,x in enumerate(sites)}
    tau = []
    pi = []
    lists = {}
    for i,(A,t,h,j) in enumerate(sites):
        B = (A+j-1)%g
        tau.append(A*2*m*g+(i+1)%(2*m*g))
        pi.append(ids[B,t,h,j^1] if j<g-1 else ids[B,t,1-h,j])
        if A != B:
            lists.setdefault((A,B),[]).append(i)
        assert len({i,pi[-1],tau[-1]}) == 3
    assert sorted(pi) == sorted(tau) == list(range(len(pi)))
    return sites,pi,tau,lists


def pins(tau,s):
    X = [None]*len(s)
    for i,r in enumerate(s):
        if r:
            assert not s[tau[i]]
            X[i],X[tau[i]] = 0,1
    return X


def getword(sites,patterns):
    return [(j%2) ^ (h & (1-patterns[A][t])) for A,t,h,j in sites]


def synchronized(g,m):
    sites,pi,tau,lists = wiring(g,m)
    totals = Counter()
    images = {pair:set() for pair in lists}
    for words in product(list(product(range(2),repeat=m)),repeat=g):
        s = getword(sites,words)
        X = pins(tau,s)
        assert X.count(None) == 2*sum(map(sum,words))
        for i,v in enumerate(s):
            if v:
                if X[pi[i]] == 0:
                    break
                X[pi[i]] = 1
        else:
            assert len(set(words)) == 1
            assert X == [1-x for x in s]
            p = sum(words[0])
            totals[p] += 1
            for pair,rows in lists.items():
                a = tuple(s[i] for i in rows)
                assert sum(i==j for i,j in zip(a,a[1:])) == 2*p-words[0][-1]
                if p == m//2:
                    images[pair].add(a)
    assert totals == {p:comb(m,p) for p in range(m+1)}
    assert all(len(x)==totals[m//2] for x in images.values())
    return dict(g=g,m=m,examined=1<<(g*m),totals=dict(sorted(totals.items())),
                images_per_pair=totals[m//2],pairs=len(lists))


def dense(g,m):
    sites,pi,tau,lists = wiring(g,m)
    for i,j in enumerate(pi):
        if sites[i][0]==sites[j][0]:
            lists.setdefault((sites[i][0],sites[j][0]),[]).append(i)
    kernel = channel(8,1,1)
    W = {i:{pi[j]:residue(kernel[a][b],MOD) for b,j in enumerate(rows)}
         for rows in lists.values() for a,i in enumerate(rows)}
    assert all(all(row.values()) for row in W.values())
    totals = Counter()
    samples = 0
    direct_words = 0
    survivors = Counter()
    witness = None
    for words in product(list(product(range(2),repeat=m)),repeat=g):
        s = getword(sites,words)
        X = pins(tau,s)
        # An unselected 0 to 1 transition kills the contribution at baseline one.
        free = [j for j,x in enumerate(X) if x is None]
        rows = [i for i,x in enumerate(s) if x]
        direct = 0
        crosscheck = m == 1 or len(free) <= 4 or all(sum(w)==1 for w in words)
        direct_words += int(crosscheck)
        for a in (product((0,1),repeat=len(free)) if crosscheck else ()):
            for j,v in zip(free,a):
                X[j] = v
            if all(s[i] or X[i] or not X[k] for i,k in enumerate(tau)):
                direct += prod(sum(w*X[j] for j,w in W[i].items()) for i in rows)
                samples += 1
        # For these particular words every free site precedes a selected row.
        # Its predecessor is a pinned 1, so no baseline factor couples it.
        X = pins(tau,s)
        for j in free:
            assert X[tau[j]] == 0 and X[tau.index(j)] == 1
        total = 1
        for packet in lists.values():
            choices = [pi[i] for i in packet if X[pi[i]] is None]
            part = 0
            for a in product((0,1),repeat=len(choices)):
                for j,v in zip(choices,a):
                    X[j] = v
                part += prod(sum(w*X[j] for j,w in W[i].items()) for i in packet if s[i])
            total = total * part % MOD
        if crosscheck:
            assert direct % MOD == total
        kind = 'synchronized' if len(set(words))==1 else 'other'
        totals[kind] += total
        if total:
            survivors[kind] += 1
            if kind=='other' and witness is None and crosscheck:
                witness = dict(patterns=words,weight=total)
    assert (m==1) == (survivors['other']==0)
    if m==2:
        assert witness and totals['other']%MOD, (survivors, totals['other']%MOD)
    return dict(g=g,m=m,T=17,mod=MOD,samples=samples,direct_words=direct_words,
                survivors=survivors,witness=witness,
                residues={k:v%MOD for k,v in totals.items()})


if __name__ == '__main__':
    assert __debug__
    out = dict(intervals=check_intervals(),signs=check_signs(),
               words=[synchronized(5,2),synchronized(5,3),synchronized(7,2)],
               dense=[dense(5,1),dense(5,2)])
    out['hashes'] = {k:sha256((ROOT/'experiments'/(k+'.py')).read_bytes()).hexdigest()
                     for k in ('destination_lists','joint_scalar')}
    print(out)
    (ROOT/'results/destination_lists.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
