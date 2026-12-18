"""Exact small-instance checks of the hierarchical filter in ring-runs.md."""
from math import comb, prod
from pathlib import Path
from itertools import permutations, product
from collections import Counter
from hashlib import sha256
from random import Random
import json

ROOT = Path(__file__).resolve().parents[1]


def turns(x,m):
    return (x & ~((x >> 1) | (x << (m-1)))).bit_count()


def candidates(m,h):
    # Generate by the transition set, avoiding a scan through 2**m.
    from itertools import combinations
    for r in range(h+1):
        for c in combinations(range(m),2*r):
            mask = sum((1 << j)-1 for j in c[::2])
            other = sum((1 << j)-1 for j in c[1::2])
            x = other-mask
            assert turns(x,m) == r
            yield x
            yield ((1 << m)-1)^x


def ring(pi):
    m = len(pi)
    return [(1 << j | 1 << k,1 << j | 1 << k)
            for i,j in enumerate(pi) for k in (i,(i+1)%m)]


def direct(pi,x):
    m = len(pi)
    return prod(((5,-1),(-2,0))[x >> j & 1][(x >> i | x >> ((i+1)%m)) & 1]
                for i,j in enumerate(pi))


def signed(m,x):
    s,r = x.bit_count(), turns(x,m)
    assert m >= 2*s+r
    return (-1)**r * (1 << s) * 5**(m-2*s-r)


def partial(v,k,alternate):
    if alternate:
        return int(v == 0) if v <= k else (-1)**k*comb(v-1,k)
    return sum(comb(v,j) for j in range(min(k,v)+1))


def verify(words,patterns,metadata):
    # Each bit of a row indexes a distinct constraint occurrence.
    bad = [sum(1 << e for e,(mask,goal) in enumerate(patterns) if x & mask == goal)
           for x in words]
    n = len(patterns)
    H = (len(words)-1).bit_length()
    K = H+1
    caps = [n]
    while caps[-1] > 8*K:
        caps.append(3*caps[-1]//4+1)
    g = [0]*len(caps)
    potential_calls = 0
    max_u = [0]*(len(g)-1)
    def passes(i,z):
        ans = int(not (g[-1] & z))
        if ans:
            for j in range(len(g)-2,i-1,-1):
                v = (z & g[j]).bit_count()
                ans *= partial(v,K,True)
        assert ans == int(not (z & g[i]))
        return ans
    def add(level,e):
        nonlocal potential_calls
        bit = 1 << e
        if level == len(g)-1:
            g[level] |= bit
            assert g[level].bit_count() <= caps[level]
            return
        cap = caps[level]
        parent,child = g[level:level+2]
        j = parent.bit_count()
        assert j < cap
        discarded = parent ^ child
        a = 0
        # The algorithm only queries this sum, using the existing
        # child filter and one positive truncated subset expansion.
        for z in bad:
            if z & bit and passes(level+1,z):
                u = (discarded & z).bit_count()
                a += partial(u,K,False)
        potential_calls += 1
        # For verification compare the two full potentials independently.
        denom = (1 << (3*cap//4+cap-j-1))
        sizecost = (1 << (H+child.bit_count())) * 3**(cap-j-1)
        diff = 2*a*denom-sizecost
        keep = diff >= 0
        if j < 3 or j % 17 == 0:
            totals = []
            for k in (0,1):
                L = child | (bit if k else 0)
                psi = sum(1 << ((parent | bit) & z).bit_count() for z in bad if not z & L)
                totals.append(psi*denom + (1 << k)*sizecost)
            assert totals[0]-totals[1] == diff
            assert min(totals) <= (2 << H)*denom
        g[level] |= bit
        if keep:
            add(level+1,e)
        else:
            mx = max(((g[level] & z).bit_count() for z in bad if not g[level+1] & z),default=0)
            assert mx <= K
            max_u[level] = max(max_u[level],mx)
    for e in range(n):
        add(0,e)
    assert g[0] == (1 << n)-1
    cert = []
    for i in reversed(range(len(g)-1)):
        witness = sum(comb((z & g[i]).bit_count(),K+1) for z in bad if passes(i+1,z))
        assert not witness
        cert.append(witness)
    survivors = [x for x,z in zip(words,bad) if passes(0,z)]
    assert survivors == [x for x,z in zip(words,bad) if not z]
    zero_by_level = Counter()
    for z in bad:
        if z:
            last = max(i for i,lst in enumerate(g) if z & lst)
            zero_by_level[last] += 1
    return dict(metadata, candidates=len(words),H=H,K=K,capacities=caps,actual=[w.bit_count() for w in g],
                max_omitted=max_u,levels_hex=[hex(w) for w in g],calls=potential_calls,
                certification=cert,eliminated_at=dict(sorted(zero_by_level.items())),
                survivors=len(survivors)),survivors


def small():
    cases = words = 0
    for m in range(3,9):
        for pi in permutations(range(m)):
            if any(j in (i,(i+1)%m) for i,j in enumerate(pi)):
                continue
            cases += 1
            constraints = ring(pi)
            for x in range(1 << m):
                z = direct(pi,x)
                assert z == (0 if any(x & mask == mask for mask,_ in constraints) else signed(m,x))
                words += 1
    return dict(permutations=cases,words=words)


def dense_instance(m,h):
    # Rotated alternating blocks: a linear-sized interval is allowed.
    pi = [(i+m//2)%m for i in range(m)]
    rec,valid = verify(list(candidates(m,h)),ring(pi),dict(m=m,h=h,pi=pi))
    counts = Counter((x.bit_count(),turns(x,m)) for x in valid)
    assert all(signed(m,x)==direct(pi,x) for x in valid)
    rec['layers'] = [[s,a,f] for (s,a),f in sorted(counts.items())]
    rec['weight'] = sum(signed(m,x) for x in valid)
    return rec


def generic():
    rng = Random(812835)
    m = 96
    words = [sum(((x >> j) & 1) << i for i,j in enumerate([i%5 for i in range(m)]))
             for x in range(32)]
    tests = []
    for _ in range(4):
        p = list(range(m))
        rng.shuffle(p)
        for i,j in zip(p[::2],p[1::2]):
            mask = 1 << i | 1 << j
            target = rng.choice((1 << i,1 << j,mask))
            tests.append((mask,target))
    return verify(words,tests,dict(seed=812835,sites=m))[0]


if __name__ == '__main__':
    assert __debug__
    tiny = small()
    print(tiny,flush=True)
    examples = [dense_instance(24,2),dense_instance(80,1),dense_instance(160,1),generic()]
    print([(v['candidates'],v['actual'],v['max_omitted'],v['survivors']) for v in examples],flush=True)
    out = dict(exhaustive=tiny,examples=examples,source=sha256(Path(__file__).read_bytes()).hexdigest())
    (ROOT/'results/ring_runs.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
