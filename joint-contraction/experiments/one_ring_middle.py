"""Exact checks of the shared-source cycle construction and rational extraction."""
from pathlib import Path
from itertools import product
from collections import Counter
from random import Random
from fractions import Fraction as Q
from math import prod
from hashlib import sha256
from json import dumps
from overlap_ports import truth

ROOT = Path(__file__).resolve().parents[1]
TEN = [(2,3),(7,8),(6,7),(5,6),(10,1),(3,4),(9,0),(8,9),(1,2),(4,5)]
THREE = [(1,2),(2,0),(3,1)]
I = (1,0,0,1)


def independent_test():
    ans = []
    for t in (0,1):
        sizes = Counter()
        nor, top = [], []
        for x in range(1024):
            y = x + 1024*t
            hit = sum((((y >> a) | (y >> b)) & 1) << i
                      for i,(a,b) in enumerate(TEN))
            if not x & hit:
                sizes[x.bit_count()] += 1
                if x.bit_count() >= 4:
                    top.append(x)
                if x | hit == 1023:
                    nor.append(x)
        assert top == nor == [526]
        ans.append(dict(t=t, sizes=dict(sorted(sizes.items())), maximum=top, nor=nor))
    return ans


def inspect(E, signs):
    n = len(E)
    assert all(i != a and i != b and a != b for i,(a,b) in enumerate(E))
    adj = [[] for _ in E]
    ports, pins = [], 0
    for i,(a,b) in enumerate(E):
        for v,u in ((a,b),(b,a)):
            ports.append(2*v+len(adj[v]))
            adj[v].append((i,u))
    assert sorted(ports) == list(range(2*n))
    for i,s in enumerate(signs):
        if s == -1:
            pins |= 2 << (2*i)
    P,Qp = [-1]*n,[-1]*n
    x, last = 0,-1
    for _ in range(n):
        i,y = next((i,y) for i,y in adj[x] if i != last)
        assert P[i] == -1
        P[i],Qp[i] = x,y
        x,last = y,i
    assert x == 0 and sorted(P) == sorted(Qp) == list(range(n))
    return dict(P=P, Q=Qp, ports=ports, pins=pins)


def construct(phi):
    n = len(phi)
    E = [[6*(i//6)+(i+1)%6,None] for i in range(12*n)]
    signs = [1]*len(E)
    used = Counter()
    match = {}
    for c,clause in enumerate(phi):
        assert len(set(abs(x) for x in clause)) == 3
        signs[6*(n+c)] = -1
        for j,literal in enumerate(clause):
            v = 6*(abs(literal)-1)+(literal < 0)+2*used[literal]
            used[literal] += 1
            assert used[literal] <= 3
            i = 6*(n+c)+2*j
            E[i][1] = v
            match[E[i][0]] = v
    assert all(used[x]+used[-x] == 3 for x in range(1,n+1))
    # Path order is free. Each start needs one incoming read, each
    # end is targeted by a source which still has a free outgoing read.
    ends = set(match.values())
    paths = [(v,match.get(v,v)) for v in range(12*n) if v not in ends]
    assert len(paths) == 9*n
    for j,(_,v) in enumerate(paths):
        i = 6*(v//6)+(v-1)%6
        assert E[i][1] is None
        base = len(E)
        E[i][1] = base
        t = paths[(j+1)%len(paths)][0]
        E.extend([[base+a if a < 10 else t, base+b] for a,b in TEN])
        signs.extend([1]*10)
    assert len(E) == 102*n
    return E,signs


def verify(phi):
    n = len(phi)
    E,signs = construct(phi)
    wiring = inspect(E,signs)
    z = sum(all(any((w >> (abs(a)-1) & 1) == (a > 0) for a in clause) for clause in phi)
            for w in range(1 << n))
    # After the exhaustive local certificate, enumerate all maximum
    # candidates. Evaluate the actual reads using reconstructed P and Q.
    fixed = 0
    for j in range(9*n):
        fixed |= 526 << (12*n+10*j)
    phase = [(21 << (6*i),42 << (6*i)) for i in range(2*n)]
    routed = list(zip(wiring['P'],wiring['Q']))
    assert all(set(e) == set(pair) for e,pair in zip(E,routed))
    neg = sum(1 << i for i,s in enumerate(signs) if s < 0)
    signed, accepted = 0, 0
    # Decompose the NOR test into disjoint owners. Each variable or
    # clause has all 64 local words available before propagation.
    for i in range(2*n):
        for lit in range(8 if i >= n else 1):
            valid = []
            for x in range(64):
                y = sum((((x >> ((k+1)%6)) & 1) |
                        (0 if k % 2 else (lit >> (k//2) & 1))) << k for k in range(6))
                if x == 63 ^ y:
                    valid.append(x)
            assert valid == ([21,42] if lit == 0 else [42])
    for combo in product(*phase):
        x = fixed | sum(combo)
        if any((x >> i & 1) and ((x >> a | x >> b) & 1)
               for i,(a,b) in enumerate(routed[:12*n])):
            continue
        hit = sum(((x >> a | x >> b) & 1) << i for i,(a,b) in enumerate(routed))
        assert not x & hit and (x | hit) == (1 << len(E))-1 and x.bit_count() == 42*n
        signed += (-2)**x.bit_count()*(-1)**(hit.bit_count()+(x & neg).bit_count())
        accepted += 1
    assert signed == z << (42*n)
    return dict(phi=phi, n=n, variables=3*len(E), selected=42*n, truth=z, coefficient=signed,
                unsigned_phase_count=accepted, **wiring)


def multiply(a,b):
    return tuple(sum(a[2*i+k]*b[2*k+j] for k in (0,1)) for i,j in product(range(2),repeat=2))


def inv(a):
    x,y,z,w = a
    return tuple(Q(t,x*w-y*z) for t in (w,-y,-z,x))


def row(x,y,z,s):
    return ((5,-1),(-2*s,0))[x][y|z]


def letter(s):
    return tuple(sum(row(i,j,k,1)*row(j,k,i,s[1])*row(k,t,j,s[2])
                     for j,k in product((0,1),repeat=2)) for i,t in product((0,1),repeat=2))


SIGNS = [(1,1,1),(1,-1,1),(1,1,-1)]
LETTERS = [letter(s) for s in SIGNS]


def identity():
    a,b,c = LETTERS
    u,v = multiply(b,inv(a)),multiply(c,inv(a))
    d = multiply(multiply(u,v),multiply(inv(u),inv(v)))
    assert d == (1,Q(-4,7),0,1)
    t = I
    for _ in range(196):
        t = multiply(t,d)
    r = multiply(multiply(a,t),inv(a))
    assert t == (1,-112,0,1) and r == (4841,-58564,400,-4839)
    return dict(letters=LETTERS,T=list(map(int,t)),R=list(map(int,r)))


def powers(d,k=4):
    if k == 1:
        yield (d,)
        return
    for i in range(d+1):
        for tail in powers(d-i,k-1):
            yield (i,)+tail


def table(d):
    p = 1000003
    mon = list(powers(d))
    basis, data, progress = {}, [], []
    for l in range(13):
        for word in product(range(3),repeat=l):
            m = I
            for j in word:
                m = multiply(m,LETTERS[j])
            exact = [prod(x**b for x,b in zip(m,a)) for a in mon]
            v = [x%p for x in exact]
            for i,t in enumerate(v):
                if not t:
                    continue
                if i not in basis:
                    inv_t = pow(t,-1,p)
                    basis[i] = [x*inv_t%p for x in v]
                    data.append((word,exact))
                    break
                v[:] = [(x-t*y)%p for x,y in zip(v,basis[i])]
            if len(data) == len(mon):
                break
        progress.append(len(data))
        if len(data) == len(mon):
            return mon,data,progress
    raise AssertionError(d)


def splice(E, signs, chosen):
    E = [list(e) for e in E]
    signs = list(signs)
    for i,j,word in chosen:
        t = E[i][j]
        for a in reversed(word):
            k = len(E)
            E.extend([[k+1,k+2],[k+2,k],[t,k+1]])
            signs.extend(SIGNS[a])
            t = k
        E[i][j] = t
    return E,signs


def interpolate(d):
    mon,data,progress = table(d)
    # One directed triangle with both orientations, hence a single
    # shared-source cycle. Use one incoming arc per distinct target.
    E = [(1,2),(2,0),(0,1)]
    signs = [1,-1,1]
    equations = []
    for word,coeffs in data:
        H,g = splice(E,signs,[(i,0,word) for i in range(d)])
        physical = inspect(H,g)
        # Enumerate the actual expanded scalar without assuming any
        # decomposition of the inserted words. Use assignment truth as
        # an independent check on the short queries.
        total = 0
        def branch(i,x):
            if i == len(H):
                return prod(row(x>>j&1,x>>a&1,x>>b&1,g[j]) for j,(a,b) in enumerate(H))
            if x & masks[i]:
                return branch(i+1,x)
            return branch(i+1,x)+branch(i+1,x | 1<<i)
        masks = [0]*len(H)
        for i,(a,b) in enumerate(H):
            for j in (a,b):
                masks[i] |= 1 << j
                masks[j] |= 1 << i
        total = branch(0,0)
        if len(H) <= 6:
            assert total == truth(len(H),physical['ports'],physical['pins'])
        equations.append(list(map(Q,coeffs+[total])))
    for i in range(len(mon)):
        j = next(j for j in range(i,len(mon)) if equations[j][i])
        equations[i],equations[j] = equations[j],equations[i]
        pivot = equations[i][i]
        equations[i] = [x/pivot for x in equations[i]]
        for j in range(len(mon)):
            if j != i:
                v = equations[j][i]
                equations[j] = [x-v*y for x,y in zip(equations[j],equations[i])]
    direct, extracted = [0]*(d+1), [0]*(d+1)
    for x in product((0,1),repeat=3):
        direct[sum(x[E[i][0]] for i in range(d))] += prod(row(x[i],x[a],x[b],signs[i]) for i,(a,b) in enumerate(E))
    for a,eq in zip(mon,equations):
        if not a[1] and not a[2]:
            extracted[a[3]] += eq[-1]
    assert direct == extracted
    return dict(d=d, ranks=progress, diagonal=direct, words=[''.join('ABC'[j] for j in w) for w,_ in data])


if __name__ == '__main__':
    assert __debug__
    checks = independent_test()
    matrices = identity()
    inputs = [[[1,2,3],[1,-2,-3],[-1,2,-3]], [[1,2,3]]*3]
    rng = Random(20261218)
    for n in (4,5,6):
        inputs.append([[(1+(i+j)%n)*rng.choice((-1,1)) for j in range(3)] for i in range(n)])
    inputs.append([[1,2,3]]*3+[[4,5,6]]*3)
    runs = [verify(phi) for phi in inputs]
    print([(r['n'],r['truth'],r['unsigned_phase_count']) for r in runs],flush=True)
    interp = [interpolate(d) for d in range(1,4)]
    print(interp,flush=True)
    ranks = [table(d)[2] for d in range(4,10)]
    print(ranks)
    hashes = {p:sha256((ROOT/'experiments'/p).read_bytes()).hexdigest()
              for p in ('one_ring_middle.py','overlap_ports.py','overlap_blocks.py','twist_blocks.py')}
    data = dict(connector=checks, matrices=matrices, cases=runs, interpolation=interp,
                ranks_4_to_9_mod_1000003=ranks, source=hashes)
    (ROOT/'results/one_ring_middle.json').write_text(dumps(data,indent=2)+'\n',encoding='utf8')
