"""Exact finite tests for the Hamiltonian-cycle reductions in cube-residue.md."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, permutations
from math import prod, comb
from random import Random
from pathlib import Path
from hashlib import sha256
import json
from sympy import Matrix
from paired_digits import finite

ROOT = Path(__file__).resolve().parents[1]
U = (2, 3, 4, 5, 1, 0)
W = (2, 3, 4, 1, 0)


def path(p, h):
    n = len(p)
    assert sorted(p) == list(range(n)) and all(x not in (i, i+1) for i,x in enumerate(p))
    out = []
    for d in range(h+1):
        total = 0
        for v in product(range(h+1), repeat=n):
            z, w = d, 1
            for i in range(n):
                y = h-v[p.index(i)]-z
                z = h-y-v[i]
                if min(y,z) < 0:
                    break
                if max(y,z,v[i]) < h:
                    w *= 2
            else:
                if z == d:
                    total += w
        out.append(total)
    return tuple(out)


def wrap(t, n=1):
    for _ in range(n):
        if len(t)==2:
            a,b = t
            t = a+b,a
        else:
            a,b,c = t
            t = a+2*b+c,2*a+2*b,a
    return t


def cat(*ts):
    return tuple(map(prod,zip(*ts)))


def normalize(t):
    return tuple(Q(x,t[0]) for x in t[1:])


def matrix_cycle(p):
    n = len(p)
    return [[int(j==p[i])+int(i==j)+int(j==(i+1)%n) for j in range(n)] for i in range(n)]


def full_check():
    """Join a W and a U path to make a single 22-vertex cycle with 11 chords.
    Use a sparse row occupancy DP independent of all signature formulas."""
    p = W+tuple(x+len(W) for x in U)
    a = matrix_cycle(p)
    assert max(map(max,a)) == 1
    def count(h):
        @lru_cache(None)
        def f(i, rem):
            if i==len(p):
                return int(not any(rem))
            r = [j for j,x in enumerate(a[i]) if x]
            v = 0
            for u in product(range(h+1),repeat=3):
                if sum(u)!=h:
                    continue
                new = list(rem)
                for j,x in zip(r,u):
                    new[j]-=x
                if min(new)>=0:
                    v += (1 if h==max(u) else 2)*f(i+1,tuple(new))
            return v
        return f(0,(h,)*len(p))
    vals = []
    for h in (1,2):
        ans = count(h)
        assert ans == sum(cat(path(U,h),path(W,h)))
        vals.append(ans)
    assert vals[0]%2 and int(Matrix(a).det())%2
    return vals


def sectors():
    rng = Random(841)
    rows = []
    for n in range(1,8):
        for _ in range(4):
            p = rng.sample(range(n),n)
            a = matrix_cycle(p)
            # e is the load on chord i. For each initial cycle load, the rest is forced.
            D = [0]*(n+1)
            total = 0
            for e in product(range(3), repeat=n):
                for d in range(3):
                    z,w = d,1
                    for i in range(n):
                        y = 2-e[p.index(i)]-z
                        z = 2-y-e[i]
                        if min(y,z)<0:
                            break
                        if max(e[i],y,z)==1:
                            w *= 2
                    else:
                        if z==d:
                            total += w
                            if 1 not in e:
                                D[e.count(2)] += w
            per = [0]*(n+1)
            for perm in permutations(range(n)):
                v = [1]
                for i,j in enumerate(perm):
                    c = int(j==i)+int(j==(i+1)%n)
                    f = int(j==p[i])
                    v = [x*c+y*f for x,y in zip(v+[0],[0]+v)]
                per = [x+y for x,y in zip(per,v)]
            assert D == [per[0]+2**n]+per[1:]
            assert total == finite(a)
            rows.append(dict(p=p, D=D, per=per, full=total))
    return rows


def menu(b):
    # Generate the full unscaled simple menu and test the projective rank mod a prime.
    prime = 1000003
    un = [path(U,2)]
    w = path(W,2)
    u = un[0]
    for _ in range((8*b**4).bit_length()):
        un = [z for v in un for z in (wrap(v,3),cat(wrap(v,3),u,u))]
    assert len(set(map(normalize,un)))==len(un)
    dim = comb(b+2,2)
    basis = {}
    chosen = []
    for v in un:
        for r in un:
            vec = cat(w,v,r)
            x,y = normalize(vec)
            X,Y = [int(t.numerator*pow(t.denominator,-1,prime)%prime) for t in (x,y)]
            row = [(pow(X,i,prime)*pow(Y,j,prime))%prime for i in range(b+1) for j in range(b-i+1)]
            for i in range(dim):
                if row[i]:
                    if i in basis:
                        row = [(a-row[i]*c)%prime for a,c in zip(row,basis[i])]
                    else:
                        basis[i] = [a*pow(row[i],-1,prime)%prime for a in row]
                        chosen.append(vec)
                        break
            if len(basis)==dim:
                return dict(b=b, size=len(un), prime=prime, rank=dim, selected=chosen)
    raise AssertionError("test sublist did not achieve full rank")


def signed_layout(weights):
    """Independently build the five-site paths and interpolate away the zero chords."""
    n = len(weights)//3
    k = 5*n
    # Input here has three distinguished parallel edges per left vertex.
    # For n>1 use three permutations, so endpoint order at the right is prescribed.
    orig = [[0]*n for _ in range(n)]
    cycle = [[0]*k for _ in range(k)]
    chords = [None]*k
    for v in range(2*n):
        for j in range(4):
            m = 5*v+j
            cycle[(m+1)//2][m//2] = 1
    for i in range(n):
        for j in range(3):
            r = (i+j)%n
            w = weights[3*i+j]
            orig[i][r] += w
            chords[5*i+j] = (5*r+2+j,w)
        for j in range(2):
            chords[5*i+3+j] = (5*i+j,0)
    assert sorted(j for j,w in chords)==list(range(k))
    def per(a):
        @lru_cache(None)
        def go(i,cols):
            if i==len(a):
                return Q(1)
            return sum(w*go(i+1,cols | (1<<j)) for j,w in enumerate(a[i]) if w and not (cols>>j)&1)
        return go(0,0)
    goal = per(orig)
    value = 0
    for q in range(1,k+2):
        m = [[Q(x,w or q) for x in row] for row,(_,w) in zip(cycle,chords)]
        for i,(j,w) in enumerate(chords):
            m[i][j] += 1
        value += (-1)**(q-1)*comb(k+1,q)*prod(w or q for j,w in chords)*per(m)
    assert value==goal
    return dict(weights=weights,count=int(value))


def run():
    assert __debug__
    paths = [[p,path(p,1),path(p,2)] for p in (U,W)]
    assert [z[1:] for z in paths]==[[(13,9),(1501,1834,385)],[(9,6),(457,556,118)]]
    for p in (U,W):
        for h in (1,2):
            assert path(tuple(len(p)-i for i in reversed(p))+(0,),h) == wrap(path(p,h))
    graphs = sectors()
    menus = [menu(b) for b in (2,3,4,6,8)]
    layouts = [signed_layout(w) for w in [(1,-1,0),(1,1,-1),(0,1,-1,1,-1,1),
                                            (1,-1,0,0,1,-1,-1,1,1)]]
    sources = [Path(__file__),ROOT/'experiments/paired_digits.py',ROOT/'paper/cube-residue.md']
    record = dict(paths=paths, full=full_check(), graphs=graphs, menus=menus, layouts=layouts,
                  hashes={x.name:sha256(x.read_bytes()).hexdigest() for x in sources})
    (ROOT/'results/cube_cycle.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8')
    print(len(graphs),record['full'],[x["rank"] for x in menus],layouts)


if __name__=='__main__':
    run()
