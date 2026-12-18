"""Exact high-degree extraction by row defects. No dependencies outside the project."""
from collections import Counter
from itertools import product, permutations, combinations
from pathlib import Path
from math import comb, prod, gcd
from hashlib import sha256
from random import Random
import json

from loop_precision import G, ROOT, scalar
from boundary_cycles import (eliminate, inverse, ID, mul, determinant, valuations,
                             tensor, block, LA, RA, LB, RB)

A = G[::2]
B = (167,20)
C = [167*y-20*x for x,y in zip(A,G[1::2])]
assert C == [0,1764,-504,0]


def rows(s,r):
    return [(i,a,b) for i,(a,b) in enumerate(zip(s,r))]


def factors(triple):
    a,b,c = triple
    return A[2*a+b]*B[c], c*C[2*a+b]


def direct(s,r):
    n = len(s)
    poly = [0]*(n+1)
    cover = 0
    distance = n
    for x in product(range(2), repeat=n):
        triples = [tuple(x[v] for v in row) for row in rows(s,r)]
        p = [1]
        bad = sum(sum(u)!=2 for u in triples)
        distance = min(distance,bad)
        cover += bad==0
        for u in triples:
            a,b = factors(u)
            assert a+b == 167*G[4*u[0]+2*u[1]+u[2]]
            if b:
                p = [a*v+b*w for v,w in zip(p+[0],[0]+p)]
            else:
                p = [a*v for v in p]
        assert 3*(len(p)-1)+bad <= 2*n
        for j,v in enumerate(p):
            poly[j] += v
    assert sum(poly)==501**n*scalar(s,r)
    if n%3==0:
        assert poly[2*n//3] == (-619872069600)**(n//3)*cover
    return poly,cover,distance


def echelon(s,r):
    # GF(2) row operations with transformation, duplicates cancel by XOR.
    base = {}
    tests = []
    n = len(s)
    for i,(a,b,c) in enumerate(rows(s,r)):
        w = (1<<a)^(1<<b)^(1<<c)
        p = 1<<i
        while w:
            j = w.bit_length()-1
            if j not in base:
                base[j] = w,p
                break
            w ^= base[j][0]
            p ^= base[j][1]
        else:
            tests.append(p)
    free = sorted(set(range(n))-base.keys())
    def generate(rhs):
        if any((t&rhs).bit_count()%2 for t in tests):
            return
        for y in range(1<<len(free)):
            x = sum(((y>>j)&1)<<k for j,k in enumerate(free))
            for j in sorted(base):
                w,p = base[j]
                x |= (((w&x).bit_count()+(p&rhs).bit_count())%2)<<j
            yield x
    return len(free),generate


def extract(s,r,D):
    n = len(s)
    R = rows(s,r)
    nullity,generate = echelon(s,r)
    out = Counter()
    seen = 0
    # The parity of a nondefective x-row is even. Guess only odd rows.
    for l in range(min(D,n)+1):
        for I in combinations(range(n),l):
            for x in generate(sum(1<<i for i in I)):
                seen += 1
                if min(2*(n-x.bit_count()),x.bit_count())*3 < 2*n-D:
                    continue
                triples = [tuple((x>>v)&1 for v in row) for row in R]
                prof = Counter(triples)
                if sum(t for u,t in prof.items() if sum(u)!=2)>D:
                    continue
                a,b = prof[0,1,1], prof[1,0,1]
                if 2*n-3*(a+b)>D:
                    continue
                fixed = prod(factors(t)[0]**k for t,k in prof.items()
                             if t not in [(0,1,1),(1,0,1)])
                for i in range(max(0,(2*n-D+2)//3-b),a+1):
                    w = fixed*comb(a,i)*1764**i*(4855*20)**(a-i)
                    for j in range(max(0,(2*n-D+2)//3-i),b+1):
                        out[i+j] += w*comb(b,j)*(-504)**j*(1595*20)**(b-j)
    if nullity==0:
        assert seen==sum(comb(n,j) for j in range(min(n,D)+1))
    return nullity,seen,dict(out)


def edge_sum(s,r,refs):
    # Select only the shared locations. No direction or value is transmitted.
    n = len(s)
    ans = [0]*(n+1)
    rev = inverse(r)
    slopes = [[u*b-v*a for a,b in zip(A,G[1::2])] for u,v in refs]
    for mask in range(1<<n):
        todo = set(range(n))
        w = 1
        while todo:
            i = min(todo)
            M = ID
            while i in todo:
                todo.remove(i)
                raw = slopes[i] if mask>>i&1 else A
                j = rev[i]
                unary = (0,1) if mask>>j&1 else refs[j]
                M = mul(M,[[unary[a]*raw[2*a+b] for b in range(2)] for a in range(2)])
                i = s[i]
            w *= M[0][0]+M[1][1]
        ans[mask.bit_count()] += w
    return ans


def boundary_check():
    T = [[G[2*i+j//2]*G[2*(i//2+2*(i%2))+j%2] for j in range(4)] for i in range(4)]
    minors = [gcd(*(abs(determinant([[T[i][j] for j in J] for i in I]))
                    for I in combinations(range(4),k) for J in combinations(range(4),k)))
              for k in range(1,5)]
    assert minors==[1,252,23814000,0]
    M = [[1]]
    checks = []
    for a in range(1,5):
        M = tensor(M,T)
        costs = valuations([r[:] for r in M],2*a+1)
        assert Counter(costs)==Counter({2*j:comb(a,j)*2**j for j in range(a+1)})
        checks.append(dict(pairs=a,valuation_histogram=dict(Counter(costs))))
    return dict(table=T,minors=minors,powers=checks)


def closed_check():
    # Start at the two actual six-clause blocks, with the original port convention.
    A0 = block(1, [(0,2,3),(1,4,5)], 50, 63)
    B0 = block(5, [(0,1,2),(5,3,4)], 56, 38)
    assert mul(LA, RA) == [[3*x for x in r] for r in A0]
    assert mul(LB, RB) == [[5*x for x in r] for r in B0]
    def wiring(u,v):
        n = len(u)*4
        s = [i^1 for i in range(n)]
        r = [i^2^((u if i%4<2 else v)[i//4]) for i in range(n)]
        tau = [(i+1)%n for i in range(n)]
        return s,r,tau
    K = [[370794877681,370770377681],[370770377681,370794877681]]
    assert determinant(K)==18168348756369000000 and determinant(K)%128==64
    polys = []
    checks = []
    for a in (1,2):
        signed = [0]*(4*a+1)
        values = []
        for u,v in product(product(range(2),repeat=a),repeat=2):
            s,r,tau = wiring(u,v)
            p = edge_sum(s,r,[B]*(4*a))
            z = eliminate(inverse(s),r,tau,[ID]*(4*a),[ID]*(4*a))
            k = sum(i^j for i,j in zip(u,v))
            assert z==K[0][0]**(a-k)*K[0][1]**k and sum(p)==501**(4*a)*z
            if a==1 and u==(0,):
                polys.append(p)
            for i,x in enumerate(p):
                signed[i] += x*(-1)**k
            values.append(dict(u=u,v=v,P=p,Z=z))
        assert signed[2*a]==(501**4*49000000)**a
        assert not any(signed[:2*a]+signed[2*a+1:])
        checks.append(dict(cells=a,signed=signed,values=values))
    c,l,t = polys[0][:3]
    delta = 501**4*24500000
    assert [x-y for x,y in zip(*polys)]==[0,0,delta,0,0]
    recovered = 0
    for record in checks:
        a = record['cells']
        base = a*t*c**(a-1)+(comb(a,2)*l*l*c**(a-2) if a>=2 else 0)
        for v in record['values']:
            k,rem = divmod(base-v['P'][2],delta*c**(a-1))
            assert rem==0 and 0<=k<=a and K[0][0]**(a-k)*K[0][1]**k==v['Z']
            recovered += 1
    return dict(blocks=[A0,B0],K=K,polynomials=polys,checks=checks,recovered=recovered)


def main():
    rng = Random(1439)
    tests = []
    def check(s,r):
        n = len(s)
        p,c,b = direct(s,r)
        assert edge_sum(s,r,[B]*n)==p
        for j,v in enumerate(p):
            extra = max(0,2*j-n)
            assert v%(2**(2*j+extra)*7**(j+extra))==0
        for h in range(1,n+1):
            assert sum(p[h:])%28**h==0
        refs = [[B,(4855,592),(1595,188)][(i+1)%3] for i in range(n)]
        mixed = edge_sum(s,r,refs)
        assert sum(mixed)*167**n==sum(p)*prod(t[0] for t in refs)
        assert sum(p)//501**n == eliminate(inverse(s),r,list(range(n)),[ID]*n,[ID]*n)
        D = min(5,n)
        nu,seen,ans = extract(s,r,D)
        assert all(ans.get(j,0)==p[j] for j in range(n+1) if 2*n-3*j<=D)
        tests.append(dict(sigma=s,rho=r,polynomial=p,mixed=mixed,cover=c,distance=b,
                          nullity=nu,budget=D,visited=seen,high=ans))
    for n in range(1,5):
        for a,b in product(permutations(range(n)),repeat=2):
            check(a,b)
    for n in range(5,11):
        for _ in range(4):
            check(rng.sample(range(n),n),rng.sample(range(n),n))
        check([(i+1)%n for i in range(n)],[(i+2)%n for i in range(n)])
    large = []
    n = 96
    # Each row sees all three residues mod 3. Three planted zero sets.
    def shift(d):
        images = [rng.sample(range((j+d)%3,n,3),n//3) for j in range(3)]
        return [images[i%3][i//3] for i in range(n)]
    for s,r in [(shift(1),shift(2)),(rng.sample(range(n),n),rng.sample(range(n),n))]:
        nu,seen,q = extract(s,r,3)
        cover = q.get(64,0)//(-619872069600)**32
        assert q.get(64,0)==cover*(-619872069600)**32
        large.append(dict(sigma=s,rho=r,nullity=nu,budget=3,visited=seen,high=q,cover=cover))
    assert large[0]['cover']>=3
    assert 2*3**39*5*40**40*13**26*27**54 < 39**39*40**80
    sources = [Path(__file__).resolve(), ROOT/'experiments/loop_precision.py',
               ROOT/'experiments/boundary_cycles.py', ROOT/'paper/loop-interaction.md']
    out = dict(cases=tests,large=large,boundary=boundary_check(),closed=closed_check(),sha256={
        p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()
        for p in sources if p.exists()})
    (ROOT/'results/return_defects.json').write_text(json.dumps(out,indent=2)+'\n')
    print(len(tests),Counter(t['cover'] for t in tests if len(t['sigma'])%3==0))
    print([(t['nullity'],t['visited'],t['cover'],list(t['high'])) for t in large])


if __name__=='__main__':
    main()
