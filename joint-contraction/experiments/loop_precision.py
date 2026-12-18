"""Exact arithmetic checks for paper/loop-precision.md. No external dependencies."""
from collections import Counter, deque
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import prod, gcd
from pathlib import Path
from random import Random
import json

from boundary_cycles import G, ID, eliminate, inverse

ROOT = Path(__file__).resolve().parents[1]
H = [1837, 5500, 971, 2960, 319, 940, 167, 500]
MASKS = (0, 3, 5, 6, 7)


def messages(h):
    m = 20**h
    r = [0, 1, 1]
    for step in range(2*h+2):
        v = [prod(r[j] for j in range(3) if j != i) % m for i in range(3)]
        def component(i,b):
            return sum(H[x]*prod(v[j] for j in range(3) if j != i and x>>j&1)
                       for x in range(8) if x>>i&1 == b) % m
        new = [component(i,1)*pow(component(i,0),-1,m)%m for i in range(3)]
        if new == r:
            break
        r = new
    else:
        raise AssertionError('no fixed point')
    F = [sum(H[x]*prod(((-r[j], 1)[x>>j&1] if mask>>j&1 else (1,v[j])[x>>j&1])
                       for j in range(3)) for x in range(8)) % m for mask in range(8)]
    Q = [(prod(-v[j] for j in range(3) if mask>>j&1)
          +prod(r[j] for j in range(3) if not (mask>>j&1))) % m for mask in range(8)]
    assert all(F[i] == Q[i] == 0 for i in (1,2,4))
    beta = F[0]*pow(3*Q[0]**2,-1,m)%m
    f = [x*pow(F[0],-1,m)%m for x in F]
    q = [x*pow(Q[0],-1,m)%m for x in Q]
    L = [[(f[i]*q[j]+f[i+4]*q[j+4])%m for j in range(4)] for i in range(4)]
    return dict(r=r,v=v,F=F,Q=Q,beta=beta,f=f,q=q,L=L,m=m,steps=step)


def incidence(sig,rho):
    n = len(sig)
    return [(j,n+i,1<<color) for j in range(n)
            for color,i in enumerate((rho[j],sig[j],j))]


def girth(edges,n):
    adj = [[] for _ in range(2*n)]
    for e,(a,b,_) in enumerate(edges):
        adj[a].append((b,e))
        adj[b].append((a,e))
    g = 2*n+2
    for e,(a,b,_) in enumerate(edges):
        d = {a:0}
        queue = deque([a])
        while queue:
            v = queue.popleft()
            for u,t in adj[v]:
                if t != e and u not in d:
                    d[u] = d[v]+1
                    queue.append(u)
        if b in d:
            g = min(g,d[b]+1)
    assert g % 2 == 0 and g <= 2*n
    return g//2


def trace_prefix(d,edges,n,g):
    h = max(2,(3*g)//2)
    m = 20**h
    arcs = edges + [(b,a,c) for a,b,c in edges]
    adj = [[] for _ in arcs]
    for u,(_,a,c) in enumerate(arcs):
        for v,(b,_,k) in enumerate(arcs):
            if a == b and c != k:
                adj[u].append((v,d['f' if a<n else 'q'][c+k]%m))
    traces = [0]*(2*h)
    for i in range(len(arcs)):
        state = Counter({i:1})
        for t in range(1,2*h):
            nxt = Counter()
            for j,w in state.items():
                for k,a in adj[j]:
                    nxt[k] += w*a
            traces[t] += nxt[i]
            state = nxt
    assert all(x == 0 for x in traces[:2*g])
    ans = 1
    for l in range(g,h):
        assert traces[2*l]%(4*l) == 0
        ans += traces[2*l]//(4*l)
    if g == 1:
        triples = Counter((a,b) for a,b,_ in edges)
        ans += sum(x == 3 for x in triples.values())*d['f'][7]*d['q'][7]
    return h,ans*pow(d['beta'],n,m)%m


def support_sum(d,n,edges):
    m = d['m']
    coeff = [0]*(2*n+1)
    count = 0
    for masks in product(MASKS,repeat=n):
        right = [0]*n
        colors = Counter()
        for a,b,i in edges:
            if masks[a]&i:
                right[b-n] |= i
                colors[i] += 1
        if any(x not in MASKS for x in right):
            continue
        t,s = n-masks.count(0),n-right.count(0)
        cost2 = 2*t+2*s-colors[1]-colors[2]
        cost5 = 2*t+3*s-4*colors[1]
        assert 2*max(t,s) <= cost2 <= 3*n and cost5 >= max(t,s)
        term = (prod(d['f'][x] for x in masks)*prod(d['q'][x] for x in right))%m
        assert gcd(m,term) == gcd(m,2**cost2*5**cost5)
        coeff[t+s] = (coeff[t+s]+term)%m
        count += 1
    return coeff,count


def color_sum(d,n,sig,rho):
    m = d['m']
    coeff = [0]*(2*n+1)
    hist = Counter()
    for x in product(range(4),repeat=n):
        right = [0]*n
        for i,a in enumerate(x):
            right[sig[i]] |= a&2
            right[rho[i]] |= a&1
        terms = [d['L'][i][j] for i,j in zip(x,right)]
        if 0 in terms:
            continue
        k = 2*n-x.count(0)-right.count(0)
        b = sum(i in (1,2) for i in x)+sum(j in (1,2) for j in right)
        z = sum(i==j==3 for i,j in zip(x,right))
        w = sum(i in (1,2) and j in (1,2) for i,j in zip(x,right))
        o = sum(i==j==0 for i,j in zip(x,right))
        assert b+2*z == k-n+z+w+o
        assert b%2 == 0
        term = prod(terms)%m
        assert gcd(term,m&-m) == min(1<<(k+b//2+z),m&-m)
        coeff[k] = (coeff[k]+term)%m
        hist[k,b//2,z] += 1
    return coeff,hist


def dense_band(d,sig,rho,j,h):
    """Independent completion by weighted matchings; direct recursion at test sizes."""
    n = len(sig)
    m = d['m']
    edges = [(a,b,c) for a,b,c in incidence(sig,rho) if c!=4]
    edges = [(a,b-n,c) for a,b,c in edges]
    M = d['L']
    k = 2*n-j
    ceiling = (5*n-3*j+1)//2+h
    # A special site has identical types on both ends or an empty end.
    options = [(a,b) for a,b in product(range(4),repeat=2) if M[a][b]
               and (not a or not b or ((a==3)==(b==3)))]
    units = [[x//(x&-x) if x else 0 for x in row] for row in M]
    def weighted(remaining):
        if not remaining:
            return 1
        i = min(remaining)
        return sum(units[3-c][3]*units[3][3-c]*weighted(remaining-{a,b})
                   for a,b,c in edges if a!=b and i in (a,b)
                   and a in remaining and b in remaining)
    total = 0
    for count in range(min(n,j+2*h)+1):
        for special in combinations(range(n),count):
            free = set(range(n))-set(special)
            for pattern in product(options,repeat=count):
                if sum((a==0)+(b==0) for a,b in pattern)!=j:
                    continue
                excess = sum((a==0)==(b==0) for a,b in pattern)
                if (k-n+excess)%2:
                    continue
                cost = k+(k-n+excess)//2
                if cost>=ceiling:
                    continue
                fixed = dict(zip(special,pattern))
                weight = prod(units[a][b] for a,b in pattern)
                touched = set()
                for a,b,c in edges:
                    if a in fixed and b in fixed:
                        if (fixed[a][0]^fixed[b][1])&c:
                            break
                    elif a in fixed and not fixed[a][0]&c:
                        if b in touched:
                            break
                        weight *= units[3][3-c]
                        touched.add(b)
                    elif b in fixed and not fixed[b][1]&c:
                        if a in touched:
                            break
                        weight *= units[3-c][3]
                        touched.add(a)
                else:
                    total += (weight*weighted(free-touched))<<cost
    return total%(1<<ceiling)


def independent(sig,rho):
    # Collapse the two colored matchings (rho,sig), preserving parallel edges.
    n = len(sig)
    adj = [set() for _ in range(2*n)]
    for a,b,i in incidence(sig,rho):
        if i != 4:
            adj[a].add(b)
            adj[b].add(a)
    labels = [-1]*(2*n)
    weights = []
    for i in range(n):
        if labels[i] != -1:
            continue
        stack = [i]
        size = 0
        while stack:
            j = stack.pop()
            if labels[j] != -1:
                continue
            labels[j] = len(weights)
            size += 1
            stack.extend(adj[j])
        weights.append(size)
    edges = [(labels[i],labels[n+i]) for i in range(n)]
    P = [0]*(2*n+1)
    for x in product(range(2),repeat=len(weights)):
        if not any(x[i]*x[j] for i,j in edges):
            P[sum(y*w for y,w in zip(x,weights))] ^= 1
    return P,weights,edges


def scalar(sig,rho):
    n = len(sig)
    left = right = 0
    for x in product(range(2),repeat=n):
        masks = [4*x[j]+2*x[sig[j]]+x[rho[j]] for j in range(n)]
        a = prod(G[i] for i in masks)
        b = prod(H[i] for i in masks)
        assert a == b and b%20**sum(x) == 0
        left += a
        right += b
    assert left == right and left%3**n == 0
    return left//3**n


def audit(d,sig,rho,full=True):
    n = len(sig)
    edges = incidence(sig,rho)
    g = girth(edges,n)
    z = scalar(sig,rho)
    assert (z-d['beta']**n)%20**g == 0
    h,tr = trace_prefix(d,edges,n,g)
    assert tr == z%20**h
    out = dict(n=n,sigma=sig,rho=rho,g=g,h=h,Z=z,trace=tr)
    if full:
        assert eliminate(inverse(sig),rho,list(range(n)),[ID]*n,[ID]*n) == z
        C, count = support_sum(d,n,edges)
        C2, hist = color_sum(d,n,sig,rho)
        assert C == C2 and count == sum(v*(1<<key[2]) for key,v in hist.items())
        assert sum(C)*pow(d['beta'],n,d['m'])%d['m'] == z
        P,weights,E = independent(sig,rho)
        assert P == [(x>>i)&1 for i,x in enumerate(C)]
        assert C[-1]%(1<<(2*n+n//2+1)) == 0
        if n<=3 or (n==4 and tuple(sig)==(1,2,3,0)):
            out['dense'] = []
            for j in range(min(n,2)+1):
                exact = dense_band(d,sig,rho,j,2)
                assert exact == C[2*n-j]%(1<<((5*n-3*j+1)//2+2))
                out['dense'].append(exact)
        out.update(supports=count,patterns=sum(hist.values()),first=P,weights=weights,collapsed=E)
    return out


def segment_test(n,m,seed):
    # Fix a single alternating cycle, choose a uniform third matching
    # and relabel variables so color 2 becomes the identity.
    assert m%2 == 0 and 2*n%m == 0
    perm = Random(seed).sample(range(n),n)
    r = 2*n//m
    A = [[0]*r for _ in range(r)]
    # Alternating traversal F0,R0,F1,R1,... by taking sig[j]=j-1.
    for a,b in enumerate(perm):
        i,j = 2*a//m,(2*b+1)//m
        A[i][j] += 1
        A[j][i] += 1
    assert all(sum(row)==m for row in A)
    L = [[Q(A[i][j])-Q(m*m,2*n)+(Q(m,5) if i==j else 0)
          for i in range(r)] for j in range(r)]
    pivots = []
    for i in range(r):
        a = L[i][i]
        pivots.append(str(a))
        if a<0 or (not a and any(L[i][i:])):
            break
        if a:
            for j in range(i+1,r):
                for k in range(i+1,r):
                    L[j][k] -= L[j][i]*L[i][k]/a
    else:
        return dict(n=n,m=m,seed=seed,passed=True,pivots=pivots,gain=(n+24*m-1)//(24*m))
    return dict(n=n,m=m,seed=seed,passed=False,pivots=pivots)


def main():
    d = messages(24)
    small = messages(6)
    assert small['r'] == [49781500,39672363,29572507]
    for h in range(1,25):
        other = messages(h)
        assert [x%other['m'] for x in d['r']] == other['r']
    assert [d['f'][i]*d['q'][i]//20%20 for i in (3,5,6,7)] == [13,18,10,9]
    assert gcd(d['L'][3][3],20**6) == 40
    cases = []
    for n in range(1,5):
        perms = list(permutations(range(n)))
        cases.extend(audit(d,s,r) for s,r in product(perms,repeat=2))
    rng = Random(4013)
    for n in (5,6):
        cases.extend(audit(d,rng.sample(range(n),n),rng.sample(range(n),n)) for _ in range(5))
    for n,a,b in [(7,1,3),(9,1,3),(13,1,4)]:
        cases.append(audit(d,[(i+a)%n for i in range(n)],[(i+b)%n for i in range(n)],n<=7))
    # Levi graph of the generalized quadrangle on duads and synthemes on six points.
    pairs = list(combinations(range(6),2))
    cols = [p for p in combinations(range(15),3)
            if len(set().union(*(set(pairs[i]) for i in p))) == 6]
    def matching(left,used):
        if not left:
            return []
        for v in left[0]-used:
            tail = matching(left[1:],used|{v})
            if tail is not None:
                return [v]+tail
        return None
    maps = []
    available = list(map(set,cols))
    for _ in range(3):
        perm = matching(available,set())
        maps.append(perm)
        for row,x in zip(available,perm):
            row.remove(x)
    idx = inverse(maps[0])
    cases.append(audit(d,[idx[x] for x in maps[1]],[idx[x] for x in maps[2]],False))
    assert cases[-1]['g'] == 4
    seg = [segment_test(8192,m,seed) for m in (256,512,1024) for seed in (74,83)]
    seg.append(segment_test(64,4,74))
    assert any(x['passed'] for x in seg) and not seg[-1]['passed']
    print('segments',[(x['m'],x['seed'],x['passed']) for x in seg])
    out = dict(fixed_point=small,cases=cases,segments=seg,
               sha256={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()
                       for p in [Path(__file__).resolve(),ROOT/'experiments/boundary_cycles.py',
                                 ROOT/'paper/loop-precision.md']})
    (ROOT/'results/loop_precision.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print('girth/2',Counter(c['g'] for c in cases),'total',len(cases))
    print('full',sum('first' in c for c in cases),'supports',sum(c.get('supports',0) for c in cases))
    print('nonzero corrections',Counter(c['g'] for c in cases if (c['Z']-d['beta']**c['n'])%20**c['h']))


if __name__ == '__main__':
    main()
