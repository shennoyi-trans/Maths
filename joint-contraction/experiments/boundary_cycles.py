"""Exact small checks for paper/boundary-cycles.md. Python 3.10+, standard library."""
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from pathlib import Path
from hashlib import sha256
from random import Random
from math import prod, comb
import json

ROOT = Path(__file__).resolve().parents[1]
EDGES = list(combinations(range(4), 2))
U = [[11, 7], [-10, -5]]
V = [[2, 11], [5, 35]]
LA = [[26, -2], [20, -2], [14, -2], [11, -2]]  # denominator 3
RA = [[1, 1, 1, 1], [4, 1, -8, -2]]
LB = [[4, 24], [4, 9], [7, 32], [7, 12]]
RB = [[5, 5, 4, 4], [0, 0, 1, 1]]  # denominator 5
G = [1837, 220, 4855, 592, 1595, 188, 4175, 500]
ID = [[1, 0], [0, 1]]


def block(o, groups, s, d):
    # Enumerate the actual six variables. The final group of a probe
    # contains only local variables, so there is one incoming wire.
    outs = [0] if o is None else [0, o]
    m = 2**len(outs)
    T = [[0]*m for _ in range(m)]
    for X in product(range(2), repeat=6):
        if not all(any(X[i] ^ ((s >> i & 1)*(v == e[1]))
                       for i, e in enumerate(EDGES) if v in e) for v in range(4)):
            continue
        for a in range(m):
            Y = list(X)
            for j, i in enumerate(reversed(outs)):
                Y[i] = a >> j & 1
            if all(any(Y[i] ^ (d >> i & 1) for i in g) for g in groups):
                T[a][sum(X[i] << j for j, i in enumerate(reversed(outs)))] += 1
    return T


def mul(A, B):
    return [[sum(x*y for x, y in zip(r, c, strict=True))
             for c in zip(*B)] for r in A]


def tensor(A, B):
    return [[x*y for x in r for y in s] for r in A for s in B]


def determinant(M):
    if len(M) == 1:
        return M[0][0]
    return sum((-1)**j*x*determinant([r[:j]+r[j+1:] for r in M[1:]])
               for j, x in enumerate(M[0]))


def valuations(M, p):
    # Diagonalization over Z/2^p. Reduce the entire trailing block after
    # each common division. No integer division of a nonzero pivot.
    M = [row[:] for row in M]
    v, costs = 0, []
    while M and v < p:
        mod = 1 << (p-v)
        pivot = next(((i, j) for i, r in enumerate(M) for j, x in enumerate(r) if x & 1), None)
        if pivot is None:
            M = [[x//2 for x in r] for r in M]
            v += 1
            continue
        i, j = pivot
        M[0], M[i] = M[i], M[0]
        for r in M:
            r[0], r[j] = r[j], r[0]
        inv = pow(M[0][0], -1, mod)
        top = [x*inv % mod for x in M[0][1:]]
        M = [[(x-r[0]*y) % mod for x, y in zip(r[1:], top)] for r in M[1:]]
        costs.append(v)
    return costs


def bits(n):
    return list(product(range(2), repeat=n))


def aligned_open(A, B, n):
    words = list(product(range(4), repeat=n))
    # Sum all intermediate bits directly, before either change of basis.
    middle = [[(w[i]&2)+(w[i-1]&1) for i in range(n)] for w in words]
    return mul([[prod(A[i][j] for i, j in zip(a, w)) for w in words] for a in words],
               [[prod(B[i][j] for i, j in zip(w, b)) for b in words] for w in middle])


def powers(A, n):
    T = [[1]]
    for _ in range(n):
        T = tensor(T, A)
    return T


def ranks(A, B):
    report = []
    for n in range(1, 8):
        X = bits(n)
        K = [[prod(U[x[i]][y[i]]*V[x[i-1]][y[i]] for i in range(n))
              for y in X] for x in X]
        c = valuations(K, 2*n+1)
        ind = sum(all(not (x[i] and x[i-1]) for i in range(n)) for x in X)
        assert c.count(0) == ind
        assert len(c) == (1 if n == 1 else 3*2**(n-2))
        record = dict(n=n, middle_costs=c, independent_sets=ind)
        if n <= 4:
            T = aligned_open(A, B, n)
            assert mul(mul(powers(LA, n), K), powers(RB, n)) == [
                [v*15**n for v in row] for row in T]
            a = valuations(T, 2*n+1)
            assert a.count(0) == 1 and len(a) == len(c)
            for p in range(1, 2*n+2):
                val = sum(z < p for z in a)
                assert val <= sum(comb(n, j) for j in range(min(n, p-1)+1))
                assert val >= 2**min(n-1, (p-1)//2)
            record.update(physical_costs=a)
        report.append(record)
    return report


def inverse(p):
    inv = [None]*len(p)
    for i,j in enumerate(p):
        inv[j] = i
    assert None not in inv
    return inv


def close_physical(A, B, pi, rho, tau, C, E):
    # Direct enumeration of the two edge bits sent by every A and B.
    n = len(pi)
    inv_pi, inv_rho, inv_tau = map(inverse, (pi, rho, tau))
    words = list(product(range(4), repeat=n))
    def table(j, w, a):
        u, v = inv_rho[j], inv_tau[j]
        return sum(C[u][w[u]//2][b]*E[v][w[v]%2][c]*A[2*b+c][a]
                   for b, c in bits(2))
    ans = 0
    for w in words:
        T = [[table(j, w, a) for a in range(4)] for j in range(n)]
        for z in words:
            ans += prod(T[j][z[j]]*B[(z[j]&2)+(z[inv_pi[j]]&1)][w[j]]
                        for j in range(n))
    return ans


def probes_check(A, B, tests):
    # n=2. All 256 legal probe assignments, independently decoded.
    T = aligned_open(A,B,2)
    D = [sum(r, []) for r in tests]
    adj = [[(-1)**(i+j)*determinant([r[:i]+r[i+1:] for k,r in enumerate(D) if k != j])
            for j in range(4)] for i in range(4)]
    words = list(product(range(4), repeat=4))
    counts = []
    for i,j,k,l in words:
        C, E = [tests[i],tests[k]], [tests[j],tests[l]]
        counts.append(eliminate([1,0],[0,1],[0,1],C,E))
    # Apply adj(D) at each site without forming the Kronecker power.
    vals = counts[:]
    for step in (1,4,16,64):
        vals = [sum(adj[(i//step)%4][j]*vals[i+(j-((i//step)%4))*step] for j in range(4))
                for i in range(256)]
    for index, (i,j,k,l) in enumerate(words):
        a = 4*(2*(i%2)+j%2)+2*(k%2)+l%2
        b = 4*(2*(i//2)+j//2)+2*(k//2)+l//2
        assert vals[index] == 45**4*T[a][b]
    return counts


def eliminate(pi, rho, tau, C, E):
    n = len(pi)
    inv_pi, inv_tau = map(inverse, (pi, tau))
    W = []
    for j in range(n):
        u = inv_tau[rho[j]]
        w = [[sum(c) for c in zip(*E[u])]]
        W.append(mul(mul([[5, 4], [0, 1]], C[j]), mul(tensor(ID, w), LA)))
    total = sum(prod(sum(U[x[j]][y]*V[x[inv_pi[j]]][y]*W[j][y][x[rho[j]]]
                         for y in range(2)) for j in range(n)) for x in bits(n))
    assert total % (15**n) == 0
    # Independent check of the two-state recurrence for local first returns.
    if rho == list(range(n)):
        unseen = set(rho)
        a = 1
        while unseen:
            j = min(unseen)
            T = ID
            while j in unseen:
                unseen.remove(j)
                H = [[sum(U[x][y]*V[b][y]*W[j][y][x] for y in range(2))
                      for x in range(2)] for b in range(2)]
                T = mul(T, H)
                j = pi[j]
            a *= T[0][0]+T[1][1]
        assert a == total
    return total//(15**n)


def check_log(pi, rho, h):
    n = len(pi)
    ip = inverse(pi)
    triples = [(j, ip[j], rho[j]) for j in range(n)]
    adj = [set() for _ in range(n)]
    for g in triples:
        for j in g:
            adj[j].update(g)
    def connected(D):
        seen = {min(D)}
        while True:
            t = seen | (set.union(*(adj[i] for i in seen)) & D)
            if t == seen:
                return t == D
            seen = t
    def numerator(S):
        return prod(G[4*(a in S)+2*(b in S)+(c in S)] for a, b, c in triples)
    def logpoly(E):
        p = [Q(0)]*(h+1)
        for k in range(len(E)+1):
            for S in combinations(E, k):
                p[k] += Q(numerator(S), 1837**n * 4**k)
        assert p[0] == 1
        log = [Q(0)]
        for k in range(1, h+1):
            log.append(p[k]-sum(i*log[i]*p[k-i] for i in range(1,k))/Q(k))
        return log
    log = [Q(0)]*(h+1)
    num_connected = 0
    for d in range(1,h+1):
        for D in combinations(range(n), d):
            if not connected(set(D)):
                continue
            num_connected += 1
            for k in range(d+1):
                for E in combinations(D,k):
                    log = [x+(-1)**(d-k)*y for x,y in zip(log, logpoly(E))]
    p = [Q(1)]
    for k in range(1,h+1):
        p.append(sum(i*log[i]*p[k-i] for i in range(1,k+1))/k)
    coeff = [sum(numerator(S) for S in combinations(range(n),k)) for k in range(n+1)]
    assert coeff[:h+1] == [x*4**k*1837**n for k,x in enumerate(p)]
    assert sum(coeff) % 3**n == 0
    assert sum(coeff[h+1:]) % (4**(h+1)) == 0
    assert sum(coeff)//3**n == eliminate(pi, rho, pi, [ID]*n, [ID]*n)
    return dict(pi=pi, rho=rho, connected=num_connected, coefficients=coeff, h=h)


def ball_test(sig, rho, s, square=False):
    n = len(sig)
    inv = {id(p):inverse(p) for p in (sig,rho)}
    bad = [i for i in range(n) if sig[rho[i]] != rho[sig[i]]]
    def orbit(D, perm, h):
        ans = set(D)
        for step in (perm,inv[id(perm)]):
            layer = set(D)
            for _ in range(h):
                layer = {step[i] for i in layer}
                ans.update(layer)
        return ans
    excluded = orbit(bad,rho,s+1)
    assert len(excluded) <= (2*s+3)*len(bad)
    if square:
        excluded = orbit(excluded,sig,s+1)
    edges = [(i,j) for i in range(n) for j in (sig[i],rho[i])]
    adj = [{i} for i in range(n)]
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    remaining = set(range(n))-excluded
    for i in remaining:
        B = {i}
        for _ in range(s):
            B = set.union(*(adj[j] for j in B)) & remaining
        assert B <= orbit(orbit({i},sig,s),rho,s)
    labels = list(range(n))
    charged = 4*len(excluded)
    sizes = []
    while remaining:
        i = min(remaining)
        B = {i}
        best = None
        for _ in range(s):
            C = set.union(*(adj[j] for j in B)) & remaining
            if best is None or len(C)*len(best[0]) < len(B)*len(best[1]):
                best = B,C
            B = C
        B,C = best
        assert len(C)**s <= (2*s+1)**2*len(B)**s
        for j in B:
            labels[j] = i
        charged += 4*(len(C)-len(B))
        remaining -= B
        sizes.append(len(B))
    cut = sum(labels[i]!=labels[j] for i,j in edges)
    assert cut <= charged
    return dict(n=n,s=s,defects=bad,isolated=len(excluded),sizes=sizes,cut=cut,charged=charged)


def main():
    A = block(1, [(0,2,3),(1,4,5)], 50, 63)
    B = block(5, [(0,1,2),(5,3,4)], 56, 38)
    tests = [block(None, [(0,1,4),(2,3,5)], 0, d) for d in range(4)]
    assert determinant([sum(r, []) for r in tests]) == 45
    assert mul(LA, RA) == [[3*x for x in r] for r in A]
    assert mul(LB, RB) == [[5*x for x in r] for r in B]
    assert mul(A,B) == [[x*y for y in [2,2,3,3]] for x in [112,90,68,57]]
    assert determinant([r[:2] for r in mul(B,A)[:2]]) == -336
    rng = Random(2684)
    results = dict(A=A, B=B, probes=tests, ranks=ranks(A,B), closed=[], logs=[],
                   external_counts=probes_check(A,B,tests))
    for n in range(1,5):
        choices = list(map(list, permutations(range(n))))
        for trial in range(16 if n < 4 else 4):
            pi, rho, tau = rng.choices(choices, k=3)
            if trial % 2 == 0:
                rho = list(range(n))
            C, E = [rng.choices(tests+[ID], k=n) for _ in range(2)]
            ans = close_physical(A,B,pi,rho,tau,C,E)
            assert ans == eliminate(pi,rho,tau,C,E)
            results['closed'].append(dict(pi=pi, rho=rho, tau=tau, C=C, E=E, count=ans))
    for n in [2,3,5,7,9,12]:
        for _ in range(3):
            results['logs'].append(check_log(rng.sample(range(n),n),
                                            rng.sample(range(n),n), min(n,4)))
    results['balls'] = []
    results['square_comparison'] = []
    for width, height, s in [(1,9,4),(3,5,3),(12,12,5),(41,43,10),(71,73,17)]:
        sig = [y*width+(x+1)%width for y in range(height) for x in range(width)]
        rho = [(j+width) % len(sig) for j in range(len(sig))]
        for swap in (False,True):
            if swap:
                rho[0],rho[1] = rho[1],rho[0]
            results['balls'].append(dict(width=width,height=height,swap=swap,**ball_test(sig,rho,s)))
            if swap:
                results['square_comparison'].append(ball_test(sig,rho,s,square=True))
    results['sha256'] = {p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()
                         for p in (Path(__file__).resolve(), ROOT/'paper/boundary-cycles.md')}
    (ROOT/'results/boundary_cycles_strip.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
    print('open ranks:',[(x['n'],len(x['middle_costs']), x.get('physical_costs')) for x in results['ranks']])
    print('closed:',len(results['closed']),'connected logs:',len(results['logs']))


if __name__ == '__main__':
    main()
