"""Small exact tests for paper/sign-jets.md. Run with python -B experiments/sign_jets.py."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
from random import Random

from one_pole import Ring

ROOT = Path(__file__).resolve().parents[1]


def rank(rows):
    pivots = {}
    for a in rows:
        while a:
            j = a.bit_length()
            if j not in pivots:
                pivots[j] = a
                break
            a ^= pivots[j]
    return len(pivots)


def structure(n):
    var = [(i + j) % n for i in range(n) for j in range(3)]
    per = [[i for i, v in enumerate(var) if v == j] for j in range(n)]
    succ = [3*(i//3)+(i+1)%3 for i in range(3*n)]
    prev = [succ[j] for j in succ]
    return var, per, succ, prev


def inventory():
    # An order-three de Bruijn cycle over the four binary word labels.
    outgoing = [list(range(4)) for _ in range(16)]
    stack, cycle = [0], []
    while stack:
        v = stack[-1]
        if outgoing[v]:
            stack.append(4*(v % 4)+outgoing[v].pop())
        else:
            cycle.append(stack.pop())
    labels = [v % 4 for v in reversed(cycle[1:])]
    n = len(labels)
    assert n == 64 and len({tuple(labels[(i+j)%n] for j in range(3))
                            for i in range(n)}) == 64
    var, _, succ, prev = structure(n)
    lo, hi = [], []
    buckets = defaultdict(list)
    for i, v in enumerate(var):
        c = (labels[i//3] ^ labels[(i//3+1)%n] ^ labels[(i//3+2)%n]) & 1
        column = c | (labels[var[prev[i]]] & 2)
        clause = (labels[var[prev[i]]] & 1) | (labels[var[succ[i]]] & 2)
        lo.append((labels[v], column))
        hi.append((clause, column))
        buckets[clause].append(i)
    assert Counter(lo) == Counter(hi) and set(Counter(lo).values()) == {12}
    for group in buckets.values():
        group.sort(key=var.__getitem__)
        assert len(group) == 48
        for i in range(16):
            assert len({var[group[i+16*j]] for j in range(3)}) == 3
    # Enumerate the actual packet slots and allocate the paired requests.
    requests = defaultdict(list)
    for i, label in enumerate(lo):
        requests[label].append(i)
    packets = []
    for low, high in product([(0, 0), (0, 1), (1, 1)], repeat=2):
        copies = 24 >> ((low[0] == low[1]) + (high[0] == high[1]))
        for j in range(copies):
            def pair(x):
                a, b = (x & 1) ^ (j & 1), (x >> 1) ^ (j & 1)
                return low[a]+2*high[b], low[1-a]+2*high[1-b]
            packet = [requests[pair(x)].pop() for x in range(2)]
            assert all(hi[succ[i]] == pair(x+2) for x, i in enumerate(packet))
            packets.append(packet + [succ[i] for i in packet])
    assert not any(requests.values())
    assert rank([(1 << var[i]) | (1 << (n+var[succ[i]])) |
                 (1 << (2*n+var[prev[i]])) for i in range(3*n)]) == 3*n-2
    return dict(n=n, labels=labels, clause_groups=dict(buckets), packets=packets)


def pmul(a, b):
    # Binary polynomials, bit i represents coefficient i.
    v = 0
    while b:
        v ^= a << ((b & -b).bit_length()-1)
        b &= b-1
    return v


def det(rows):
    dp = {0: 1}
    for row in rows:
        nxt = defaultdict(int)
        for j, c in enumerate(row):
            if c:
                for mask, a in dp.items():
                    if not mask >> j & 1:
                        nxt[mask | (1 << j)] ^= pmul(a, c)
        dp = nxt
    return dp.get((1 << len(rows))-1, 0)


def xor(a, b):
    return [x ^ y for x, y in zip(a, b)]


def check_span(n):
    var, per, succ, prev = structure(n)
    m = 3*n
    def forms(perm):
        return [[2*(i == j) ^ (3*(perm[i] == j)) for j in range(m)]
                for i in range(m)]
    V, U = forms(succ), forms(prev)
    dif = [xor(V[a], V[c]) for i, j, c in per for a in (i, j)]
    sums = Counter()
    witnesses = {}
    for J in combinations(range(m), n):
        a = det([U[i] for i in J] + dif)
        b = det([[2*(var[i] == j) ^ (3*(var[succ[i]] == j)) ^
                  (6*(var[prev[i]] == j)) for j in range(n)] for i in J])
        assert a == b and a.bit_count() % 2 == (len({var[i] for i in J}) == n)
        sums[a] += 1
        witnesses.setdefault(a, J)
    # Independently sum all column values for the top sign coefficients.
    if n == 4:
        direct = dict.fromkeys(combinations(range(m), n), 0)
        for X in product(range(2), repeat=m):
            v = [2*X[i] ^ (3*X[succ[i]]) for i in range(m)]
            u = [2*X[i] ^ (3*X[prev[i]]) for i in range(m)]
            eq = 1
            for i, j, k in per:
                eq = pmul(eq, 4 ^ pmul(2, v[i]^v[j]^v[k]) ^
                          pmul(v[i], v[j]) ^ pmul(v[i], v[k]) ^ pmul(v[j], v[k]))
            if not eq:
                continue
            for J in direct:
                f = eq
                for i in J:
                    f = pmul(f, 2 ^ u[i])
                direct[J] ^= f
        for J, f in direct.items():
            assert f == det([U[i] for i in J] + dif)
    assert rank(sums) == rank(list(sums)+[7 << i for i in range(2*n-1)]) == 2*n-1
    return dict(n=n, rank=rank(sums), counts=dict(sums), examples=witnesses)


def pf_test(rng):
    results = []
    for size in (4, 8, 12, 16):
        W = [[rng.randrange(-50, 51) for _ in range(size)] for _ in range(size)]
        @cache
        def match(S, signed):
            if not S:
                return 1
            i = S & -S
            a = S ^ i
            ans = 0
            while a:
                j = a & -a
                a ^= j
                sign = -1 if signed and ((S & (j-1)).bit_count() % 2 == 0) else 1
                ans += sign*W[i.bit_length()-1][j.bit_length()-1]*match(S^i^j, signed)
            return ans
        def shuffle(T, S):
            a = S ^ T
            k = 0
            while T:
                i = T & -T
                T ^= i
                k += (a & (i-1)).bit_count()
            return (-1)**k
        g = {}
        full = (1 << size)-1
        for p in (1, 2, 3):
            ans = 0
            for w in range(0, min(size, 4*(p-1))+1, 2):
                for sub in combinations(range(size), w):
                    S = sum(1 << i for i in sub)
                    if S not in g:
                        val = match(S, False)
                        T = S
                        while T:
                            T = (T-1) & S
                            if T.bit_count() % 2 == 0:
                                val -= shuffle(T, S)*g[T]*match(S^T, True)
                        assert val % (1 << ((w+3)//4)) == 0
                        g[S] = val
                    ans += shuffle(S, full)*g[S]*match(full^S, True)
            assert (ans-match(full, False)) % (1 << p) == 0
            results.append([size, p, ans, match(full, False)])
    return results


def conv(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def count_test(n, clauses, signs):
    var, per, _, _ = structure(n)
    b = [(signs >> i) & 1 for i in range(3*n)]
    brute, ie = [0]*(3*n+1), [0]*(3*n+1)
    match = Counter()
    for x in product(range(2), repeat=n):
        f = [1]
        for clause in clauses:
            g = [1]
            for i in clause:
                g = conv(g, [1-x[var[i]], (2*x[var[i]]-1)*b[i]])
            f = conv(f, [1-g[0]]+[-v for v in g[1:]])
        brute = [v+w for v, w in zip(brute, f)]
    for mask in range(1 << n):
        lost = {i for j, clause in enumerate(clauses) if mask >> j & 1 for i in clause}
        if len({var[i] for i in lost}) == len(lost):
            match[mask.bit_count()] += 1
        f = [(-1)**(n-mask.bit_count())]
        for indices in per:
            g, h = [1], [1]
            for i in indices:
                if i not in lost:
                    g, h = conv(g, [0, b[i]]), conv(h, [1, -b[i]])
            f = conv(f, [v+w for v, w in zip(g, h)])
        for j, v in enumerate(f):
            assert v % (1 << max(0, 3*mask.bit_count()+j-2*n)) == 0
            ie[j] += v
    assert ie == brute and not any(ie[2*n+1:])
    if all(b):
        assert ie[2*n] == (-1)**n * sum(v*(-8)**j*3**(n-3*j) for j, v in match.items())
    return dict(n=n, signs=signs, coefficients=ie[:2*n+1], matchings=dict(match))


def graph_test(v, edges, rng):
    n = len(edges)
    assert 2*n == 3*v and len(set(edges)) == n
    pos = [[j for j, e in enumerate(edges) if i in e] for i in range(v)]
    assert all(len(g) == 3 for g in pos)
    histograms = []
    for trial in range(8):
        perm = list(range(n))
        if trial:
            rng.shuffle(perm)
        groups = [perm[i:i+3] for i in range(0, n, 3)]
        hist = Counter()
        for S in range(1 << v):
            internal = [int((S >> a) & (S >> b) & 1) for a, b in edges]
            bins = Counter(sum(internal[j] for j in g) for g in groups)
            hist[bins[1], bins[2], bins[3]] += (-1)**S.bit_count()
        prediction = [0]*(n+1)
        for (a, b, c), value in hist.items():
            f = [(-1)**n*value]
            for k in [0]*(n//3-a-b-c)+[1]*a+[2]*b+[3]*c:
                g = [1]
                for _ in range(3-k):
                    g = conv(g, [1, -1])
                g[0] -= 2**k
                f = conv(f, g)
            for j, x in enumerate(f):
                prediction[j] += x
        brute = [0]*(n+1)
        for X in range(1 << n):
            if not all(any(X >> j & 1 for j in g) for g in pos):
                continue
            f = [1]
            for g in groups:
                h = [1]
                for j in g:
                    h = conv(h, [0, 1] if X >> j & 1 else [1, -1])
                f = conv(f, [1-h[0]]+[-x for x in h[1:]])
            for j, x in enumerate(f):
                brute[j] += x
        assert brute == prediction and brute[n] == hist[0, 0, 0]
        assert sum(brute) == sum(w*2**(a+2*b)*7**c for (a, b, c), w in hist.items())
        histograms.append(dict(groups=groups, coefficients=brute, count=sum(brute),
                               hist=[[*k, x] for k, x in sorted(hist.items())]))
    return dict(vertices=v, edges=edges, trials=histograms)


def connected_rings():
    def transfer(edges, groups):
        rows = [[0]*(len(edges)+1) for _ in range(4)]
        for X in product(range(2), repeat=len(edges)):
            if not all(any(X[i] for i, e in enumerate(edges) if v in e)
                       for v in range(2*len(edges)//3)):
                continue
            for incoming in (0, 1):
                f = [1]
                for group in groups:
                    h = [1]
                    for i in group:
                        h = conv(h, [0, 1] if (X[i] if i else incoming) else [1, -1])
                    f = conv(f, [1-h[0]]+[-x for x in h[1:]])
                j = 2*incoming + X[0]
                rows[j] = [v+w for v, w in zip(rows[j], f)]
        return rows
    def add(x, y, s=1):
        assert len(x) == len(y)
        return [a+s*b for a, b in zip(x, y)]
    def mul(A, B):
        return [add(conv(A[i], B[j]), conv(A[i+1], B[j+2]))
                for i in (0, 2) for j in (0, 1)]
    def determinant(A):
        return add(conv(A[0], A[3]), conv(A[1], A[2]), -1)
    def degree(f, modulus=0):
        return max(i for i, x in enumerate(f) if (x % modulus if modulus else x))
    A = transfer(list(combinations(range(4), 2)), [(0, 1, 4), (2, 3, 5)])
    B = transfer(list(product(range(3), range(3, 6))), [(0, 1, 2), (3, 4, 5), (6, 7, 8)])
    DA = determinant(A)
    DC = determinant([add(a, b, -1) for a, b in zip(mul(A, B), mul(B, A))])
    assert (degree(DA), degree(DA, 2), DA[9], sum(DA)) == (9, 3, -8, 63)
    assert (degree(DC), degree(DC, 2), DC[27], sum(DC)) == (27, 23, -16, -62209)
    def trace(word):
        T = [[1], [0], [0], [1]]
        for c in word:
            T = mul(T, A if c == 'A' else B)
        return add(T[0], T[3])
    rings = []
    target = [-x for x in DC]
    for r in range(1, 13):
        n = 12*r+18
        f = trace(('A'*r+'B')*2)
        g = trace('A'*(r+1)+'B'+'A'*(r-1)+'B')
        diff = add(f, g, -1)
        assert f[n] == g[n] == 9**r and diff == target
        assert sum(diff) == 62209*63**(r-1) and degree(diff) == n-3*r
        assert degree(diff, 2) == n-(9*r-2)
        bands = [n-degree(diff, 2**p) for p in range(1, n+2)]
        assert all(b >= max(3*r, n-(3*(r-1)+6*i+27)) for i, b in enumerate(bands))
        rings.append(dict(r=r, n=n, counts=[sum(f), sum(g)], integer_band=3*r,
                          bands=bands, first=f, second=g))
        target = conv(target, DA)
    return dict(A=A, B=B, det_A=DA, det_commutator=DC, rings=rings)


def check_kernel(signs, reduced):
    # N=3, K_3,3. Pack two cells per packet with a blank cell at the end.
    var, per, succ, prev = structure(3)
    r = Ring(2, 6, 23)
    plus, mul = r.add, r.mul
    t = plus(r.one, r.z)
    upper = plus(t, r.one)
    slots = [None]*20
    for i in range(9):
        j = 4*(i//2)+i%2
        slots[j], slots[j+2] = i, succ[i]
    kernel = []
    for j in range(20):
        scale = r.z if j % 4 < 2 else upper
        row = []
        for k in range(j//4*4, j//4*4+4):
            if slots[k] is None or (reduced and (j-k) % 2):
                continue
            row.append((slots[k], t if abs(k-j) == 2 else mul(scale, r.entry(k-j))))
        kernel.append(row)
    total = r.zero
    for X in product(range(2), repeat=9):
        v, u = [None]*9, [None]*9
        for j, idx in enumerate(slots):
            if idx is None:
                continue
            a = r.zero
            for i, c in kernel[j]:
                if X[i]:
                    a = plus(a, c)
            if j % 4 < 2:
                v[idx] = a
            else:
                u[idx] = a if signs >> idx & 1 else plus(upper, a, -1)
        prod = r.one
        for i, j, k in per:
            same = mul(mul(v[i], v[j]), v[k])
            other = mul(mul(plus(r.z, v[i], -1), plus(r.z, v[j], -1)), plus(r.z, v[k], -1))
            prod = mul(prod, plus(same, other))
        for i in range(0, 9, 3):
            prod = mul(prod, plus(mul(mul(upper, upper), upper),
                                  mul(mul(u[i], u[i+1]), u[i+2]), -1))
        total = plus(total, prod)
    assert not any(total[:3])
    actual = sum(all(any(X[var[i]] ^ (signs >> i & 1) for i in range(j, j+3))
                     for j in range(0, 9, 3)) for X in product(range(2), repeat=3))
    for p in range(1, 7):
        assert (actual+sum((-1)**j*c for j, c in enumerate(total[:15+p]))) % (1 << p) == 0
    return dict(signs=signs, reduced=reduced, count=actual, C=total)


if __name__ == '__main__':
    rng = Random(3321)
    out = dict(inventory=inventory(), span=[check_span(n) for n in (4, 5)],
               pfaffians=pf_test(rng))
    print('Inventory, highest degree and signed matching tests passed.', flush=True)
    out['counts'] = []
    for n in [3, 4, 6, 8]:
        clauses = [list(range(i, i+3)) for i in range(0, 3*n, 3)]
        masks = range(512) if n == 3 else [(1 << (3*n))-1, 0]+[rng.getrandbits(3*n) for _ in range(12)]
        out['counts'].extend(count_test(n, clauses, s) for s in masks)
    print('Count and valuation tests passed.', flush=True)
    out['kernels'] = [check_kernel(s, reduced) for s in [0, 0x37, 0x15A, 511]
                      for reduced in (False, True)]
    graphs = [(4, list(combinations(range(4), 2))),
              (6, list(product(range(3), range(3, 6)))),
              (6, [(i, (i+1)%6) for i in range(6)]+[(0, 2), (1, 4), (3, 5)]),
              (8, [(i, i ^ j) for i in range(8) for j in [1, 2, 4] if i < (i ^ j)])]
    out['graphs'] = [graph_test(v, edges, rng) for v, edges in graphs]
    out['connected'] = connected_rings()
    for g in out['graphs']:
        print(g['vertices'], [(x['coefficients'][-1], x['count']) for x in g['trials']])
    out['sha256'] = {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest()
                     for p in [Path(__file__).resolve(), ROOT/'experiments/one_pole.py',
                               ROOT/'paper/sign-jets.md']}
    (ROOT/'results/sign_jets.json').write_text(json.dumps(out, indent=2)+'\n', encoding='utf8')
    print('Full and reduced kernels passed.', len(out['counts']), 'sign tests.')
