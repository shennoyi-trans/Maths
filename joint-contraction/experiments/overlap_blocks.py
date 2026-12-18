"""Integer checks for overlap-blocks.md. Only standard library modules."""
from pathlib import Path
from hashlib import sha256
from itertools import product, combinations
from collections import Counter
import json
from twist_blocks import subspaces, parity, walsh

ROOT = Path(__file__).resolve().parents[1]


def bits(mask):
    while mask:
        one = mask & -mask
        yield one.bit_length()-1
        mask ^= one


def spans(generators):
    a = [0]
    for v in generators:
        a += [x ^ v for x in a]
    return a


def check_digits(f, z2, reconstruct=False):
    N = len(f)
    k = N.bit_length()-1
    assert N == 1 << k and sum(f) == z2 << (k-1)
    a = f[:]
    for i in range(k):
        for s in range(N):
            if s >> i & 1:
                a[s] -= a[s ^ (1 << i)]
    assert all(t % (1 << s.bit_count()) == 0 for s, t in enumerate(a[:-1]))
    assert (a[-1] - sum(f)) % N == 0
    if reconstruct:
        for p in range(1, k):
            y = [t if s.bit_count() < p else 0 for s, t in enumerate(a)]
            for i in range(k):
                for s in range(N):
                    if s >> i & 1:
                        y[s] += y[s ^ (1 << i)]
            assert all((v-w) % (1 << p) == 0 for v, w in zip(y, f))
    return a[-1]


def prior():
    source = ROOT/'results/twist_blocks.json'
    data = json.loads(source.read_bytes())
    assert data['sha256'] == sha256(Path(__file__).with_name('twist_blocks.py').read_bytes()).hexdigest()
    tests = odd = 0
    for record in data['cases']:
        a = record['numerators']
        N = len(a)
        assert walsh(a) == [x*(N//2) for x in record['counts']]
        for W in subspaces(N):
            if len(W) == N:
                continue
            covered = set(W)
            generators = []
            for i in range(N.bit_length()-1):
                if 1 << i not in covered:
                    generators.append(1 << i)
                    covered |= {x ^ (1 << i) for x in covered}
            reps = spans(generators)
            for t, count in enumerate(record['counts']):
                f = [sum((-1)**parity(t & (x^w))*a[x^w] for w in W) for x in reps]
                assert all(v % len(W) == 0 for v in f)
                check_digits([v//len(W) for v in f], count)
                tests += 1
                odd += count % 2
    return dict(subspace_twist_cases=tests, odd=odd, source_sha256=sha256(source.read_bytes()).hexdigest())


def example(core, partition, mixed, fresh, theta=0):
    n = len(core)
    q = n//3
    assert sorted(partition) == sorted(list(range(q))*3)
    E = [(i, j) for i, (u, v) in enumerate(core) for j in (u, v, 2*q+partition[i])]
    inc = [sum(1 << e for e, (i, j) in enumerate(E) if i == a or n+j == a) for a in range(2*n)]
    assert all(m.bit_count() == 3 for m in inc)
    b = sum(1 << e for j, triple in enumerate(mixed+fresh)
            for t, e in enumerate(bits(inc[n+j])) if triple >> t & 1)
    h = sum(t in (0, 7) for t in mixed)
    sig = b ^ theta
    edge_signs = [parity(sig & (3 << (3*i))) for i in range(n)]
    ell = min(sum((z >> u ^ z >> v ^ s) & 1 for (u, v), s in zip(core, edge_signs))
              for z in range(1 << (2*q)))
    P = sum(4 << (3*i) for i in range(n))
    wp = [1 << i for i in range(n)]
    gens = []
    for j in range(q):
        a, c, d = (wp[i] for i in bits(sum(1 << i for i, g in enumerate(partition) if g == j)))
        gens.extend((a ^ d, c ^ d))
    words = spans(gens)
    def retained(x):
        return sum(4 << (3*i) for i in bits(x))
    labels = {retained(x): i for i, x in enumerate(words)}
    # Independent route 1. Physical truth count of the two sheets.
    fails = []
    for i in range(n):
        for layer in (0, 1):
            lit = [(j+n*(layer ^ (theta >> e & 1)), b >> e & 1)
                   for e, (_, j) in enumerate(E) if E[e][0] == i]
            fails.append((sum(1 << j for j, _ in lit), sum(s << j for j, s in lit)))
    z2 = sum(all(w & m != t for m, t in fails) for w in range(1 << (2*n)))
    # Route 2. Generate all even subgraphs by elimination on incidence columns.
    basis, cycles = {}, []
    for e, (i, j) in enumerate(E):
        m, a = (1 << i) | (1 << (n+j)), 1 << e
        while m:
            u = m.bit_length()-1
            if u not in basis:
                basis[u] = (m, a)
                break
            r, s = basis[u]
            m, a = m ^ r, a ^ s
        else:
            cycles.append(a)
    assert len(cycles) == n+1
    def U(J):
        ids = [i for i in range(n) if not J & inc[n+i]]
        total = 0
        for values in product((-1, 0, 1), repeat=len(ids)):
            val = dict(zip(ids, values))
            a = 4**sum(x >= 0 for x in values)
            for i in range(n):
                fixed = [val[E[e][1]] == (b >> e & 1)
                         for e in range(3*i, 3*i+3) if val.get(E[e][1], -1) >= 0]
                factor = 8*int(all(fixed))
                if not J & inc[i]:
                    factor -= (32 >> len(fixed))*(1+int(len(fixed) == 3 and all(fixed)))
                a *= factor
                if not a:
                    break
            total += a
        assert total % (8**n) == 0
        return total//(8**n)
    direct = [0]*len(words)
    for J in spans(cycles):
        u = U(J)
        assert u % 2
        direct[labels[J & P]] += (-1)**(n+parity(J & sig))*u
    assert all(x % (2 << q) == 0 for x in direct)
    direct = [x//(2 << q) for x in direct]
    top = check_digits(direct, z2, True)
    # Route 3. Common supports, pinned spins and disconnected core tests.
    adj = [[] for _ in inc]
    for e, (i, j) in enumerate(E):
        if e % 3 != 2:
            adj[i].append((n+j, sig >> e & 1))
            adj[n+j].append((i, sig >> e & 1))
    def components(F):
        pot = {}
        comps = []
        for i in range(n+2*q):
            if i in pot or F >> i & 1:
                continue
            pot[i] = 0
            queue = [i]
            for j in queue:
                for t, s in adj[j]:
                    if F >> t & 1:
                        continue
                    z = pot[j] ^ s
                    if t not in pot:
                        pot[t] = z
                        queue.append(t)
                    elif pot[t] != z:
                        return None
            comps.append(sum(1 << j for j in queue if j < n))
        return comps, sum((pot.get(i, 0) ^ (sig >> (3*i+2) & 1)) << i for i in range(n))
    def common(T, Y):
        options = []
        for j in bits(Y):
            pins = {b >> e & 1 for e in bits(inc[n+j]) if not T >> (e//3) & 1}
            if len(pins) > 1:
                return 0
            options.append(pins or (0, 1))
        triples = [i for i in bits(T) if all(Y >> E[e][1] & 1 for e in range(3*i, 3*i+3))]
        total = 0
        for vals in product(*options):
            v = dict(zip(bits(Y), vals))
            total += 1 << sum(all(v[E[e][1]] == (b >> e & 1) for e in range(3*i, 3*i+3))
                              for i in triples)
        return total
    out = [0]*len(words)
    hist = Counter()
    pure_witness = None
    for T in range(1 << n):
        for Y in range(1 << n):
            X = Y >> (2*q)
            forbidden = T | sum(1 << i for i, g in enumerate(partition) if X >> g & 1)
            F = T | Y << n
            r0 = common(T, Y)
            if not r0:
                continue
            result = components(F)
            if result is None:
                continue
            comps, signmask = result
            g = forbidden.bit_count()-X.bit_count()+len(comps)-1
            assert F.bit_count() <= 10*g+h
            if h == 0:
                assert F.bit_count() <= 5*(g+1) and 9*g >= 2*ell
            if g == 0 and F and r0 % 2 and pure_witness is None:
                pure_witness = [T, Y, r0]
            hist[g] += 1
            term = (-1)**(n+T.bit_count())*(r0 << g)
            for j, x in enumerate(words):
                if not x & forbidden and not any(parity(x & c) for c in comps):
                    out[j] += term*(-1)**parity(x & signmask)
    assert out == direct
    return dict(n=n, core=core, partition=partition, b=b, theta=theta, h=h, ell=ell, z2=z2,
                top=top, words=words, blocks=out, terms_by_exponent=dict(sorted(hist.items())),
                pure_witness=pure_witness)


if __name__ == '__main__':
    assert __debug__
    K4 = list(combinations(range(4), 2))
    K33 = [(i, j) for i in range(3) for j in range(3, 6)]
    cases = [example([(0, 1)]*3, [0]*3, [1, 2], [1]),
             example(K4, [0, 1]*3, [1, 3, 5, 6], [2, 5]),
             example(K4, [0, 1]*3, [1, 3, 5, 6], [2, 5], 577),
             example(K4, [1]*3+[0]*3, [0]*4, [0]*2),
             example(K33, [0, 1, 2]*3, [1, 2, 5, 4, 1, 6], [2, 1, 4])]
    for c in cases:
        print(c['n'], c['ell'], c['z2'], c['top'], c['terms_by_exponent'], c['pure_witness'], flush=True)
    checks = prior()
    print(checks)
    record = dict(cases=cases, prior=checks, sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    (ROOT/'results/overlap_blocks.json').write_text(json.dumps(record, indent=2)+'\n', encoding='utf8')
