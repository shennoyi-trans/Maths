"""Exact finite checks for signed-chains.md and literal-slice.md, sections 4–5."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
import json
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORDS = range(4)


def move(x, link):
    if link & 4:
        x = (x >> 1) + 2*(x & 1)
    return x ^ (link & 3)


def matrix(links, z):
    t = [[1]*4, [0, z, 0, z], [0, 0, z, z], [1]*4]
    r = t
    for f in links:
        r = [[sum(row[move(i, f)]*col[i] for i in WORDS) for col in zip(*r)] for row in t]
    return r


def physical(links, z):
    # Sum directly over all private assignments, testing both original clauses.
    out = [[0]*4 for _ in WORDS]
    for a in WORDS:
        for xs in product(WORDS, repeat=len(links)+1):
            inputs = (a,)+tuple(move(x, l) for x, l in zip(xs, links))
            if all((not (x & 2) or x & 1 or b & 2) and
                   (not (x & 1) or x & 2 or b & 1) for x, b in zip(xs, inputs)):
                out[xs[-1]][a] += z**sum(x in (1, 2) for x in xs)
    return out


def factor(r, z):
    a, b, c, d = r
    assert a == d
    if b == c:
        if all(z*x == 2*y for x, y in zip(a, b)):
            return [([2, z, z, 2], [2*y//z for y in b])]
        return [([2, 0, 0, 2], a), ([0, 2, 2, 0], b)]
    assert all(u+v == z*x for x, u, v in zip(a, b, c))
    return [([2, z, z, 2], a), ([0, 1, -1, 0], [u-v for u, v in zip(b, c)])]


def chains():
    tests = Counter()
    for z in [1, 2, 5]:
        for length in range(2, 6):
            for w in product(range(8), repeat=length-1):
                r = matrix(w, z)
                ft = factor(r, z)
                one = all(row[0]*r[0][j] == row[j]*r[0][0] for row in r for j in WORDS)
                assert one == any((f & 3) in (1, 2) for f in w[:-1])
                assert len(ft) == 2-int(one)
                assert all(sum(u[i]*v[j] for u, v in ft) == 2*r[i][j]
                           for i, j in product(WORDS, repeat=2))
                if length <= 3 or (length == 4 and z == 1):
                    assert r == physical(w, z)
                    tests["clause_tables"] += 1
                tests["rank_"+str(len(ft))] += 1
    return dict(tests)


def interp(row, x, y):
    return (1-x)*((1-y)*row[0]+y*row[1])+x*((1-y)*row[2]+y*row[3])


def cauchy(L, t, i, j):
    return Fraction(prod(t-k for k in range(-L, L) if k != j-i),
                    prod(-k for k in range(-L, L) if k != 0))


def dense(links, order, signs, packets, L, t, z):
    # order lists physical wire ids around an alternating cycle.
    # Output tables see positions (0,1),(2,3),... and input tables see
    # positions (1,2),(3,4),..., (last,0), in that order.
    n = len(order)
    assert sorted(order) == list(range(n)) and n == 2*len(links)
    r = [physical(w, z) for w in links]
    ft = [factor(s, z) for s in r]
    def reads(packet, bits):
        fs = {}
        for i, a in enumerate(packet):
            f = sum(cauchy(L, t, i, j)*bits[b] for j, b in enumerate(packet))
            fs[a] = 1-f if signs >> a & 1 else f
        return fs

    def inputs(i):
        return order[2*i+1], order[(2*i+2) % n]

    def outputs(i):
        return order[2*i], order[2*i+1]

    # Entire joint value with no bond choices or packet endpoint expansion.
    answer = 0
    for x in product(range(2), repeat=n):
        f = {j: value for p in packets for j, value in reads(p, x).items()}
        answer += prod(interp(table[2*x[a]+x[b]], f[c], f[d])
                       for i, table in enumerate(r) for a,b in [outputs(i)]
                       for c,d in [inputs(i)])
    total = 0
    assert sum(packets, []) == order
    for terms in product(*ft):
        accum = [[1, 0], [0, 1]]
        for p in packets:
            tab = [[0, 0], [0, 0]]
            for word in product(range(2), repeat=len(p)):
                x = dict(zip(p, word))
                f = reads(p, x)
                for left, right in product(range(2), repeat=2):
                    val = 1
                    for i, (u, v) in enumerate(terms):
                        for kind, (a, b) in enumerate((outputs(i), inputs(i))):
                            # At the wrap of a single full packet, both endpoints
                            # are local. Smaller examples always have >=2 packets.
                            if a in x and b in x:
                                val *= interp(v, f[a], f[b]) if kind else u[2*x[a]+x[b]]
                            elif a in x:
                                val *= interp(v, f[a], right) if kind else u[2*x[a]+right]
                            elif b in x:
                                val *= (f[b] if left else 1-f[b]) if kind else int(x[b] == left)
                    tab[left][right] += val
            accum = [[sum(x*y for x,y in zip(row,col)) for col in zip(*tab)] for row in accum]
        total += accum[0][0]+accum[1][1]
    assert total == answer*(2**len(links))
    return str(answer)


def walsh(xs):
    a = xs.copy()
    h = 1
    while h < len(a):
        for i in range(len(a)):
            if i & h:
                u, v = a[i-h], a[i]
                a[i-h], a[i] = u+v, u-v
        h *= 2
    return a


def pair_checks():
    stats = Counter()
    examples = {}
    for p in (2, 3, 4):
        n = 2*p
        for source in permutations(range(n)):
            if any((x//2 == j//2) for j, x in enumerate(source)):
                continue
            if p == 4 and (source[0] != 2 or any(source[i] > source[i+1] for i in range(0,n,2))):
                continue
            stats['wirings'] += 1
            values = [0]*(1 << n)
            for x in range(1 << n):
                # A clause requires its external literal exactly at a 0,1 transition.
                need = sum(1 << i for i in range(n) if not x >> i & 1 and x >> (i^1) & 1)
                req = sum((1-(x >> j & 1)) << i for i, j in enumerate(source)) & need
                for a in range(1 << n):
                    values[a] += (a & need) == req
            spec = walsh(values)
            assert spec[0] == 12**p
            supports = []
            for mask, weight in enumerate(spec):
                heads = [mask >> (2*i) & 3 for i in range(p)]
                hits = Counter(j//2 for i,j in enumerate(source) if mask >> i & 1)
                valid = 3 not in heads and all(h or hits[i] != 1 for i,h in enumerate(heads))
                assert bool(weight) == valid
                if mask and weight:
                    supports.append(sum(int(h != 0) << i for i,h in enumerate(heads)))
                stats['frequencies'] += 1
            best = -1
            for k in range(1 << p):
                adj = [set() for _ in range(p)]
                for i, j in enumerate(source):
                    if k >> (i//2) & 1:
                        adj[j//2].add(i//2)
                valid = all(len(t) <= 1 for t in adj)
                for i in range(p):
                    seen = set()
                    while k >> i & 1 and adj[i] and valid:
                        if i in seen:
                            valid = False
                            break
                        seen.add(i)
                        i = next(iter(adj[i]))
                assert valid == (not any(s & k == s for s in supports))
                if valid:
                    best = max(best, k.bit_count())
                    bins = Counter()
                    for a, val in enumerate(values):
                        syndrome = tuple((a >> (2*i) & 3) if k >> i & 1 else
                                         (a >> (2*i) & 3).bit_count()%2 for i in range(p))
                        bins[syndrome] += val
                    assert set(bins.values()) == {12**p//(2**(p+k.bit_count()))}
                    stats['equal_cosets'] += len(bins)
                stats['sets'] += 1
            assert 6*best >= p
            examples.setdefault(str((p,best)), list(source))
    return dict(stats), examples


def graph_checks():
    # All subsets of the cyclic edge set, including paths and odd cycles.
    count = 0
    for n in range(3, 11):
        for edges in range(1 << n):
            cols = [0]*n
            d = 0
            if edges == (1 << n)-1:
                for i in range(n//2):
                    cols[2*i] = cols[2*i+1] = 1 << i
                d = n//2
                if n % 2:
                    cols[-1] = (1 << d)-1
            else:
                start = next(i for i in range(n) if not edges >> ((i-1)%n) & 1)
                j = 0
                while j < n:
                    i = (start+j) % n
                    cols[i] = 1 << d
                    if edges >> i & 1:
                        cols[(i+1) % n] = 1 << d
                        j += 1
                    d += 1
                    j += 1
            best = 0
            for s in range(1,1 << n):
                if s & ((s >> 1) | ((s & 1) << (n-1))) & edges:
                    continue
                y = 0
                for j in range(n):
                    if s >> j & 1:
                        y ^= cols[j]
                assert y
                best = max(best, s.bit_count())
            assert d == best
            count += 1
    return count


def square_checks():
    # Every labelled permutation of second destinations for four vertices,
    # first destinations fixed. The square wiring allows loops and parallel edges.
    records = []
    for q in permutations(range(4)):
        edges = [(i,(i+1)%4) for i in range(4)] + list(enumerate(q))
        hist = Counter()
        for mask in range(256):
            labels = list(range(4))
            for i,(v,w) in enumerate(edges):
                if mask >> i & 1:
                    labels = [labels[v] if z == labels[w] else z for z in labels]
            sizes = Counter(labels[v] for i,(v,w) in enumerate(edges) if mask >> i & 1)
            hist[max(sizes.values(),default=0)] += 3**(8-mask.bit_count())
        assert sum(hist.values()) == 4**8
        records.append([q, dict(sorted(hist.items()))])
    return records


if __name__ == '__main__':
    assert __debug__
    records = []
    for order in ([0,1,2,3,4,5],[4,5,2,3,0,1]):
        for lengths in [(3,3), (1,3,2), (2,2,2), (4,2)]:
            ps = []
            for h in lengths:
                start = sum(map(len, ps))
                ps.append(order[start:start+h])
            for links in [[(1,0),(3,5),(4,)],[(1,0),(2,4),(7,1,3)]]:
                for t,z in [(0,1),(9,1),(-7,2),(17,3)]:
                    y = dense(links,order,37,ps,4,t,z)
                    records.append(dict(order=order, packets=ps, links=links, signs=37, t=t,z=z,value=y))
    data = dict(chains=chains(), dense=records, pairs=pair_checks(), graphs=graph_checks(),
                squares=square_checks(), sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    print(data['chains'], len(data['dense']), data['pairs'][0], data['graphs'], len(data['squares']))
    (ROOT/'results/signed_chains.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
