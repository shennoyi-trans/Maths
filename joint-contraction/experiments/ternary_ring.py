"""A single ordinary ring computes the first ternary digit of a cubic count."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json
from one_ring_middle import inspect, row
from uniform_ring import cnf_count

ROOT = Path(__file__).resolve().parents[1]
# Key = forbidden variable bit and direction (0 = read by variable).
WORDS = {(0, 0): '125403', (0, 1): '124053',
         (1, 0): '1360524', (1, 1): '1345062'}
GAP = '0231'


def route(word):
    k = len(word)
    path = [k, *range(1, k), 0]
    assert sorted(map(int, word)) == list(range(k))
    pairs = [path[int(d):int(d)+2] for d in word]
    assert all(i not in pair for i, pair in enumerate(pairs))
    return pairs


@cache
def matrix(word):
    if not word:
        return (1, 0, 0, 1)
    r = route(word)
    out = [0]*4
    for bits in product(range(2), repeat=len(r)+1):
        out[2*bits[0]+bits[-1]] += prod(row(bits[j], bits[a], bits[b], 1)
                                        for j, (a, b) in enumerate(r))
    return tuple(out)


def effective(word):
    a, b, c, d = matrix(word)
    return tuple(x % 3 for x in (a+c, b+d, a, b))


def certificates():
    assert effective(GAP) == (1,)*4 and effective('') == (1,1,1,0)
    for (bad, direction), w in WORDS.items():
        for i, j in product(range(2), repeat=2):
            x, y = (j, i) if direction else (i, j)
            assert effective(w)[2*i+j] == ((-1)**x * (not (y and x == bad))) % 3
    return {w: dict(M=matrix(w), FM_mod3=effective(w))
            for w in ['', GAP, *WORDS.values()]}


def injection(rows):
    # Augment along alternating paths, including when keys are orbit labels.
    owner, ans = {}, []
    for root in range(len(rows)):
        todo, prev = [root], {}
        for z in todo:
            for j in sorted(rows[z]):
                if j in prev:
                    continue
                prev[j] = z
                if j in owner:
                    todo.append(owner[j])
                    continue
                ans.append(None)
                while j is not None:
                    v = prev[j]
                    owner[j] = v
                    ans[v], j = j, ans[v]
                break
            else:
                continue
            break
        else:
            raise AssertionError(rows)
    return ans


def orbits(p):
    left = set(range(len(p)))
    out = []
    while left:
        v = min(left)
        cycle = []
        while v in left:
            cycle.append(v)
            left.remove(v)
            v = p[v]
        assert v == cycle[0] and len(cycle) >= 2
        out.append(cycle)
    return out


def skeleton(phi):
    n = len(phi)
    adj = [set() for _ in phi]
    for j, clause in enumerate(phi):
        assert len(clause) == len(set(map(abs, clause))) == 3
        for x in clause:
            assert 1 <= abs(x) <= n
            adj[abs(x)-1].add(j)
    assert all(len(a) == 3 for a in adj)
    match = injection(adj)
    adj = [{i for i, c in enumerate(match) if c in a} - {v}
           for v, a in enumerate(adj)]
    p = injection(adj)
    q = [-1]*n
    for v, a in enumerate(adj):
        q[next(iter(a-{p[v]}))] = v
    po, qo = orbits(p), orbits(q)
    blue = set(injection(po+qo)[:len(po)])
    # Each item is (source, target, original clause index), with None for gaps.
    arcs, paths = [], []
    for side, (perm, chosen) in enumerate([(p, set(range(n))-blue), (q, blue)]):
        source, target = n*side, n*(1-side)
        for i, t in enumerate(perm):
            arcs.append((source+i, target+t, match[i if side else t]))
            if i in chosen:
                arcs.append((source+i, target+i, match[i]))
            else:
                while t in chosen:
                    t = perm[t]
                paths.append((source+i, target+t))
    assert len(paths) == n
    for i, (source, _) in enumerate(paths):
        arcs.append((source, paths[(i+1) % n][1], None))
    assert Counter(s for s, _, _ in arcs) == Counter({i:2 for i in range(2*n)})
    assert Counter(t for _, t, _ in arcs) == Counter({i:2 for i in range(2*n)})
    return arcs


def compile_ring(phi, arcs):
    n = len(phi)
    signs = [{} for _ in phi]
    for c, clause in enumerate(phi):
        for x in clause:
            signs[abs(x)-1][c] = int(x > 0)
    special = []
    for a in signs:
        maj = int(sum(a.values()) >= 2)
        minority = [c for c, s in a.items() if s != maj]
        special.append((minority[0], 0) if minority else (min(a), 1))
    reads = [[] for _ in range(2*n)]
    for s, t, c in arcs:
        w = GAP
        if c is not None:
            var = min(s, t)
            assert c in signs[var] and max(s, t) >= n
            exceptional, bad = special[var]
            w = WORDS[bad, int(s >= n)] if c == exceptional else ''
        reads[s].append((t, w))
    return reads


def expand(reads):
    rows = [[] for _ in reads]
    for i, pair in enumerate(reads):
        for t, w in pair:
            if not w:
                rows[i].append(t)
                continue
            off = len(rows)
            rows[i].append(off)
            rows.extend([[off+a if a != len(w) else t for a in pair]
                         for pair in route(w)])
    routing = inspect(rows, [1]*len(rows))
    inverse = {a:i for i, a in enumerate(routing['P'])}
    cycle = [0]
    for _ in range(len(rows)-1):
        cycle.append(routing['Q'][inverse[cycle[-1]]])
    position = {a:i for i, a in enumerate(cycle)}
    pi = [position[inverse[v]] for v in cycle]
    assert sorted(pi) == list(range(len(rows)))
    assert all(z not in (i, (i+1) % len(rows)) for i, z in enumerate(pi))
    return rows, routing['ports'], pi


def contract(reads):
    # Eliminate the interiors using integer M, without any modular split.
    tables = []
    for i, ((s, w), (t, u)) in enumerate(reads):
        a, b = matrix(w), matrix(u)
        table = [sum(row(x, j, k, 1)*a[2*j+y]*b[2*k+z]
                     for j, k in product(range(2), repeat=2))
                 for x, y, z in product(range(2), repeat=3)]
        tables.append((i, s, t, table))
    return sum(prod(tab[4*x[i]+2*x[s]+x[t]] for i, s, t, tab in tables)
               for x in product(range(2), repeat=len(reads)))


def truth(phi):
    return sum(all(any(x[abs(t)-1] == (t > 0) for t in clause) for clause in phi)
               for x in product(range(2), repeat=len(phi)))


def cases():
    base = [[1,2,3]]*3
    for mask in range(512):
        yield [[(-1)**(mask >> (3*i+j) & 1)*v for j, v in enumerate(cl)]
               for i, cl in enumerate(base)]
    yield [[1,2,3],[-1,2,-4],[1,-3,4],[-2,3,4]]
    yield [[1,-2,3],[-1,2,3],[1,2,3],[4,5,6],[4,-5,6],[4,5,-6]]
    for n in (5,6,7,8):
        yield [[(-1)**((j*i+i+j*j//2) % 3 == 0)*(1+(i+j) % n)
                for j in (0,1,3)] for i in range(n)]


def main():
    assert __debug__
    stats = certificates()
    hist, sizes, raw, digest = Counter(), Counter(), [], sha256()
    for i, phi in enumerate(cases()):
        arcs = skeleton(phi)
        reads = compile_ring(phi, arcs)
        rows, ports, pi = expand(reads)
        n = len(phi)
        assert 12*n <= len(rows) <= 13*n
        count, z = truth(phi), contract(reads)
        assert count % 3 == z % 3
        hist[count % 3] += 1
        sizes[len(rows)] += 1
        digest.update(json.dumps([phi, pi, count, z]).encode())
        if i in (0, 1, 7, 42, 512, 513, 514):
            raw_z, width = cnf_count(ports)
            assert raw_z == z
            raw.append(dict(phi=phi, pi=pi, count=count, Z=z, cnf_variables=3*len(rows),
                            elimination_width=width))
    hashes = {p:sha256((ROOT/'experiments'/p).read_bytes()).hexdigest()
              for p in ('ternary_ring.py', 'one_ring_middle.py', 'uniform_ring.py')}
    result = dict(words=stats, residues=dict(hist), sizes=dict(sizes),
                  raw_checks=raw, cases_sha256=digest.hexdigest(), source=hashes)
    print(stats, hist, sizes, len(raw))
    (ROOT/'results/ternary_ring.json').write_text(json.dumps(result, indent=2)+'\n',encoding='utf8')


if __name__ == '__main__':
    main()
