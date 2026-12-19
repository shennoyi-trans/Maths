"""Independent exact checks of (6)--(8) and the high end."""
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod
from random import Random
import json
from cube_residue import ROOT, Path, direct_poly, detpoly, mul, quotient, finite


def qpoly(a, S):
    """Compute Q(S) from the eliminated complement, not from (6)."""
    k = len(a)
    T = sorted(set(range(k))-set(S))
    n = 2*k
    b = [[-2*a[i][j] for j in T] for i in T]
    den = detpoly(b, 1, n) if T else [1]+[0]*n
    acc = [0]*(n+1)
    for v in product(range(3), repeat=len(S)):
        base = [sum(a[i][j]*x for j, x in zip(S, v)) for i in range(k)]
        h = [base[i] for i in T]
        rows = [[x, base[i]] for i, x in zip(S, v)]
        for d in range(2, n+1):
            for i, row in zip(S, rows):
                row.append(sum(2*a[i][j]*x for j, x in zip(T, h)))
            h = [sum(2*a[i][j]*x for j, x in zip(T, h)) for i in T]
        p = [(-2)**v.count(1)]+[0]*n
        for row in rows:
            p = mul(p, mul(row, row))
        acc = [x+y for x, y in zip(acc, p)]
    assert all(x % 2**len(S) == 0 for x in acc)
    return quotient([x//2**len(S) for x in acc], den)


def support(a, target):
    k = len(a)
    layer = []
    errors = []
    for s in range(k):
        row = [0]*(2*k+1)
        for S in combinations(range(k), s):
            row = [x+y for x, y in zip(row, qpoly(a, S))]
        layer.append(row)
        trunc = [sum((-1)**(s-i)*comb(k-i-1, s-i)*x for i, x in enumerate(v))
                 for v in zip(*layer)]
        d = 2*s+2
        assert trunc[:d] == target[:d]
        expected = (-3)**(s+1)*sum(finite([[a[i][j] for j in S] for i in S])
                                    for S in combinations(range(k), s+1))
        assert target[d]-trunc[d] == expected
        errors.append(expected)
    assert trunc[-1] == (1-(-3)**k)*target[-1]
    return errors


def residual(a):
    k = len(a)
    # Label both copies of a parallel pair.
    edges = [(i, k+j) for i, row in enumerate(a) for j, w in enumerate(row) for _ in range(w)]
    incident = [[] for _ in range(2*k)]
    for j, pair in enumerate(edges):
        for x in pair:
            incident[x].append(j)
    assert all(len(z) == 2 for z in incident)
    todo = set(range(len(edges)))
    cycles = []
    while todo:
        j = min(todo)
        x = edges[j][0]
        cycle = []
        while j in todo:
            cycle.append(x)
            todo.remove(j)
            x = sum(edges[j])-x
            j = sum(incident[x])-j
        assert x == cycle[0]
        cycles.append(cycle)
    ans = [0]*(2*k+1)
    for e in product(range(3), repeat=k):
        value = 1
        for cycle in cycles:
            z = 0
            for start in range(3):
                incoming = start
                weight = 1
                for x in cycle:
                    ref = e[x % k]
                    outgoing = 2-ref-incoming
                    if outgoing < 0:
                        break
                    if x < k and max(ref, incoming, outgoing) == 1:
                        weight *= 2
                    incoming = outgoing
                else:
                    if incoming == start:
                        z += weight
            value *= z
        ans[2*k-sum(e)] += value
    return ans, cycles


def run():
    assert __debug__
    rng = Random(9301)
    rows = []
    for k in range(1, 8):
        for sample in range(5):
            if sample == 0:
                p, q = range(k), [(i+1) % k for i in range(k)]
            else:
                p, q = rng.sample(range(k), k), rng.sample(range(k), k)
            a = [[int(p[i] == j)+int(q[i] == j) for j in range(k)] for i in range(k)]
            if sample == 4:
                a = [[rng.randint(-2, 2) for _ in range(k)] for _ in range(k)]
            direct = direct_poly(a)
            cycles = None
            if sample != 4:
                r, cycles = residual(a)
                assert r == direct
            err = support(a, direct)
            if sample == 0:
                assert err[:-1] == [(-3)**d*comb(k, d) for d in range(1, k)]
            rows.append(dict(matrix=a, cycles=cycles, target=direct, errors=err))
    sources = [Path(__file__), ROOT/'experiments/cube_residue.py', ROOT/'experiments/paired_digits.py',
               ROOT/'paper/cube-residue.md']
    out = dict(sources={x.name: sha256(x.read_bytes()).hexdigest() for x in sources},
               rows=rows, truncations=sum(len(r['errors']) for r in rows),
               reverse=sum(r['cycles'] is not None for r in rows))
    (ROOT/'results/cube_support.json').write_text(json.dumps(out, indent=2)+'\n', encoding='utf-8')
    print(len(rows), out['truncations'], out['reverse'])


if __name__ == '__main__':
    run()
