"""Integer checks for paper/cube-residue.md. Run with python -B."""
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
from pathlib import Path
from random import Random
import json

from sympy import Matrix
from paired_digits import finite, ternary

ROOT = Path(__file__).resolve().parents[1]


def mul(a, b):
    c = [0]*len(a)
    for i, x in enumerate(a):
        if x:
            for j in range(len(a)-i):
                c[i+j] += x*b[j]
    return c


def detpoly(a, step, n):
    out = [0]*(n+1)
    for j, x in enumerate(Matrix(a).charpoly().all_coeffs()):
        if j*step <= n:
            out[j*step] = int(x)*(-1)**j
    return out


def quotient(a, b):
    assert b[0] == 1
    c = []
    for j, x in enumerate(a):
        c.append(x-sum(b[j-i]*v for i, v in enumerate(c)))
    return c


def direct_poly(a):
    """Apply second differences in x on the original I+tA product."""
    k = len(a)
    ans = [0]*(2*k+1)
    for v in product(range(3), repeat=k):
        p = [(-2)**v.count(1)]+[0]*(2*k)
        for i, row in enumerate(a):
            r = [v[i], sum(x*y for x, y in zip(row, v))]+[0]*(2*k-1)
            p = mul(mul(p, r), r)
        ans = [x+y for x, y in zip(ans, p)]
    assert all(x % (2**k) == 0 for x in ans)
    return [x//(2**k) for x in ans]


def orders(a, top):
    k = len(a)
    n = 2*k
    cube = [[x**3 for x in row] for row in a]
    pref = quotient(detpoly(cube, 3, n), detpoly(a, 1, n))
    yield pref
    for j in range(1, top+1):
        total = [0]*(n+1)
        for picks in combinations_with_replacement(range(k), j):
            S = sorted(set(picks))
            powers = [3*picks.count(i) for i in S]
            den = prod(factorial(d) for d in powers)
            sums = [0]*(n+1)
            # Inactive coordinates of v vanish. The walks are on the full matrix.
            for q in product(*(range(d+1) for d in powers)):
                weight = (-1)**(3*j-sum(q))*prod(comb(d, v) for d, v in zip(powers, q))
                u = [0]*k
                for i, v in zip(S, q):
                    u[i] = v
                walks = [u]
                for _ in range(n):
                    walks.append([-sum(x*y for x, y in zip(row, walks[-1])) for row in a])
                cubes = [mul(mul(v, v), v) for v in zip(*walks)]
                p = [weight]+[0]*n
                for i in picks:
                    g = [-x for x in cubes[i]]
                    g[0] += u[i]**3
                    for l, w in enumerate(cube[i]):
                        if w:
                            for d in range(3, n+1):
                                g[d] -= w*cubes[l][d-3]
                    assert g[0] == 0 and all(x % 3 == 0 for x in g)
                    p = mul(p, g)
                sums = [x+y for x, y in zip(sums, p)]
            assert all(x % den == 0 for x in sums)
            total = [x+y//den for x, y in zip(total, sums)]
        assert not any(total[:j]) and all(x % (3**j) == 0 for x in total)
        yield mul(pref, total)


def cases():
    rng = Random(8164)
    for k in range(1, 7):
        for shift in [(0, 1, 2), (0, 0, 1)]:
            yield [[sum((i+d) % k == l for d in shift) for l in range(k)] for i in range(k)]
        yield [[int(i == l)*3 for l in range(k)] for i in range(k)]
        p = [rng.sample(range(k), k) for _ in range(3)]
        yield [[sum(u[i] == l for u in p) for l in range(k)] for i in range(k)]
        yield [[rng.randint(-3, 3) for _ in range(k)] for _ in range(k)]
        yield [[0]*k for _ in range(k)]


def run():
    assert __debug__
    data = []
    for a in cases():
        k = len(a)
        direct = direct_poly(a)
        assert direct[-1] == finite(a)
        top = 2*k if k <= 3 else (3 if k <= 5 else 2)
        values = []
        acc = [0]*len(direct)
        for j, row in enumerate(orders(a, top)):
            values.append(row[-1])
            acc = [x+y for x, y in zip(acc, row)]
            assert all((x-y) % 3**(j+1) == 0 for x, y in zip(acc, direct))
            if j < 4:
                assert acc[-1] % 3**(j+1) == ternary(a, j+1)[0]
        if top == 2*k:
            assert acc == direct
        data.append(dict(a=a, det=int(Matrix(a).det()), direct=direct, by_order=values))
    sources = [Path(__file__), ROOT/'experiments/paired_digits.py', ROOT/'paper/cube-residue.md']
    out = dict(sources={x.name: sha256(x.read_bytes()).hexdigest() for x in sources},
               cases=data, precision_checks=sum(len(x["by_order"]) for x in data),
               full_checks=sum(len(x["by_order"]) == len(x["direct"]) for x in data))
    (ROOT/'results/cube_residue.json').write_text(json.dumps(out, indent=2)+'\n', encoding='utf-8')
    print(len(data), out['precision_checks'], out['full_checks'])


if __name__ == '__main__':
    run()
