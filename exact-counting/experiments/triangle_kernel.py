"""Exact checks for paper/triangle-kernel.md. Run with assertions enabled."""
from collections import Counter
from itertools import combinations, permutations, product
from hashlib import sha256
from pathlib import Path
from random import Random
import json

from sympy import Matrix, zeros, eye, kronecker_product

ROOT = Path(__file__).resolve().parents[1]
RNG = Random(712071)


def mat(rows):
    return Matrix([[int(j in r) for j in range(len(rows))] for r in rows])


def solve(rows, parts, b, refine):
    """Rational image coordinates. Materialize tiny local histograms only."""
    A = mat(rows)
    n = A.cols
    assert sorted(sum(parts, [])) == list(range(n))
    local, bases, offsets = [], [], []
    for part in parts:
        P = A[:, part]
        hist = Counter()
        for word in product(range(2), repeat=len(part)):
            z = tuple(P * Matrix(word))
            if all(z[i] <= b[i] and (not set(r) <= set(part) or z[i] == b[i])
                   for i, r in enumerate(rows)):
                hist[z] += 1
        if not hist:
            return 0, None
        local.append(hist)
        if refine:
            off = Matrix(next(iter(hist)))
            cols = Matrix.hstack(*(Matrix(w)-off for w in hist)).columnspace()
        else:
            off = zeros(n, 1)
            cols = P.columnspace()
        offsets.append(off)
        bases.append(Matrix.hstack(*cols) if cols else zeros(n, 0))
    H = Matrix.hstack(*bases)
    off = sum(offsets, zeros(n, 1))
    rhs = Matrix(b)-off
    R, pi = H.row_join(rhs).rref()
    if H.cols in pi:
        return 0, None
    sol = zeros(H.cols, 1)
    for i, j in enumerate(pi):
        sol[j] = R[i, -1]
    ker = H.nullspace()
    d = len(ker)
    if not refine:
        assert d == sum(P.cols for P in bases)-A.rank()
    M = zeros(n*len(parts), H.cols)
    start = 0
    for j, P in enumerate(bases):
        if P.cols:
            M[j*n:(j+1)*n, start:start+P.cols] = P
        start += P.cols
    y = Matrix.vstack(*offsets)+M*sol
    if d:
        D = M*Matrix.hstack(*ker)
        idx = list(D.T.rref()[1])
        assert len(idx) == d
        T = D*D[idx, :].inv()
        y -= T*y[idx, :]
    answer = 0
    for bits in product(range(2), repeat=d):
        word = y+T*Matrix(bits) if d else y
        count = 1
        for j, hist in enumerate(local):
            count *= hist[tuple(word[j*n:(j+1)*n, 0])]
        answer += count
    if refine:
        # Check the retained row tests alone, independently of the pivots above.
        test = H.T.rref()[1]
        check = 0
        for chosen in product(*[list(h.items()) for h in local]):
            u = [sum(w[i] for w, _ in chosen) for i in range(n)]
            assert all(u[i] == b[i] for i in test) == (tuple(u) == b)
            if tuple(u) == b:
                ways = 1
                for _, c in chosen:
                    ways *= c
                check += ways
        assert check == answer
    return int(answer), [d, len(pi)]


def cell(t):
    rows, parts = [], []
    for i in range(t):
        g = [t+5*i+a for a in range(5)]
        parts.append(g)
        for j, w in enumerate(("01", "02", "13", "024", "134", "234")):
            rows.append([g[int(a)] for a in w]+([(i+j) % t] if j < 3 else []))
    return rows, parts+[[i] for i in range(t)]


def rows3(t):
    # Three perfect incidence classes in the transposed system.
    rows = []
    for _ in range(3):
        a = list(range(3*t))
        RNG.shuffle(a)
        rows.extend([a[i:i+3] for i in range(0, 3*t, 3)])
    return rows


def raw(rows):
    m = [sum(1 << a for a in r) for r in rows]
    hist = Counter()
    for x in range(1 << len(m)):
        y = tuple((x & a).bit_count() for a in m)
        if max(y) <= 1:
            hist[y] += 1
    return hist


def test_quotient():
    cases = []
    for t in range(1, 6):
        rows, parts = cell(t)
        b = (1,)*(6*t)
        a, (d, _) = solve(rows, parts, b, False)
        assert 6*t-mat(rows).rank() == t+1 and d == 1 and a == 2**t+1
        if t <= 3:
            assert raw(rows)[b] == a
            assert solve(rows, parts, b, True) == (a, [1, 2*t-1])
        cases.append([t, d, a])
    checks = 0
    for t in (1, 2, 3):
        for _ in range(5):
            rows = rows3(t)
            hist = raw(rows)
            perm = list(range(3*t))
            RNG.shuffle(perm)
            parts = [perm[i:i+3] for i in range(0, len(perm), 3)]
            bs = set(hist) | {(1,)*(3*t), tuple(RNG.randrange(2) for _ in perm)}
            for b in sorted(bs):
                for refine in (False, True):
                    assert solve(rows, parts, b, refine)[0] == hist[b]
                    checks += 1
    return dict(cell_t_d_count=cases, comparisons=checks)


def parity(x):
    return x.bit_count() & 1


def sign(x):
    return 1-2*(x & 1)


def rank2(words):
    piv = {}
    for x in words:
        while x:
            i = x.bit_length()-1
            if i not in piv:
                piv[i] = x
                break
            x ^= piv[i]
    return len(piv)


def pf(a):
    if not a:
        return 1
    ans = 0
    for j in range(1, len(a)):
        if a[0][j]:
            ix = [i for i in range(1, len(a)) if i != j]
            ans += sign(j+1)*a[0][j]*pf([[a[i][l] for l in ix] for i in ix])
    return ans


def filter_audit(rows, D, modify):
    n = len(rows)
    B = [r[:] for i, r in enumerate(rows) if i not in D]
    F = [r for i, r in enumerate(rows) if i in D]
    for row in B:
        RNG.shuffle(row)
    m = len(B)
    ends = [tuple(i for i, r in enumerate(B) if j in r) for j in range(n)]
    w = [RNG.choice([-5, -2, 1, 3, 4]) for _ in range(n)]
    pos = [[3*i+r.index(j) for i, r in enumerate(B) if j in r] for j in range(n)]
    cross = []
    for i, j in combinations(range(n), 2):
        a, b = pos[i]
        c, d = pos[j]
        if (a < c < b) != (a < d < b):
            cross.append((i, j))
    if modify:
        cross += [tuple(row[:2]) for row in F]

    def q(x):
        return sum(((x >> i) & (x >> j) & 1) for i, j in cross) & 1

    def mask(r):
        return sum(1 << i for i in r)

    BM, FM = list(map(mask, B)), list(map(mask, F))
    C = [x for x in range(1 << n) if all(not parity(x & r) for r in BM)]
    K = [x for x in C if all(not parity(x & r) for r in FM)]
    h = len(C).bit_length()-len(K).bit_length()

    def polar(S):
        return rank2(sum((q(x ^ y) ^ q(x) ^ q(y)) << i for i, y in enumerate(S))
                     for x in S)
    r = polar(K)
    r0 = polar(C)
    if not modify:
        tau, rho = {}, {}
        for i, row in enumerate(B):
            for j, e in enumerate(row):
                a, b = pos[e]
                tau[a], tau[b] = b, a
                rho[3*i+j] = 3*i+(j+1) % 3
        unseen = set(tau)
        f = 0
        while unseen:
            f += 1
            u = min(unseen)
            while u in unseen:
                unseen.remove(u)
                u = rho[tau[u]]
        components = len(C).bit_length()-1-n+m
        assert r0 == n-m+2*components-f
    # Every row has odd size, so all ones is always an affine reference.
    ref = (1 << n)-1
    chars = set()
    total, support = 0, 0
    for a in range(1 << n):
        name = sum(parity(x & a) << i for i, x in enumerate(C))
        if name in chars:
            continue
        chars.add(name)
        coeff = sum(sign(q(ref ^ x) ^ parity(x & a)) for x in K)
        if not coeff:
            continue
        support += 1
        A = [[0]*m for _ in B]
        for z, (i, j) in enumerate(ends):
            A[i][j] += w[z]*sign(a >> z)
            A[j][i] = -A[i][j]
        total += coeff*sign(parity(a & ref))*pf(A)
        if len(chars) == len(C):
            break
    assert len(chars) == len(C) and support == 2**(h+r)
    raw_count = 0
    for x in range(1 << n):
        if all((x & row).bit_count() == 1 for row in BM+FM):
            val = 1
            for z in range(n):
                if (x >> z) & 1:
                    val *= w[z]
            raw_count += val
    assert total == raw_count*len(C)
    return h, r, r0, support, raw_count


def test_filter():
    records = []
    for t in (1, 2, 3, 4):
        for _ in range(4):
            rows = rows3(t)
            for D in combinations(range(3*t), t):
                if sorted(e for i in D for e in rows[i]) == list(range(3*t)):
                    for change in (False, True):
                        records.append(filter_audit(rows, D, change))
    return dict(tests=len(records), strict_rank_drop=sum(r < r0 for _, r, r0, *_ in records),
                max_support=max(x[3] for x in records), sample=records[-15:])


def enumerate_pm(a):
    def rec(prefix, cols, value):
        if len(prefix) == len(a):
            yield tuple(prefix), value
            return
        for j, w in enumerate(a[len(prefix)]):
            if w and not cols >> j & 1:
                yield from rec(prefix+[j], cols | 1 << j, w*value)
    return rec([], 0, 1)


def inversion(p):
    return sum(i > j for a, i in enumerate(p) for j in p[a+1:]) % 2


def test_seven():
    cnt = Counter()
    for p in permutations(range(7)):
        if all((j-i) % 7 in (0, 1, 3) for i, j in enumerate(p)):
            cnt[p[0], inversion(p)] += 1
    assert cnt == {(j, 0): 8 for j in (0, 1, 3)}
    out = []
    for k in (2, 3):
        a = [[0]*(7*k) for _ in range(7*k)]
        for j in range(k):
            for i in range(7):
                for offset in (0, 1, 3):
                    a[7*j+i][7*j+(i+offset) % 7] = RNG.choice([-2, -1, 1, 3])
            a[7*j][7*j] = 0
            a[7*j][7*((j+1) % k)] = 2
        total, ways = 0, 0
        for p, w in enumerate_pm(a):
            assert inversion(p) == ((k-1)*(p[0] == 7)) % 2
            ways += 1
            total += w
        a[0][7] *= sign(k-1)
        assert ways == 16**k+8**k and total == Matrix(a).det()
        out.append([k, ways, total])
    return out


BLOCK = [(i, j) for i in range(3) for j in range(3) if (i, j) != (0, 0)]
BLOCK += [(0, 3), (3, 3), (3, 0)]


def lift(v):
    a, b, c, d, e, f = v
    return Matrix([[a, -d, 0], [0, b, -e], [-f, 0, c]])


def test_obstruction():
    a = [[int((i, j) in BLOCK) for j in range(4)] for i in range(4)]
    cases = sorted((inversion(p) ^ (p[0] == 3), p) for p, _ in enumerate_pm(a))
    assert [i for i, _ in cases] == [0]*3+[1]*3
    for i, j in BLOCK:
        assert sum(sign(z) for z, p in cases if p[i] == j) == 0
    samples = []
    for _ in range(25):
        weights = {e: RNG.randrange(-4, 5) for e in BLOCK}
        values = []
        for _, p in cases:
            val = 1
            for e in enumerate(p):
                val *= weights[e]
            values.append(val)
        assert lift(values).rank() <= 2
        samples.append(lift(values))
    s = lift([1]*3+[-1]*3)
    assert s.det() == 2 and kronecker_product(s, s).rank() == 9
    assert max(kronecker_product(x, y).rank() for x, y in zip(samples, samples[1:])) == 4
    return dict(states=cases, tests=len(samples), double_target_rank=9, double_term_max=4)


def permanent_by_subsets(a):
    # Independent dynamic program for small test cases only.
    tab = {0: 1}
    for row in a:
        ret = Counter()
        for mask, count in tab.items():
            for j, w in enumerate(row):
                if w and not mask >> j & 1:
                    ret[mask | (1 << j)] += count*w
        tab = ret
    return tab.get((1 << len(a))-1, 0)


def test_replace():
    out = []
    for t in range(1, 6):
        E = [(i, (i+offset) % t) for i in range(t) for offset in (0, 1, 2)]
        base = [[E.count((i, j)) for j in range(t)] for i in range(t)]
        # Keep the original left vertices first, so the verification DP stays small.
        a = [[0]*(13*t) for _ in range(13*t)]
        for l, (u, v) in enumerate(E):
            p = t+4*l
            for i, j in BLOCK:
                a[p+i][p+j] = 1
            a[u][p+3] = a[p+3][v] = 1
        assert all(sum(r) == 3 for r in a) and all(sum(r) == 3 for r in zip(*a))
        P = permanent_by_subsets(base)
        new = permanent_by_subsets(a)
        assert new == P * 4**t * 6**(2*t)
        out.append([t, P, new])
    return out


def all_targets(rows, D):
    n = len(rows)
    order = [i for i in range(n) if i not in D]+list(D)
    m = n-len(D)
    keep = [j for j in range(n) if sum(j in rows[i] for i in D) == 1]
    extra = sorted(set(range(n))-set(keep))
    edges = [tuple(i for i in range(m) if j in rows[order[i]]) for j in keep]
    lists = [rows[i][:] for i in order]
    ends = [(i, j) for i in range(m) for j in lists[i] if j in keep]
    pos = [[ends.index((i, j)) for i in edges[u]] for u, j in enumerate(keep)]
    cross = [(i, j) for i, (a, b) in enumerate(pos) for j, (c, d) in enumerate(pos)
             if i < j and ((a < c < b) != (a < d < b))]
    words = range(1 << len(keep))
    q = [sum((x >> i) & (x >> j) & 1 for i, j in cross) & 1 for x in words]

    def polar(x, y):
        return q[x ^ y] ^ q[x] ^ q[y]

    def data(cols):
        masks = [sum(1 << i for i, j in enumerate(cols) if j in row) for row in lists]
        hist, refs = Counter(), {}
        for x in range(1 << len(cols)):
            u = [(x & r).bit_count() for r in masks]
            z = sum((b & 1) << i for i, b in enumerate(u))
            refs.setdefault(z, x)
            if max(u) <= 1:
                hist[z] += 1
        return masks, hist, refs

    masks, actual, refs = data(keep)
    C = [x for x in words if not any(parity(x & r) for r in masks[:m])]
    K = [x for x in C if not any(parity(x & r) for r in masks[m:])]
    R = [x for x in K if not any(polar(x, y) for y in K)]
    chars = {}
    for a in words:
        chars.setdefault(tuple(parity(x & a) for x in C), a)
    assert len(chars) == len(C)
    tables, labels = {}, {}
    for a in chars.values():
        A = [[0]*m for _ in range(m)]
        for j, (u, v) in enumerate(edges):
            A[u][v] += sign(a >> j)
            A[v][u] = -A[u][v]
        tables[a] = A
    counts = Counter()
    for z in range(1 << n):
        if z not in refs:
            assert not actual[z]
            continue
        ref = refs[z]
        label = tuple(q[x] ^ polar(ref, x) for x in R)
        ix = [i for i in range(m) if z >> i & 1]
        balanced = len(ix) == 2*(z >> m).bit_count()
        total, support = 0, []
        for a, A in tables.items():
            coeff = sum(sign(q[ref ^ x] ^ parity(x & a)) for x in K)
            assert bool(coeff) == (label == tuple(parity(a & x) for x in R))
            if not coeff:
                continue
            support.append(a)
            if balanced:
                total += coeff*sign(parity(a & ref))*pf([[A[i][j] for j in ix] for i in ix])
        assert len(support)*len(R) == len(C)
        assert labels.setdefault(label, support) == support
        assert total == actual[z]*len(C)
        if total:
            counts[z] = total//len(C)
    assert sum(map(len, labels.values())) == len(set().union(*labels.values()))
    shifts = [sum(polar(1 << j, y) << i for i, y in enumerate(R)) for j in range(len(keep))]
    assert 1 << rank2(shifts) == len(labels)
    exc = data(extra)[1]
    full = Counter()
    for z, v in counts.items():
        for y, w in exc.items():
            if not z & y:
                full[z | y] += v*w
    assert full == data(list(range(n)))[1]
    return len(labels), len(refs), bool(extra)


def test_targets():
    data = []
    for t in (2, 3):
        for _ in range(4):
            rows = rows3(t)
            choices = list(combinations(range(3*t), t))
            for D in choices[:1]+RNG.sample(choices, 8):
                data.append((3*t, *all_targets(rows, D)))
    return dict(instances=len(data), targets=sum(1 << n for n, *_ in data),
                feasible_parities=sum(k for _, _, k, _ in data),
                exceptional=sum(b for *_, b in data),
                distinct_supports=sorted(Counter(v for _, v, *_ in data).items()))


def combined(rows, D, b, w, change):
    n = len(rows)
    retained = [i for i in range(n) if i not in D]
    masks = [sum(1 << j for j in row) for row in rows]
    ends = [tuple(i for i in retained if j in rows[i]) for j in range(n)]
    assert max(map(len, ends)) <= 2
    cross = []
    for j, e in enumerate(ends):
        if len(e) != 2:
            continue
        u, v = e
        for k, f in enumerate(ends):
            if len(f) == 2 and j < k and not set(e) & set(f):
                if (u < f[0] < v) != (u < f[1] < v):
                    cross.append((j, k))
            if len(f) == 1 and u < f[0] < v:
                cross.append((j, k))
    if change:
        cross.extend(tuple(r[:2]) for r in rows)
    words = range(1 << n)
    phase = [sum((x >> j) & (x >> k) & 1 for j, k in cross) & 1 for x in words]
    targets = [tuple(parity(x & m) for m in masks) for x in words]
    C = [x for x in words if not any(targets[x][i] for i in retained)]
    K = [x for x in C if not any(targets[x])]
    rank = rank2(sum((phase[x] ^ phase[y] ^ phase[x ^ y]) << i for i, y in enumerate(K))
                 for x in K)
    h = (len(C)//len(K)).bit_length()-1
    if b not in targets or sum(b) % 3:
        return 0, h+rank, False
    ref = targets.index(b)
    keep = [i for i in retained if b[i]]
    dummy = len(keep) % 2
    size = len(keep)+dummy
    key = {v: i for i, v in enumerate(keep)}
    # Big radix evaluation for exact coefficient extraction on tiny cases.
    radix = 1 << (6*n+3)
    assert max(map(abs, w)) <= 4
    total, support, seen = 0, 0, set()
    # Use one coordinate character per basis element in the dual of C.
    selected, vectors = [], []
    for j in range(n):
        v = sum(((x >> j) & 1) << i for i, x in enumerate(C))
        if rank2(vectors+[v]) > len(vectors):
            selected.append(j)
            vectors.append(v)
    assert 1 << len(selected) == len(C)
    for bits in range(len(C)):
        a = sum(((bits >> i) & 1) << j for i, j in enumerate(selected))
        char = tuple(parity(x & a) for x in C)
        if char in seen:
            continue
        seen.add(char)
        c = sum(sign(phase[x ^ ref] ^ parity(a & x)) for x in K)
        if not c:
            continue
        support += 1
        A = [[0]*size for _ in range(size)]
        singles = [0]*len(keep)+[1]*dummy
        scale = 1
        for j, e in enumerate(ends):
            if any(u not in key for u in e):
                continue
            z = sign(a >> j)*w[j]*radix
            if len(e) == 2:
                A[key[e[0]]][key[e[1]]] += z
            elif e:
                singles[key[e[0]]] += z
            else:
                scale *= 1+z
        for i, j in combinations(range(size), 2):
            A[i][j] += singles[i]*singles[j]
            A[j][i] = -A[i][j]
        total += c*sign(parity(a & ref))*scale*pf(A)
        if len(seen) == len(C):
            break
    assert support == 1 << (h+rank)
    assert total % len(C) == 0
    total //= len(C)
    for _ in range(sum(b)//3):
        total = (total+radix//2)//radix
    return (total+radix//2) % radix-radix//2, h+rank, True


def test_combined():
    checks = evaluated = odd = all_types = 0
    for t in (1, 2, 3):
        for _ in range(4):
            rows = rows3(t)
            n = len(rows)
            w = [RNG.choice([-3, -2, 1, 4]) for _ in rows]
            expected = Counter()
            for bits in product(range(2), repeat=n):
                b = tuple(sum(bits[j] for j in r) for r in rows)
                if max(b) <= 1:
                    value = 1
                    for i, bit in enumerate(bits):
                        if bit:
                            value *= w[i]
                    expected[b] += value
            choices = [D for k in range(t, n+1) for D in combinations(range(n), k)
                       if len({j for i in D for j in rows[i]}) == n]
            groups = [choices[0], choices[-1]]+RNG.sample(choices, min(8, len(choices)))
            for D in groups:
                types = {sum(j in rows[i] for i in D) for j in range(n)}
                bs = set(expected) | {(1,)*n, tuple(RNG.randrange(2) for i in rows)}
                for b in sorted(bs):
                    for change in [False, True]:
                        ans, cost, used = combined(rows, D, b, w, change)
                        assert ans == expected[b], (rows, b, w, D, change, ans, expected[b])
                        checks += 1
                        evaluated += used
                        odd += used and sum(b[i] for i in range(n) if i not in D) % 2
                        all_types += used and len(types) == 3
    return dict(checks=checks, evaluated=evaluated, dummy=odd, all_three_types=all_types)


def test_uniform():
    # All hitting sets on duplicated K_3,3, and all polar changes by local products.
    left = [[3*i+j for j in range(3)] for i in range(3)]
    right = [[3*i+j for i in range(3)] for j in range(3)]
    rows = left+right+left
    masks = [sum(1 << j for j in row) for row in rows]
    K = [x for x in range(512) if not any(parity(x & w) for w in masks)]
    basis = []
    for x in K:
        if rank2(basis+[x]) > len(basis):
            basis.append(x)
    def pair(i, j):
        return sum((((x >> i & y >> j) ^ (x >> j & y >> i)) & 1) << (4*l+k)
                   for l, x in enumerate(basis) for k, y in enumerate(basis))
    def rk(a):
        return rank2([(a >> (4*i)) & 15 for i in range(4)])
    changes = [0]
    for i, j, _ in left+right:
        changes += [a ^ pair(i, j) for a in changes]
    out = Counter()
    for S in range(512):
        ix = [i for i in range(9) if S >> i & 1]
        ends = [[i for i in ix if j in rows[i]] for j in range(9)]
        if max(map(len, ends)) > 2:
            continue
        h = 5-rank2([masks[i] for i in ix])
        u = 6-len({i % 6 for i in ix})
        q = 0
        for i, e in enumerate(ends):
            if len(e) != 2:
                continue
            a, b = e
            for j, f in enumerate(ends):
                if len(f) == 2 and i < j and not set(f) & set(e):
                    if (a < f[0] < b) != (a < f[1] < b):
                        q ^= pair(i, j)
                if len(f) == 1 and a < f[0] < b:
                    q ^= pair(i, j)
        r = min(rk(q ^ c) for c in changes)
        assert h >= u-1 and r >= 2-4*u
        if u == 0:
            assert r == 2
        out[h+r] += 1
    return dict(sets=sum(out.values()), changes_per_set=len(changes), costs=sorted(out.items()))


def run():
    assert __debug__
    out = dict(quotient=test_quotient(), parity=test_filter(), determinant=test_seven(),
               linear_map=test_obstruction(), replacement=test_replace(), targets=test_targets(),
               combined=test_combined(), uniform=test_uniform())
    out["sha256"] = {f: sha256((ROOT/f).read_bytes()).hexdigest()
                     for f in ["experiments/triangle_kernel.py", "paper/triangle-kernel.md"]}
    (ROOT/"results/triangle_kernel.json").write_text(json.dumps(out, indent=2)+"\n", encoding="utf8")
    print(out)


if __name__ == "__main__":
    run()
