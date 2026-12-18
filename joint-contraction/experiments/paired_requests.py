"""Exact tests for paper/paired-requests.md. Run from the research root."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from math import comb, lcm, prod
from pathlib import Path
import json

from joint_scalar import channel, residue

ROOT = Path(__file__).resolve().parents[1]
MOD = 1 << 112


def masks(n, k):
    return [sum(1 << j for j in s) for s in combinations(range(n), k)]


def parity(rows, S):
    # No division. Multiply in the algebra with xi_y^2 = 1.
    vec = {0: 1}
    for i, row in enumerate(rows):
        if S >> i & 1:
            nxt = Counter()
            for mask, a in vec.items():
                for y, b in enumerate(row):
                    if b:
                        nxt[mask ^ (1 << y)] += a*b
            vec = nxt
    return vec


def factors(a, b):
    return [prod(b[i] if mask >> i & 1 else x for i, x in enumerate(a))
            for mask in range(1 << len(a))]


def read(W, bits):
    return [sum(x*y for x, y in zip(row, bits)) % MOD for row in W]


def trial(t, signs):
    # Four clauses, four variables, two K2,2 cycles and a crossing
    # matching. Each direction has two bits. Use the same channel for
    # every packet. Column reindexing also reindexes its row owner.
    w = [[residue(x, MOD) for x in row] for row in channel(8, t, 1)]
    def matrix(slots):
        return [[w[x][y] for y in slots] for x in slots]
    F, G = matrix([0, 1]), matrix([3, 0])
    cw, vw = matrix(range(4)), matrix([0, 2, 1, 3])
    qf, qg = [[parity(A, s) for s in range(4)] for A in (F, G)]
    def literal(pos, value):
        return value if signs >> pos & 1 else 1-value
    def internal(bits, part):
        c, v = read(cw, bits), read(vw, bits)
        # c[i,j] and v[i,j] have the same physical occurrence order.
        D = [prod(literal(6*part + 3*i + j, c[2*i+j]) for j in range(2))
             for i in range(2)]
        ab = [(v[i], v[2+i]) for i in range(2)]
        return D, ab
    inside = [[internal(x, side) for x in product(range(2), repeat=4)] for side in (0, 1)]
    outside = [(read(F, x), read(G, x)) for x in product(range(2), repeat=2)]
    direct = 0
    for inner in product(*inside):
        for outer in product(outside, repeat=2):
            term = 1
            for side in (0, 1):
                D, ab = inner[side]
                f, g = outer[side][0], outer[1-side][1]
                for i, (a, b) in enumerate(ab):
                    term *= (1-D[i]*literal(6*side+3*i+2, f[i]))
                    term *= (a*b*g[i]+(1-a)*(1-b)*(1-g[i]))
            direct = (direct+term) % MOD
    tables = []
    for side in (0, 1):
        table = Counter()
        for D, ab in inside[side]:
            A, B, C, H = [], [], [], []
            for i, (a, b) in enumerate(ab):
                bit = signs >> (6*side+3*i+2) & 1
                B.append(-(2*bit-1)*D[i])
                A.append(2*(1-(1-bit)*D[i])+B[-1]*sum(F[i]))
                H.append(a+b-1)
                C.append(2*(1-a)*(1-b)+H[-1]*sum(G[i]))
            for s, x in enumerate(factors(A, B)):
                for j, y in enumerate(factors(C, H)):
                    table[s, j] = (table[s, j]+x*y) % MOD
        tables.append(table)
    def options():
        for s, j, u in product(range(4), repeat=3):
            a, b = qf[s].get(u, 0) % MOD, qg[j].get(u, 0) % MOD
            if a*b % MOD:
                assert all(x.bit_count() >= u.bit_count() and
                           (x.bit_count()-u.bit_count()) % 2 == 0 for x in (s, j))
                yield (s, j, u), a, b
    entries = list(options())
    def cost(mask):
        return (comb(2, mask.bit_count())-1).bit_length()
    def profile(m):
        # Try different references to force direction changes.
        return tuple((x ^ y).bit_count() for x, y in zip(m, (0, 1, 2)))
    def route(m):
        return min(range(3), key=lambda i: (cost(m[i] ^ (0, 1, 2)[i]), i))
    result, removed, odd = 0, 0, 0
    ref = Counter()
    for (m, a, b), (n, c, d) in product(entries, repeat=2):
        value = tables[0][m[0], n[1]]*tables[1][n[0], m[1]]*a*b*c*d % MOD
        result += value
        ref[profile(m), profile(n)] += value
        if any(x.bit_count() > z[2].bit_count() for z in (m, n) for x in z[:2]):
            removed += value
        odd += int(value != 0)
    assert result % MOD == 16*direct % MOD and removed % MOD
    assert (result % MOD)//16 == direct % (MOD//16)
    # Compute (5) via separate end contributions. A sent mask has one
    # copy of its own local factor regardless of how many other masks fit.
    profiles = sorted(set(profile(m) for m, _, _ in entries))
    def routes(prof, fixed):
        k = min(range(3), key=lambda i: (comb(2, prof[i]), i)) if fixed < 0 else fixed
        by_code = {}
        for m, a, b in entries:
            if profile(m) != prof:
                continue
            left, right = by_code.setdefault(m[k], (Counter(), Counter()))
            if k == 0:
                left[m[0]] = 1
                right[m[1]] += a*b
            elif k == 1:
                left[m[0]] += a*b
                right[m[1]] = 1
            else:
                left[m[0]] = a
                right[m[1]] = b
        return list(by_code.values())
    checks = 0
    for fixed in (-1, 0, 1, 2):
        for p, q in product(profiles, repeat=2):
            total = 0
            for (l, r), (ll, rr) in product(routes(p, fixed), routes(q, fixed)):
                total += sum(tables[0][s,j]*x*y for s,x in l.items() for j,y in rr.items()) * (
                    sum(tables[1][s,j]*x*y for s,x in ll.items() for j,y in r.items()))
            assert (total-ref[p,q]) % MOD == 0
            checks += 1
    return dict(t=t, signs=signs, scalar=direct, scaled=result % MOD,
                recovered_mod_2_108=(result % MOD)//16,
                removed_if_ignoring_repeats=removed % MOD, assignments=4096,
                directions=sorted({route(m) for m, _, _ in entries}),
                nonzero_terms=odd, profile_checks=checks)


def valuation(x):
    assert x
    return (x & -x).bit_length()-1


def smith(matrix, precision):
    m = [list(row) for row in matrix]
    mod = 1 << precision
    pivots = []
    while m:
        low, i, j = min((valuation(x % mod) if x % mod else precision, i, j)
                        for i, row in enumerate(m) for j, x in enumerate(row))
        if low == precision:
            break
        pivots.append(low)
        pivot = m.pop(i)
        inv = pow(pivot[j] >> low, -1, mod)
        m = [[(x-(row[j] >> low)*inv*y) % mod for l, (x, y) in enumerate(zip(row, pivot))
              if l != j] for row in m]
    return pivots


def marked(d):
    L = 1 << (4*d).bit_length()
    t = 2*d+1
    scale = lcm(*range(1, L+1))
    E = [[scale//(t+2*i-2*j) for j in range(d)] for i in range(d)]
    # Only the even real prefix enters. The unused odd slots can have
    # centre hits, for which a stripped derivative is not a reciprocal.
    diff = [[sum((-1)**(i+j-x-y)*comb(i,x)*comb(j,y)*E[x][y]
                 for x in range(i+1) for y in range(j+1))
             for j in range(d)] for i in range(d)]
    def weights(i,j):
        out = Counter()
        for x in range(i+1):
            for y in range(j+1):
                out[min(x,y)] += comb(i,x)*comb(j,y)*diff[x][y]
        assert sum(out.values()) == E[i][j]
        return out
    grid = [[weights(i,j) for j in range(d)] for i in range(d)]
    selectors = masks(d, d//2)
    Q = [parity(E, s) for s in selectors]
    rows = []
    for s in selectors:
        c = {(0, 0): 1}
        for i in range(d):
            if s >> i & 1:
                nxt = Counter()
                for (u, a), z in c.items():
                    for j in range(d):
                        for b, v in grid[i][j].items():
                            nxt[u ^ (1 << j), a+b] += z*v
                c = nxt
        rows.append(c)
    direct = [[prod(sum(v*x for v, x in zip(E[i], xi)) for i in range(d) if s >> i & 1)
               for s in selectors] for xi in product((-1,1), repeat=d)]
    gram = [[sum(v*right.get(u, 0) for u,v in left.items()) for right in Q] for left in Q]
    assert all(gram[i][j]*(1 << d) == sum(r[i]*r[j] for r in direct)
               for i in range(len(Q)) for j in range(len(Q)))
    tails = []
    for threshold in (0, 1, d//2, d):
        mat = [[sum(v*right.get(u, 0) for (u, a), v in left.items() if a >= threshold)
                for right in Q] for left in rows]
        if threshold == 0:
            assert mat == gram
        pivots = smith(mat, 512)
        if threshold == 0:
            assert len(pivots) == len(Q)
        tails.append(dict(threshold=threshold, rank_mod_2_512=len(pivots),
                          smith_valuations=pivots,
                          matrix_hash=sha256(json.dumps(mat).encode()).hexdigest()))
    return dict(d=d, L=L, t=t, scale=scale, selectors=selectors, sign_vectors=len(direct),
                derivative_scale_v2=d*(1+valuation(L)-valuation(scale)), tails=tails)


def cuts():
    # Transverse partitions of 6 real bits. Enumerate all tensor indices
    # with nonzero weights, group by profile, and contract each cut.
    F = [(0, 1, 2), (3, 4, 5)]
    G = [(0, 3, 4), (1, 2, 5)]
    intersections = [tuple(sorted(set(x) & set(y))) for x in F for y in G]
    edges = [(0,1,F[0]),(0,2,F[1]),(3,5,G[0]),(4,5,G[1])] + [
        (1+i//2,3+i%2,x) for i,x in enumerate(intersections)]
    H = lcm(*range(1, 13))
    matrix = [[H//(7+2*i-2*j) for j in range(3)] for i in range(3)]
    Q = [parity(matrix, s) for s in range(8)]
    def sub(x, positions):
        return sum(((x >> p)&1) << i for i,p in enumerate(positions))
    def out(pack, u):
        return [(s, z) for s in range(64)
                if (z := prod(Q[sub(s,p)].get(sub(u,p), 0) for p in pack))]
    direct = Counter()
    tensors = [dict() for _ in range(6)]
    incident = [[i for i,(a,b,_) in enumerate(edges) if v in (a,b)] for v in range(6)]
    terms = 0
    for u in range(64):
        for (s, x), (j, y) in product(out(F,u), out(G,u)):
            values = tuple(sub(s if i<2 else j if i<4 else u, p)
                           for i,(_,_,p) in enumerate(edges))
            profile = tuple(v.bit_count() for v in values)
            factors = [s+2]+[Q[sub(m,p)][sub(u,p)] for m,pack in ((s,F),(j,G)) for p in pack]+[3*j+1]
            for v, f in enumerate(factors):
                key = tuple(values[i] for i in incident[v])
                assert tensors[v].setdefault(key, f) == f
            direct[profile] += (s+2)*x*y*(3*j+1)
            terms += 1
    patterns = Counter()
    for prof, answer in direct.items():
        cost = [(comb(len(p),k)-1).bit_length() for (_,_,p),k in zip(edges,prof)]
        def crossing(side):
            return [i for i,(a,b,_) in enumerate(edges) if side[a]!=side[b]]
        best, side = min((sum(cost[i] for i in crossing(x)), x)
                         for x in ((0,)+mask+(1,) for mask in product(range(2),repeat=4)))
        cut = crossing(side)
        patterns[''.join(map(str,side[1:5]))] += 1
        tables = []
        for shore in (0,1):
            vertices = [v for v in range(6) if side[v]==shore]
            ids = sorted(set(i for v in vertices for i in incident[v]))
            table = Counter()
            for vals in product(*(masks(len(edges[i][2]), prof[i]) for i in ids)):
                z = dict(zip(ids, vals))
                table[tuple(z[i] for i in cut)] += prod(
                    tensors[v].get(tuple(z[i] for i in incident[v]), 0) for v in vertices)
            tables.append(table)
        assert sum(x*tables[1][key] for key,x in tables[0].items()) == answer
    # Three disjoint 4-slot paths. Only the designated cut edge is free.
    sample = [(15,3,3),(3,15,3),(3,3,0)]
    q4 = [parity([[lcm(*range(1,16))//(9+2*i-2*j)
                   for j in range(4)] for i in range(4)], s) for s in range(16)]
    assert all(q4[s][u]*q4[j][u] for s,j,u in sample)
    costs = [(comb(12,sum(x[i].bit_count() for x in sample))-1).bit_length() for i in range(3)]
    path_cost = sum(min((comb(4,x.bit_count())-1).bit_length() for x in triple) for triple in sample)
    assert path_cost == 0 < min(costs)
    return dict(terms=terms, profiles=len(direct), placements=dict(patterns),
                mixed_sample=dict(masks=sample, whole=costs, mincut=path_cost))


def isolate():
    # One full packet with 5 hits and one two-row sparse packet.
    # Freeze cycle reads at their zero constant. Strip only the
    # common derivative of the sparse packet.
    L, t = 8, 3
    c = residue(channel(L, t, 0)[0][t], MOD)
    Z = 15
    kept = 0
    nonzero = 0
    for bits in range(1 << L):
        weight = prod((2-c if not bits >> i & 1 else -c)
                      for i in range(4)) % MOD
        total = 0
        for s in range(1 << (L-t)):
            # Omit only terms whose three matching masks have >=6 code bits.
            if (comb(L, s.bit_count())-1).bit_length() < 6:
                continue
            term = 1
            for i in range(L):
                hit = c if i < L-t else 0
                sign = bits >> i & 1
                if s >> i & 1:
                    term *= (1-2*sign)*hit*(-hit)
                else:
                    term *= (2*sign+(1-2*sign)*hit)*(2-hit)
            total += term
        nonzero += int(bool(total % MOD))
        kept = (kept + weight*total) % MOD
    assert Z.bit_count() == L//2
    expected = (2**L*(-c*c)**(L//2)*(2-c)**(L//2-t)*2**t) % MOD
    assert kept == expected and valuation(kept) == L+t
    H = lcm(*range(1, 6))
    E = [[H//(t+2*i-2*j) for j in range(2)] for i in range(2)]
    diff = E[1][1]-E[1][0]-E[0][1]+E[0][0]
    # w >= 1 requires row 1 and column 1 at order 1.
    sparse = -(1 << 2)*sum(diff*x[1] for x in product(range(2),repeat=2))
    assert diff < 0 and sparse*kept % MOD
    return dict(L=L, t=t, signings=1 << L, nonzero=nonzero,
                isolated=kept, valuation=valuation(kept), sparse_stripped=sparse)


def response():
    # One 5-edge path. Enumerate both internal literals on both sides.
    # Compare direct evaluations, multilinear coefficients and all cuts.
    W = [[residue(v, MOD) for v in row] for row in channel(8, 3, 1)]
    F, G = ([[W[i][j] for j in pos] for i in pos] for pos in ((0, 1),(3, 0)))
    def ends(mask, clause):
        A, B = [], []
        for i in range(2):
            a,b = [(mask >> (2*i+j)) & 1 for j in range(2)]
            if clause:
                D = (1-a)*b
                B.append((1-2*i)*D)
                A.append(2*(1-(1-i)*D)+B[-1]*sum(F[i]))
            else:
                B.append(a+b-1)
                A.append(2*(1-a)*(1-b)+B[-1]*sum(G[i]))
        return factors(A,B)
    def coeff(clause):
        tab = [ends(x, clause) for x in range(16)]
        for bit in (1,2,4,8):
            for i in range(16):
                if i & bit:
                    tab[i] = [(x-y) % MOD for x,y in zip(tab[i],tab[i^bit])]
        return tab
    def powers(z):
        return [prod(x for i,x in enumerate(z) if mask >> i & 1) % MOD for mask in range(16)]
    left = [2, 3, 5, 7]
    right = [11, 13, 17, 19]
    direct = 0
    for x in product(range(2), repeat=2):
        f, g = read(F,x), read(G,x)
        term = 1
        for i in range(2):
            a,b = left[2*i:2*i+2]
            p,q = right[2*i:2*i+2]
            term *= (1-(1-a)*b*(f[i] if i else 1-f[i]))
            term *= (1-p)*(1-q)+(p+q-1)*g[i]
        direct += term
    chain = [[powers(left)], coeff(True),
             [[parity(F,i).get(j,0) for j in range(4)] for i in range(4)],
             [[parity(G,j).get(i,0) for j in range(4)] for i in range(4)],
             list(zip(*coeff(False))), [[x] for x in powers(right)]]
    lengths = (4,2,2,2,4)
    ref = Counter()
    for ids in product(*(range(1 << d) for d in lengths)):
        v = (0,)+ids+(0,)
        z = prod(m[v[i]][v[i+1]] for i,m in enumerate(chain)) % MOD
        if z:
            ref[tuple(x.bit_count() for x in ids)] += z
    assert (sum(ref.values())-4*direct) % MOD == 0
    checks = 0
    for prof,total in ref.items():
        sets = [[0]]+[masks(n,k) for n,k in zip(lengths,prof)]+[[0]]
        for cut in range(1,6):
            a,b = {0:1},{0:1}
            for k in range(cut):
                a = {j:sum(x*chain[k][i][j] for i,x in a.items()) for j in sets[k+1]}
            for k in reversed(range(cut,6)):
                b = {i:sum(chain[k][i][j]*x for j,x in b.items()) for i in sets[k]}
            assert (sum(a[i]*b[i] for i in a)-total) % MOD == 0
            checks += 1
    return dict(profiles=len(ref),checks=checks,direct=direct % MOD)



if __name__ == '__main__':
    files = ['experiments/paired_requests.py','experiments/joint_scalar.py','experiments/near_reads.py',
             'paper/paired-requests.md','paper/paired-requests-zh.md','paper/near-reads.md',
             'paper/alternating-reads.md','sources/openai_quantitative_contraction.tex']
    out = dict(cubic=[trial(t,s) for t,s in [(1,0),(5,1746),(-3,3923)]],
               cuts=cuts(), isolated=isolate(), response=response(), gram=[marked(d) for d in (4,6,8)],
               sha256={f:sha256((ROOT/f).read_bytes()).hexdigest() for f in files})
    text = json.dumps(out, indent=2)
    (ROOT/'results/paired_requests.json').write_text(text+'\n',encoding='utf8')
    print(text)
