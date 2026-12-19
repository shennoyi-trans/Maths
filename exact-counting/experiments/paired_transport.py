"""Integer and rational replays for paired-transport.md, with no numerical tolerances."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product, combinations, permutations
from math import prod
from pathlib import Path
from random import Random
import json

from sympy import Matrix, diag, eye, zeros

ROOT = Path(__file__).resolve().parents[1]
rng = Random(117713)


def perm(M):
    if not M:
        return 1
    return sum(prod(row[j] for row, j in zip(M, p)) for p in permutations(range(len(M))))


def perm_dp(a):
    tab = {0: 1}
    for row in a:
        nxt = Counter()
        for used, val in tab.items():
            for i, x in enumerate(row):
                if x and not (used >> i & 1):
                    nxt[used | (1 << i)] += x*val
        tab = nxt
    return tab.get((1 << len(a))-1, 0)


def minor(A, I, J):
    return A.extract(I, J).det() if len(I) == len(J) else 0


def kernel(L, T, mask=False):
    grid = list(range(-L, L))
    den = prod(-t for t in grid if t)
    def val(i, j):
        if mask and (j-i) % 2:
            return 0
        hit = (j-i)//(1+mask)
        num = prod(T-t for t in grid if t != hit)
        q = Q(int(num), den)
        assert q.denominator % 2
        return q
    return Matrix(L, L, val)


def transport():
    count = localized = 0
    L = 4
    for t in range(-L, L):
        W = kernel(L, t)*kernel(L, t, True).T
        for i, j in product(range(L), repeat=2):
            assert not W[i, j] or i-j == t
            localized += int(W[i, j] != 0)
    for T in [0, 1, -2, 6, 9]:
        F, G = kernel(L, T), kernel(L, T, True)
        W = F*G.T
        slots = range(L)
        P = Matrix([[1, 0, 1, 0], [0, 1, 0, 1]])
        X, Y = diag(1, 3, -2, 5), diag(2, 4, -3, 1)
        value = joined = 0
        for k in range(L+1):
            S = list(combinations(slots, k))
            for I, J in product(S, repeat=2):
                v = minor(W, I, J)
                assert v == sum(minor(F, I, U)*minor(G, J, U) for U in S)
                count += 1
                value += v*v*prod(int(X[i, i]) for i in I)*prod(int(Y[j, j]) for j in J)
                if k == 2:
                    joined += v*minor(P, (0, 1), I)*minor(P, (0, 1), J)
        assert value == (eye(L)+X*W*Y*W.T).det()
        assert joined == (P*W*P.T).det()
    # Verify the profile sign step in (3) by actually sorting each local block.
    checks = 0
    for _ in range(16):
        groups = [1, 0, 1, 2, 0, 2]
        targets = [(0, 1), (0, 1), (1, 2), (2, 0)]
        def rand():
            return rng.choice([-2, -1, 1, 3])
        H = Matrix(6, 6, lambda i, j: rand() if groups[i] == groups[j] else 0)
        U, V = [Matrix(6, 4, lambda i, j: rand() if groups[i] == targets[j][t] else 0)
                for t in (0, 1)]
        W = H+U*V.T
        for k in (0, 2, 4, 6):
            I, J = [sorted(rng.sample(range(6), k)) for _ in range(2)]
            sums = 0
            for mask in range(16):
                ids = [i for i in range(4) if mask >> i & 1]
                D = H.extract(I, J).row_join(U.extract(I, ids)).col_join(
                    (-V.extract(J, ids).T).row_join(zeros(len(ids), len(ids))))
                r = [groups[i] for i in I]+[targets[i][1] for i in ids]
                c = [groups[j] for j in J]+[targets[i][0] for i in ids]
                phase = sum(x > y for z in (r, c) for i, x in enumerate(z)
                            for j, y in enumerate(z) if j > i and j >= k)
                sums += (-1)**phase * prod(minor(D, [i for i, x in enumerate(r) if x == g],
                                                  [i for i, x in enumerate(c) if x == g])
                                          for g in range(3))
            assert sums**2 == minor(W, I, J)**2
            checks += 1
    return dict(minors=count, node_hits=localized, sorted_squares=checks)


def triangles():
    out = []
    for n in (3, 6, 9):
        rows = [[i, (i+1) % n, (i+2) % n] for i in range(n)]
        ports = [[3*i+j for i, r in enumerate(rows) for j, v in enumerate(r) if v == a]
                 for a in range(n)]
        for p in ports:
            rng.shuffle(p)
        rho = {x: y for p in ports for x, y in zip(p, p[1:]+p[:1])}
        coeff = Counter()
        for picks in product(range(3), repeat=n):
            source = [3*i+j for i, j in enumerate(picks)]
            dest = [rho[x]//3 for x in source]
            if len(set(dest)) != n:
                continue
            inv = sum(a > b for i, a in enumerate(dest) for b in dest[i+1:])
            key = sum(1 << x for x in source) ^ sum(1 << rho[x] for x in source)
            coeff[key] += (-1)**inv
        raw = sum(all(sum(word[j] for j in r) == 1 for r in rows)
                  for word in product([0, 1], repeat=n))
        assert coeff[0] == raw
        for _ in range(8):
            z = rng.getrandbits(3*n)
            A = zeros(n)
            for x, y in rho.items():
                A[x//3, y//3] += (-1)**(((z >> x) ^ (z >> y)) & 1)
            assert A.det() == sum(v*(-1)**((z & h).bit_count()) for h, v in coeff.items())
        # Independent reconstruction of (12) from character boundaries.
        for key in coeff:
            if not key:
                continue
            steps = {}
            for v, p in enumerate(ports):
                e = [i for i in p if key >> i & 1]
                if not e:
                    continue
                assert len(e) == 2
                u = next(i for i in e if rho[i] in e)
                steps[v] = (u//3, rho[u]//3, rho[rho[u]]//3)
            adj = {}
            for v, (a, b, _) in steps.items():
                adj.setdefault(a, []).append(v)
                adj.setdefault(b, []).append(v)
            unseen = set(steps)
            cyc = []
            while unseen:
                i = steps[min(unseen)][0]
                seq = []
                while any(v in unseen for v in adj[i]):
                    v = next(v for v in adj[i] if v in unseen)
                    unseen.remove(v)
                    a, b, c = steps[v]
                    seq.append((i == b, c))
                    i = a if i == b else b
                cyc.append(seq)
            total = 0
            for orient in product(range(2), repeat=len(cyc)):
                extra = [c for flip, seq in zip(orient, cyc) for rev, c in seq if rev != flip]
                if len(set(extra)) != len(extra) or set(extra) & set(adj):
                    continue
                left = set(range(n))-set(extra)-set(adj)
                full = [{x//3 for x in p} for v, p in enumerate(ports)
                        if v not in steps and {x//3 for x in p} <= left]
                if len(left) % 3 == 0:
                    count = sum(set().union(*sel) == left for sel in combinations(full, len(left)//3))
                    total += (-1)**(len(steps)+len(extra)-len(cyc))*count
            assert total == coeff[key]
        out.append(dict(n=n, answer=raw, characters=len(coeff), cancelled=sum(v == 0 for v in coeff.values())))
    # Nonzero T: check the whole Laurent projection by a sign average.
    P = Matrix(3, 9, lambda i, j: int(j//3 == i))
    rho = [(i+3) % 9 for i in range(9)]
    for T in (0, 1, 5):
        U = P*diag(kernel(4, T), kernel(4, T), 1)
        total = 0
        for z in range(64):
            D = zeros(9)
            for i, j in enumerate(rho):
                D[i, j] = (-1)**(((z >> i) ^ (z >> j)) & 1)
            total += (U*D*U.T).det()
        assert total == 64*sum(U[:, [j, j+3, j+6]].det()**2 for j in range(3))
    return out


def matchings(a):
    def rec(bits, p):
        if len(p) == len(a):
            yield p
            return
        for j in a[len(p)]:
            if not bits >> j & 1:
                yield from rec(bits | 1 << j, p+[j])
    return list(rec(0, []))


def square():
    bad = matchings([[0,5,4],[1,4,2],[2,3,0],[3,2,5],[4,0,1],[5,1,3]])
    assert (len(bad),sum(p[0]==0 for p in bad)) == (18,7)
    rows = [[0, 2, 3], [1, 3, 0], [2, 0, 1], [3, 1, 2]]
    flip = {(1, 3), (1, 0), (3, 2)}
    A = Matrix(4, 4, lambda i, j: (1-2*int((i, j) in flip))*int(j in rows[i]))
    assert A.det() == -3 and len(matchings(rows)) == 9
    seven = [[0, 6, 2], [1, 3, 4], [2, 5, 1], [3, 4, 0], [4, 1, 5], [5, 0, 6], [6, 2, 3]]
    neg = {(0, 6), (1, 3), (2, 5), (3, 4), (3, 0), (4, 1), (4, 5), (5, 0), (6, 2), (6, 3)}
    sig = []
    for j in seven[0]:
        signed = []
        for p in permutations(range(7)):
            if p[0] == j and all(v in seven[i] for i, v in enumerate(p)):
                inv = sum(a > b for i, a in enumerate(p) for b in p[i+1:])
                signed.append((-1)**(inv+len(set(enumerate(p)) & neg)))
        sig.append([len(signed), sum(signed)])
    assert sig == [[9, 3], [9, -3], [9, -3]]
    # Actual attached graph with four interacting blocks.
    B = zeros(28)
    for i, r in enumerate(rows):
        for t, j in enumerate(r):
            B[j, 7*i+seven[0][t]] = A[i, j]*(-1 if t == 2 else 1)
        for l in range(1, 7):
            for j in seven[l]:
                B[4+6*i+l-1, 7*i+j] = -1 if (l, j) in neg else 1
    assert all(sum(map(abs, r)) == 3 for r in B.tolist()+B.T.tolist())
    answer = perm_dp([[abs(int(v)) for v in r] for r in B.tolist()])
    assert B.det() == 3**4*A.det() and B.det()**2 == answer
    return dict(signature=sig, combined=int(B.det()), count=answer)


def residual(a):
    # Each explicit row is processed twice, two hits required per column.
    t = len(a)
    tab = {(0,)*t: 1}
    for r in a:
        for _ in range(2):
            nxt = Counter()
            for counts, num in tab.items():
                for j in r:
                    if counts[j] < 2:
                        v = list(counts)
                        v[j] += 1
                        nxt[tuple(v)] += num
            tab = nxt
    return tab.get((2,)*t, 0)


def six():
    edges = list(combinations(range(4), 2))
    for a, b in combinations(range(6), 2):
        assert perm([[int(i in e) for j, e in enumerate(edges) if j not in (a, b)]
                     for i in range(4)]) == 2
    T = zeros(9)
    for a, b, x, y, z in product(range(3), repeat=5):
        if a+x == 2 and b+y <= 2 and x+y+z == 2:
            T[3*a+b, 3*(b+y)+z] += 1 if 2 in (x, y, z) else 2
    out = []
    for k in range(3, 12):
        rows = [[i, (i+1) % k, (i+2) % k] for i in range(k)]
        N = residual(rows)
        assert N == (T**k).trace()
        if k % 3:
            assert N % 2
        if k <= 7:
            ps = matchings(rows)
            check = 0
            for p, q in product(ps, repeat=2):
                inv = [p.index(i) for i in range(k)]
                left = {i for i in range(k) if p[i] != q[i]}
                ell = len(left)
                while left:
                    ell -= 1
                    j = min(left)
                    while j in left:
                        left.remove(j)
                        j = inv[q[j]]
                check += 1 << ell
            assert check == N
        if k <= 5:
            A = [[0]*(6*k) for _ in range(6*k)]
            for j in range(k):
                for i in range(4):
                    for v, e in enumerate(edges):
                        A[2*k+4*j+i][6*j+v] = int(i in e)
            for i, r in enumerate(rows):
                for t, j in enumerate(r):
                    for u in range(2):
                        A[2*i+u][6*j+2*t+u] = 1
            assert all(sum(r) == 3 for r in A+list(zip(*A)))
            assert perm_dp(A) == N*2**k
            for _ in range(4):
                S = Matrix([[rng.choice([-1, 1])*x for x in r] for r in A])
                assert S.det() % 2**k == 0
        out.append([k, N, N*2**k])
    return dict(values=out, trace_100=str(2**100*int((T**100).trace())))


def xor_checks():
    table = [[0,-1,-1,1],[0,0,1,1],[0,-1,1,-1],[1,0,-1,-1]]
    def sub(I, J):
        return perm([[w for j, w in enumerate(row) if j not in J]
                     for i, row in enumerate(table) if i not in I])
    sig = [sub([], []), sub([0,1], [0,1])]+[sub([i],[j]) for i,j in product(range(2),repeat=2)]
    assert sig == [0,0,2,0,0,2]
    # Full signed incidence before degree repair. Sparse row ordering
    # follows the exclusive-or devices, with pruning on the last available row.
    results = []
    for rows in ([[0,1,2]]*3, [[i,(i+1)%4,(i+2)%4] for i in range(4)]):
        n = len(rows)
        edges = []
        idx = Counter()
        for i, row in enumerate(rows):
            for v in row:
                j = idx[v]
                idx[v] += 1
                edges.append((3*v+j, 3*v+(j+1)%3, 1))
        idx.clear()
        for i, row in enumerate(rows):
            for l, v in enumerate(row):
                k = 4*n+4*(3*i+l)
                vport = 3*v+idx[v]
                idx[v] += 1
                edges.extend([(vport, k, 1), (k, vport, 1), (3*n+i,k+1,1), (k+1,3*n+i,1)])
                edges.extend((k+x,k+y,table[x][y]) for x,y in product(range(4),repeat=2)
                             if table[x][y])
        N = 16*n
        # Expand signed devices via independent cofactor summation, eliminating
        # their internal columns together when the last row is processed.
        order = list(range(3*n))
        for i in range(n):
            order.append(3*n+i)
            order.extend(range(4*n+12*i,4*n+12*(i+1)))
        answer = sparse_perm(N, edges, order)
        raw = sum(all(sum(bits[i] for i in row)==1 for row in rows)
                  for bits in product(range(2),repeat=n))
        assert answer == raw*2**(3*n)
        repaired, new_count, new_order = repair(N, edges, order)
        assert sparse_perm(new_count,repaired,new_order) == answer
        results.append([N,new_count,answer,raw])
    return dict(signature=sig, systems=results)


def repair(n, edges, order):
    # Replace a high degree vertex on either shore by an alternating path.
    E = [list(e) for e in edges]
    old = n
    for side in (0,1):
        for i in range(old):
            incidents = [z for z in E if z[side]==i]
            if len(incidents)<=3:
                continue
            prev = i
            for z in incidents[1:]:
                z[side] = n
                E += [[prev,n,1] if side==0 else [n,prev,1],[n,n,1]]
                order.insert(order.index(prev if side==0 else next(e[0] for e in E if e[1]==prev))+1,n)
                prev = n
                n += 1
    free = []
    for side in (0,1):
        deg = Counter(e[side] for e in E)
        free.append([i for i in range(n) for _ in range(3-deg[i])])
    assert len(free[0])==len(free[1])
    E += [[i,j,0] for i,j in zip(*free)]
    assert all(Counter(e[side] for e in E)=={i:3 for i in range(n)} for side in (0,1))
    assert sorted(order)==list(range(n))
    return E,n,order


def sparse_perm(n, edges, order):
    adj = [[] for _ in range(n)]
    for i, j, w in edges:
        if w:
            adj[i].append((j, w))
    last = {}
    for i in order:
        for j, _ in adj[i]:
            last[j] = i
    need = Counter()
    for j, i in last.items():
        need[i] |= 1 << j
    tab = {0: 1}
    for i in order:
        ret = Counter()
        for mask, ways in tab.items():
            if not ways:
                continue
            for j, w in adj[i]:
                if mask >> j & 1:
                    continue
                new = mask | (1 << j)
                if new & need[i] == need[i]:
                    ret[new] += ways*w
        tab = ret
    return tab.get((1 << n)-1, 0)


def mul(a, b):
    return tuple(x*y for x, y in zip(a, b))


def L(a):
    A,B,C = a
    return (A+2*B+C, 2*(A+B), A)


def cube(a):
    return L(L(L(a)))


def ratios(a):
    A,B,C = a
    return Q(B,A), Q(C,A), Q(B*B,A*C)


def catalog(d):
    one = (1,1,1)
    scale = mul(cube(one),cube(one))
    triples = [one]
    for _ in range(d):
        triples = [item for a in triples for item in (cube(a),mul(cube(a),scale))]
    assert len(set(ratios(a) for a in triples)) == 2**d
    all_words = triples+list(map(cube,triples))
    assert all(A%2 and C%2 for A,B,C in all_words)
    y = {ratios(a)[1]:a for a in all_words}
    beta = {ratios(a)[2]:a for a in all_words}
    assert len(y)**2 >= 2**d and 4*len(beta)**2 >= 2**d
    return y, beta


def physical_menu():
    # Build the actual cubic two-terminal graphs, and enumerate all
    # conditional flows with pruning as soon as each column closes.
    def graph(ops):
        cells = []
        u = 0
        for d in ops:
            cells.append(u)
            for j in range(u,u+d):
                if j+1 < u+d:
                    yield j,j+1
                    yield j+1,j
                yield j,j
                if j+1 == u+d:
                    yield j,j
            u += d
        for i,j in zip(cells,cells[1:]):
            yield i,j
        yield -1,cells[0]
        yield cells[-1],-1
    for ops in ([1],[2],[3],[1,3],[2,3,3],[3,3,3],[1,3,3,3,3]):
        E = list(graph(ops))
        n = sum(ops)
        assert all(sum(u==i for u,v in E)==sum(v==i for u,v in E)==3 for i in range(n))
        def conditional(size, val):
            adj = [[v for u,v in E if u==i] for i in range(n)]
            tab = {(val,)+(0,)*n:1}
            for i, row in enumerate(adj):
                for _ in range(size):
                    nxt = Counter()
                    for state, c in tab.items():
                        for j in row:
                            if state[j] < (val if j==-1 else size):
                                z = list(state)
                                z[j] += 1
                                nxt[tuple(z)] += c
                    tab = nxt
                for j in set(row):
                    if j>=0 and not any(j in r for r in adj[i+1:]):
                        tab = {state:c for state,c in tab.items() if state[j]==size}
            return tab.get((size,)*n+(val,),0)
        # The last left socket chooses exactly val external hits, but
        # labels of those hits should be counted by the internal left vertex.
        triple = (1,1,1)
        ordinary = (1,1)
        for d in ops:
            x = (1,1,1)
            p = (1,1)
            for _ in range(d):
                x = L(x)
                p = (p[0]+p[1],p[0])
            triple = mul(triple,x)
            ordinary = mul(ordinary,p)
        assert tuple(conditional(2,j) for j in range(3))==triple
        assert tuple(conditional(1,j) for j in range(2))==ordinary
    return 7


def lagrange(xs, target):
    return [prod((target-b)/(a-b) for b in xs if b!=a) for a in xs]


def interpolation():
    y, beta = catalog(6)
    grid = []
    # Fixed matching is diagonal. A batch is defined by its weight and membership.
    for t in (1,2,3,4):
        E = [(i,(i+j)%t,j) for i in range(t) for j in range(3)]
        base = [L((1,1,1)) if j==0 else L(L((1,1,1))) for i,v,j in E]
        weights = [1 if j==0 else (-1 if j==1 else 0) for i,v,j in E]
        if t==1:
            weights = [-1,0,0]
        if t==2:
            weights = [1,1,0,1,-1,0]
        if t==3:
            weights = [1 if j==0 else (-1 if j==1 else 0) for i,v,j in E]
        expected = perm([[sum(w for (i,v,j),w in zip(E,weights) if i==a and v==b)
                          for b in range(t)] for a in range(t)])
        keys = [(j==0,w) for (i,v,j),w in zip(E,weights)]
        batches = list(dict.fromkeys(keys))
        choices = []
        for key in batches:
            xs = list(y)[:keys.count(key)+1]
            assert len(xs) == keys.count(key)+1
            target = Q(key[1], 1)/ratios(base[keys.index(key)])[1]
            choices.append(list(zip((y[x] for x in xs),lagrange(xs,target))))
        bs = list(beta)[:t+1]
        zweights = list(zip((beta[z] for z in bs),lagrange(bs,0)))
        # Enumerate each exact two-copy flow once, including split multiplicities.
        flows = Counter()
        for sel in product(range(3),repeat=2*t):
            ids = [3*(i//2)+j for i,j in enumerate(sel)]
            if all(sum(E[q][1]==j for q in ids)==2 for j in range(t)):
                flows[tuple(ids.count(i) for i in range(len(E)))] += 1
        answer = 0
        calls = 0
        for batch_rows in product(*choices):
            w = prod(v[1] for v in batch_rows)
            first = [mul(a,batch_rows[batches.index(key)][0]) for a,key in zip(base,keys)]
            for Z, wz in zweights:
                args = [mul(a,Z) for a in first]
                value = sum(mult*prod(a[j] for a,j in zip(args,flow)) for flow,mult in flows.items())
                assert value % 2 == 1
                answer += w*wz*Q(value,prod(a[0] for a in args))/ratios(Z)[1]**t
                calls += 1
        assert answer == expected
        grid.append(dict(t=t,queries=calls,answer=int(answer)))
    return grid


def run():
    assert __debug__
    result = dict(transport=transport(), triangle=triangles(), square=square(), six=six(),
                  xor=xor_checks(), physical_gadgets=physical_menu(), interpolation=interpolation(),
                  catalogs={i:list(map(len,catalog(i))) for i in range(1,11)})
    result["sha256"] = {p:sha256((ROOT/p).read_bytes()).hexdigest()
                        for p in ["experiments/paired_transport.py","paper/paired-transport.md",
                                  "sources/openai_quantitative_contraction.tex"]}
    (ROOT/"results/paired_transport.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print(result)


if __name__=="__main__":
    run()
