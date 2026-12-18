"""Exhaustive rational tests of the shared-column coding and exchange steps."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import permutations, product
import json
from math import prod, factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def marginal(q):
    p = Counter()
    for (x, _), v in q.items():
        p[x] += v
    return p


def packet_law(a, packets):
    c = Counter()
    for x, y in packets:
        for s in range(1 << a):
            c[x ^ ((x ^ y) & s), y ^ ((x ^ y) & s)] += 1
    return {k: F(v, c.total()) for k, v in c.items()}


def projection(q, mask):
    p = Counter()
    for (x, y), v in q.items():
        p[x & mask, y & mask] += v
    return p


def exchange(a, law):
    counts = Counter()
    for s in range(1, 1 << a):
        q = projection(law, s)
        p = marginal(q)
        for u in range(1 << a):
            if u & ~s:
                continue
            v = s ^ u
            pu, pv = marginal(projection(q, u)), marginal(projection(q, v))
            for (x, y), w in q.items():
                z, h = (x & u) | (y & v), (x & v) | (y & u)
                assert q[z, h] == w and q[y, x] == w
                assert w <= min(p[z], p[h], p[x], p[y])
                assert p[z] <= min(pu[x & u], pv[y & v])
                counts["mixed"] += 1
            for x in p:
                pred = {y: p[(x & u) | (y & v)] * p[(x & v) | (y & u)]
                        / (pu[x & u] * pv[x & v]) for y in range(1 << a)
                        if not y & ~s}
                assert sum(pred.values()) == 1
                for k in (1, 2, 4, 16):
                    bad = sum(q[x, y] for y in pred if pred[y]*p[x] > k*q[x, y])
                    assert bad*k <= p[x]
                    counts["conditional_tests"] += 1
    return dict(counts)


def code(q, keep, n, clip):
    """Sum of forward and backward masses, bounding the geometric mean."""
    p = marginal(q)
    rows = sorted(keep) + ([-1] if clip else [])
    w = {x: (p[x] if x != -1 else F(1))/(1+int(clip)) for x in rows}
    kernel = {}
    for x, z in product(rows, repeat=2):
        k = sum(q[x, y]*q[z, y]/(p[x]*p[y]) for y in p) if min(x,z)>=0 else F()
        kernel[x, z] = (k+w[z])/2 if clip else k
    for x in rows:
        assert sum(kernel[x, z] for z in rows) <= 1
    perms = list(permutations(range(n)))
    def weights(src, dst):
        d = Counter(dst)
        return [prod(kernel[x, dst[j]]/d[dst[j]] for x, j in zip(src, perm))
                for perm in perms]
    # The same label lists serve all three matchings, hence cube BEFORE summing.
    forward, reverse = F(), F()
    for labels in product(rows, repeat=2*n):
        l, r = labels[:n], labels[n:]
        mass = prod(w[x] for x in labels)
        f, g = weights(l,r), weights(r,l)
        assert sum(f) <= 1 and sum(g) <= 1
        forward += mass * sum(f)**3
        reverse += mass * sum(g)**3
    assert forward == reverse and 0 < forward <= 1
    return dict(keep=sorted(keep), clip=clip, mass=str(forward),
                label_matching_triples=len(rows)**(2*n)*factorial(n)**3)


def padding():
    # K3,3: all real labels zero except a single column of label 7.
    # This realizes (0,7) twice and (0,0) sixteen times.
    q = packet_law(3, [(0,0)]*2+[(0,7)]*2)
    p = {(0,7): F(2,18), (0,0): F(16,18)}
    c = F(32,18)
    assert all(v <= c*q[k] for k,v in p.items())
    r = packet_law(3, [(0,0)]*16+[(0,7)]*2)
    ratio = max(v/r[k] for k,v in p.items())
    assert ratio == 8 > c
    return dict(slot_overhead=str(c), real_symmetrization_ratio=str(ratio),
                scope="shared cubic incidences, exchange and padding only, no balance")


def constants():
    rho = F(10001,9999)
    assert rho**81 < F(102,100) and F(100,102)>F(98,100)
    assert 81*(F(1,100)-F(4,100000))/2 > F(4,10)
    assert (rho-1)*F(16,10) < F(5,1000)
    assert F(2,10000)+F(1,100)+F(4,100000) < F(11,1000)
    assert F(2**21,10000) >= 4*48
    assert (F(1,300000)-F(1,2**23))*F(3,120004)>F(4,10**11)
    # Binary entropy condition after clearing exponent 600.
    assert 200**200 * (99**99)**6 > 19**19 * 181**181 * 100**600
    assert 2**316 <= 3**200 < 2**317
    return dict(eta="1/100000000000", minimum_bits=2**22, saved_positions=316)


def structured():
    checks = Counter()
    bits = list(product((0,1), repeat=3))
    def span(v):
        s = {0}
        for x in v:
            s |= {z ^ x for z in s}
        return s
    # Three two-bit symbols, a two-bit syndrome. All linear checks.
    for t in product(range(4), repeat=6):
        maps = [(0,x,y,x^y) for x,y in zip(t[::2],t[1::2])]
        prev = [span(t[:2*i]) for i in range(3)]
        for diff in product(range(4), repeat=3):
            x,y,z = v = [f[d] for f,d in zip(maps,diff)]
            counts = Counter((i*x)^(j*y)^(k*z) for i,j,k in bits)
            assert set(counts.values()) == {8//len(counts)}
            assert 1 << sum(val not in s for val,s in zip(v,prev)) <= len(counts)
            checks["syndrome_packets"] += 1
    # Arbitrary prefix functions, including predictions outside both classes.
    for pairs in product([(0,0),(0,1),(1,2),(2,0)], repeat=3):
        for order in permutations(range(3)):
            for seed in range(3):
                messages = set()
                for address in bits:
                    prefix, err, raw = [], [], []
                    for i in order:
                        pair = pairs[i]
                        p = (seed + sum((j+1)*x for j,x in enumerate(prefix))) % 3
                        bit = address[i]
                        if pair[0] == pair[1]:
                            raw.append(bit)
                        else:
                            e = bit ^ int(p == pair[1])
                            assert e <= int(p != pair[bit])
                            err.append(e)
                        prefix.append(pair[bit])
                    msg = (tuple(raw),tuple(err))
                    assert msg not in messages
                    messages.add(msg)
                    ri, ei, decoded, seen = iter(raw), iter(err), {}, []
                    for i in order:
                        u,v = pairs[i]
                        p = (seed + sum((j+1)*x for j,x in enumerate(seen))) % 3
                        decoded[i] = next(ri) if u==v else next(ei)^int(p==v)
                        seen.append(pairs[i][decoded[i]])
                    assert address == tuple(decoded[i] for i in range(3))
                    checks["nonlinear_decodings"] += 1
    return dict(checks)


if __name__ == "__main__":
    examples = [[(0,7)], [(0,0)]*2+[(0,7)]*2,
                [(0,3),(1,5),(7,2),(1,1),(3,6),(1,5)]]
    q = projection(packet_law(2, [(0,0),(0,1),(1,1),(1,1)]), 1)
    codes = [code(q,{0,1},3,False)]+[code(q,k,3,True) for k in
                                     [set(),{0},{1},{0,1}]]
    files = [Path(__file__).resolve(), ROOT/"paper/shared-label-budget.md",
             ROOT/"sources/openai_quantitative_contraction.tex"]
    out = dict(constants=constants(), padding=padding(), codes=codes, structured=structured(),
               exchange=[dict(packets=p, **exchange(3,packet_law(3,p))) for p in examples],
               sha256={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()
                       for p in files})
    print(sum(t["label_matching_triples"] for t in codes),out["exchange"],out["structured"])
    (ROOT/"results/shared_label_budget.json").write_text(json.dumps(out,indent=2)+"\n")
