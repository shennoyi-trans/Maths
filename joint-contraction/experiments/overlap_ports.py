"""Cross-check the final count, connected log and paired carry obstruction."""
from fractions import Fraction as Q
from itertools import permutations, product
from hashlib import sha256
from random import Random
import json
from overlap_blocks import ROOT, Path, bits, example


def terms(q, ports, pins):
    incoming = [0]*q
    for j, i in enumerate(ports):
        incoming[i//2] |= 1 << (j//2)
    adj = [0]*q
    for i, a in enumerate(incoming):
        for j, b in enumerate(incoming):
            if i != j and (a & b or a >> j & 1 or b >> i & 1):
                adj[i] |= 1 << j
    def weight(U):
        sources, sign = 0, 1
        for i in bits(U):
            sources |= incoming[i]
            if (pins >> (2*i) & 3) in (1, 2):
                sign *= -1
        if sources & U:
            return 0
        t, d = U.bit_count(), sources.bit_count()
        return sign*(-2)**t*(-1)**d*5**(q-t-d)
    return weight, adj


def truth(q, ports, pins):
    # Each assignment below already passes the two local clauses.
    pairs = [(ports[j], ports[j+1]) for j in range(0, 2*q, 2)]
    local = [(a, y, b) for a, y, b in product(range(2), repeat=3)
             if (a, b, y) not in ((0, 0, 0), (1, 0, 1))]
    total = 0
    for xs in product(local, repeat=q):
        diff = sum((a+2*y) << (2*i) for i, (a, y, _) in enumerate(xs)) ^ pins
        total += all(not xs[i][2] or diff >> j & 1 or diff >> k & 1
                     for i, (j, k) in enumerate(pairs))
    return total


def subsets(S):
    x = S
    while x:
        yield x
        x = (x-1) & S
    yield 0


def connected(S, adj):
    reached = S & -S
    while True:
        old = reached
        for v in bits(old):
            reached |= S & adj[v]
        if reached == old:
            return reached == S


def check_bands(q, ports, pins):
    weight, _ = terms(q, ports, pins)
    for U in range(1 << q):
        exact = weight(U)
        s = U.bit_count()
        for sigma, budget in [(0, 4*s), (1, 2*(q-2*s))]:
            errors = sum((U >> (j//2) ^ U >> (target//2) ^ sigma) & 1
                         for j, target in enumerate(ports))
            if errors > budget:
                assert exact == 0
                continue
            a = [1]
            for i in range(q):
                x = U >> i & 1
                eps = 1 if (pins >> (2*i) & 3) in (0, 3) else -1
                def entry(hit):
                    if x:
                        return 0 if hit else -2*eps
                    return -1 if hit else 5
                base = entry(x ^ sigma)
                real = entry(any(U >> (p//2) & 1 for p in ports[2*i:2*i+2]))
                a = [base*v+(real-base)*(a[j-1] if j else 0)
                     for j, v in enumerate(a+[0])][:budget+1]
            assert sum(a) == exact
            if exact:
                assert errors == budget


def log_check(q, ports, pins):
    check_bands(q, ports, pins)
    weight, adj = terms(q, ports, pins)
    # Tiny-instance audit also enumerates disconnected supports.
    w = [weight(U) for U in range(1 << q)]
    full = [sum(v for U, v in enumerate(w) if U.bit_count() == j) for j in range(q+1)]
    logs, total, skipped = [], [Q(0)]*(q+1), 0
    for S in range(1 << q):
        a, b = [Q(0)]*(q+1), [Q(0)]*(q+1)
        for U in subsets(S):
            a[U.bit_count()] += Q(w[U], 5**q)
        assert a[0] == 1
        for j in range(1, q+1):
            b[j] = a[j]-sum(i*b[i]*a[j-i] for i in range(1, j))/Q(j)
        logs.append(b)
        if not S:
            continue
        delta = [sum((-1)**((S^U).bit_count())*logs[U][j] for U in subsets(S))
                 for j in range(q+1)]
        assert not any(delta[:S.bit_count()])
        if not connected(S, adj):
            assert not any(delta)
            skipped += 1
            continue
        total = [x+y for x, y in zip(total, delta)]
    out = [Q(5**q)]
    for j in range(1, q+1):
        out.append(sum(i*total[i]*out[j-i] for i in range(1, j+1))/j)
    assert out == full
    for p in range(1, q+2):
        assert (sum(full[:p])-sum(full)) % (1 << p) == 0
    z = truth(q, ports, pins)
    assert z == sum(full) and z % 2
    return dict(q=q, ports=ports, pins=pins, Z=z, coefficients=full,
                disconnected_differences=skipped)


def exhaustive(q):
    # For each ordered routing, count all pin configurations at once.
    seen = set()
    checked = 0
    for a in permutations(range(2*q)):
        key = tuple(tuple(sorted(a[j:j+2])) for j in range(0, 2*q, 2))
        if key in seen:
            continue
        seen.add(key)
        for pins in range(1 << (2*q)):
            w, _ = terms(q, a, pins)
            z = sum(w(U) for U in range(1 << q))
            assert z == truth(q, a, pins) and z % 2
            checked += 1
    return checked


def collision(q):
    core = sum(([(2*i, 2*i+1)]*2+[(2*i+1, (2*i+2) % (2*q))] for i in range(q)), [])
    # The last A wire at site zero is the incoming occurrence.
    cases = [example(core, [i//3 for i in range(3*q)], [2, 6]+[2, 4]*(q-1),
                     [f]+[2]*(q-1)) for f in (1, 3)]
    assert (cases[0]['b'] ^ cases[1]['b']).bit_count() == 1
    for c, scale in zip(cases, (28, 25)):
        assert c['z2'] == (scale*5**(q-2))**2 and c['h'] == 0
    delta = [x-y for x, y in zip(*(c['blocks'] for c in cases))]
    assert all(v % (1 << q) == 0 for v in delta)
    return dict(q=q, common_bits=min((v & -v).bit_length()-1 for v in delta if v), cases=cases)


if __name__ == '__main__':
    assert __debug__
    small = [exhaustive(i) for i in range(1, 4)]
    print(small, flush=True)
    rng = Random(290127)
    logs = []
    for q in range(4, 9):
        ports = list(range(2*q))
        rng.shuffle(ports)
        logs.append(log_check(q, ports, rng.randrange(4**q)))
        print(logs[-1], flush=True)
    for pins in (0, 1):
        ring = [(i+2) % 12 for i in range(12)]
        logs.append(log_check(6, ring, pins))
        assert logs[-1]['coefficients'][3] == (16 if not pins else 0)
    for q in range(1, 4):
        for ports in permutations(range(2*q)):
            if all(a < b for a, b in zip(ports[::2], ports[1::2])):
                for pins in range(1 << (2*q)):
                    check_bands(q, ports, pins)
    pairs = [collision(i) for i in (2, 3)]
    print([x['common_bits'] for x in pairs])
    hashes = {f: sha256((ROOT/'experiments'/f).read_bytes()).hexdigest()
              for f in ('overlap_ports.py', 'overlap_blocks.py', 'twist_blocks.py')}
    data = dict(exhaustive=small, logs=logs, collisions=pairs, source=hashes)
    (ROOT/'results/overlap_ports.json').write_text(json.dumps(data, indent=2)+'\n', encoding='utf8')
