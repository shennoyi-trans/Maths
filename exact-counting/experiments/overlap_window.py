"""Integer audits for overlap-window.md. Run with Python assertions enabled."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import json

from two_track_band import ROOT, add, matrices, mul, transform


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


@lru_cache(None)
def weights(l, r, b):
    def neg(t):
        return int(t == 0) if l == 0 else (-1)**t * comb(l+t-1, t)
    return tuple(sum(neg(i-j) * (-1)**(i-b+l) * comb(i, b-l)
                     for i in range(max(j, b-l), r-l+1))
                 for j in range(r-l+1))


def inversion():
    trials = peak = 0
    for r in range(33):
        for l in range(r+1):
            for b in range(l, r+1):
                w = weights(l, r, b)
                peak = max(peak, max(map(abs, w)))
                for c in range(l, r+1):
                    assert sum(comb(c,j)*a for j,a in enumerate(w)) == int(b==c)
                    trials += 1
    return dict(trials=trials, max_abs=peak, example=weights(7, 10, 9))


def rows(q, chosen, h):
    n = len(q)
    red = list(range(n))
    blue = dict(zip(q, q[1:]+q[:1]))
    groups = [tuple(i for i in red if (chosen >> i & 1) == a) for a in (0,1)]
    # This finite audit uses the sharp Frechet interval from the two marginals
    # rather than building a large spectral graph for <= 5 switches.
    stats = Counter()
    for bits in product((0,1), repeat=2*n):
        x, y = bits[:n], bits[n:]
        dx = {i for i in red if x[i] != x[(i+1)%n]}
        dy = {i for i in red if y[i] != y[blue[i]]}
        if len(dx) > h or len(dy) > h:
            continue
        stats['words'] += 1
        stats['double'] += int(bool(dx & dy))
        stats['larger_union'] += int(len(dx | dy) > h)
        hist = Counter()
        for a, sites in enumerate(groups):
            u = sum(x[i] for i in sites)
            v = sum(y[i] for i in sites)
            l, r = max(0,u+v-len(sites)), min(u,v)
            stats['shifted_nontrivial'] += int(0 < l < r)
            # Sum matching subset codes independently on the two sides.
            sums = [sum(all(x[i] for i in S) * all(y[i] for i in S)
                        for S in combinations(sites,j)) for j in range(r-l+1)]
            values = [sum(t*s for t,s in zip(weights(l,r,b),sums))
                      for b in range(l,r+1)]
            assert set(values) <= {0,1} and sum(values) == 1
            c = l + values.index(1)
            for p,t in enumerate((len(sites)-u-v+c,u-c,v-c,c)):
                hist[a,p,p] += t
        for i in sorted(dx) + sorted(dy-dx):
            p, t = x[i]+2*y[i], x[(i+1)%n]+2*y[blue[i]]
            a = chosen >> i & 1
            hist[a,p,p] -= 1
            hist[a,p,t] += 1
        assert all(t >= 0 for t in hist.values())
        assert hist == Counter((chosen >> i & 1,x[i]+2*y[i],x[(i+1)%n]+2*y[blue[i]])
                               for i in red)
        yield +hist, stats


def multiply(poly, a, b, mod):
    out = [(0,0)]*(len(poly)+1)
    for j,w in enumerate(poly):
        out[j] = add(out[j],mul(w,a,mod),mod)
        out[j+1] = add(out[j+1],mul(w,b,mod),mod)
    return out


def full_precision(path):
    C, J = matrices()
    H, h = 36, 2
    M = 1 << H
    W, L = transform(C,4,M), transform(J,256,M)
    stats = Counter()
    examples = []
    for case in json.loads(path.read_text())['switch']['mixed']['cases']:
        q = case['q']
        n = len(q)
        succ = dict(zip(q,q[1:]+q[:1]))
        # No inherited precision cap. Use the untransformed integer matrices.
        diffs = [0]*(1<<n)
        for s in product(range(4),repeat=n):
            factors = [1]
            for i in range(n):
                t = 4*s[i]+(s[(i+1)%n]&1)+(s[succ[i]]&2)
                factors = [a*b for a in (C[t],J[t]) for b in factors]
            diffs = [a+b for a,b in zip(diffs,factors)]
        assert [x%(1<<case['precision']) for x in diffs] == case['differences']
        stats['physical_differences'] += len(diffs)
        for U in sorted({0,1,(1<<n)-1,(1<<n)-2,0x55 & ((1<<n)-1)}):
            exact = [0]*(n+1)
            for mask,diff in enumerate(diffs):
                if mask & ~U:
                    continue
                j = mask.bit_count()
                assert diff % (1 << (6*j)) == 0
                exact[j] += diff >> (6*j)
            # Calculate the restricted sum at all H digits, including high carries.
            out = [(0,0)]*(n+1)
            for hist,sub in rows(q,U,h):
                poly = [(1,0)]
                for (a,p,t),count in sorted(hist.items()):
                    for _ in range(count):
                        poly = multiply(poly,W[4*p+t],L[4*p+t] if a else (0,0),M)
                out = [add(u,v,M) for u,v in zip(out,poly)]
            stats.update(sub)
            assert all(b==0 for a,b in out)
            low = [a for a,b in out]
            rem = [(x-y)%M for x,y in zip(exact,low)]
            # A cyclic word has an even number of changes, so those with >2
            # on at least one track have >=4 changes in their union.
            assert all(x%16==0 for x in rem)
            if n<=3:
                assert not any(rem)
            stats['nonzero_remainders'] += int(any(rem))
            direct = sum((-64)**j * x for j,x in enumerate(exact))%M
            base = sum((-64)**j * x for j,x in enumerate(low))%M
            assert (base + sum((-64)**j * x for j,x in enumerate(rem)
                               if 6*j+4 < H))%M == direct
            if direct != base:
                stats['high_carry_examples'] += 1
                if len(examples)<2:
                    examples.append(dict(q=q,U=U,restricted=low,remaining=rem,
                                         restricted_value=base,full_value=direct))
            stats['inputs'] += 1
    return dict(H=H,h=h,stats=stats,examples=examples)


def dyadic():
    # Deterministic nontrivial sparse certificate. D*=64 on a 512 x 512
    # array, red sweeps rows and blue sweeps columns. The graph on D-blocks
    # splits into K_{D,D} components. Delete the diagonal of each. The
    # removed matching has Laplacian norm 2, while the positive gap is D.
    # Therefore relative error <= 2/D. Use the full graph when necessary.
    T, d = 4, 512
    m = d*d
    h = m//T**3
    qs = (64,32,16,8,4)
    records = []
    for case in range(5):
        x = [int(((i//(83+case*13))*13+1)%19 < 10) for i in range(m)]
        y = [int(((i//(77+case*7))*7+4)%23 < 9) for i in range(m)]
        fx,fy = (sum(w[i]!=w[i-1] for i in range(m)) for w in (x,y))
        assert max(fx,fy) <= h
        target = sum(x[i]*y[i%d*d+i//d] for i in range(m))
        sums = []
        prev = estimate = 0
        for D in qs:
            z = next(j for j in range(1,D+1) if j*j*T>=D)
            drop = 4*z <= D
            total = sparse = 0
            for i in range(m):
                r,c = divmod(i,d)
                j = c*d+r
                cur = x[i//D*D]*y[j//D*D]
                vx = 0 if D==64 else x[i//(2*D)*(2*D)]
                vy = 0 if D==64 else y[j//(2*D)*(2*D)]
                term = (x[i//D*D]-vx)*y[j//D*D]+vx*(y[j//D*D]-vy)
                total += cur
                if not drop or r%D != c%D:
                    sparse += term
            assert abs(total-prev-sparse)*T <= m
            sums.append([D, total-prev, sparse, m//D if drop else 0])
            estimate += sparse
            prev = total
        assert abs(target-prev) <= 2*h*(T-1)
        assert abs(target-estimate) <= (len(qs)+2)*m//T
        records.append(dict(fx=fx,fy=fy,target=target,estimate=estimate,scales=sums))
    assert any(a!=b for t in records for _,a,b,_ in t['scales'])
    return dict(side=d,T=T,h=h,records=records)


if __name__ == '__main__':
    assert __debug__
    path = ROOT/'results/two_track_dense.json'
    files = [Path(__file__).resolve(),ROOT/'experiments/two_track_band.py',
             ROOT/'experiments/two_track_dense.py',ROOT/'results/kernel_two_cycles.json',path]
    data = dict(inversion=inversion(), physical=full_precision(path), dyadic=dyadic(),
                hashes={p.relative_to(ROOT).as_posix():digest(p) for p in files})
    print(data['inversion'],data['physical'],data['dyadic']['records'][0])
    (ROOT/'results/overlap_window.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
