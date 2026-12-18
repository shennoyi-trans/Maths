"""Tests of free-site completion, deterministic signed discrepancy and reconstruction."""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import comb, isqrt
from pathlib import Path
from random import Random
import json
from ring_runs import turns, direct, signed, ring

ROOT = Path(__file__).resolve().parents[1]


def check(pi):
    m = len(pi)
    tests = ring(pi)
    free = []
    for j in range(m):
        old = sum(1 << a for a in free)
        x = old | (1 << j)
        if not any(x & mask == mask for mask,_ in tests) and turns(x,m)==len(free)+1:
            free.append(j)
    assert 7*len(free) >= m
    I = sum(1 << i for i in free)
    ref = Counter()
    via = Counter()
    total = empty = 0
    hist = Counter()
    by_exterior = Counter()
    predicted = {}
    for x in range(1 << m):
        z = direct(pi,x)
        if not z:
            continue
        total += z
        by_exterior[x & ~I] += z
        if not x & ~I:
            empty += z
        ref[x.bit_count(),turns(x,m)] += 1
        if x & I:
            continue
        C = [0,0,0]
        for i in free:
            y = x | (1 << i)
            if not any(y & mask == mask for mask,_ in tests):
                j = ((x >> ((i-1)%m)) & 1)+((x >> ((i+1)%m)) & 1)
                C[j] += 1
        hist[tuple(C)] += 1
        power5 = m-2*x.bit_count()-turns(x,m)-3*C[0]-2*C[1]-C[2]
        assert power5 >= 0
        weight = (-1)**turns(x,m)*(1 << x.bit_count())*5**power5
        weight *= 123**C[0]*27**C[1]*3**C[2]
        e3 = C[0]+3*C[1]+C[2]
        assert weight % 3**e3 == 0 and weight % 3**(e3+1)
        predicted[x] = weight
        for a,b,c in product(*(range(t+1) for t in C)):
            key = (x.bit_count()+a+b+c,turns(x,m)+a-c)
            via[key] += comb(C[0],a)*comb(C[1],b)*comb(C[2],c)
    assert ref == via
    assert dict(by_exterior) == predicted
    assert total == sum((-1)**a*(1<<s)*5**(m-2*s-a)*v for (s,a),v in via.items())
    assert empty == 5**(m-3*len(free))*123**len(free)
    return dict(pi=pi,free=free,total=total,empty=empty,words=sum(ref.values()),exteriors=len(predicted),
                layers=[[s,a,v] for (s,a),v in sorted(via.items())],
                histograms=[[*k,v] for k,v in sorted(hist.items())])


def binomial_transform(values):
    result = []
    while values:
        result.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return result


def indicator(t,y,b):
    # Integer-valued Lagrange polynomial by binomial expansion of samples.
    assert -b <= t <= b
    bincoeff = binomial_transform([int(i==y) for i in range(-b,b+1)])
    # Expand binom(t+b,j) in the ordinary integer-valued basis.
    return sum(c*comb(t+b,j) for j,c in enumerate(bincoeff))


def moments(K,n):
    # Recurrence M(b+1,k)=(M(b,k) after a single extra random sign).
    values = [[1]+[0]*K]
    for _ in range(n):
        old = values[-1]
        values.append([sum(comb(2*k,2*i)*old[i] for i in range(k+1)) for k in range(K+1)])
    for b in range(0,min(10,n)+1):
        for k in range(K+1):
            assert values[b][k]*(1 << b) == sum(comb(b,i)*(b-2*i)**(2*k) for i in range(b+1))
    tables = [binomial_transform([v[k] for v in values[:k+1]]) for k in range(K+1)]
    def moment(a,b):
        direct = sum(comb(2*K,2*i)*a**(2*K-2*i)*values[b][i] for i in range(K+1))
        marked = sum(comb(2*K,2*i)*a**(2*K-2*i)*
                     sum(comb(b,j)*v for j,v in enumerate(coeff)) for i,coeff in enumerate(tables))
        assert marked == direct
        return direct
    return moment


def split(seed):
    K = 4
    rng = Random(seed)
    n = 2304
    rows = [[rng.randrange(2) for _ in range(n)] for _ in range(1 << (K-1))]+[[1]*n]
    moment = moments(K,n)
    lists = [list(range(n))]
    trace = []
    while len(lists[-1]) > 256*K:
        L = lists[-1]
        plus = []
        signed_sum = [0]*len(rows)
        pending = [sum(r[i] for i in L) for r in rows]
        old = sum(moment(0,b) for b in pending)
        for j in L:
            p = [r[j] for r in rows]
            pending = [b-c for b,c in zip(pending,p)]
            costs = []
            for sign in (-1,1):
                costs.append(sum(moment(a+sign*c,b) for a,b,c in zip(signed_sum,pending,p)))
            assert sum(costs) == 2*old
            old = min(costs)
            sign = 1 if costs[1] < costs[0] else -1
            if sign > 0:
                plus.append(j)
            signed_sum = [a+sign*c for a,c in zip(signed_sum,p)]
        bound = isqrt(4*K*len(L))
        assert max(map(abs,signed_sum)) <= bound
        assert len(plus)*4 <= 3*len(L)
        trace.append((bound,[-x for x in signed_sum]))
        lists.append(plus)
    for r,row in enumerate(rows):
        c = sum(row[i] for i in lists[-1])
        for bound,vals in reversed(trace):
            actual = vals[r]
            # All off-target Lagrange nodes have a zero factor. Check
            # finite differences on actual, neighbouring and endpoint guesses.
            for target in {actual,-bound,bound,actual-1,actual+1}:
                if -bound <= target <= bound:
                    assert indicator(actual,target,bound)==int(actual==target)
            c = actual+2*c
        assert c == sum(row)
    return dict(seed=seed,K=K,lists=list(map(len,lists)),trace=trace,counts=list(map(sum,rows)))


if __name__ == '__main__':
    assert __debug__
    rng = Random(989)
    cases = []
    for n in range(4,17):
        pi = list(range(n))
        while any(x in (i,(i+1)%n) for i,x in enumerate(pi)):
            rng.shuffle(pi)
        cases.append(check(pi))
    print([(len(c['pi']),c['free'],c['total']) for c in cases],flush=True)
    test = split(1987)
    print(test,flush=True)
    hashes = {f:sha256((ROOT/'experiments'/f).read_bytes()).hexdigest()
              for f in ('ring_free.py','ring_runs.py')}
    data = dict(cases=cases,discrepancy=test,source=hashes)
    (ROOT/'results/ring_free.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
