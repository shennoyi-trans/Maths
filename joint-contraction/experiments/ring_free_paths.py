"""Integer path expansion, independent checks of the leading ternary residue."""
from pathlib import Path
from hashlib import sha256
from itertools import product
from collections import Counter
from fractions import Fraction as Q
from math import prod
import json
from ring_runs import direct, ring

ROOT = Path(__file__).resolve().parents[1]


def transfer(js):
    a,b = Q(1),Q(0)
    for j in js:
        w = Q(-2,125)*(-5)**j
        a,b = a+b,w*(a-5*b)
    return a+b


def residue(x):
    return x.numerator*pow(x.denominator,-1,3)%3


def val(x):
    assert x
    k = 0
    while x%3 == 0:
        x //= 3
        k += 1
    return k


def check(js):
    n = len(js)
    z = transfer(js)
    first = z/3**((n+1)//2)
    assert first.denominator%3
    if n%2 == 0:
        assert residue(first)==1
    else:
        ref = sum(residue((1+Q(-2,125)*(-5)**js[i])/3) for i in range(0,n,2))-n//2
        assert residue(first)==ref%3
    return residue(first)


def all_paths():
    counts = Counter()
    for n in range(1,85):
        for a,b in product(range(2),repeat=2):
            js = [0]*n
            js[0] += a
            js[-1] += b
            counts[n%2,check(js)] += 1
            exact_val = (n+1)//2
            if n%2 and a!=b:
                exact_val += 2+val((n+1)//2)
            assert val(transfer(js).numerator) == exact_val
            if n<=10:
                exact = sum(prod(-2*(-5)**j if x>>i&1 else 125 for i,j in enumerate(js))
                            *(-5)**(x & (x >> 1)).bit_count() for x in range(1 << n))
                assert exact == transfer(js)*125**n
    return [[i,r,c] for (i,r),c in sorted(counts.items())]


def audit(pi):
    m = len(pi)
    tests = ring(pi)
    I = 0
    for i in range(m):
        y = I | (1<<i)
        if all(y & e != e for e,_ in tests):
            I = y
    assert I.bit_count()*5>=m
    by_x = Counter()
    signed = 0
    for y in range(1<<m):
        z = direct(pi,y)
        if z:
            by_x[y & ~I] += z
            signed += (-1)**y.bit_count()
    assert (sum(by_x.values())-signed*5**m)%3==0
    sizes = Counter()
    for x,weight in by_x.items():
        avail = {i for i in range(m) if I>>i&1 and all((x|1<<i)&e != e for e,_ in tests)}
        base = direct(pi,x)
        got = Q(base)
        expected = 0
        for i in sorted(avail):
            if (i-1)%m in avail:
                continue
            js = []
            while i in avail:
                js.append((x >> ((i-1)%m) & 1)+(x >> ((i+1)%m) & 1))
                i = (i+1)%m
            got *= transfer(js)
            expected += (len(js)+1)//2
            if len(js)%2 and sum(js)==1:
                expected += 2+val((len(js)+1)//2)
            sizes[len(js)] += 1
        assert got == weight and weight%3**((len(avail)+1)//2)==0
        assert val(weight) == expected
    return dict(m=m,free=I,exteriors=len(by_x),sizes=dict(sorted(sizes.items())),total=sum(by_x.values()))


if __name__=='__main__':
    assert __debug__
    parent = ROOT/'results/ring_free.json'
    cases = [audit(r['pi']) for r in json.loads(parent.read_bytes())['cases']]
    for m in (10,12,14,16):
        cases.append(audit([(i+m//2)%m for i in range(m)]))
    summary = all_paths()
    print(summary, sum(r['exteriors'] for r in cases),max(max(r['sizes']) for r in cases))
    data = dict(cases=cases,leading=summary,hashes={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()
                  for p in (Path(__file__).resolve(),parent,ROOT/'experiments/ring_runs.py')})
    (ROOT/'results/ring_free_paths.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
