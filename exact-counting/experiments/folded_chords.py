"""Exact integer contractions in folded order and class sums on short shifts."""
from itertools import product
from math import factorial, prod
from random import Random
from hashlib import sha256
from pathlib import Path
import json

from paired_digits import finite
from chord_cancellation import direct, graph_stats

ROOT = Path(__file__).resolve().parents[1]


def edges(p):
    k = len(p)
    return [(i,k+j) for i,a in enumerate(p) for j in (i,(i+1)%k,a)]


def folded(k,q):
    return sorted(range(2*k),key=lambda i:(min(q*i%k,(-q*i)%k),i%k,i//k))


def width(p,q):
    k = len(p)
    f = folded(k,q)
    idx = {v:i for i,v in enumerate(f)}
    delta = [0]*(2*k)
    for x,y in edges(p):
        i,j = sorted([idx[x],idx[y]])
        delta[i] += 1
        delta[j] -= 1
    a = w = 0
    for d in delta:
        a += d
        w = max(w,a)
    return w


def evaluate(p,q,h):
    """Sparse-table sweep for checking. The paper uses recursion for polynomial space."""
    k = len(p)
    incident = [[] for _ in range(2*k)]
    for j,(a,b) in enumerate(edges(p)):
        incident[a].append(j)
        incident[b].append(j)
    states = {():1}
    active = []
    peak = 1
    for i in folded(k,q):
        old = [active.index(j) for j in incident[i] if j in active]
        new = [j for j in incident[i] if j not in active]
        carry = [j for j,e in enumerate(active) if e not in incident[i]]
        active = [active[j] for j in carry]+new
        next_ = {}
        for key,c in states.items():
            prev = tuple(key[j] for j in old)
            for v in product(range(h+1),repeat=len(new)):
                if sum(prev)+sum(v)!=h:
                    continue
                res = tuple(key[j] for j in carry)+v
                w = factorial(h)//prod(factorial(x) for x in prev+v) if i<k else 1
                next_[res] = next_.get(res,0)+w*c
        states = next_
        peak = max(peak,len(states))
    assert not active
    return states[()],peak


def counts(p):
    k = len(p)
    a = [[int(j==i)+int(j==(i+1)%k)+int(j==p[i]) for j in range(k)] for i in range(k)]
    q = min(range(1,k),key=lambda z:width(p,z))
    ordinary,peak1 = evaluate(p,q,1)
    double,peak2 = evaluate(p,q,2)
    assert ordinary==direct(p)[0][0]
    assert double==finite(a)
    return dict(p=p,q=q,old=width(p,0),new=width(p,q),ordinary=ordinary,double=double,
                table_peak=[peak1,peak2])


def run_weights(k):
    p = [(i+2)%k for i in range(k)]
    total = 0
    classes = 0
    for U in range(1,2**k-1):
        bits = format(U,f'0{k}b')
        j = (bits*2).index("01")+1
        word = bits[j:]+bits[:j]
        runs = word.split("00")
        if runs[-1] or any(len(r)<2 or '0' in r for r in runs[:-1]):
            continue
        core,r,d,g = graph_stats(p,U)
        assert U==core
        assert all(graph_stats(p,U|(1<<i))[1]>r for i in range(k) if not (U>>i)&1)
        assert g==prod(2**(len(a)//2) for a in runs[:-1])
        total += g*(-1)**U.bit_count()
        classes += 1
    B = [0]*4+[(-1)**j*2**((j-2)//2) for j in range(4,k+1)]
    # R = X B' + B R.
    R = []
    for j in range(k+1):
        R.append(j*B[j]+sum(B[i]*R[j-i] for i in range(1,j+1)))
    assert total==R[k]
    return [k,classes,total]


def run():
    assert __debug__
    rng = Random(3188)
    small = []
    for k in range(3,10):
        for p in [[(i+k//2)%k for i in range(k)], [(3-i)%k for i in range(k)],rng.sample(range(k),k)]:
            small.append(counts(p))
    large = []
    for k in [64,128,256,512,1024]:
        p = [(i+k//2)%k for i in range(k)]
        # q=2 folds the half-turn to distance zero.
        a = width(p,2)
        assert a<=12
        large.append(dict(k=k, cyclic=width(p,0),folded=a, counts=[evaluate(p,2,h) for h in (1,2)]))
    classes = [run_weights(k) for k in range(8,16)]
    files = [Path(__file__),ROOT/'experiments/paired_digits.py',ROOT/'experiments/chord_cancellation.py',
             ROOT/'paper/chord-cancellation.md']
    data = dict(small=small,large=large,run_sums=classes,
                sources={x.name:sha256(x.read_bytes()).hexdigest() for x in files})
    print(len(small),[(r["k"],r["cyclic"],r["folded"],r["counts"][1][1]) for r in large],classes)
    (ROOT/'results/folded_chords.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')


if __name__=='__main__':
    run()
