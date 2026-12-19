"""Exact Walsh test of free diagonal correction. Gaussian integers use integer pairs."""
from pathlib import Path
from hashlib import sha256
from itertools import permutations
import json
from chord_cancellation import direct, sign, rank

ROOT = Path(__file__).resolve().parents[1]


def walsh(v):
    n = len(v)
    w = 1
    while w<n:
        for i in range(0,n,2*w):
            for j in range(i,i+w):
                x,y = v[j],v[j+w]
                v[j],v[j+w] = x+y,x-y
        w *= 2
    return v


def columns(p):
    c = [sorted([2*i+1,2*j]) for i,j in enumerate(p)]
    return [sum(int((a<x<b)^(a<y<b))<<i for i,(x,y) in enumerate(c)) for a,b in c]


def image(A):
    values = {0:0}
    for i,x in enumerate(A):
        if x not in values:
            values.update({y^x:u^(1<<i) for y,u in values.items()})
    return values


def greedy(A):
    n = len(A)
    U = set(range(n))
    residual = A[:]
    s = 0
    while True:
        pair = next(((a,b) for a in sorted(U) for b in sorted(U)
                     if a!=b and residual[a]>>b&1),None)
        if pair is None:
            break
        a,b = pair
        U.difference_update(pair)
        s += 1
        for i in U:
            if residual[i]>>b&1:
                residual[i] ^= residual[a]
    return s,sum(residual[i]&(1<<i) for i in U)


def verify(p):
    k = len(p)
    A = columns(p)
    n = 1<<k
    phase = [sum((A[j]&x).bit_count() for j in range(k) if x>>j&1)//2 for x in range(n)]
    profile = []
    for d in range(n):
        M = [a^((1<<j)&d) for j,a in enumerate(A)]
        lifts = image(M)
        r = rank(M)
        assert len(lifts)==1<<r
        exp = [(2*phase[x]+(x&d).bit_count())%4 for x in range(n)]
        re = walsh([[1,0,-1,0][j] for j in exp])
        im = walsh([[0,1,0,-1][j] for j in exp])
        support = [i for i in range(n) if re[i] or im[i]]
        s = support[0]
        assert len(support)==1<<r
        for y,u in lifts.items():
            x = s^y
            assert re[x]**2+im[x]**2==1<<(2*k-r)
            a,b = re[s]*sign((s&u).bit_count()),im[s]*sign((s&u).bit_count())
            assert (re[x],im[x])==[(a,b),(b,-a),(-a,-b),(-b,a)][exp[u]]
        assert walsh(re)==[n*[1,0,-1,0][j] for j in exp]
        assert walsh(im)==[n*[0,1,0,-1][j] for j in exp]
        profile.append(r)
    s,chosen = greedy(A)
    assert s<=min(profile)<=profile[chosen]<=3*s
    return dict(p=p,initial=profile[0],best=min(profile),d=profile.index(min(profile)),
                lower_bound=s,greedy_d=chosen,greedy_rank=profile[chosen],
                permanent=direct(p)[0][0],histogram=[profile.count(j) for j in range(k+1)])


def run():
    assert __debug__
    tests = [verify(p) for k in range(1,7) for p in permutations(range(k))
             if k<=4 or all(j not in (i,(i+1)%k) for i,j in enumerate(p))]
    tests += [verify(tuple((i+a)%k for i in range(k))) for k,a in [(7,4),(8,2),(9,2),(9,5),(10,2)]]
    for k in range(5,201):
        if k%2:
            A = columns([(i+(k+1)//2)%k for i in range(k)])
            assert rank(A)==k-1 and rank([x^(1<<i) for i,x in enumerate(A)])==1
        A = columns([(i+2)%k for i in range(k)])
        assert rank([x^((1<<i) if k%2 and i<3 else 0) for i,x in enumerate(A)])==k-2
    sources = [Path(__file__),ROOT/'experiments/chord_cancellation.py',ROOT/'paper/chord-cancellation.md']
    data = dict(count=len(tests),diagonals=sum(1<<len(r['p']) for r in tests),
                reduced=sum(r['initial']>r['best'] for r in tests), tests=tests,
                sources={x.name:sha256(x.read_bytes()).hexdigest() for x in sources})
    print(data['count'], data['diagonals'], data['reduced'])
    (ROOT/'results/chord_diagonal.json').write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='utf8')


if __name__=='__main__':
    run()
