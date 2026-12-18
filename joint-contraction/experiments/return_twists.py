"""All twists on small two-sheeted networks and long-cycle scalar tests."""
from itertools import product, permutations
from math import prod
from hashlib import sha256
from pathlib import Path
import json

from return_defects import G, ROOT, edge_sum, scalar, inverse


def local(D,J,a):
    assert J&D==J and not D&a and not J.bit_count()%2
    v = sum(G[i]*G[i^D]*(-1)**((i&J).bit_count()) for i in range(8) if i&~D==a)
    w,r = divmod(v,1<<D.bit_count())
    assert not r and w*(-1)**bool(J&4)>0
    return w


W = {(D,J,a):local(D,J,a) for D,J,a in product(range(8),repeat=3)
     if J&D==J and not D&a and not J.bit_count()%2}


def lifted(s,r,t):
    n = len(s)
    match = [[2*i+j for i in range(n) for j in range(2)] for _ in range(3)]
    for color,col in enumerate((r,s,list(range(n)))):
        for i,a in enumerate(col):
            for j in (0,1):
                match[color][2*i+j]=2*a+(j^(t>>(3*i+color)&1))
    rev = inverse(match[2])
    return scalar([rev[x] for x in match[1]],[rev[x] for x in match[0]])


def walsh(v):
    L = list(v)
    b = 1
    while b<len(L):
        for j in range(0,len(L),2*b):
            for i in range(j,j+b):
                L[i],L[i+b] = L[i]+L[i+b],L[i]-L[i+b]
        b *= 2
    return L


def matching_layer(rows,t,j):
    # Independent reduction of a near-full signed layer to weighted permanents.
    from itertools import combinations
    n = len(rows)
    ans = 0
    for U in combinations(range(n),j):
        for V in combinations(range(n),j):
            forced = {(i,c) for i,row in enumerate(rows) for c,v in enumerate(row)
                      if i in U or v in V}
            left = [sum((i,c) in forced for c in range(3)) for i in range(n)]
            right = [sum(rows[i][c]==v for i,c in forced) for v in range(n)]
            if any((i not in U and left[i]>1) or (i not in V and right[i]>1)
                   for i in range(n)):
                continue
            L = [i for i,x in enumerate(left) if not x]
            R = [i for i,x in enumerate(right) if not x]
            if len(L)!=len(R):
                continue
            fixed = (-1)**(t.bit_count()+sum((t>>(3*i+c))&1 for i,c in forced))
            for vals in product(range(3),repeat=j):
                states = dict(zip(V,vals))
                w = fixed<<vals.count(2)
                M = []
                for i,row in enumerate(rows):
                    D = sum((states.get(v,2)==2)<<c for c,v in enumerate(row))
                    a = sum((states.get(v,2)==1)<<c for c,v in enumerate(row))
                    if left[i]:
                        J = sum(1<<c for c in range(3) if (i,c) not in forced)
                        w *= abs(W[D,J,a])
                    else:
                        M.append([sum(abs(W[D,7^(1<<c),a])*(-1)**((t>>(3*i+c))&1)
                                      for c,v in enumerate(row) if v==k) for k in R])
                ans += w*sum(prod(M[i][col] for i,col in enumerate(p))
                             for p in permutations(range(len(R))))
    w,rem = divmod(ans,9**n)
    assert rem==0
    return w


def audit(s,r):
    n = len(s)
    t0 = sum(4<<(3*i) for i in range(n))
    fs = [lifted(s,r,x^t0) for x in range(1<<(3*n))]
    spec = walsh(fs)
    rows = [(r[i],s[i],i) for i in range(n)]
    coeff = []
    for q,y in enumerate(spec):
        masks = [q>>(3*i)&7 for i in range(n)]
        deg = [0]*n
        for m,row in zip(masks,rows):
            for c,a in enumerate(row):
                deg[a] += m>>c&1
        if any(d%2 for d in deg) or any(m.bit_count()%2 for m in masks):
            assert y==0
            continue
        num = 0
        for states in product(range(3),repeat=n):
            if any(k and t!=2 for k,t in zip(deg,states)):
                continue
            term = 1<<states.count(2)
            for m,row in zip(masks,rows):
                D = sum((states[v]==2)<<i for i,v in enumerate(row))
                a = sum((states[v]==1)<<i for i,v in enumerate(row))
                term *= abs(W[D,m,a])
            num += term
        w,rem = divmod(num,9**n)
        assert not rem and w>0 and y==w<<(3*n) and w<(1<<(24*n))
        v = sum(d!=0 for d in deg)
        assert w%(1<<v)==0
        assert w%7**sum(bool(m&1) for m in masks)==0
        if v==n:
            assert w%(2<<n)==1<<n
        coeff.append((q,w))
    assert sum(w for q,w in coeff)==fs[0]==max(fs)
    assert sum(v==fs[0] for v in fs)*len(coeff)==len(fs)
    layers = []
    for j in range(n+1):
        vec = [0]*len(fs)
        for q,w in coeff:
            if q.bit_count()==2*(n-j):
                vec[q] = w>>(n-j)
        layer = walsh(vec)
        if not j:
            for t,w in enumerate(layer):
                sign = (-1)**(t.bit_count()+sum(t>>(3*i)&1 for i in range(n)))
                assert w%7==(sign*555**n)%7 and 0<abs(w)<=2305**n
        for t in sorted({0,t0,len(fs)-1,(len(fs)-1)//5}):
            assert matching_layer(rows,t,j)==layer[t]
        layers.append(dict(j=j,zeroes=layer.count(0),at_reference=layer[0]))
    return dict(sigma=s,rho=r,coefficients=coeff,maximum=fs[0],minimum=min(fs),
                tested=len(fs),layers=layers,full=sum(q.bit_count()==2*n for q,w in coeff))


def long_cycle(m,e):
    s = [i^1 for i in range(2*m)]
    r = [((i+2)%(2*m))^(e if i<2 else 0) for i in range(2*m)]
    P = edge_sum(s,r,[(167,20)]*(2*m))
    z = scalar(s,r)
    assert sum(P)==501**(2*m)*z
    return dict(sigma=s,rho=r,polynomial=P,count=z)


def main():
    tests = []
    for n in (1,2,3):
        ps = list(permutations(range(n)))
        tests.extend(audit(s,r) for s,r in product(ps,repeat=2))
    cycles = []
    for m in range(2,7):
        a,b = long_cycle(m,0),long_cycle(m,1)
        diff = [x-y for x,y in zip(a['polynomial'],b['polynomial'])]
        assert diff==[0]*m+[2*(-31500*167**2)**m]+[0]*m
        assert a['count']-b['count']==2*(-3500)**m
        cycles.append((a,b))
    sources = [Path(__file__).resolve(),ROOT/'paper/loop-interaction.md']+[
        ROOT/'experiments'/f for f in ['return_defects.py','loop_precision.py','boundary_cycles.py']]
    out = dict(local=[[*k,v] for k,v in W.items()],tests=tests,cycles=cycles,
               sha256={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()
                       for p in sources})
    (ROOT/'results/return_twists.json').write_text(json.dumps(out,indent=2)+'\n')
    print(len(W),len(tests),sum(t['tested'] for t in tests),
          sum(len(t['coefficients']) for t in tests),sum(t['full'] for t in tests))
    print([(a['count'],b['count']) for a,b in cycles])


if __name__=='__main__':
    main()
