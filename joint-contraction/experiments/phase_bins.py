"""Exact arithmetic audit of phase-bins.md. No floating-point operations."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import prod,ceil
from pathlib import Path
import json
import sympy as sp
import paired_boundary as paired

ROOT=paired.ROOT


def sparsify(s,E):
    r=s-1
    if not r:
        return {},{}
    edges=sorted(set(E))
    count=Counter(E)
    X=sp.zeros(r,len(edges))
    for i,(a,b) in enumerate(edges):
        X[a,i]=1
        if b<r:
            X[b,i]=-1
    L=X*sp.diag(*(count[e] for e in edges))*X.T
    A=sp.zeros(r)
    def at(u,upper):
        R=(u*L-A if upper else A-u*L).inv()
        Y=R*X
        one=[v for v in (X.T*Y).diagonal()]
        two=[v for v in (Y.T*L*Y).diagonal()]
        return (R*L).trace(),one,two
    lo,hi=-8*r,8*r
    l,h=sp.Rational(1,8),sp.Rational(1,8)
    result=Counter()
    hist=[]
    for step in range(16*r):
        nl,u,v=at(lo+1,False)
        nh,x,y=at(hi+2,True)
        low=[b/(nl-l)-a for a,b in zip(u,v)]
        high=[b/(h-nh)+a for a,b in zip(x,y)]
        i=max(range(len(edges)),key=lambda j:low[j]-high[j])
        m=len(E)
        assert (low[i]-high[i])*4*m>=1
        grid=int(ceil(high[i]*8*m))
        assert low[i]>=sp.Rational(grid,8*m)>=high[i]>0
        scale=sp.Rational(8*m,grid)
        A+=scale*X[:,i]*X[:,i].T
        result[edges[i]]+=scale
        lo+=1
        hi+=2
        l=((A-lo*L).inv()*L).trace()
        h=((hi*L-A).inv()*L).trace()
        assert 0<l<=sp.Rational(1,8) and 0<h<=sp.Rational(1,8)
        hist.append((i,grid))
    assert (A-8*r*L).is_positive_definite and (40*r*L-A).is_positive_definite
    # Keep the unrounded rational version to measure slack in small cases.
    weights={e:Q(v/(8*r)) for e,v in result.items()}
    data=dict(steps=len(hist),edges=edges,grid=hist,weights=[
        [a,b,str(v),ceil(v*s)] for (a,b),v in sorted(weights.items())])
    return weights,data


U=dict(zip(['000','001','002','011','012','022','111','112','122','222'],
           [545,384,272,272,192,136,193,136,96,68]))
table={w:U[''.join(map(str,sorted(w)))] for w in product(range(3),repeat=3)}


def polynomial(c,triples):
    P=[prod([2,-2,1][x] for x in c)]
    for u,v,w in triples:
        a=table[c[u],c[u],c[u]]
        d=table[c[u],c[v],c[w]]-a
        if d:
            P=[a*i+d*j for i,j in zip(P+[0],[0]+P)]
        else:
            P=[i*a for i in P]
    return P


def check(pieces,perms):
    n=len(pieces)
    s=max(pieces)+1
    triples=[tuple(p.index(j) for p in perms) for j in range(n)]
    edges=[(u,v) for t in triples for u,v in combinations(t,2) if u!=v]
    RE=[tuple(sorted((pieces[u],pieces[v]))) for u,v in edges if pieces[u]!=pieces[v]]
    weights,cert=sparsify(s,RE)
    # Exact cut constants on small graphs for a tighter finite filter.
    parts=[{i for i,x in enumerate(pieces) if x==j} for j in range(s)]
    eta=Q(1)
    for part in parts:
        for j in range(1,len(part)//2+1):
            for subset in combinations(part,j):
                cross=sum((u in subset)^(v in subset) for u,v in edges if u in part and v in part)
                eta=min(eta,Q(cross,j))
    assert eta>0
    alpha=Q(1)
    for x in product(range(3),repeat=s):
        k=sum(x[a]!=x[b] for a,b in RE)
        z=sum(w for (a,b),w in weights.items() if x[a]!=x[b])
        zr=sum(ceil(w*s) for (a,b),w in weights.items() if x[a]!=x[b])
        assert k<=z<=5*k and k*s<=zr<=5*s*k+16*s
        if k:
            alpha=max(alpha,Q(zr,k*s))
    vals=[]
    for c in product(range(3),repeat=n):
        x=[max(range(3),key=lambda j:sum(c[i]==j for i in part)) for part in parts]
        ne=sum(c[i]!=x[pieces[i]] for i in range(n))
        z=sum(ceil(w*s) for (a,b),w in weights.items() if x[a]!=x[b])
        k=sum(c[u]!=c[v] for u,v in edges)
        assert ne*eta<=2*k and k*s<=z+6*s*ne and z<=s*alpha*(k+6*ne)
        P=polynomial(c,triples)
        value=prod([2,-2,1][x] for x in c)*prod(table[tuple(c[i] for i in t)] for t in triples)
        assert sum(P)==value and value%(1<<n)==0
        assert len(P)-1<=k//2
        vals.append((k,ne,z,value>>n,P))
    full=sum(v for k,e,z,v,P in vals)
    if n<=4:
        assert full+(-2)**n==sum(paired.eliminate(paired.full_cnf(perms,0,[0]*(3*n)))[0].values())
    out=[]
    for p in [1,2,3,4,6,8,12,16,24]:
        # K <= 3 (p-1) from the proof. Use the sharper table bound
        # K <= (p-1) because each nonconstant triple pays at least K_local
        # after allocating one third of a bit per h incidence.
        k0=p-1
        a=int(2*k0/eta)
        threshold=int(s*alpha*(k0+6*a))
        cap=min(n,(threshold//s+6*a)//2)
        kept=bad=partial=0
        for k,e,z,v,P in vals:
            assert not v%(1<<p) or k<=k0
            if e>a or z>threshold:
                assert v%(1<<p)==0
                bad+=1
            else:
                assert len(P)<=cap+1
                kept+=1
                partial+=sum(P[:cap+1])
        assert partial%(1<<n)==0 and ((partial>>n)-full)%(1<<p)==0
        out.append(dict(p=p,cap=cap,kept=kept,omitted=bad,total=partial>>n))
    # Exhaust all filter budgets, including artificial intermediate ones.
    filters=0
    for a in range(n+1):
        for threshold in sorted({z for k,e,z,v,P in vals}):
            cap=(threshold//s+6*a)//2
            assert all(len(P)<=cap+1 for k,e,z,v,P in vals if e<=a and z<=threshold)
            filters+=1
    return dict(pieces=pieces,triples=triples,sparse=cert,eta=str(eta),alpha=str(alpha),
                tests=out,filters=filters,average=full,colourings=len(vals))


def unfiltered():
    records=[]
    for b in range(4,11,2):
        triples=[(i,(i+1)%b,(i+2)%b) for i in range(b)]
        layers=[0]*(b+1)
        for c in product(range(3),repeat=b):
            for j,v in enumerate(polynomial(c,triples)):
                assert v%(1<<b)==0
                layers[j]+=v>>b
        full=sum(layers)
        uniform=545**b+(-193)**b+34**b
        cap=(b-2)//3
        cut=sum(layers[:cap+1])
        assert full%4==uniform%4==2 and cut%4==0
        assert layers[0]==386**b
        assert all(v%(1<<max(0,b-3*j))==0 for j,v in enumerate(layers))
        records.append(dict(b=b,cap=cap,cut=cut,full=full,uniform=uniform,layers=layers))
    return records


if __name__=='__main__':
    res=[]
    for b,step,size in [(3,2,1),(4,3,1),(6,3,2),(8,3,2),(9,4,3)]:
        perms=[[(i+d)%b for i in range(b)] for d in (0,1,step)]
        case=check([i//size for i in range(b)],perms)
        print(b,case['filters'],case['average'])
        res.append(case)
    files=[Path(__file__).resolve(),ROOT/'paper/phase-bins.md',ROOT/'experiments/paired_boundary.py']
    out=dict(cases=res,unfiltered=unfiltered(),sha256={f.relative_to(ROOT).as_posix():sha256(f.read_bytes()).hexdigest()
                               for f in files})
    (ROOT/'results/phase_bins.json').write_text(json.dumps(out,indent=2)+'\n')
