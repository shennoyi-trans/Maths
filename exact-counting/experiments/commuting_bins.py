"""Deterministic level-set partition and full polynomial contraction."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
import json

from central_truth import ROOT,hist,mul


def partition(p,q,D):
    n=len(p)
    k=sum(p[q[i]]!=q[p[i]] for i in range(n))
    arcs=[(i,s[i]) for i in range(n) for s in (p,q)]
    rows=[]
    levels=set()
    for i in range(n):
        t=Counter()
        j=i
        for _ in range(D):
            a=j
            for _ in range(D):
                t[a]+=1
                a=q[a]
            j=p[j]
        assert sum(t.values())==D**2
        rows.append(t)
        levels.update(t.items())
    charges=Counter()
    for i,j in arcs:
        charges[i]+=sum(abs(rows[i][a]-rows[j][a]) for a in rows[i].keys()|rows[j].keys())
    loss=sum(charges.values())
    bound=4*n*D+D*D*(D-1)*k
    assert loss<=bound
    # Keep a separate nonnegative integer height r for each column.
    active=set(range(n))
    parts=[]
    cost=0
    while active:
        for a,r in sorted(levels):
            A={i for i in active if rows[i][a]>=r}
            if not A:
                continue
            cut=sum((i in A)!=(j in A) for i,j in arcs if i in active and j in active)
            if cut*D**2<=sum(charges[i] for i in A):
                assert len(A)<=D**2
                parts.append(sorted(A))
                active-=A
                cost+=cut
                break
        else:
            raise AssertionError("no valid level set")
    where={v:j for j,g in enumerate(parts) for v in g}
    assert cost==sum(where[i]!=where[j] for i,j in arcs)
    assert cost*D**2<=loss
    return parts,dict(n=n,D=D,defects=k,loss=loss,bound=bound,cost=cost,
                      max_size=max(map(len,parts)),parts=len(parts))


def join(p,q,groups):
    n=len(p)
    where={i:j for j,g in enumerate(groups) for i in g}
    ports=sorted({v for i in range(n) for v in (p[i],q[i]) if where[v]!=where[i]})
    out=[0]*(n+1)
    for shared in product((0,1),repeat=len(ports)):
        values=dict(zip(ports,shared))
        f=[1]
        for g in groups:
            private=[i for i in g if i not in values]
            poly=[0]*(len(g)+1)
            for b in product((0,1),repeat=len(private)):
                x={**values,**dict(zip(private,b))}
                L=[1-x[i]+x[p[i]]+x[q[i]] for i in g]
                if min(L)>0:
                    poly[L.count(3)]+=1
            f=mul(f,poly)
        out=[a+b for a,b in zip(out,f)]
    assert not any(out[n//3+1:])
    return out[:n//3+1]


def run():
    rng=Random(346)
    tests=Counter()
    for n in range(3,12):
        for _ in range(8):
            p=list(range(n))
            q=list(range(n))
            while True:
                rng.shuffle(p)
                rng.shuffle(q)
                if all(len({i,p[i],q[i]})==3 for i in range(n)):
                    break
            target=hist(p,q)
            for D in (1,2,3):
                g,info=partition(p,q,D)
                assert join(p,q,g)==target
                tests[n]+=1
    cases=[]
    for length in [8,12,16]:
        n=length**2
        p=[i//length*length+(i+1)%length for i in range(n)]
        q=[(i+length)%n for i in range(n)]
        for flips in range(3):
            if flips:
                i=flips*length
                q[i],q[i+3]=q[i+3],q[i]
            g,d=partition(p,q,length//2)
            assert all(len({i,p[i],q[i]})==3 for i in range(n))
            cases.append(d)
    print(sum(tests.values()),cases)
    files=[Path(__file__).resolve(),ROOT/'experiments/central_truth.py']
    return dict(tests=tests,cases=cases,hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/commuting_bins.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
