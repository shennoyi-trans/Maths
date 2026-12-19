"""Sixth-root specialization, cancellation at both ends, component sum."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
import json

from protected_turns import ROOT,solutions


def coupled(n,edges,neg):
    good=[0]*3
    parts=[]
    for i in range(n):
        cells=[e for e,(v,c) in enumerate(edges) if v==i]
        parts.append([sum(((b>>j&1)^(neg>>e&1))<<e for j,e in enumerate(cells))
                       for b in range(1,7)])
    for masks in product(*parts):
        h=sum(masks)
        m=sum((h>>(3*i)&7) in (0,7) for i in range(n))
        good[h.bit_count()%3]+=2**m*(-1)**(n-m)
    return good


def subsets(n,edges,neg):
    # Compute in Z[w]/(1+w+w^2), by forcing selected equalities.
    total=[0,0]
    histogram=Counter()
    for mask in range(1<<(2*n)):
        adj=[[] for _ in edges]
        for i in range(2*n):
            if mask>>i&1:
                E=[e for e,(v,c) in enumerate(edges) if (v if i<n else c+n)==i]
                for j in E[1:]:
                    a=E[0]
                    b=((neg>>j)^(neg>>a))&1 if i<n else 0
                    adj[j].append((a,b))
                    adj[a].append((j,b))
        bits={}
        coeff=(-1)**(n+mask.bit_count())*3**(mask>>n).bit_count()
        x,y=coeff,0
        ok=True
        enhanced=0
        for root in range(3*n):
            if root in bits:
                continue
            bits[root]=0
            stack=[root]
            r=s=0
            while stack:
                a=stack.pop()
                s+=1
                r+=bits[a]
                for j,b in adj[a]:
                    if j in bits:
                        ok &= bits[j]==bits[a]^b
                    else:
                        bits[j]=bits[a]^b
                        stack.append(j)
            enhanced+=int((s-2*r)%3==0)
            u,v=x,y
            x=y=0
            for t in [r%3,(s-r)%3]:
                a,b=[(u,v),(-v,u-v),(v-u,-u)][t]
                x+=a
                y+=b
        if ok:
            histogram[enhanced]+=coeff
            assert y==0 and abs(x)==abs(coeff)*2**enhanced
            total[0]+=x
            total[1]+=y
    return total,histogram


def audit(n,seq,neg):
    edges=[(v,i//3) for i,v in enumerate(seq)]
    cs=[[(seq[j]+1)*(-1)**(neg>>j&1) for j in range(i,i+3)] for i in range(0,3*n,3)]
    count=len(solutions(n,cs))
    h=coupled(n,edges,neg)
    assert h[1]==h[2] and h[0]-h[1]==count*3**n
    c,g=subsets(n,edges,neg)
    assert c==[count*3**n,0]
    return dict(n=n,clauses=cs,weights=h,count=count,component_total=c,by_enhanced=dict(g))


def run():
    rng=Random(652)
    tests=Counter()
    examples=[]
    for n in range(1,6):
        for j in range([0,8,64,48,32,6][n]):
            seq=[v for _ in range(3) for v in range(n)]
            if n==3:
                seq=list(range(3))*3
            else:
                rng.shuffle(seq)
            neg=j if n<=2 else rng.getrandbits(3*n)
            record=audit(n,seq,neg)
            tests[n]+=1
            if j<2:
                examples.append(record)
    files=[Path(__file__).resolve(),ROOT/'experiments/protected_turns.py']
    print(tests)
    return dict(tests=tests,examples=examples,hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/sixth_boundary.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
