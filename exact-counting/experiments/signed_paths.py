"""Integer signed open paths. Direct subset enumeration and rational span."""
from itertools import permutations
from math import comb,gcd
from pathlib import Path
import json
from hashlib import sha256
ROOT=Path(__file__).resolve().parents[1]


def direct(q):
    ans={}
    for t in range(1<<len(q)):
        seq=[i for i in q if t>>i&1]
        sign=(-1)**sum(x>y for j,x in enumerate(seq) for y in seq[j+1:])
        for e in range(4):
            x,y=e&1,e>>1
            p=r=0
            for i in range(len(q)):
                p|=x<<i
                x^=(t>>i)&1
            for i in q:
                r|=y<<i
                y^=(t>>i)&1
            if t&(r^p):
                continue
            if t.bit_count()%2:
                assert e in (0,3)
            j=e if t.bit_count()%2==0 else (4+e//3)
            cnt=(p&r&~t).bit_count()
            for b in range(cnt+1):
                key=(t.bit_count(),b,j)
                ans[key]=ans.get(key,0)+sign*comb(cnt,b)
    return {k:v for k,v in ans.items() if v}


def extend(row,side):
    out=dict(row)
    for (a,b,j),v in row.items():
        if j==3 or (not side and j==4):
            k=(a,b+1,j)
            out[k]=out.get(k,0)+v
        h=([4,None,None,5,0,3],[None,5,4,None,2,1])[side][j]
        if h is not None:
            k=(a+1,b,h)
            out[k]=out.get(k,0)+(-v if side and j>=4 else v)
    return {k:v for k,v in out.items() if v}


def pivot(P,row,coeff):
    while row:
        h=max(row)
        if h not in P:
            return h,row,coeff
        x,y=P[h]
        g=gcd(row[h],x[h])
        a,b=x[h]//g,-row[h]//g
        def step(U,V):
            return {i:t for i in U.keys()|V.keys() if (t:=a*U.get(i,0)+b*V.get(i,0))}
        row=step(row,x)
        coeff=step(coeff,y)
        d=gcd(*row.values(),*coeff.values())
        if d>1:
            row={i:v//d for i,v in row.items()}
            coeff={i:v//d for i,v in coeff.items()}
    return None,row,coeff


def span(n):
    basis=[]
    for i in range(4,n+1):
        p={}
        if i==4:
            cand=[(q,direct(q)) for q in permutations(range(4))]
        else:
            cand=[(q+(i-1,) if not bit else (i-1,)+q,extend(v,bit))
                  for q,v in basis for bit in range(2)]
        basis=[]
        for q,v in cand:
            h,w,u=pivot(p,v,{len(basis):1})
            if h:
                p[h]=w,u
                basis.append((q,v))
    def solve(f,b,indices=range(4)):
        h,v,u=pivot(p,{(f,b,i):1 for i in indices},{-1:-1})
        if h:
            return None
        return u.pop(-1),[(basis[i][0],z) for i,z in sorted(u.items())]
    return basis,solve
