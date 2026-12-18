"""Finite checks of grouped-sliding.md, including disconnected tensor factors."""
from collections import Counter
from itertools import product
from pathlib import Path
from hashlib import sha256
import json

ROOT=Path(__file__).resolve().parents[1]


def partitions(n,cap):
    def rec(a,m):
        if len(a)==n:
            yield a
            return
        for c in range(m+1):
            if a.count(c)<cap:
                yield from rec(a+(c,),max(c+1,m))
    yield from rec((),0)


def graph_record(n,E):
    record=Counter()
    best=None
    for a in partitions(n,n):
        k=max(a)+1
        es=set((min(a[i],a[j]),max(a[i],a[j])) for i,j in E if a[i]!=a[j])
        deg=Counter(x for e in es for x in e)
        r=n-k
        C=n//2+k-len(es)
        assert sum(a.count(i)+2-deg[i] for i in range(k))==2*C
        assert 3*n//2-len(es)<=6*r
        record['partitions']+=1
        if max(deg.values(),default=0)<=3:
            record['small_degree']+=1
            assert 2*C>=r
        if min(deg.values(),default=0)==3 and max(deg.values())==3 and len(deg)==k:
            record['cubic']+=1
            if best is None or r>best['r']:
                best=dict(r=r,C=C,groups=a)
    return dict(edges=E,checks=record,best=best)


def rank(col,p):
    # Integer fraction-free elimination at p=0, modular elimination otherwise.
    from math import gcd
    piv={}
    for x in col:
        x=list(x)
        while True:
            i=next((j for j,w in enumerate(x) if w),None)
            if i is None:
                break
            if i not in piv:
                piv[i]=x
                break
            y=piv[i]
            if p:
                x=[(a*y[i]-b*x[i])%p for a,b in zip(x,y)]
            else:
                x=[a*y[i]-b*x[i] for a,b in zip(x,y)]
                c=gcd(*x)
                if c>1:
                    x=[a//c for a in x]
    return len(piv)


def actions(A,port):
    mask=sum(1<<i for i in port)
    ids=[i for i in range(len(A)) if not i&~mask]
    return [[A[(x&~mask)|j] if x&mask==i else 0 for x in range(len(A))]
            for i in ids for j in ids]


def dim(A,ports,p=0):
    # Parameterize the common output by one action per port. Eliminate
    # kernels by using dimensions of the separate action images.
    L=[actions(A,i) for i in ports]
    if p:
        L=[[[x%p for x in c] for c in columns] for columns in L]
    z=[0]*len(A)
    cols=[c*(len(L)-1) for c in L[0]]
    for i,B in enumerate(L[1:]):
        cols.extend(z*i+c+z*(len(L)-2-i) for c in B)
    return sum(rank(B,p) for B in L)-rank(cols,p)


def path(n,first,sign,cycle=False):
    # Each node has a side bit. The free path ends have indices n and n+1.
    def matrix(i,x):
        if (i+first)%2==0:
            return (1,0,0,0) if not x else (0,0,0,1)
        idx=3*((i+first)//2)
        return tuple(int((k+4*x)!=(sign>>idx&7)) for k in range(4))
    A=[]
    for word in range(1<<(n if cycle else n+2)):
        a,b,c,d=1,0,0,1
        for i in range(n):
            e,f,g,h=matrix(i,word>>i&1)
            a,b,c,d=a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
        A.append(a+d if cycle else (a,c,b,d)[word>>n])
    return A


def raw(n,first,sign):
    # Enumerate side, left, right and internal bits. No transfer matrix.
    out=[0]*(1<<(n+2))
    for word in range(len(out)):
        for z in range(1<<(n-1)):
            edges=[word>>n&1]+[z>>j&1 for j in range(n-1)]+[word>>(n+1)]
            for i in range(n):
                a,b,c=edges[i],edges[i+1],word>>i&1
                if (i+first)%2:
                    idx=3*((i+first)//2)
                    if (a,b,c)==tuple(sign>>(idx+j)&1 for j in [1,0,2]):
                        break
                elif not a==c==b:
                    break
            else:
                out[word]+=1
    return out


def fast_pair(A,i,j,p):
    # The two-port action equality can be tested on independent 2x2 slices.
    # Each set contains at most four independent slices.
    pieces=set(tuple(A[k+(u<<i)+(v<<j)] for u in range(2) for v in range(2))
               for k in range(len(A)) if not (k>>i&1 or k>>j&1))
    rows=[]
    for a,b,c,d in pieces:
        rows.extend([[a,c,0,0,-a,-b,0,0],[b,d,0,0,0,0,-a,-b],
                     [0,0,a,c,-c,-d,0,0],[0,0,b,d,0,0,-c,-d]])
    if p:
        rows=[[w%p for w in row] for row in rows]
    return 8-rank(rows,p)


def tests():
    counts=Counter()
    for n in range(2,7):
        for first in range(2):
            for sign in range(1<<(3*((n+first)//2))):
                A=path(n,first,sign)
                if n<=3 or sign in [0,1,7]:
                    assert A==raw(n,first,sign)
                    counts['raw']+=1
                for p in [0,2]:
                    assert fast_pair(A,0,n-1,p)==1
                    counts['paths_Q' if not p else 'paths_F2']+=1
    for n in (4,6,8):
        for sign in range(1<<(3*n//2)):
            A=path(n,1,sign,True)
            if n==8:
                assert fast_pair(A,2,3,0)==1
                counts['cycle8']+=1
            else:
                counts['cycle'+str(n)+'_dim'+str(fast_pair(A,0,1,0))]+=1
    cases=Counter()
    for n in (2,3):
        for sign in range(1<<(3*(n//2))):
            A=path(n,0,sign)
            for part in partitions(n+2,2):
                if max(part)<2:
                    continue
                ports=[[i for i,j in enumerate(part) if j==k] for k in range(max(part)+1)]
                owner=list(range(n))+[0,n-1]
                sing=[owner[i[0]] for i in ports if len(i)==1]
                d=dim(A,ports)
                if len(set(sing))>=2:
                    assert d==1
                cases[f'{n}_{len(ports)}_{d}']+=1
    var=[1,0,0,0,0,0,0,1]
    for s in range(8):
        clause=[int(k!=s) for k in range(8)]
        B=[x*y for y in clause for x in var]
        for ports in [[[0,3],[1,4],[2,5]],[[0,3],[1,2],[4,5]],[[0],[1,3],[2,4],[5]]]:
            for p in [0,2]:
                assert dim(B,ports,p)==dim(var,[[i for i in P if i<3] for P in ports],p)*dim(
                    clause,[[i-3 for i in P if i>=3] for P in ports],p)
                counts['disconnected']+=1
    return dict(counts=counts,grouped=cases)


def precision():
    # Directly enumerate all 2x2 actions and intersect actual images.
    # A nonprimitive table has the extra factor p before reduction.
    report=Counter()
    for mod,prime in [(4,2),(8,2),(9,3)]:
        for n in [2,3]:
            for s in [0,5,7]:
                A=raw(n,0,s)
                for c in [1,prime]:
                    B=[x*c for x in A]
                    scalar={bytes(x*t%mod for x in B) for t in range(mod)}
                    common=None
                    for i in [0,n-1]:
                        columns=actions(B,[i])
                        rows=list(zip(*columns))
                        images={bytes((a*x+b*y+d*z+e*w)%mod for x,y,z,w in rows)
                                for a,b,d,e in product(range(mod),repeat=4)}
                        common=images if common is None else common & images
                    assert common==scalar and len(common)==mod//c
                    report[f'mod{mod}_content{c}']+=1
    # Check protected ports on longer cycles over three residue fields.
    for n in [10,12]:
        for sign in [0,1,5,11,121,4271,11985,32767]:
            A=path(n,0,sign,True)
            for p in [2,3,5]:
                assert fast_pair(A,3,4,p)==1
                report[f'cycle{n}_p{p}']+=1
    return report


if __name__=='__main__':
    out=tests()
    out['precision']=precision()
    out['graphs']=[graph_record(2*b,[(i,b+(i+d)%b) for i in range(b) for d in [-1,0,1]])
                   for b in (3,4)]
    print(out)
    files=[Path(__file__).resolve(),ROOT/'paper/grouped-sliding.md']
    out['sha256']={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in files}
    (ROOT/'results/grouped_sliding.json').write_text(json.dumps(out,indent=2)+'\n')
