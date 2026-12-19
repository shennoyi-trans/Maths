"""Compile a signed formula into an exact all-true set with positive occurrences."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
import json
from signed_paths import ROOT


def compile_rows(cnf):
    src=list(cnf)
    if len(src)%2:
        src.append(src[-1])
    m=len(src)
    assert m and all(len(c)==3 and all(c) for c in src)
    tops=[(i,i+1,i+2) for i in range(0,21*m//2,3)]
    ones=[i for c in tops for i in c]*2
    zero_start=21*m//2
    left=zero_start+6*m
    rows=[(i,ones.pop(),ones.pop()) for i in range(zero_start,left)]
    zeros=[i for i in range(zero_start,left) for _ in range(2)]
    chains={}
    def pair(i):
        nonlocal left
        a,b=left,left+1
        left+=2
        chains.setdefault(abs(i),[]).append((a,b))
        return (b,a) if i<0 else (a,b)
    def pad(x):
        rows.append((x,zeros.pop(),ones.pop()))
    n=max(abs(a) for c in src for a in c)
    for j,(a,b,c) in enumerate(src):
        x,X=pair(a)
        y,Y=pair(b)
        v,V=pair(c)
        z,Z=pair(n+j+1)
        t,T=pair(n+j+1)
        r,R=pair(n+j+1)
        rows.extend([(x,y,z),(X,Z,zeros.pop()),(Y,T,zeros.pop()),(R,v,zeros.pop())])
        for i in [V,t,r]:
            pad(i)
    for L in chains.values():
        for j,(x,y) in enumerate(L):
            rows.extend([(x,y,zeros.pop()),(y,L[(j+1)%len(L)][0],ones.pop())])
    assert not ones and not zeros and left==len(rows)+len(tops)==57*m//2
    assert all(len(set(c))==3 for c in rows+tops)
    assert Counter(i for c in rows+tops for i in c)=={i:3 for i in range(left)}
    return rows,tops,chains,zero_start,n


def replay(cnf):
    C,U,chains,z,n=compile_rows(cnf)
    N=len(C)+len(U)
    m=len(C)*2//50
    assert 2*len(U)==7*m
    found=Counter()
    costs=Counter()
    # Check every setting of every logical input and every auxiliary gate
    # bit. All private completions are forced by the cyclic comparisons.
    for key in range(1<<(n+m)):
        x=[1]*z+[0]*(6*m)+[-1]*(12*m)
        for label,L in chains.items():
            for a,b in L:
                x[a]=key>>(label-1)&1
                x[b]=1-x[a]
        assert -1 not in x and all(sum(x[i] for i in c)==3 for c in U)
        degrees=[sum(x[i] for i in c) for c in C]
        if all(s in (1,2) for s in degrees):
            found[key%(1<<n)]+=1
            costs[3*x.count(0)+degrees.count(2)]+=1
            assert degrees.count(2)==14*m
    truth={k:1 for k in range(1<<n) if all(any(((k>>(abs(a)-1))&1)^(a<0) for a in c)
                                             for c in cnf)}
    assert found==truth
    assert not found or costs=={50*m:len(found)}
    return dict(source=cnf,N=N,top=len(U),solutions=len(truth),cost=dict(costs),
                tested=1<<(n+m),rows=C,all_true=U)


def local():
    for k in range(1,9):
        fixed=[]
        for mask in range(1<<(2*k)):
            x=[mask>>i&1 for i in range(2*k)]
            if all(x[2*i]+x[2*i+1]>=1 and x[2*i+1]+x[(2*i+2)%(2*k)]<=1
                   for i in range(k)):
                fixed.append(mask)
        assert fixed==[(4**k-1)//3,2*(4**k-1)//3]
    def nae(v):
        return 0<sum(v)<3
    for a,b,c in product([0,1],repeat=3):
        result=[z for z in (0,1) if all(nae(v) for v in
                 [(a,b,z),(1-a,1-z,0),(1-b,1-z,0),(1-z,c,0)])]
        assert result==([int(not (a or b))] if a or b or c else [])


def run():
    local()
    rng=Random(969)
    sources=[[(1,1,1)],[(1,1,1),(-1,-1,-1)],[(1,2,-3),(-1,3,2),(3,1,2)]]
    for n in range(1,7):
        for _ in range(4):
            seq=list(range(1,n+1))*3
            rng.shuffle(seq)
            w=[v*rng.choice([1,-1]) for v in seq]
            sources.append([tuple(w[i:i+3]) for i in range(0,len(w),3)])
    results=[replay(c) for c in sources]
    for row in results[3:]:
        del row['rows'],row['all_true']
    print(len(results),sum(r['tested'] for r in results))
    return dict(tests=results,script=sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/monotone_middle.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
