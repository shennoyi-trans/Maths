"""Exact tests for sliding-channels.md. Python 3, sympy for rational rank."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from random import Random
from pathlib import Path
import sympy as sp
from paired_boundary import PAIRS, L, R, ok, linked, ROOT


def dim(A,B,d):
    # Two trivalent vertices and three identity edges. Use X at the
    # first end, transpose at the second. Retain all 3 unknown matrices.
    rows=[]
    for trans,T in enumerate((A,B)):
        for word in product(range(d),repeat=3):
            for other in [1,2]:
                row=[0]*(3*d*d)
                for leg,sign in [(0,1),(other,-1)]:
                    for j in range(d):
                        a,b=(j,word[leg]) if trans else (word[leg],j)
                        row[leg*d*d+a*d+b]+=sign*T[word[:leg]+(j,)+word[leg+1:]]
                if any(row):
                    rows.append(row)
    return 3*d*d-sp.Matrix(rows).rank()


def detectors():
    E=Counter({(0,0,0):1,(1,1,1):1})
    signs=[dim(E,Counter({w:1 for w in product(range(2),repeat=3) if w!=bad}),2)
           for bad in product(range(2),repeat=3)]
    assert signs==[1]*8
    A=Counter({tuple(map(PAIRS.index,x)):w for x,w in L.items()})
    B=Counter({w:sum(v for d,v in R.items() if ok(tuple(PAIRS[i] for i in w),d))
               for w in product(range(4),repeat=3)})
    swap=(0,2,1,3)
    for T in [A,B]:
        for x,y,z in product(range(4),repeat=3):
            assert T[swap[x],y,z]==T[x,swap[y],z]==T[x,y,swap[z]]
    both=dim(A,B,4)
    assert both==2
    return dict(ungrouped=signs,paired=both)


def graph(n,edges):
    ports=[[] for _ in range(n)]
    adj=[set() for _ in range(n)]
    for i,(u,v) in enumerate(edges):
        ports[u].append((i,0))
        ports[v].append((i,1))
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(r)==3 for r in ports)
    return ports,adj


def run(name,n,edges,lengths,seed):
    rng=Random(seed)
    ports,adj=graph(n,edges)
    states=[(c,j) for c,h in enumerate(lengths) for j in range(h)]
    rev=[states.index((c,lengths[c]-1-j)) for c,j in states]
    d=len(states)
    A,B=[],[]
    for v in range(n):
        a,b={},{}
        val={}
        for w in product(range(d),repeat=3):
            chains=tuple(states[i][0] for i in w)
            total=sum(states[i][1] for i in w)
            if (chains,total) not in val:
                val[chains,total]=rng.choice([-2,-1,1,2])
            a[w]=val[chains,total] if total<min(lengths[c] for c in chains) else 0
            b[w]=rng.randint(-2,2)
        # Verify all three leg actions, including the chain boundaries.
        for w in a:
            def raised(k):
                c,j=states[w[k]]
                return (a[w[:k]+(w[k]+1,)+w[k+1:]] if j+1<lengths[c] else 0)
            assert raised(0)==raised(1)==raised(2)
        A.append(a)
        B.append(b)
    def entry(v,x):
        return tuple(rev[x[e]] if side else x[e] for e,side in ports[v])
    direct=[0]*(n+1)
    bound=0
    # Direct sum on every bond assignment. The least possible number of
    # corrections is the number of vanishing A entries in that assignment.
    for x in product(range(d),repeat=len(edges)):
        f=[1]
        t=0
        for v in range(n):
            w=entry(v,x)
            a,b=A[v][w],B[v][w]
            if not (a or b):
                break
            t+=int(a==0)
            f=[a*y+b*z for y,z in zip(f+[0],[0]+f)]
        else:
            touched={v for i,c in enumerate(x) if c for v in edges[i]}
            assert len(touched)<=4*t and sum(map(bool,x))<=6*t
            if t:
                bound=max(bound,len(touched)/t)
            for i,y in enumerate(f):
                direct[i]+=y
    q=min(2,n)
    def local(S):
        ans=[0]*(q+1)
        es=[j for j,(u,v) in enumerate(edges) if u in S and v in S]
        for vals in product(range(d),repeat=len(es)):
            x=[0]*len(edges)
            for j,k in zip(es,vals):
                x[j]=k
            f=[1]+[0]*q
            for v in range(n):
                w=entry(v,x)
                a,b=A[v][w],B[v][w] if v in S else 0
                f=[a*y+b*z for y,z in zip(f,[0]+f)]
            for i,y in enumerate(f):
                ans[i]+=y
        return ans
    # For log degree i the inclusion-exclusion cap is 4i, not i.
    got,sets=linked(adj,q,local,cap=4*q)
    assert direct[:q+1]==got
    return dict(name=name,edges=edges,lengths=lengths,seed=seed,values=d**len(edges),
                direct=direct,linked=got,connected_sets=sets,max_touched_per_correction=bound)


def cycle():
    edges=[(0,1),(1,2),(2,0),(0,3),(1,3),(2,3)]
    ports,_=graph(4,edges)
    terms=[]
    for x in product(range(2),repeat=6):
        if [sum(x[e]^side for e,side in row) for row in ports]==[1,1,1,3]:
            terms.append(x)
    assert len(terms)==2
    return terms


if __name__=="__main__":
    K4=[(0,1),(1,2),(2,0),(0,3),(1,3),(2,3)]
    tests=[run('parallel',2,[(0,1)]*3,[1,2,3],31),
           run('tetrahedron',4,K4,[1,2],32),run('tetrahedron',4,K4,[1,3],33),
           run('bipartite',6,[(i,j) for i in range(3) for j in range(3,6)],[1,2],34)]
    result=dict(test=detectors(),cycle=cycle(),networks=tests)
    print(result)
    files=[Path(__file__).resolve(),ROOT/'experiments/paired_boundary.py',
           ROOT/'paper/sliding-channels.md']
    result['sha256']={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in files}
    (ROOT/'results/sliding_channels.json').write_text(json.dumps(result,indent=2)+'\n')
