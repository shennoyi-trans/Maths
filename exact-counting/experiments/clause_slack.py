"""Exact rational completion at the all-true end of a signed cubic count."""
from fractions import Fraction
from itertools import combinations,product
from random import Random
from collections import Counter
from pathlib import Path
from hashlib import sha256
import json
from protected_turns import ROOT,solutions


def elimination(matrix):
    n=len(matrix)
    B=[[Fraction(x) for x in row]+[Fraction(i==j) for j in range(n)]
       for i,row in enumerate(matrix)]
    piv=[]
    for j in range(n):
        k=len(piv)
        p=next((i for i in range(k,n) if B[i][j]),None)
        if p is None:
            continue
        piv.append(j)
        B[p],B[k]=B[k],B[p]
        B[k]=[x/B[k][j] for x in B[k]]
        for i in range(n):
            if i!=k and B[i][j]:
                B[i]=[x-B[i][j]*y for x,y in zip(B[i],B[k])]
    free=[i for i in range(n) if i not in piv]
    def complete(b):
        y=[sum(i*j for i,j in zip(row[n:],b)) for row in B]
        if any(y[len(piv):]):
            return
        for bits in product([0,1],repeat=len(free)):
            u=[0]*n
            for j,x in zip(free,bits):
                u[j]=x
            for i,j in enumerate(piv):
                u[j]=y[i]-sum(B[i][l]*u[l] for l in free)
            if all(x in (0,1) for x in u):
                yield list(map(int,u))
    return len(free),complete


def solve(cs,h):
    n=len(cs)
    neg=[sum(x==-i for c in cs for x in c) for i in range(1,n+1)]
    assert all(sum(abs(x)==i for c in cs for x in c)==3 for i in range(1,n+1))
    M=[[0]*n for _ in cs]
    S=[[0]*n for _ in cs]
    for i,c in enumerate(cs):
        for lit in c:
            v=abs(lit)-1
            minority=int((lit<0)!=(neg[v]>=2))
            M[i][v]+=minority
            S[i][v]+=1-2*minority
    m=list(map(sum,M))
    a=[3-2*sum(row) for row in zip(*M)]
    A=[[sum(x*y for x,y in zip(row,other))+2*(i==j) for j,other in enumerate(M)]
       for i,row in enumerate(S)]
    nu,complete=elimination(A)
    get=lambda row,x:sum(p*q for p,q in zip(row,x))
    seen={}
    for size in range(h+1):
        for edits in combinations(range(2*n),size):
            E=[int(j in edits) for j in range(n)]
            T=[int(n+j in edits) for j in range(n)]
            d=get(a,E)+sum(T)
            if d>h:
                continue
            rhs=[2-m[i]-T[i]-get(S[i],E) for i in range(n)]
            for U in complete(rhs):
                f=[get(col,U)+e for col,e in zip(zip(*M),E)]
                if max(f)>1:
                    continue
                L=[3-m[i]-get(S[i],f) for i in range(n)]
                if min(L)<1 or [int(x==3) for x in L]!=U or [int(x==2) for x in L]!=T:
                    continue
                word=sum((v^(neg[i]<2))<<i for i,v in enumerate(f))
                assert word not in seen
                seen[word]=d
    expected={}
    for x in solutions(n,cs):
        U=[int(all(((x>>(abs(i)-1))&1)==(i>0) for i in c)) for c in cs]
        d=n+a.count(3)-get([2+y for y in m],U)
        assert d>=0
        if d<=h:
            expected[x]=d
    assert seen==expected
    return dict(clauses=cs,h=h,nu=nu,hist=dict(Counter(seen.values())),matrix=A)


def run():
    rng=Random(619)
    tests=Counter()
    hist=Counter()
    examples=[]
    for n in range(1,9):
        for j in range(22):
            seq=list(range(n))*3
            rng.shuffle(seq)
            raw=[(x+1)*rng.choice([-1,1]) for x in seq]
            cs=[raw[i:i+3] for i in range(0,len(raw),3)]
            if j==0 and n>=3:
                cs=[[-i-1,(i+1)%n+1,(i+2)%n+1] for i in range(n)]
            ans=solve(cs,min(n,3))
            tests[n]+=1
            hist.update(ans['hist'])
            if not j or (j==1 and n>=4):
                examples.append(ans)
    print(tests,hist)
    files=[Path(__file__).resolve(),ROOT/'experiments/protected_turns.py']
    return dict(tests=tests,hist=hist,examples=examples,
                hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/clause_slack.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
