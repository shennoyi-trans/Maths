"""Two ends of the same collision expansion over F_2."""
from itertools import permutations, combinations
from pathlib import Path
from math import comb
from hashlib import sha256
import json
from parity_layer import ROOT, paths


def det(rows):
    # over F_2
    piv = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in piv:
                piv[i] = x
                break
            x ^= piv[i]
        if not x:
            return 0
    return 1


def gap_count(q, k):
    n = len(q)
    v = 0
    for A in combinations(range(n), k):
        # First in red belongs to A. All others must fall after A[0].
        a = set(A)
        matrix = [0]*k
        r = {}
        g = -1
        for i in range(n):
            if i in a:
                g += 1
            elif g>=0:
                r[i] = g
        b = -1
        for i in q:
            if i in a:
                b += 1
            elif i in r:
                matrix[r[i]] ^= 1 << (b%k)
        v ^= det(matrix)
    return v


def strict(A,B,order,cyclic):
    # B then A if a site is in both sets
    word = []
    for i in order:
        if B>>i&1:
            word.append(1)
        if A>>i&1:
            word.append(0)
    if not word:
        return [0,1] if cyclic else [0]
    if any(x==y for x,y in zip(word,word[1:])) or (not cyclic and word[0]):
        return []
    return [word[0]]


def residual(q,k,j):
    n=len(q)
    names=list(range(n))
    v=0
    for a in combinations(names,k-j):
        A=sum(1<<i for i in a)
        for b in combinations(names,k-j):
            B=sum(1<<i for i in b)
            if not strict(A,B,names,False):
                continue
            for init in strict(A,B,q,True):
                x,y=0,init
                ok=set()
                for i in names:
                    if not ((A|B)>>i&1) and x:
                        ok.add(i)
                    x^=(A^B)>>i&1
                c=0
                for i in q:
                    c+=y*(i in ok)
                    y^=(A^B)>>i&1
                v^=comb(c,j)%2
    return v


def mul(a,b):
    x=0
    while a:
        x ^= b << (a.bit_length()-1)
        a ^= 1 << (a.bit_length()-1)
    return x


def exact(a,b):
    assert b
    q=0
    while a and a.bit_length()>=b.bit_length():
        d=a.bit_length()-b.bit_length()
        q ^= 1 << d
        a ^= b << d
    assert not a
    return q


def poly_det(M):
    # fraction-free elimination in F_2[X] with row swaps
    prev=1
    for j in range(len(M)-1):
        p=next((i for i in range(j,len(M)) if M[i][j]),None)
        if p is None:
            return 0
        M[j],M[p]=M[p],M[j]
        for i in range(j+1,len(M)):
            for h in range(j+1,len(M)):
                M[i][h]=exact(mul(M[i][h],M[j][j]) ^ mul(M[i][j],M[j][h]),prev)
        prev=M[j][j]
    return M[-1][-1]


def minors(q,T):
    n=len(q)
    # Instead of high powers use row replacements for mandatory indices:
    # det [[I, R],[B^t, I]], with forbidden diagonal entries zero.
    M=[[0]*(2*n+2) for _ in range(2*n+2)]
    for i in range(n+1):
        for a in (i,n+1+i):
            if i<n and not (T>>i&1):
                M[a][a]=1
        for j in range(n+1):
            if (i==j==n) or i<j<n:
                M[i][n+1+j]=1 if i==n else 2
            if (i==n)^(j==n) or (i<n and j<n and q.index(i)<q.index(j)):
                M[n+1+j][i]=1
    return poly_det(M)


def by_pairs(q,k):
    n=len(q)
    c=[0]*(k+1)
    for a in combinations(range(n),k):
        A=sum(1<<i for i in a)
        for b in combinations(range(n),k):
            B=sum(1<<i for i in b)
            m=[sum((i<j)<<t for t,j in enumerate(b)) for i in a]
            t=[(1<<k)+sum((q.index(i)<q.index(j))<<l for l,j in enumerate(b)) for i in a]+[(1<<k)-1]
            z=det(m)*det(t)
            assert z==int(bool(strict(A,B,range(n),False) and strict(A,B,q,True)))
            c[(A&B).bit_count()]+=z
    return c


def co(n,k,j):
    return (comb(k-1,j)*comb(n+k-1-j,2*k-j))%2


def check():
    orders=layers=pairs=matrices=0
    examples=[]
    for n in range(2,7):
        for tail in permutations(range(1,n)):
            q=(0,)+tail
            orders+=1
            original=paths(q,True)
            totals=[0]*(n//2+1)
            for j in range(n//2):
                for T in combinations(range(n),j):
                    totals[j]^=minors(q,sum(1<<i for i in T))
                    matrices+=1
            for k in range(1,n//2+1):
                layers+=1
                c=by_pairs(q,k)
                pairs+=comb(n,k)**2
                assert c[0]==original[0][2*k]+original[10][2*k]
                assert c[0]%2==gap_count(q,k)
                ans=[sum(comb(e,j)*w for e,w in enumerate(c))%2 for j in range(k+1)]
                assert sum(ans)%2==c[0]%2
                assert ans==[(v>>k)&1 for v in totals[:k+1]]
                assert ans==[residual(q,k,j) for j in range(k+1)]
                if q==tuple(range(n)):
                    assert ans==[co(n,k,j) for j in range(k+1)]
                if n==6 and k==3 and not any(x['ans']==ans for x in examples):
                    examples.append(dict(q=q,c=c,ans=ans))
    long=[]
    for n in [30,42,54,78,222,444,888,1776]:
        k=n//6
        mask=[j for j in range(k) if co(n,k,j)]
        assert len(mask)%2==comb(n,2*k)%2
        if n%222==0:
            assert mask==[4*(n//222)]
        long.append(dict(n=n,k=k,odd=mask))
    # Check the determinant at real one-third densities beyond tiny cases.
    wide=[]
    for n in (12,18,24,30):
        k=n//6
        for q in (tuple(range(n)),tuple(range(0,n,2))+tuple(range(1,n,2))):
            p=gap_count(q,k)
            a=[0]*k
            for j in range(min(k,2)):
                for T in combinations(range(n),j):
                    a[j]^=(minors(q,sum(1<<i for i in T))>>k)&1
            if q==tuple(range(n)):
                assert p==comb(n,2*k)%2 and a[:2]==[co(n,k,j) for j in (0,1)]
            if k>=3:
                a[-1]=residual(q,k,k-1)
            if k<=3:
                assert sum(a)%2==p
            wide.append(dict(q=q,answer=p,low=a[:2],last=a[-1]))
    print(orders,layers,pairs,matrices,examples,long)
    files=[Path(__file__).resolve(),ROOT/'experiments/parity_layer.py']
    return dict(orders=orders,layers=layers,pairs=pairs,matrices=matrices,examples=examples,
                equal_order=long,wide=wide,hashes={f.name:sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/alternating_minors.json').write_text(json.dumps(check(),indent=2)+'\n',encoding='utf8')
