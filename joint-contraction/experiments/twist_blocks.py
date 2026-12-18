"""All cycle subspaces vs direct two-sheet SAT truth counts."""
from hashlib import sha256
from pathlib import Path
from itertools import product, permutations
from collections import Counter
import json

ROOT=Path(__file__).resolve().parents[1]


def parity(x):
    return x.bit_count()%2


def walsh(a):
    a=list(a)
    r=1
    while r<len(a):
        for i in range(len(a)):
            if not i&r:
                a[i],a[i+r]=a[i]+a[i+r],a[i]-a[i+r]
        r*=2
    return a


def subspaces(N):
    seen={frozenset([0])}
    stack=list(seen)
    while stack:
        B=stack.pop()
        yield B
        for x in range(1,N):
            if x not in B:
                H=B.union(x^b for b in B)
                if H not in seen:
                    seen.add(H)
                    stack.append(H)


def graph(n,sign):
    E=[(i,(i+k)%n) for i in range(n) for k in range(3)]
    order=list(range(1<<(3*n)))
    incidence=[sum(1<<e for e,(i,j) in enumerate(E) if i==a or j+n==a) for a in range(2*n)]
    C=[j for j in order if all(not parity(j&t) for t in incidence)]
    assert len(C)==1<<(n+1)
    # Choose independent coordinates of cycle space for twist enumeration.
    coords=[]
    basis=list(C)
    for i in range(3*n):
        if any(x>>i&1 for x in basis):
            coords.append(i)
            basis=[x for x in basis if not x>>i&1]
    def mask(z):
        return sum(((z>>k)&1)<<i for k,i in enumerate(coords))
    C.sort(key=lambda j:sum((j>>i&1)<<k for k,i in enumerate(coords)))
    N=len(C)
    def truth(theta):
        invalid=[]
        for c in range(n):
            for layer in (0,1):
                ids=[E[e][1]+n*(layer^(theta>>e&1)) for e in range(c*3,c*3+3)]
                invalid.append((sum(1<<j for j in ids),
                                sum((sign>>(3*c+i)&1)<<j for i,j in enumerate(ids))))
        return sum(all(x&m!=b for m,b in invalid) for x in range(1<<(2*n)))
    counts=[truth(mask(x)) for x in range(N)]
    full=walsh(counts)
    assert all(f%4==2 for f in full)
    numer=[f//2 for f in full]
    # Sum (6) directly in the three-state model, independent of truth counts.
    cache={}
    def U(B):
        if B in cache:
            return cache[B]
        total=0
        for vals in product((-1,0,1),repeat=len(B)):
            x=dict(zip(B,vals))
            a=sum(r>=0 for r in vals)
            t=sum(i<n and r>=0 for i,r in x.items())
            e0=0
            for e,(i,j) in enumerate(E):
                s,y=x.get(i,-1),x.get(n+j,-1)
                e0+=int(s>=0 and y>=0)
                if (y==-1 and s==1) or (s!=0 and y>=0 and y!=(sign>>e&1)):
                    break
            else:
                total+=(-1)**t<< (2*a-e0)
        cache[B]=total
        return total
    layers=Counter()
    for j,num in zip(C,numer):
        B=tuple(i for i,v in enumerate(incidence) if not v&j)
        assert num==(-1)**(n+parity(j&sign))*U(B)
        layers[len(B)//2]+=num
    # Matching formula independently sums all omitted matching choices.
    matching=Counter()
    for bits in range(1<<(2*n)):
        B=tuple(i for i in range(2*n) if bits>>i&1)
        if 2*sum(i<n for i in B)!=len(B):
            continue
        A=set(range(2*n))-set(B)
        M={(i,n+j):(-1)**(sign>>e&1) for e,(i,j) in enumerate(E) if i in A and n+j in A}
        deg={i:sum(i in t for t in M) for i in A}
        if any(r<2 for r in deg.values()):
            continue
        L=[i for i in A if i<n and deg[i]==3]
        R=[i for i in A if i>=n and deg[i]==3]
        if len(L)!=len(R):
            continue
        per=0
        for p in permutations(R):
            z=1
            for i,j in zip(L,p):
                z*=M.get((i,j),0)
            per+=z
        matching[len(B)//2]+=(-1)**(n+sum(x<0 for x in M.values()))*U(B)*per
    assert matching==layers
    sharp=Counter()
    zero=Counter()
    num=Counter()
    parities={}
    for W in subspaces(N):
        k=(N//len(W)).bit_length()-1
        if k==0:
            continue
        found=[]
        cosets={min(a^x for x in W) for a in range(N)}
        num[k]+=1
        v=[walsh([numer[x] if x^a in W else 0 for x in range(N)]) for a in cosets]
        if k>=2:
            v0=walsh([numer[x] if x in W else 0 for x in range(N)])
            parities[W]=sum(((x//len(W))%2)<<i for i,x in enumerate(v0))
        for h in range(N):
            col=[t[h] for t in v]
            assert sum(col)==counts[h]<<n
            assert all(x%len(W)==0 for x in col)
            residues={x//len(W)%2 for x in col}
            if k>=2:
                assert len(residues)==1
                if 1 in residues:
                    found.append(h)
        if k>=2:
            assert len(found)%(1<<k)==0 and (len(found)>>k)%2==1
            sharp[k]+=1
            zero[k]+=int(0 in found)
    planes=0
    for k in range(2,n+2):
        z=0
        for W,m in parities.items():
            if N//len(W)==1<<k:
                z^=m
        assert z==(1<<N)-1
    for W,m in parities.items():
        if 8*len(W)>N:
            continue
        ell=[0 if i in W else m^parities[W.union(i^x for x in W)] for i in range(N)]
        for j in range(n+1):
            assert all(ell[i]^ell[1<<j]==ell[i^(1<<j)] for i in range(N))
        planes+=1
    return dict(n=n,sign=sign,edges=E,coords=coords,counts=counts,cycles=C,numerators=numer,
                layers=dict(layers),partitions=dict(num),sharp=dict(sharp),sharp_at_zero=dict(zero),
                extension_checks=planes)


if __name__=='__main__':
    assert __debug__
    runs=[graph(n,s) for n in (3,4,5) for s in (0,57,317)]
    print([(x['n'],sum(x['partitions'].values()),x['sharp_at_zero']) for x in runs])
    out=dict(cases=runs,sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    (ROOT/'results/twist_blocks.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
