"""Two independent cycles of 17-vertex graphs. All sums use integers."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product, permutations
from math import prod
from pathlib import Path
from random import Random
import json
from kernel_digits import ROOT, cross, nullity, edgeset, direct

B=(6807,123,41,1)
BASE=[(i,(i+j)%17) for i in range(17) for j in (1,4)]
INTERNAL=[e for e in BASE if e not in [(0,1),(2,6)]]
MASKS=[0x7901,0xf202,0x1e404,0x1b108,0x11b10,0x4f20,0x9e40,0x13c80]
SHARED=[0,1,2,6]
PRIVATE=[3,4,5,7]


def tensor():
    cap=Counter()
    for x in range(1<<17):
        t=sum((x>>i&1)<<k for k,i in enumerate(SHARED))
        cap[t]+=prod(B[2*(x>>u&1)+(x>>v&1)] for u,v in INTERNAL)
    V=[]
    for i,j in product(range(4),repeat=2):
        s=sum(cap[t]*B[2*(t&1)+(j&1)]*B[2*(t>>2&1)+(j>>1)]
              for t in range(16) if (t>>1&1)+2*(t>>3)==i)
        assert s%(1<<18)==0
        V.append(s>>18)
    assert [v%256 for v in V]==[128,158,138,185,232,36,65,140,220,177,36,120,241,34,22,128]
    return V


def graph(P,Q):
    return ([(17*a+i,17*a+j) for a in range(len(P)) for i,j in INTERNAL]
            +[(17*a,17*b+1) for a,b in enumerate(P)]
            +[(17*a+2,17*b+6) for a,b in enumerate(Q)])


def labels(n):
    V=[]
    for a in range(n):
        order=SHARED+PRIVATE
        for i in range(17):
            V.append(sum(((MASKS[j]>>i)&1)<<(k+(4*a if k>=4 else 0)) for k,j in enumerate(order)))
    return V


def ext(xs):
    R={0}
    for v in xs:
        S=set()
        while v:
            bit=v&-v
            v-=bit
            S^={z|bit for z in R if not z&bit}
        R=S
    return R


def omega(E,C,perm=None):
    if perm:
        E=[(perm[i],perm[j]) for i,j in E]
        C=[v for _,v in sorted(zip(perm,C))]
    out=set()
    for e,f in combinations(edgeset(E),2):
        if cross(e,f):
            out^=ext(C[i] for i in e+f)
    return out


def top(S,n):
    # Monomial factors of exp(2*Omega_hat), with 2 per choice removed.
    items=sorted(S,key=lambda x:(x.bit_length(),x))
    future=(1<<n)-1
    if not items:
        return 0,0
    table={0:1}
    width=0
    for i,t in enumerate(items):
        rest=0
        for x in items[i+1:]:
            rest|=x
        need=future&~rest
        nxt=Counter()
        for s,v in table.items():
            if need&s==need:
                nxt[s&rest]+=v
            if not s&t and (s|t)&need==need:
                inv=sum((s>>(j+1)).bit_count() for j in range(n) if t>>j&1)
                nxt[(s|t)&rest]+=v*(-1)**inv
        table=nxt
        future=rest
        width=max(width,len(table))
    return table.get(0,0),width


def pair_sum(P,Q,V):
    ans=0
    for s in product(range(4),repeat=len(P)):
        ans+=prod(V[4*x+(s[P[i]]&1)+(s[Q[i]]&2)] for i,x in enumerate(s))
    return ans


def walk(P):
    a=0
    for _ in P:
        yield a
        a=P[a]


def flips(P,Q,V,h):
    # Use the alternating pattern with given defect sets on two cycles.
    n=len(P)
    m=1<<h
    def choices(R,S):
        x=[0]*n
        for a in walk(R):
            b=R[a]
            t=x[a]^(a not in S)
            if b==0:
                assert t==0
            else:
                x[b]=t
        return x
    ans=0
    for k in range(h):
        for D in combinations(range(n),k):
            S=set(D)
            for states in product((1,2,3),repeat=k):
                A={i for i,t in zip(D,states) if t&1}
                C={i for i,t in zip(D,states) if t&2}
                if (len(A)-n)%2 or (len(C)-n)%2:
                    continue
                x,y=choices(P,A),choices(Q,C)
                for init in range(4):
                    z=1
                    for i in range(n):
                        r=init^(x[i]+2*y[i])
                        c=init^(x[P[i]]+2*y[Q[i]])
                        z=z*V[4*r+c]%m
                    ans+=z
    return ans%m


def cycle(seq):
    w=[0]*len(seq)
    for i,j in zip(seq,seq[1:]+seq[:1]):
        w[i]=j
    return w


def short(V):
    R=[(x-int(i//4+i%4==3))//2 for i,x in enumerate(V)]
    assert [x%2 for x in R]==[int(i in (0,3) and j in (1,2)) for i,j in product(range(4),repeat=2)]
    out=[]
    for n in range(2):
        for k in (1,2,3):
            def turn(order,mask):
                z=[None]*k
                for i,j in enumerate(order):
                    z[j]=(order[(i+1)%k],mask[i] if i<k-1 else (sum(mask)+n-k)%2)
                return z
            for tail in permutations(range(1,k)):
                vals=[]
                for q in product(range(2),repeat=2*k-2):
                    X=turn(list(range(k)),q[:k-1])
                    Y=turn([0,*tail],q[k-1:])
                    s=0
                    for x in product(range(4),repeat=k):
                        t=1
                        for i in range(k):
                            j,h=X[i]
                            l,m=Y[i]
                            t*=R[4*x[i]+((x[j]^h)&1)+((x[l]^(m*2))&2)]
                        s+=t
                    vals.append(s%(1<<(5-k)))
                assert vals=={1:[4 if n else 12],2:[0,4,4,0],3:[0]*16}[k]
                out.append([n,k,tail,vals])
    return out


def prediction(P,Q):
    n=len(P)
    X,Y=list(walk(P)),list(walk(Q))
    inv=sum(Y.index(a)>Y.index(b) for a,b in combinations(X,2))
    return (4*(1-n%2)+(8 if n%2 else 24)*n+16*(n%2)*inv)%32


if __name__=='__main__':
    V=tensor()
    out=[]
    rng=Random(2006)
    assert nullity(17,BASE)==8
    for n in range(1,9):
        P=cycle(list(range(n)))
        for t in list(permutations(range(1,n))) if n<=5 else [tuple(rng.sample(range(1,n),n-1)) for _ in range(3)]:
            Q=cycle([0,*t])
            E=graph(P,Q)
            C=labels(n)
            nu=4*n+4
            assert nullity(17*n,E)==nu
            for i in range(17*n):
                x=C[i]
                for a,b in E:
                    if a==i or b==i:
                        x^=C[a^b^i]
                assert x==0
            F=omega(E,C)
            local=set()
            for a in range(n):
                local^=omega(BASE,C[17*a:17*a+17])
            assert F==local==omega(E,C,rng.sample(range(17*n),17*n))
            assert all((15<<(4*a+4)) in F for a in range(n))
            boundary=max(sum(any(x>>j&1 and x>>i for x in F) for j in range(i)) for i in range(nu+1))
            assert boundary<=7
            z=pair_sum(P,Q,V)
            assert prediction(P,Q)==z%32
            if n==1:
                assert z<<18==direct(17,E)
            lead,w=top(F,nu)
            assert z%2==0 and (z>>1)%2==lead%2
            for h in (2,3,4,5):
                assert flips(P,Q,V,h)==z%(1<<h)
            out.append(dict(n=n,Q=Q,nu=nu,omega=sorted(F),boundary=boundary,
                            live_states=w,top=lead,valuation=(z&-z).bit_length()-1,
                            normalized=z,low=z%32))
    bysize=[]
    for n in range(1,9):
        A=[x for x in out if x['n']==n]
        bysize.append([n,len(A),len(set(t['normalized'] for t in A)),
                       len(set(t['low'] for t in A)),max(t['boundary'] for t in A)])
    data=dict(transfer=V,tests=out,counts=bysize,short=short(V),
              hashes={f:sha256((ROOT/'experiments'/f).read_bytes()).hexdigest()
                      for f in ['kernel_two_cycles.py','kernel_digits.py']})
    print(bysize)
    (ROOT/'results/kernel_two_cycles.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
