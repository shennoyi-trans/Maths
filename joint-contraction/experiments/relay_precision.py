"""Sharp disc precision test. Independent check by modular row elimination."""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from pathlib import Path
from hashlib import sha256
from random import Random
import json

ROOT = Path(__file__).resolve().parents[1]


def val(n):
    assert n
    return (n & -n).bit_length()-1


def grid(A,i):
    return tuple(range(-(1<<A)+(1<<i),1<<A,2<<i))


def prec(P,t,j):
    z = P.get(t,0)
    return (z[j] if j<len(z) else 0) if isinstance(z,list) else z


def tree(leaves,demand):
    @lru_cache(None)
    def g(V,x):
        hi = max(0,max(demand(t,0) for t in V)-x)
        if len(V)==1:
            return next(m for m in range(hi+1) if m+x>=demand(V[0],m))
        if hi==0:
            return 0
        lo = 0
        while lo<hi:
            m = (lo+hi)//2
            if m>=g(V[::2],x+m)+g(V[1::2],x+m):
                hi = m
            else:
                lo = m+1
        return lo

    def place(V,x,dual):
        m = g(V,x)
        if not m or len(V)==1:
            return [V[0]]*m
        y = x+m-int(dual)
        both = place(V[::2],y,dual)+place(V[1::2],y,dual)
        if dual:
            assert len(both)>=m
            return both[:m]
        assert len(both)<=m
        return both+[V[0]]*(m-len(both))

    return place(leaves,0,False),place(leaves,0,True)


def uniform(A,p,P):
    ns = [0]*A
    for i in reversed(range(A)):
        b = P[i]-p+1+sum((j-i)*ns[j] for j in range(i+1,A))
        lo,hi = 0,max(b,0)
        while lo<hi:
            m = (lo+hi)//2
            if sum(m>>j for j in range(A-i+1))>=b:
                hi = m
            else:
                lo = m+1
        ns[i] = lo
    return ns


def solve(A,p,P):
    ns = [0]*A
    left,right = [],[]
    for i in reversed(range(A)):
        V = grid(A,i)
        credit = sum((j-i)*ns[j] for j in range(i+1,A))
        primal,dual = tree(V,lambda t,j:prec(P,t,j)-p+1+credit)
        assert len(primal)==len(dual)
        ns[i] = len(primal)
        left += primal
        right += dual
    for t in range(-(1<<A),1<<A):
        def content(s):
            return (A+1 if s==t else val(s-t))-val(s)
        assert p-1+sum(map(content,left)) >= prec(P,t,left.count(t))
        if t in right:
            assert p-1+sum(map(content,right))-content(t)<prec(P,t,right.count(t)-1)
    return ns,left,right


def independent_test(A,p,P,d):
    """Check uniqueness by linear algebra on the monomial coefficients.

    Write F=2^-h f with h=d*(A+1), so integrality on the zero disc
    ensures f integral. Every disc row divided by a fixed power of two
    becomes an ordinary congruence at a common precision. The desired
    row must belong to their span over Z/2^k.
    """
    h = d*(A+1)
    k = h+max(p,max(prec(P,t,0) for t in P))
    mod = 1<<k
    target = [1<<(k-h-p)]+[0]*d
    basis = {}

    def reduce_row(r,add):
        while any(r):
            i = next(i for i,v in enumerate(r) if v)
            if i not in basis or val(r[i])<val(basis[i][i]):
                if not add:
                    return False
                scale = r[i]&-r[i]
                u = pow(r[i]//scale,-1,mod)
                old = basis.get(i)
                basis[i] = [v*u%mod for v in r]
                # A torsion multiple kills the pivot but can give a new later row.
                if scale!=1:
                    reduce_row([v*(mod//scale)%mod for v in basis[i]],True)
                if old is None:
                    return True
                r = old
            a = r[i]//basis[i][i]
            r = [(x-a*y)%mod for x,y in zip(r,basis[i])]
        return True

    for t in range(-(1<<A),1<<A):
        for j in range(d+1):
            shift = k-h-prec(P,t,j)+(A+1)*j
            if shift>=k:
                break
            reduce_row([0]*j+[(comb(i,j)*t**(i-j)<<shift)%mod for i in range(j,d+1)],True)
    return reduce_row(target,False)


def check(A,p,P):
    ns,l,r = solve(A,p,P)
    N = sum(ns)
    if N:
        assert independent_test(A,p,P,N-1)
    assert not independent_test(A,p,P,N)
    return dict(A=A,p=p,P=P,ns=ns,N=N,primal=l,dual=r)


def recover(A,p,P,r,polynomial):
    # Integer-valued test inputs use the binomial basis. Use the actual lifts
    # of truncated residue data for the Hermite reconstruction.
    L = 1<<A
    ans = Q(0)
    for t in sorted(set(r)):
        m = r.count(t)
        jet = [Q(0)]*m
        term = [Q(1)]+[Q(0)]*(m-1)
        for j,c in enumerate(polynomial):
            jet = [v+c*u for v,u in zip(jet,term)]
            term = [((t-j)*v+2*L*w)/(j+1) for v,w in zip(term,[Q(0)]+term)]
        assert all(v.denominator%2 for v in jet)
        scale = Q(1)
        data = []
        for j,z in enumerate(jet):
            mod = 1<<prec(P,t,j)
            data.append(Q(z.numerator*pow(z.denominator,-1,mod)%mod))
        for s in r:
            if s!=t:
                scale *= Q(-s,t-s)
                for j in range(1,m):
                    data[j] -= Q(2*L,t-s)*data[j-1]
        ans += scale*sum(v*Q(-t,2*L)**j for j,v in enumerate(data))
    assert ans.denominator%2 and (ans-polynomial[0]).numerator%(1<<p)==0
    return str(ans)


def positive(A,t):
    L = 1<<A
    S = range(-L,L)
    c = Q(prod(t-j for j in S if j!=t),prod(-j for j in S if j))
    R = [[Q(int(y==x+t)) if 0<=x+t<L else Q(L,t+x-y)
          for y in range(L)] for x in range(L)]
    assert all(w.denominator%2 and w.numerator%2==(y==(x+t)%L)
               for x,row in enumerate(R) for y,w in enumerate(row))
    z = sum(prod(sum(row[j] for j,b in enumerate(bits) if b) for row in R)
            for bits in product(range(2),repeat=L))
    assert z.numerator%2 and z.denominator%2
    if t==1:
        assert z==1+2*L*sum(Q(1,d) for d in range(1,L))
    return dict(A=A,t=t,initial=str(z*c**L*2**abs(t)))


def schedule(M,A,u,p,degree_rows):
    L = 1<<A
    old = (3*M+u-1)//u
    H = sum((L>>j)*(u-j) for j in range(u))
    h = degree_rows*(2*L-1)//H+1
    levels = []
    for i in range(u):
        D = L>>i
        q = h*(u-i)
        cost = p+6*h*D+(A+1-i)*(q-1)
        loss = sum((D>>j)*j*min(u-i,j)*h for j in range(1,A+1-i))
        assert cost-loss-(A+1-i)*(q-1)>=p
        levels.append(dict(i=i,requested=q,old_requested=old*(u-i),P=cost,
                           old_P=p+8*old*D+8*M*(A+1),cardinal_loss=loss))
    assert H*h>degree_rows*(2*L-1)
    record = dict(M=M,A=A,u=u,p=p,degree_rows=degree_rows,h=h,
                  jets=H*h,old_jets=H*old,levels=levels)
    if A<=4:
        P = {t:([levels[i]['P']]*levels[i]['requested'] if i<u else [])
             for i in range(A) for t in grid(A,i)}
        ns,l,r = solve(A,p,P)
        assert len(l)>degree_rows*(2*L-1)
        record['exact_capacity'] = sum(ns)
    return record


def main():
    rng = Random(4602)
    small = []
    for A,maxP in [(1,6),(2,2)]:
        V = sum((grid(A,i) for i in range(A)),())
        for raw in product(range(maxP+1),repeat=len(V)):
            for p in (1,2,3):
                small.append(check(A,p,dict(zip(V,raw))))
    for A in (3,4):
        for _ in range(42):
            P = {t:rng.randrange(7) for i in range(A) for t in grid(A,i)}
            small.append(check(A,rng.randrange(1,6),P))
    for A in range(1,8):
        for _ in range(20):
            P = [rng.randrange(40) for _ in range(A)]
            p = rng.randrange(1,8)
            assert uniform(A,p,P)==solve(A,p,{t:P[i] for i in range(A) for t in grid(A,i)})[0]
    jets = []
    for A in (1,2,3):
        for _ in range(60):
            P = {t:sorted([rng.randrange(8) for _ in range(rng.randrange(6))],reverse=True)
                 for i in range(A) for t in grid(A,i)}
            p = rng.randrange(1,6)
            record = check(A,p,P)
            if record['N']:
                cs = [rng.randrange(-100,101) for _ in range(min(record['N'],2<<A))]
                record['binomial'] = cs
                record['lift'] = recover(A,p,P,record['dual'],cs)
            jets.append(record)
    print('staircases',len(jets),'matrix',sum(1+(x['N']>0) for x in jets),
          'recovered',sum('lift' in x for x in jets))
    packets = [positive(A,t) for A in (1,2,3) for t in range(-(1<<A),1<<A)]
    schedules = [schedule(6*n,2*u,u,n+1,a*n) for a in (5,6) for n,u in
                 [(1,1),(2,2),(5,2),(1<<20,16),(1<<40,128)]]
    large = []
    for A in (4,8,16,32,64,128,256):
        N = 1<<32
        lo,hi = 0,12*N
        while lo<hi:
            k = (lo+hi)//2
            ns = uniform(A,1,[k<<(A-i) for i in range(A)])
            if sum(ns)>N*((2<<A)-1):
                hi = k
            else:
                lo = k+1
        large.append(dict(A=A,degree=N*((2<<A)-1),scale=N,k=lo,normalized=lo*A/N))
    print(len(small),'profiles',sum(1+(x['N']>0) for x in small),'matrix tests')
    print([(t['A'],t['normalized']) for t in large])
    sources = [Path(__file__).resolve(),ROOT/'paper/relay-packing.md',
               ROOT/'sources/openai_quantitative_contraction.tex']
    out = dict(small=small,jets=jets,packets=packets,large=large,schedules=schedules,sha256={
        p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in sources})
    (ROOT/'results/relay_precision.json').write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__':
    main()
