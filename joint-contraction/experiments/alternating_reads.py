"""Integer regression for paper/alternating-reads.md. Run from research root."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import prod, comb, factorial, lcm
from pathlib import Path
import json
from joint_scalar import channel, residue

ROOT = Path(__file__).resolve().parents[1]


def order(n):
    return (n & -n).bit_length()-1 if n else 10**9


def vandermonde(S):
    return prod(b-a for a,b in combinations(S,2))


@lru_cache(None)
def weights(d):
    k = d//2
    V = prod(factorial(h) for h in range(k))
    c = {}
    for I in combinations(range(d),k):
        J = sorted(set(range(d))-set(I))
        n = vandermonde(I)*vandermonde(J)
        assert n % (V*V) == 0
        c[I] = (-1)**(sum(I)-comb(k,2))*(n//(V*V))
    assert c[tuple(range(k))] == 1 and sum(c.values()) == 0
    return c


def alternating(f):
    return sum(c*prod(pair[int(j in I)] for j,pair in enumerate(f))
               for I,c in weights(len(f)).items())


def det(f):
    # Subset DP in column order, no use of the closed-form weights.
    d = len(f)
    a = {0:1}
    for h in range(d):
        b = defaultdict(int)
        for mask,n in a.items():
            for j,row in enumerate(f):
                if mask >> j & 1:
                    continue
                sign = (-1)**((mask >> j).bit_count())
                b[mask | (1<<j)] += n*sign*row[int(h<d//2)]*comb(j,h%(d//2))
        a = b
    return a[(1<<d)-1]


def algebra():
    out = []
    for k in range(1,9):
        d = 2*k
        f = [(1,(2*j)**k) for j in range(d)]
        value = alternating(f)
        assert value == det(f) and order(value) == 2*k*k-k
        out.append(dict(d=d,terms=len(weights(d)),sharp=order(value),
                        max_abs=max(map(abs,weights(d).values()))))
    return out


def cycle():
    out = {}
    for d in (2,4,6):
        counts = {}
        for I in weights(d):
            count = 0
            for inp in product(range(8),repeat=d):
                if all(b not in (2*int(j in I),4) and
                       (b & 6)+(inp[(j+1)%d]&1) != 2*int(j>=d//2)
                       for j,b in enumerate(inp)):
                    count += 1
            counts[I] = count
        assert [I for I,n in counts.items() if n%2] == [tuple(range(d//2))]
        s = sum(c*counts[I] for I,c in weights(d).items())
        assert s%2
        out[d] = dict(counts=list(counts.values()),signed=s)
    return out


def inventory():
    r,a,u = 2,4,2
    L=1<<a
    runs=defaultdict(list)
    loads=Counter()
    for i,A,B in product(range(u),range(L),range(L)):
        for x in range(L):
            if x>>i & 1:
                continue
            flip = (A^B)&x
            p,q=A^flip,B^flip
            runs[p].append((q,i,A,B,x))
            loads[p,q]+=18
    assert len(loads)==L**2 and len(set(loads.values()))==1
    cells=[]
    ends={}
    for p in range(L):
        cells.extend((p,q,*info) for q,*info in sorted(runs[p],reverse=True))
        ends[p]=len(cells)-1
        assert cells[-1][1]==0
    occupied=set()
    row=Counter()
    column=Counter()
    changed=0
    for j,(p,q,*_) in enumerate(cells):
        for role in range(9):
            dest=(j+1)%len(cells) if role==8 else j
            target=cells[dest][0]
            slot=j if p==target else ends[target]
            changed += slot!=j
            for shore,pos,owner in [(0,j,(j,role//3)),(1,slot,(dest,role%3))]:
                s,t,i,A,B,x=cells[pos]
                assert (s,t)==(cells[owner[0]][0],q)
                assert not (x>>i & 1)
                assert (s,t)==(A^((A^B)&x),B^((A^B)&x))
                occupied.add((shore,pos,role))
                row[shore,owner]+=1
                column[j,role]+=1
    assert set(row.values())=={3} and set(column.values())=={2}
    assert len(occupied)==18*len(cells)
    return dict(cells=len(cells),ports=len(occupied),pair_load=loads[0,0],
                crossed_runs=changed)


def physical():
    # At fixed shared X only the three P packets enter the alternation.
    out=[]
    for L,i in [(8,0),(16,1),(16,0),(32,1)]:
        S=[y for y in range(L) if not (y>>i & 1)]
        d=L>>(i+1)
        bound=comb(d,2)
        mod=1<<(bound+112)
        n=0
        least=order(0)
        for t in range(-L,L):
            if order(t)!=i:
                continue
            W=channel(L,t,1)
            for b,seed in product(range(1<<i),range(4)):
                f=[]
                for j in range(d):
                    x=b+(j<<(i+1))
                    U,V,Z=[sum(residue(W[x][y],mod) for y in S
                               if (y*y+3*y+seed+z*z+z*y)%(5+z)<3)%mod
                           for z in range(3)]
                    f.append((1-(1-U)*(1-V)*(1-Z),1-(1-U)*V*(1-Z)))
                s=alternating(f)
                assert s==det(f) and s%(1<<bound)==0
                least=min(least,order(s%mod))
                n+=1
        assert least<order(0)
        out.append(dict(L=L,i=i,tests=n,minimum=least,bound=bound))
    return out


def exceptions():
    checks=frozen=0
    for k in (1,2,4,8):
        for subset in range(1,1<<k):
            A=[j for j in range(k) if subset>>j & 1]
            J=A+[j+k for j in A]
            ref=vandermonde(A)**2
            for I in combinations(J,len(A)):
                den=vandermonde(I)*vandermonde([j for j in J if j not in I])
                assert order(den)>=order(ref)
                frozen+=1
        if k<=4:
            for path in product((-1,0,1),repeat=2*k):
                s=sum(p>=0 for p in path)
                f=[(int(p!=1),int(p!=0)*(2*j)**k) for j,p in enumerate(path)]
                assert order(alternating(f))>=2*k*k-k-4*k*s
                if s<k:
                    assert alternating([(int(p!=1),int(p!=0)) for p in path])==0
                checks+=1
    return dict(paths=checks,reference_ratios=frozen)


def filters():
    cases=0
    for i,h in product(range(4),range(1,4)):
        n=2<<i
        g=(2*h-1).bit_length()
        maps=Counter()
        for forms in product(range(2*n),repeat=g):
            S=sum(1<<x for x in range(n)
                  if all(((x|n)&a).bit_count()%2==0 for a in forms))
            maps[S]+=1
        N=sum(maps.values())
        for x in range(n):
            assert sum(c for S,c in maps.items() if S>>x&1)==N>>g
        for a in range(1,h+1):
            for shifts in combinations(range(1,n),a):
                if n//2 not in shifts:
                    continue
                good=sum(c for S,c in maps.items() for x in range(n) if S>>x&1
                         and all(not (S>>((x+t)%n)&1) for t in shifts))
                assert good*2*(1<<g)>=n*N
                cases+=1
    return cases


def marked():
    # A mixed product with i=1 and shifts of levels 0 and 1.
    # Only residue 0 mod 4 is occupied. At t=1 the padded tile
    # also contains the odd positions of its Newton index.
    L=16
    rows=list(range(0,L,4))
    d=len(rows)
    mod=1<<100
    def add(a,b,s=1):
        c=dict(a)
        for m,x in b.items():
            c[m]=(c.get(m,0)+s*x)%mod
        return {m:x for m,x in c.items() if x}
    def mul(a,b):
        c=Counter()
        for p,x in a.items():
            for q,y in b.items():
                c[tuple(sorted(p+q))]+=x*y
        return {m:x%mod for m,x in c.items() if x%mod}
    one={():1}
    def choices(t,x,W):
        step=2<<order(t)
        f={}
        a=[W[x][y] for y in range(0,L,step)]
        raw=0
        for b in range(len(a)):
            moment=sum(comb(y//step,b) for y in rows if y!=4)
            raw+=a[0]*moment
            if moment:
                eta=b+order(factorial(b))
                f[(100*t+b,)]=residue(a[0]*moment/(1<<eta),mod)
            a=[v-u for u,v in zip(a,a[1:])]
        assert raw==sum(W[x][y] for y in rows if y!=4)
        # Two other packets read zero, so P selects f or 1-f.
        return f,add(one,f,-1)
    W={t:channel(L,t,1) for t in (1,2)}
    pairs=[[mul(p,q) for p,q in zip(choices(1,x,W[1]),choices(2,x,W[2]))]
           for x in rows]
    acc={}
    for I,c in weights(d).items():
        term=one
        for j,p in enumerate(pairs):
            term=mul(term,p[int(j in I)])
        acc=add(acc,term,c)
    minimum=min(map(order,acc.values()))
    assert minimum>=comb(d,2)
    return dict(terms=len(acc),minimum=minimum,bound=comb(d,2))


def mixed_newton():
    # Dense test at a numerical point. Independently difference both axes.
    tested=0
    for L in (4,8,16):
        for t in range(-L,L):
            if not t or order(t)>=2:
                continue
            T=t+2*L
            W=channel(L,t,1)
            A=W[0][0]*T
            i=order(t)
            s=2<<i
            d=L//s
            for x,y in product(range(s),repeat=2):
                if x>>i != y>>i:
                    continue
                R=T+x-y
                for a,b in product(range(d),repeat=2):
                    K=((-1)**a*A*s**(a+b)*factorial(a+b) /
                       prod(R+s*v for v in range(-b,a+1)))
                    diff=sum((-1)**(a+b-j-l)*comb(a,j)*comb(b,l)*W[x+s*j][y+s*l]
                             for j in range(a+1) for l in range(b+1))
                    assert diff==K
                    assert order(K.numerator)-order(K.denominator)==(
                        L.bit_length()-i+a+b+order(factorial(a+b))+
                        (i-order(R))*(a+b+1))
                    tested+=1
    return tested


def split_reads():
    # A single directed tile. Three reads, one Boolean word shared by all
    # three rows. A fourth local row reads that same word before summation.
    L,t=8,1
    W=channel(L,t,1)
    d=4
    weight=[a+order(factorial(a)) for a in range(d)]
    K={(a,b):sum((-1)**(a+b-j-l)*comb(a,j)*comb(b,l)*W[2*j][2*l]
                 for j in range(a+1) for l in range(b+1))
       for a,b in product(range(d),repeat=2)}
    direct=defaultdict(Fraction)
    split=defaultdict(Fraction)
    full=Fraction()
    # Row end coefficients, with variables indexed by channel and mode.
    row=defaultdict(Fraction)
    for A in product(*[range(j+1) for j in (1,2,3)]):
        base=prod(comb(j,a) for j,a in zip((1,2,3),A))
        for B in product(range(d),repeat=3):
            left=tuple(sorted(a for a,b in zip(A,B) if a<=b))
            right=tuple(sorted(b for a,b in zip(A,B) if a>b))
            u=sum(weight[a] for a,b in zip(A,B) if a>b)
            # Equal row indices in the first channel are formal variables.
            # The column end will make the first-channel b choices once.
            if all(b==a for a,b in zip(A,B) if a<=b):
                row[left,right,u]+=base*prod(K[a,b] for a,b in zip(A,B) if a>b)
    for X in product((0,1),repeat=d):
        C=[sum(comb(l,b)*X[l] for l in range(d)) for b in range(d)]
        local=1-sum(W[1][2*l]*X[l] for l in range(d))
        full+=local*prod(sum(W[2*j][2*l]*X[l] for l in range(d)) for j in (1,2,3))
        for A in product(*[range(j+1) for j in (1,2,3)]):
            for B in product(range(d),repeat=3):
                key=(sum(weight[a] for a in A),sum(weight[b] for b in B),
                     sum(min(weight[a],weight[b]) for a,b in zip(A,B)))
                direct[key]+=local*prod(comb(j,a)*K[a,b]*C[b]
                                        for j,a,b in zip((1,2,3),A,B))
        for (left,right,u),value in row.items():
            if not value:
                continue
            cheap1=sum(weight[a] for a in left)
            cheap2=sum(weight[b] for b in right)
            for B in product(*(range(a,d) for a in left)):
                v=sum(weight[b] for b in B)
                term=local*value*prod(C[b] for b in right)
                term*=prod(K[a,b]*C[b] for a,b in zip(left,B))
                split[u+cheap1,v+cheap2,cheap1+cheap2]+=term
    assert direct==split and sum(split.values())==full
    strict=sum(bool(c) and h<min(u,v) for (u,v,h),c in split.items())
    assert strict>0
    return dict(nonzero=sum(bool(c) for c in split.values()),strict=strict,
                exact=[full.numerator,full.denominator])


def tail(h,reverse):
    # All shared assignments of a short bichromatic packet.
    n=2*h
    t=n+1
    H=lcm(*range(1,4*h+1))
    data=Counter()
    raw=0
    for X in product(range(2),repeat=n):
        total={0:1}
        direct=1
        for x in range(n):
            direct*=sum(X[y]*(H//(t+x-y)) for y in range(n))
            tile=list(range(x%2,n,2))
            row=tile[::-1] if reverse else tile
            j=row.index(x)
            local=sum(X[y]*(H//(t+x-y)) for y in range(1-x%2,n,2))
            layer=Counter({0:local})
            for b in range(h):
                C=sum(comb(l,b)*X[y] for l,y in enumerate(tile))
                grouped=Counter()
                for a in range(j+1):
                    K=sum((-1)**(a+b-q-l)*comb(a,q)*comb(b,l)*(H//(t+row[q]-tile[l]))
                          for q in range(a+1) for l in range(b+1))
                    grouped[min(a,b)]+=C*comb(j,a)*K
                for m,v in grouped.items():
                    assert v*(1 if reverse else (-1)**m)>=0
                    layer[m]+=v
            new=Counter()
            for m,x1 in layer.items():
                for c,x2 in total.items():
                    new[c+m]+=x1*x2
            total=new
        assert sum(total.values())==direct
        data.update(total)
        raw+=direct
    assert all(data[m]*(1 if reverse else (-1)**m)>0 for m in range(h*(h-1)+1))
    for start in range(h*(h-1)+1):
        assert sum(v for j,v in data.items() if j>=start)*(1 if reverse else (-1)**start)>0
    return dict(h=h,reverse=reverse,raw=raw,layers=[data[j] for j in range(len(data))])


def hashes():
    names=['experiments/alternating_reads.py','experiments/joint_scalar.py',
           'sources/openai_quantitative_contraction.tex','paper/alternating-reads.md']
    return {s:sha256((ROOT/s).read_bytes()).hexdigest() for s in names}


if __name__=='__main__':
    result=dict(algebra=algebra(),cycle=cycle(),inventory=inventory(),
                physical=physical(),exceptions=exceptions(),filter_sets=filters(),
                mixed_product=marked(),mixed_differences=mixed_newton(),
                split=split_reads(),tails=[tail(h,r) for h in (2,3,4) for r in (False,True)],
                sha256=hashes())
    text=json.dumps(result,indent=2)
    (ROOT/'results/alternating_reads.json').write_text(text+'\n',encoding='utf8')
    print(text)
