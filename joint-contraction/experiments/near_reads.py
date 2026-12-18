"""Exact checks for paper/near-reads.md. Run from the research root."""
from collections import Counter
from itertools import product, combinations
from math import comb, lcm, prod
from hashlib import sha256
from pathlib import Path
import json

from joint_scalar import channel, residue

ROOT = Path(__file__).resolve().parents[1]
MOD = 1 << 112


def add(a, b, factor=1):
    c = Counter(a)
    for k, v in b.items():
        c[k] += factor*v
    return {k:v for k,v in c.items() if v}


def multiply(a, b):
    c = Counter()
    for k,v in a.items():
        for j,w in b.items():
            c[tuple(x+y for x,y in zip(k,j))] += v*w
    return {k:v for k,v in c.items() if v}


def fold(seq, one):
    out = one
    for term in seq:
        out = multiply(out, term)
    return out


def packing():
    # u=2, four fine symbols at each coordinate. Count full swap orbits.
    a,r=4,4
    words=list(product(range(r),repeat=a))
    rows=Counter()
    fine=Counter()
    same=Counter()
    for internal in (True,False):
        counts=Counter()
        for A,B in product(words,repeat=2):
            if internal and any(x//2!=y//2 for x,y in zip(A,B)):
                continue
            for x in range(1<<a):
                U=tuple((B if x>>j&1 else A)[j] for j in range(a))
                V=tuple((A if x>>j&1 else B)[j] for j in range(a))
                counts[U,V]+=1
                rows[internal,U[0]]+=1
                same[internal]+=U[0]//2==V[0]//2
                fine[internal]+=U[0]==V[0]
        assert set(counts.values())=={1<<a}
        n=sum(counts.values())
        assert all(rows[internal,x]==n//r for x in range(r))
        assert same[internal]==(n if internal else n//2)
        assert fine[internal]==(n//2 if internal else n//4)
    return dict(slots=sum(rows.values()),coarse_equal=[same[i] for i in (True,False)],
                fine_equal=[fine[i] for i in (True,False)])


def near_far():
    # All row output words, all column assignments and all near masks.
    # Compare a direct enumeration with coefficient extraction and list decoding.
    cases=terms=0
    L=8
    for t,H,S in [(1,2,(0,1,2,3)),(-1,4,(0,1,2,5)),(2,4,(0,2,4,6))]:
        W=[[residue(v,MOD) for v in row] for row in channel(L,t,1)]
        modes=[(y,b) for y in range(H) for b in range(L//H)]
        for X in product(range(2),repeat=len(S)):
            moments={(y,b):sum(v*comb((l-y)//H,b) for l,v in zip(S,X) if l%H==y)
                     for y,b in modes}
            near={x:sum(W[x][l]*v for l,v in zip(S,X) if (x+t-l)%H==0)%MOD for x in S}
            far={x:sum(W[x][l]*v for l,v in zip(S,X) if (x+t-l)%H)%MOD for x in S}
            for Y in product(range(2),repeat=len(S)):
                coeff={(0,(0,)*L):1}
                direct={0:1}
                for j,(x,ybit) in enumerate(zip(S,Y)):
                    sign=2*ybit-1
                    new=Counter()
                    for (mask,e),v in coeff.items():
                        new[mask,e]+=v*(1-ybit)
                        new[mask | (1<<j),e]+=v*sign
                        for idx,(y,b) in enumerate(modes):
                            if (x+t-y)%H==0:
                                continue
                            K=sum((-1)**(b-l)*comb(b,l)*W[x][y+H*l] for l in range(b+1))
                            assert K%(2<<b)==0
                            index=list(e)
                            index[idx]+=1
                            new[mask,tuple(index)]+=v*sign*K
                    coeff={k:v%MOD for k,v in new.items() if v%MOD}
                    direct={m | (h<<j):c*(sign*near[x] if h else 1-ybit+sign*far[x])%MOD
                            for m,c in direct.items() for h in (0,1)}
                got=Counter()
                for (m,e),v in coeff.items():
                    got[m]+=v*prod(near[x] for j,x in enumerate(S) if m>>j&1)*prod(
                        moments[key]**mult for key,mult in zip(modes,e))
                assert all(got[m]%MOD==v for m,v in direct.items())
                assert sum(got.values())%MOD==prod(1-y+(2*y-1)*(near[x]+far[x])
                                                   for x,y in zip(S,Y))%MOD
                cases+=1
                terms+=len(direct)
    return dict(assignments=cases,mask_checks=terms)


def min_charge_matrix(L,t):
    # W stripped of its common derivative scalar at the no-hit centre.
    scale=lcm(*range(1,L+1))
    def G(x,y):
        return scale//(t+x-y)
    def entry(x,y):
        if (x-y)%2:
            return {0:G(x,y)}
        j,l=x//2,y//2
        out=Counter()
        for a in range(j+1):
            for b in range(l+1):
                diff=sum((-1)**(a+b-r-s)*comb(a,r)*comb(b,s)*G(x%2+2*r,y%2+2*s)
                         for r in range(a+1) for s in range(b+1))
                out[min(a,b)]+=comb(j,a)*comb(l,b)*diff
        assert sum(out.values())==G(x,y)
        return out
    return [[entry(x,y) for y in range(L//2)] for x in range(L//2)]


def fixture(S,clause_sets):
    L,t=16,9
    G=min_charge_matrix(L,t)
    caps=sorted((x//2 for x in S),reverse=True)
    capacity=sum(caps)
    leading=[next(d for d in range(1,len(S)+1) if sum(caps[:d])>=q)
             for q in range(1,capacity+1)]
    answers=Counter()
    trials=0
    for X in product((0,1),repeat=len(S)):
        row={}
        for x in S:
            f=Counter()
            for y,v in zip(S,X):
                for m,c in G[x][y].items():
                    f[1,m]+=v*c
            row[x]=f
        one={(0,0):1}
        poly=one
        feasible={0:0}
        for clause in clause_sets:
            first=max(clause,key=lambda x:(x//2,-x))
            others=[x for x in clause if x!=first]
            term=fold([row[first]]+[add(one,row[x],-1) for x in others],one)
            poly=multiply(poly,add(one,term,-1))
            avail={x:min(x//2,max([0]+[y//2 for y,v in zip(S,X) if v and (x-y)%2==0]))
                   for x in clause}
            old=feasible
            feasible=dict(old)
            for j in range(len(others)+1):
                for subset in combinations(others,j):
                    chosen=(first,)+subset
                    if not all(avail[x] for x in chosen):
                        continue
                    for d,c in old.items():
                        feasible[d+len(chosen)]=max(feasible.get(d+len(chosen),0),
                                                   c+sum(avail[x] for x in chosen))
        for q,d in enumerate(leading,1):
            assert all(m<q or j>=d for j,m in poly)
            v=sum(c for (j,m),c in poly.items() if j==d and m>=q)
            assert v*(-1)**(d+q)>=0
            assert bool(v)==(feasible.get(d,0)>=q)
            answers[q]+=v
            trials+=1
    assert all(answers[q] for q in range(1,capacity+1))
    return dict(slots=S,clause_sets=clause_sets,trials=trials,orders=leading,
                signed=[answers[q] for q in range(1,capacity+1)])


def cubic(t, signs):
    # Two K2,2 cycles. A perfect matching sends each clause to the other
    # cycle's variable of matching index. 8 cycle bits and 4 matching bits.
    L=8
    W=[[residue(v,MOD) for v in row] for row in channel(L,t,1)]
    def read(x,slots,bits):
        return sum(W[x][y]*v for y,v in zip(slots,bits))%MOD
    def mul(p,q):
        out=[0]*(len(p)+len(q)-1)
        for j,x in enumerate(p):
            for k,y in enumerate(q):
                out[j+k]+=x*y
        return [v%MOD for v in out]
    def literal(i,x):
        return x if signs>>i&1 else 1-x
    def internal(bits):
        # cycle bit index is 2*clause+variable within each K2,2
        c=[read(x,(0,1,2,3),bits) for x in range(4)]
        v=[read(x,(0,2,1,3),bits) for x in range(4)]
        return c,v
    def ext(bits):
        f=[read(x,(0,1,2,3),bits) for x in range(4)]
        # variable i reads its own two-row packet with matching bits
        # ordered by destination. Columns 0 and 2 can both be reused.
        g=[read(2*(i%2),(0,2),bits[2:4] if i<2 else bits[0:2]) for i in range(4)]
        return f,g
    inner=[internal(x) for x in product((0,1),repeat=4)]
    outer=[(x,*ext(x)) for x in product((0,1),repeat=4)]
    direct=[0]*13
    scalar=0
    for (c,v),(e,w) in product(inner,repeat=2):
        C,V=c+e,v+w
        for _,f,g in outer:
            p=[1]
            unmarked=1
            for i in range(4):
                a,b=V[2*i:2*i+2]
                A,B=C[2*i:2*i+2]
                k=3*i
                d,e0=1-((signs>>k)&1),1-((signs>>(k+1))&1)
                l=(1-2*d)*A
                r=(1-2*e0)*B
                m=literal(k+2,f[i])
                p=mul(p,[1-m*d*e0,-m*(d*r+e0*l),-m*l*r])
                p=mul(p,[(1-a)*(1-b),(a+b-1)*g[i]])
                unmarked=unmarked*(1-literal(k,A)*literal(k+1,B)*m)%MOD
                unmarked=unmarked*(a*b*g[i]+(1-a)*(1-b)*(1-g[i]))%MOD
            scalar=(scalar+unmarked)%MOD
            direct=[(a+b)%MOD for a,b in zip(direct,p)]
    assert sum(direct)%MOD==scalar

    # Two internal tables on outgoing clause subsets and incoming bit unions.
    # Obtain union coefficients by independent Boolean evaluation/inversion.
    tables=[]
    for side in range(2):
        tab=Counter()
        for c,v in inner:
            for bits in range(4):
                g=[sum(W[2*i][2*j] for j in range(2) if bits>>j&1) for i in range(2)]
                factors=[]
                for i in range(2):
                    a,b=v[2*i:2*i+2]
                    factors.append([1-a-b+a*b,(a+b-1)*g[i]])
                poly=mul(*factors)
                for S in range(16):
                    mult=prod(x for i,x in enumerate(c) if S>>i&1)%MOD
                    for h,z in enumerate(poly):
                        tab[S,bits,h]=(tab[S,bits,h]+z*mult)%MOD
        for bit in (1,2):
            for S,U,j in product(range(16),range(4),range(3)):
                if U&bit:
                    tab[S,U,j]=(tab[S,U,j]-tab[S,U^bit,j])%MOD
        tables.append(tab)
    ans=[0]*13
    collision=0
    excess=0
    for S in range(256):
        out=[0]*16
        for X,f,_ in outer:
            z=1
            for i in range(4):
                mask=S>>(2*i)&3
                value=literal(3*i+2,f[i])
                for j in (0,1):
                    bit=signs>>(3*i+j)&1
                    value*=2*bit-1 if mask>>j&1 else 1-bit
                z=z*(int(mask==0)-value)%MOD
            present=sum(x<<i for i,x in enumerate(X))
            for U in range(16):
                if U&present==U:
                    out[U]=(out[U]+z)%MOD
        for U,z in enumerate(out):
            if not z:
                continue
            p=mul([tables[0][S&15,U>>2,j] for j in range(3)],
                  [tables[1][S>>4,U&3,j] for j in range(3)])
            for j,v in enumerate(p):
                k=S.bit_count()+j
                ans[k]=(ans[k]+z*v)%MOD
                if j>U.bit_count() and z*v%MOD:
                    collision+=1
                    excess=(excess+z*v)%MOD
    assert ans==direct and collision>0
    # Independent one-bit clause code. A nonempty selection of the two
    # internal rows is summed locally, leaving a single external literal.
    compressed=[0]*13
    for pattern in range(16):
        local=[]
        for side in range(2):
            val=Counter()
            for S,U,j in product(range(16),range(4),range(3)):
                support=int(bool(S&3))+2*int(bool(S&12))
                if support!=((pattern>>(2*side))&3):
                    continue
                scale=1
                for a in range(4):
                    if support>>(a//2)&1:
                        sig=signs>>(6*side+3*(a//2)+a%2)&1
                        scale*=2*sig-1 if S>>a&1 else 1-sig
                val[U,j+S.bit_count()]+=scale*tables[side][S,U,j]
            local.append(val)
        for X,f,_ in outer:
            coeff=1
            for i in range(4):
                m=literal(3*i+2,f[i])
                b=int((signs>>(3*i))&3==0)
                coeff*= -m if pattern>>i&1 else 1-m*b
            present=sum(x<<i for i,x in enumerate(X))
            for U in range(16):
                if U&present==U:
                    p=mul([local[0][U>>2,j] for j in range(7)],
                          [local[1][U&3,j] for j in range(7)])
                    compressed=[(v+coeff*w)%MOD for v,w in zip(compressed,p)]
    assert compressed==direct and excess
    return dict(t=t,signs=signs,assignments=4096,collision_terms=collision,
                collision_sum=excess,without_collisions=(scalar-excess)%MOD,
                one_bit_patterns=16,scalar=scalar,layers=ans)


def hashes():
    files=['experiments/near_reads.py','experiments/joint_scalar.py',
           'paper/near-reads.md','paper/alternating-reads.md','sources/openai_quantitative_contraction.tex']
    return {f:sha256((ROOT/f).read_bytes()).hexdigest() for f in files}


if __name__=='__main__':
    out=dict(inventory=packing(),substitution=near_far(),
             cubic=[cubic(t,s) for t,s in [(1,0),(5,1746),(-3,3923)]],leading=[
        fixture(tuple(range(8)),[(x,) for x in range(8)]),
        fixture((0,2,3,5,6,7),[(0,6,7),(2,3,5)]),
        fixture((2,4,5,7),[(2,5),(4,7)])],sha256=hashes())
    text=json.dumps(out,indent=2)
    (ROOT/'results/near_reads.json').write_text(text+'\n',encoding='utf8')
    print(text)
