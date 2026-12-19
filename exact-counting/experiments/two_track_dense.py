"""Equal-size two-track tiles.  Standalone integer certificates."""
from itertools import permutations, product, combinations
from math import prod, comb, isqrt
from pathlib import Path
from hashlib import sha256
import json

ROOT=Path(__file__).resolve().parents[1]
source=ROOT/'results/kernel_two_cycles.json'
V=json.loads(source.read_text())['transfer']
I=tuple(int(i==j) for i in range(4) for j in range(4))


def block(q,m=0,table=V):
    # Each site has one predecessor and one successor per track, both open.
    n=len(q)
    b=[0]*16
    W=[a%m for a in table] if m else table
    for x in product(range(4),repeat=n+1):
        t=prod(W[4*x[i]+(x[i+1]&1)+(x[j]&2)] for i,j in zip(q,q[1:]+(n,)))
        b[4*((x[0]&1)+(x[q[0]]&2))+x[n]]+=t
    return tuple(y%m if m else y for y in b)


def v2(x):
    return (x&-x).bit_length()-1 if x else 100000


def mul(a,b,m):
    return tuple(sum(a[4*i+k]*b[4*k+j] for k in range(4))%m
                 for i in range(4) for j in range(4))


def invert(A,m):
    R=[list(A[4*i:4*i+4])+list(I[4*i:4*i+4]) for i in range(4)]
    for i in range(4):
        j=next(j for j in range(i,4) if R[j][i]%2)
        R[i],R[j]=R[j],R[i]
        R[i]=[v*pow(R[i][i],-1,m)%m for v in R[i]]
        for j in range(4):
            if j!=i:
                R[j]=[(a-R[j][i]*b)%m for a,b in zip(R[j],R[i])]
    B=sum((tuple(r[4:]) for r in R),())
    assert mul(A,B,m)==I
    return B


def project(A,m):
    u=pow(A[0],-1,m)
    return tuple(x*u%m for x in A)


def filter_basis(seeds,h=32):
    m=1<<h
    piv={}
    counts=[]
    def add(x):
        x=project(x,m)
        for _ in range(15*h):
            t=min(v2((a-b)%m) for a,b in zip(x,I))
            if t>=h:
                return
            assert t>=2
            mask=sum(((a-b)>>t&1)<<j for j,(a,b) in enumerate(zip(x[1:],I[1:])))
            key=t,mask.bit_length()-1
            if key not in piv:
                piv[key]=x
                if t+1<h:
                    add(mul(x,x,m))
                return
            x=project(mul(x,piv[key],m),m)
        raise ArithmeticError
    for x in seeds:
        add(x)
        counts.append([sum(t==j for t,k in piv) for j in range(2,h)])
    return counts,piv


def invs(q):
    return sum(i>j for i,j in combinations(q,2))


def certificate():
    qs=[q for q in permutations(range(5)) if invs(q)==5 and
        sum((i-j)%2 for i,j in enumerate(q))==2]
    h=13
    m=1<<h
    W=[block(q,m) for q in qs]
    assert len(W)==20
    base=invert(W[0],m)
    ratios=[mul(w,base,m) for w in W[1:]]
    C,P=filter_basis(ratios,h)
    assert C[-1]==[0,2,2,2,5,7,9,10,11,12,15]
    masks=[sum(((x-y)>>12&1)<<k for k,(x,y) in enumerate(zip(P[12,i][1:],I[1:])))
           for i in range(15)]
    assert all(1<<i<=x<2<<i for i,x in enumerate(masks))
    return dict(alphabet=qs,words=W,counts=C[-1],masks=masks)


def rank(rows,p):
    B={}
    for row in rows:
        x=[v%p for v in row]
        for i,v in enumerate(x):
            if not x[i]:
                continue
            if i not in B:
                B[i]=[a*pow(x[i],-1,p)%p for a in x]
                break
            x=[(a-x[i]*b)%p for a,b in zip(x,B[i])]
    return len(B)


def jet(q,p):
    # All 6 coefficient tables in the number of marks.
    # Use grid evaluations of F+t(V-F).
    tables=[]
    for t in range(6):
        a=[t*x+(1-t)*int(i//4+i%4==3) for i,x in enumerate(V)]
        tables.append(block(q,p,a))
    for k in range(6):
        for t in reversed(range(k+1,6)):
            tables[t]=tuple((x-y)*pow(k+1,-1,p)%p for x,y in zip(tables[t],tables[t-1]))
    out=[[0]*16 for _ in range(6)]
    basis=[1]
    for k in range(6):
        for j,b in enumerate(basis):
            out[j]=[(x+b*y)%p for x,y in zip(out[j],tables[k])]
        basis=[(a-k*b)%p for a,b in zip([0]+basis,basis+[0])]
    assert tuple(sum(row[j] for row in out)%p for j in range(16))==block(q,p)
    return out


def power(a,k,m):
    r=I
    while k:
        if k&1:
            r=mul(r,a,m)
        a=mul(a,a,m)
        k//=2
    return r


def odd_cert(W):
    from math import lcm
    p=11
    m=p*p
    k=lcm(*[p**i-1 for i in range(1,5)])
    assert all(power(x,k*p*p,m)==I for x in W)
    a=power(W[0],k*p*p-1,m)
    rows=[]
    powers=[]
    for x in W[1:]:
        y=power(mul(x,a,m),k,m)
        t=k
        if any((u-v)%p for u,v in zip(y,I)):
            y=power(y,p,m)
            t*=p
        assert all((u-v)%p==0 for u,v in zip(y,I))
        rows.append([(u-v*y[0])//p%p for u,v in zip(y[1:],I[1:])])
        powers.append(t)
    assert rank(rows,p)==15
    return dict(tables=W,powers=powers,tangent=rows,rank=15)


def literals(bit,last_red,last_blue):
    # Clause bit flags the all-false test. bit is the falsifying input.
    return tuple(int(((i&1)==bit or not (i&2)) and
                     (last_red or not ((i^j)&1)) and
                     (last_blue or not ((i^j)&2)))*
                 (-1 if last_blue and i&2 else 1)
                 for i in range(4) for j in range(4))


def check_formulas():
    # Independently eliminate zero local entries, first on the red wires.
    rows=[]
    for signs in range(512):
        t=[literals(signs>>i&1,i%3==2,i//3==2) for i in range(9)]
        direct=sum(all(any((x>>i&1)!=(signs>>(3*i+j)&1) for i in range(3))
                       for j in range(3)) for x in range(8))
        scalar=0
        for r in product(range(2),repeat=3):
            acc=1
            for j in range(3):
                # The last blue edge resets, so the starting column bit can be fixed to zero.
                acc*=sum(prod(t[3*i+j][4*(r[i]+2*y)+r[(i+int(j==2))%3]+2*y*int(i<2)]
                               for i in range(3)) for y in range(2))
            scalar+=acc
        assert scalar==direct
        rows.append(direct)
    return rows


def linear_weights(W,p):
    # Interpolate a single arbitrary table with a zero-sum vector of coefficients.
    # Choose first 17 independent rows augmented by 1.
    basis=[]
    for i,x in enumerate(W):
        if rank([list(W[t])+[1] for t in basis+[i]],p)>len(basis):
            basis.append(i)
    assert len(basis)==17
    D=[list(W[i])+[1]+[int(i==j) for j in basis] for i in basis]
    for i in range(17):
        j=next(j for j in range(i,17) if D[j][i]%p)
        D[i],D[j]=D[j],D[i]
        D[i]=[x*pow(D[i][i],-1,p)%p for x in D[i]]
        for j in range(17):
            if j!=i:
                D[j]=[(x-D[j][i]*y)%p for x,y in zip(D[j],D[i])]
    checks=[]
    for bit,r,b in product((0,1),repeat=3):
        t=literals(bit,r,b)
        z=[sum(t[i]*D[i][17+j] for i in range(16))%p for j in range(17)]
        assert sum(z)%p==0
        assert all(sum(z[i]*W[k][j] for i,k in enumerate(basis))%p==t[j]%p for j in range(16))
        checks.append(z)
    return dict(indices=basis,weights=checks)


def family(U):
    L=[I]
    for _ in range(4):
        L=[mul(x,y,121) for x in L for y in U]
    assert rank(L,11)==16
    return odd_cert(L)


def exact_mul(a,b):
    return tuple(sum(a[4*i+k]*b[4*k+j] for k in range(4)) for i in range(4) for j in range(4))


def mixed_digits(C,D):
    H=(1,1,1,1,1,-1,1,-1,1,1,-1,-1,1,-1,-1,1)
    def transform(W,k):
        Z=exact_mul(exact_mul(H,W),H)
        assert all(x%k==0 for x in Z)
        return tuple(x//k for x in Z)
    W=transform(C,4)
    L=transform(tuple(x-y for x,y in zip(C,D)),256)
    assert tuple(x%4 for x in W)==I
    assert all((x-y)%2==0 for x,y in zip(L,L[::-1]))
    tr=[]
    z=I
    for i in range(1,65):
        z=mul(z,L,256)
        val=sum(z[::5])%256
        if not i%2:
            assert val%4==2
        tr.append(val)
    def count(q,mat,m):
        n=len(q)
        pred=dict(zip(q,q[1:]+q[:1]))
        return sum(prod(mat[i][4*s[i]+(s[(i+1)%n]&1)+(s[pred[i]]&2)]
                        for i in range(n)) for s in product(range(4),repeat=n))%m
    cases=[]
    for n in range(1,6):
        m=1<<(6*n+8)
        c,d,w,l=[tuple(v%m for v in x) for x in (C,D,W,L)]
        for tail in permutations(range(1,n)):
            q=(0,)+tail
            T=[count(q,[d if t>>i&1 else c for i in range(n)],m) for t in range(1<<n)]
            for i in range(n):
                for t in range(1<<n):
                    if t>>i&1:
                        T[t]=(T[t^(1<<i)]-T[t])%m
            for t,z in enumerate(T):
                k=t.bit_count()
                assert z%(1<<(6*k+1))==0
                if k%2==0:
                    assert z%(1<<(6*k+2))==(0 if not k else 2<<(6*k))
                assert z==(count(q,[l if t>>i&1 else w for i in range(n)],m)<<(6*k))%m
            cases.append(dict(q=q,differences=T,precision=6*n+8))
    return dict(W=[x%256 for x in W],L=[x%256 for x in L],traces=tr,cases=cases)


def switch_cert(qs,R):
    a,b=[block(qs[i]) for i in [0,3]]
    C,D=exact_mul(a,b),exact_mul(b,a)
    margins=[D[4+k]*C[l]-C[4+l]*D[k] for k,l in product(range(4),repeat=2)]
    assert min(margins)>0
    m=1<<37
    T=[tuple(t%m for t in x) for x in (C,D)]
    L=[mul(T[1],invert(T[0],m),m)]
    for i in range(3):
        L=[mul(mul(y,x,m),invert(y,m),m) for x in L for y in T]+L
    c,piv=filter_basis(L,37)
    assert c[-1][-1]==15
    masks=[sum(((x-y)>>36&1)<<k for k,(x,y) in enumerate(zip(piv[36,i][1:],I[1:])))
           for i in range(15)]
    assert all(1<<i<=x<2<<i for i,x in enumerate(masks))
    a1,b1=[block(qs[i],121,R) for i in [0,3]]
    M=[mul(a1,b1,121),mul(b1,a1,121)]
    x,y,z=[jet(q,121)[2] for q in (qs[0],qs[1],qs[3])]
    G=[tuple((u-v)%121 for u,v in zip(j,x)) for j in [y,z]]
    J=tuple((u-v)%121 for u,v in zip(C,D))
    return dict(orders=[qs[i] for i in (0,1,3)],masks=masks,counts=c[-1],
                min_margin_bits=min(margins).bit_length(),full=family((C,D)),
                marked=family(M),two_fifths=family(G),
                difference=family([mul(J,C,121),mul(C,J,121)]),mixed=mixed_digits(C,D))


def checks():
    rec=certificate()
    qs=rec['alphabet']
    p=1000003
    assert all(p%i for i in range(2,isqrt(p)+1))
    R=[(a-int(i//4+i%4==3))//2 for i,a in enumerate(V)]
    jets=[jet(q,p) for q in qs]
    assert all(J[:2]==jets[0][:2] for J in jets)
    rec['prefix_ranks']=[rank([sum(t[:j],[]) for t in jets],p) for j in range(1,7)]
    E=[block(q,p) for q in qs]
    rec['full_weights']=linear_weights(E,p)
    rec['all_marked_weights']=linear_weights([block(q,p,R) for q in qs],p)
    rec['all_marked']=odd_cert([block(q,121,R) for q in qs])
    T=[block(q,121) for q in qs]
    rec['difference']=odd_cert([tuple((x-y)%121 for x,y in zip(t,T[0])) for t in T[1:]])
    rec['signed_cubic']=check_formulas()
    rec['switch']=switch_cert(qs,R)
    rec['hashes']={str(f.relative_to(ROOT)):sha256(f.read_bytes()).hexdigest()
                   for f in [source,Path(__file__).resolve()]}
    return rec


if __name__=='__main__':
    assert __debug__
    d=checks()
    print(d['counts'],d['masks'],d['prefix_ranks'],len(d['signed_cubic']))
    (ROOT/'results/two_track_dense.json').write_text(json.dumps(d,indent=2)+'\n',encoding='utf8')


