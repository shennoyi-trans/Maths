"""Four-wire exact counts, closed path cancellation and dense interpolation."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, permutations, combinations
from hashlib import sha256
from math import prod, comb
from pathlib import Path
import json
from joint_scalar import channel
from dense_caps import restore, value
from expanding_truth import ROOT, plus, mul, trim
from central_truth import compile_cubic

W=list(product(range(2),repeat=4))
P=list(product(range(2),repeat=2))
U=[2,1,1,2]
V=[2,3,3,4]
J=[0,1,-1,0]
S="1032 1032 1230 2301 2301 3012 3210".split()


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def mm(a,b):
    t=list(zip(*b))
    return [[dot(x,y) for y in t] for x in a]


def layer(p,z=1):
    return [[prod([0,1,1,z][1-x[i]+x[int(j)]+y[i]] for i,j in enumerate(p))
             for y in W] for x in W]


def rank(a):
    b=[list(map(Q,r)) for r in a]
    k=0
    for j in range(len(b[0])):
        h=next((i for i in range(k,len(b)) if b[i][j]),None)
        if h is None:
            continue
        b[h],b[k]=b[k],b[h]
        for i in range(k+1,len(b)):
            if b[i][j]:
                r=b[i][j]/b[k][j]
                b[i]=[a-r*c for a,c in zip(b[i],b[k])]
        k+=1
    return k


def end(a,b,x,g=(0,1,2,3)):
    i,j,k,l=[x[i] for i in g]
    return a[2*i+j]*b[2*k+l]


def seven():
    r=[]
    for z in (1,2):
        M=[[int(x==y) for y in W] for x in W]
        profile=[]
        for k,p in enumerate(S,1):
            M=mm(M,layer(p,z))
            profile.append(rank(M))
            if z==1 and k in (6,7):
                for i,x in enumerate(W):
                    u=237*end(U,U,x)-end(J,J,x)
                    v=end(U,J,x)-end(J,U,x)
                    for j,y in enumerate(W):
                        a,b,c,d=y
                        if k==6:
                            h=20+27*sum(y)+8*(a*c+b*d)
                            assert 4*M[i][j]==3*u*h+111*v*(a-b-c+d)
                        else:
                            g=(0,3,1,2)
                            assert 2*M[i][j]==3*u*(39*end(V,V,y,g)-2*end(J,J,y,g))
        r.append(profile)
    assert r[0]==[9,4,4,4,2,2,1] and r[1][-1]>1
    return r


def local_word(x,f):
    # q=1230. Each of the four rows has one affine matching read.
    return prod(f[i] if x[i]>x[(i+1)%4] else 1 for i in range(4))


def local(s,f):
    a,b,c,d=f
    return [20+27*sum(f)+8*(a*c+b*d),7*(a-c)-5*(b-d),
            -5*(a-c)-7*(b-d),-a+b-c+d][s]


def variables(s,x):
    return end((U,J)[s>>1],(U,J)[s&1],x,(0,2,1,3))


def check_cell():
    for f in W+[(2,-4,7,9),(Q(2,3),Q(-1,7),Q(1,4),Q(5,3))]:
        for i in range(4):
            assert local(i,f)==sum(end((V,J)[i>>1],(V,J)[i&1],x,(0,2,1,3))*
                                   local_word(x,f) for x in W)
    A=[[sum(local(i,x)*variables(j,x) for x in W) for j in range(4)] for i in range(4)]
    assert A==[[2856,0,0,0],[0,60,-84,0],[0,84,60,0],[0,0,0,0]]
    # Compute the expansion of the two-pair physical chain directly.
    T=[[int((not a or b or c) and (not b or a or d)) for c,d in P] for a,b in P]
    for i,r in enumerate(mm(T,T)):
        assert all(2*x==U[i]*V[j]+J[i]*J[j] for j,x in enumerate(r))
    return A


def physical(p,swaps):
    # Each router has ring variables 0..3 and two pairs per outgoing wire.
    # p sends output bundle j of router v to read bundle k at router u.
    n=len(p)//2
    q=[None]*(12*n); r=q[:]
    for v in range(n):
        a=12*v
        for i in range(4):
            q[a+i]=a+(i+1)%4
        for j in range(2):
            e=2*v+j
            u,k=divmod(p[e],2)
            for d in range(2):
                b=a+4+4*j+d
                q[b]=a+4+4*j+(1-d)
                q[b+2]=q[b]+2
                r[b]=a+j+2*d
                r[b+2]=b
                r[12*u+k+2*(d^swaps[e])]=b+2
    assert sorted(q)==sorted(r)==list(range(12*n))
    assert all(len({i,q[i],r[i]})==3 for i in range(12*n))
    return q,r


def raw(q,r):
    # Use one bit per assignment, in batches of 2^16.
    n=len(q)
    k=min(16,n)
    mask=(1<<(1<<k))-1
    w=[mask//((1<<(1<<j))+1)<<(1<<j) for j in range(k)]
    z=0
    for y in range(1<<(n-k)):
        x=w+[mask if y>>j&1 else 0 for j in range(n-k)]
        v=mask
        for i in range(n):
            v&=(mask^x[i])|x[q[i]]|x[r[i]]
            if not v:
                break
        z+=v.bit_count()
    return z


def modes(A,p,swaps):
    h=len(p)//2
    total=0
    for b in product(range(2),repeat=len(p)):
        a=[0]*len(p)
        for i,t in enumerate(p):
            a[t]=b[i]
        total+=(-1)**dot(b,swaps)*prod(A[2*b[i]+b[i+1]][2*a[i]+a[i+1]]
                                       for i in range(0,len(p),2))
    assert total%4**h==0
    return total//4**h


def circuit(edges):
    # Two routers in series per edge. One crossed bundle at each join.
    pos={x:[] for e in edges for x in e}
    for i,E in enumerate(edges):
        for j,v in enumerate(E):
            pos[v].append((i,j))
    p=[None]*(4*len(edges));s=[0]*len(p)
    for i in range(len(edges)):
        for j in range(2):
            a=4*i+j
            p[a]=4*i+2+j
            s[a]=j
    for visits in pos.values():
        for (i,j),(k,l) in zip(visits,visits[1:]+visits[:1]):
            a=4*i+2+j
            p[a]=4*k+l
            s[a]=j
    assert sorted(p)==list(range(len(p)))
    return p,s


def independent(edges):
    n=max(max(e) for e in edges)+1
    ans=[0]*(len(edges)+1)
    for b in product(range(2),repeat=n):
        if not any(b[i] and b[j] for i,j in edges):
            ans[sum(b[i]+b[j] for i,j in edges)]+=1
    return trim(ans)


def gate(A):
    B=[[x*(-1)**(i&1) for x in row] for i,row in enumerate(A)]
    return mm(B,B)


# Pair order (02,13). Router variables x use the original ring order.
FLIPS=[tuple((j+2*f[j%2])%4 for j in range(4)) for f in P]
GROUP=[tuple((j^b) for j in a) for a in FLIPS for b in (0,1)]
def explicit(t,L):
    # Sum the actual Y in slot order once for each kernel, then relabel
    # all router arguments. Index each open tensor by (out,in) words.
    K=channel(L,t,0)
    m=L//4
    H=list(product(range(4),repeat=m))
    result={}
    for y in product(range(2),repeat=L):
        f=tuple(dot(a,y) for a in K)
        # Average simultaneous row and column permutations within a router,
        # exactly equivalent to enumerating the placements before summation.
        tabs=[]
        for j in range(m):
            a=[[0]*4 for i in range(4)]
            for g in GROUP:
                F=[f[4*j+i] for i in g]
                Y=[y[4*j+i] for i in g]
                B=[variables(e,Y) for e in range(4)]
                C=[local(e,F) for e in range(4)]
                for u,v in product(range(4),repeat=2):
                    a[u][v]+=C[u]*B[v]
            tabs.append(a)
        for u,v in product(H,repeat=2):
            term=prod(tabs[i][u[i]][v[i]] for i in range(m))
            if term:
                result[u,v]=result.get((u,v),0)+term
    R={}
    for u,v in product(H,repeat=2):
        z=[result.get((tuple(u[i] for i in p),tuple(v[i] for i in p)),0)
           for p in permutations(range(m))]
        R[u,v]=Q(sum(z),len(z)*8**m)
    return R


# Coefficients of f0-f2 and f1-f3 in the two single-mode rows.
ROT=[[0]*4,[0,-5,7,0],[0,-7,-5,0],[0]*4]
@lru_cache(None)
def sym_weights(t,L,m=None):
    K=channel(L,t,0)
    m=m or L//4
    h=[0]*(m+1)
    for y in product(range(2),repeat=4*m):
        f=tuple(dot(a,y) for a in K)
        g=[1]
        for i in range(m):
            Y=y[4*i:4*i+4];F=f[4*i:4*i+4]
            a=variables(0,Y)*local(0,F)
            b=sum(variables(2-d,Y)*(F[d]-F[2+d]) for d in (0,1))/Q(2)
            g=mul(g,[a,b])
        h=plus(h,g)
    return [Q(a,comb(m,i)) for i,a in enumerate(h)]


def dense_check(t,L):
    R=explicit(t,L)
    h=sym_weights(t,L)
    c=0
    for (u,v),a in R.items():
        if any(j and (j==3 or i not in (1,2)) for i,j in zip(u,v)):
            assert a==0
        elif not any((not j and i) for i,j in zip(u,v)):
            assert a==h[sum(bool(j) for j in v)]*prod(
                ROT[i][j] if j else 1 for i,j in zip(u,v))
        elif a:
            c+=1
    assert not c
    return dict(t=t,L=L,weights=list(map(str,h)),strict_increases=c)


def combined(t,sizes):
    h=[1]
    for m in sizes:
        h=mul(h,[comb(m,k)*a for k,a in enumerate(sym_weights(t,4*max(sizes),m))])
    return [Q(a,comb(sum(sizes),k)) for k,a in enumerate(h)]


def recover(edges):
    # Packet size 4, arbitrarily many packets. Direct evaluation of
    # decoded path sum, then interpolation using integer samples.
    n=len(edges)
    H=independent(edges)
    D=28*n
    F=[]
    cols=[[] for i in range(n+1)]
    for t in range(D+1):
        a,b=sym_weights(t,4)
        Jt=[[a if i==j==0 else b*ROT[i][j] for j in range(4)] for i in range(4)]
        M=gate(Jt)
        assert M[1][1]==M[2][2]==74*b*b
        p,s=circuit(edges)
        # independent contraction by local states for small instances
        terms=[(a*a)**(n-j)*(74*b*b)**j/16**n for j in range(n+1)]
        for col,y in zip(cols,terms):
            col.append(y)
        F.append(dot(H,terms))
        if n<=2 and t in (0,1,5,9):
            assert F[-1]==modes_q(Jt,p,s)
    p=restore(F)
    assert all(value(p,i)==v for i,v in enumerate(F))
    # Shift to -4 by evaluating interpolants at consecutive points.
    def shift(a):
        g=restore(a)
        return restore([value(g,j-4) for j in range(D+1)])
    r=shift(F)
    ans=[]
    for j,col in enumerate(cols):
        v=shift(col)
        assert not any(v[:2*j]) and v[2*j]
        x=Q(r[2*j] if 2*j<len(r) else 0,v[2*j])
        assert x.denominator==1
        ans.append(int(x))
        r=trim(plus(r,[-x*w for w in v]))
    assert trim(ans)==H and not any(r)
    return dict(edges=edges,coefficients=H,answer=int(F[0]),degree=len(p)-1)


def modes_q(A,p,s):
    # permute whole two-port words through the physical network
    total=0
    for a in product(range(2),repeat=len(p)):
        v=[a[p.index(i)] for i in range(len(p))]
        total+=(-1)**dot(a,s)*prod(A[2*a[j]+a[j+1]][2*v[j]+v[j+1]]
                                   for j in range(0,len(p),2))
    return Q(total,4**(len(p)//2))


def leading(L,m):
    # First nonzero coefficients at T=-L from direct first derivatives.
    # C'(-L)/C'(0) = (-1)^L binom(2L-1,L).
    der=[[Q((-1)**L*comb(2*L-1,L),-L+i-j) for j in range(4*m)] for i in range(4*m)]
    h=[0]*(m+1)
    for y in product(range(2),repeat=4*m):
        f=[dot(r,y) for r in der]
        p=[1]
        for j in range(m):
            Y=y[4*j:4*j+4]
            b=sum(variables(2-i,Y)*(f[4*j+i]-f[4*j+2+i]) for i in (0,1))/Q(2)
            p=mul(p,[20*variables(0,Y),b])
        h=plus(h,p)
    assert all((-1)**k*a>0 for k,a in enumerate(h))
    return [Q(x,comb(m,i)) for i,x in enumerate(h)]


def multi():
    # 2 real routers in a full packet, then 1 in a padded packet.
    sizes=[2,1]
    L=8
    h=[1]
    for m in sizes:
        h=mul(h,[comb(m,k)*a for k,a in enumerate(leading(L,m))])
    h=[Q(x,comb(3,k)) for k,x in enumerate(h)]
    # Degree of an active factor is at most 15, idle at most 30.
    vals=[combined(t,sizes) for t in range(91)]
    for k,col in enumerate(zip(*vals)):
        a=restore(col)
        b=restore([value(a,t-L) for t in range(91)])
        assert not any(b[:k]) and b[k]==h[k]
    return list(map(str,h))


def graph_audit():
    reports=[]
    for src in [[(1,1,1)],[(1,1,1),(-1,-1,-1)],[(1,2,3),(-1,-2,3)]]:
        C,*_=compile_cubic(src)
        E=[pair for row in C for pair in combinations(row,2)]
        n=len(C)
        d=[0]*n
        for a,b in E:
            d[a]+=1
            d[b]+=1
        assert d==[6]*n
        p,s=circuit(E)
        q,r=physical(p,s)
        assert len(q)==72*n
        # Enumerate maximum-size independent sets by branching on an
        # uncovered triangle and deleting all triangles it covers.
        masks=[0]*n
        for i,row in enumerate(C):
            for j in row:
                masks[j]|=1<<i
        def count(m):
            if not m:
                return 1
            best=None
            rem=m
            while rem:
                bit=rem&-rem
                opts=[j for j in C[bit.bit_length()-1] if m&masks[j]==masks[j]]
                if len(opts)<2:
                    return 0 if not opts else count(m^masks[opts[0]])
                if best is None or len(opts)<len(best):
                    best=opts
                rem-=bit
            return sum(count(m^masks[j]) for j in best)
        a=count((1<<n)-1)
        z=sum(all(any(x[abs(i)-1]^(i<0) for i in row) for row in src)
              for x in product(range(2),repeat=max(abs(i) for row in src for i in row)))
        assert a==z
        reports.append(dict(src=src,triangles=n,sites=len(q),count=z))
    return reports


def obstruction():
    # Even a single, fully populated, four-slot packet distinguishes the
    # unsymmetrized and averaged contractions after closing the transfers.
    K=channel(4,1,0)
    A=[[sum(local(i,[dot(a,y) for a in K])*variables(j,y) for y in W)
        for j in range(4)] for i in range(4)]
    a,b=sym_weights(1,4)
    v=modes_q(A,*circuit([(0,1)]))
    w=(a*a+148*b*b)/16
    assert v==Q(1127425,9) and w==Q(4687225,36)
    return [str(v),str(w)]


RHO=Q(37,28322)


def branch(bits):
    # Suffix partition functions with the current vertex absent / present.
    x,y=1,RHO
    for bit in bits:
        x,y=(x+y)*(1+RHO)**bit,RHO**(2+bit)*x
    return x+y,RHO**7*x/(x+y)


def scalar_test():
    ratios=[]
    for k in range(9):
        r={branch(b)[1] for b in product((0,1),repeat=k)}
        assert len(r)==2**k
        ratios.append(len(r))
    # A triangle of multiplicity 3, or a cycle of multiplicity 3.
    ret=[]
    for n in [3,4,5]:
        E=[(j,(j+1)%n) for j in range(n)]*3
        # All groups vary independently, including a partial final group.
        groups=[list(range(i,min(i+3,n))) for i in range(0,n,3)]
        grid=[list(product((0,1),repeat=2))[:len(g)+1] for g in groups]
        total=[0]*(n+1)
        for codes in product(*grid):
            weight=[1]
            for code,choices in zip(codes,grid):
                a=branch(code)[1]
                for other in choices:
                    if code!=other:
                        b=branch(other)[1]
                        weight=mul(weight,[-b/(a-b),1/(a-b)])
            new=E[:]
            root=n
            scale=1
            for group,code in zip(groups,codes):
                for vertex in group:
                    scale*=branch(code)[0]
                    old=vertex
                    for bit in list(reversed(code))+[0]:
                        new.append((old,root))
                        old=root
                        root+=1
                        if bit:
                            new.append((old,root))
                            root+=1
            deg=[0]*root
            adj=[0]*root
            for i,j in new:
                deg[i]+=1
                deg[j]+=1
                adj[i]|=1<<j
                adj[j]|=1<<i
            @lru_cache(None)
            def part(mask):
                if not mask:
                    return 1
                i=(mask&-mask).bit_length()-1
                x=mask^(1<<i)
                return part(x)+RHO**deg[i]*part(x&~adj[i])
            count=part((1<<root)-1)*509796**len(new)
            assert count.denominator==1
            total=plus(total,[v*count/(509796**len(new)*scale) for v in weight])
        assert total==independent(E)[::6]+[0]*(n+1-len(independent(E)[::6]))
        ret.append(list(map(int,trim(total))))
    return dict(ratios=ratios,polynomials=ret)


def run():
    profile=seven()
    A=check_cell()
    assert gate(A)==[[8156736,0,0,0],[0,10656,0,0],[0,0,10656,0],[0]*4]
    direct=[]
    tests=[[(0,1)],[(0,0)],[(0,1),(1,2)],[(0,1),(0,1)],
           [(0,1),(1,2),(2,0)],[(0,1),(1,2),(2,3),(3,0)]]
    for E in tests:
        p,s=circuit(E)
        q,r=physical(p,s)
        z=modes(A,p,s)
        assert z==sum(c*509796**(len(E)-i)*666**i for i,c in enumerate(independent(E)))
        if len(E)==1:
            assert z==raw(q,r)
            direct.append(dict(q=q,r=r,count=z))
    print('direct', [x['count'] for x in direct],flush=True)
    dense=[dense_check(t,L) for L in (4,8) for t in (0,1,L+1)]
    print('dense',dense,flush=True)
    records=[recover(E) for E in tests]
    print('recovery',records,flush=True)
    return dict(ranks=profile,router=A,gate=gate(A),direct=direct,dense=dense,recovery=records,
                graph=graph_audit(),leading=multi(),fixed_vs_average=obstruction(),
                scalar=scalar_test())


if __name__=='__main__':
    assert __debug__
    data=run()
    data['sha256']={s:sha256((Path(__file__).parent/s).read_bytes()).hexdigest() for s in
                    ['four_passage.py','dense_caps.py','expanding_truth.py','central_truth.py','joint_scalar.py']}
    (ROOT/'results/four_passage.json').write_text(json.dumps(data,indent=1)+'\n',encoding='utf8')
