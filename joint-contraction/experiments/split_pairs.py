"""Exact checks of split-pairs.md. Pfaffian checks use finite fields."""
from pathlib import Path
from itertools import product, permutations
from functools import lru_cache
from hashlib import sha256
import json
import networkx as nx

ROOT=Path(__file__).resolve().parents[1]


def layout(s,p,e,l):
    n=2*sum(l)
    Q=[None]*n
    offset=[2*sum(l[:i]) for i in range(len(l)+1)]
    for i,j in enumerate(p):
        for k in range(offset[j],offset[j+1]-2,2):
            for t in range(2):
                Q[k+t]=k+2+(t^(e[j] if k==offset[j] else 0))
        swap=e[j] if l[j]==1 else 0
        Q[offset[j+1]-2+swap]=offset[i]+1
        Q[offset[j+1]-1-swap]=offset[s[i]]
    assert sorted(Q)==list(range(n)) and all(y//2!=i//2 for i,y in enumerate(Q))
    return Q


def direct(Q):
    # Check each original negative clause as soon as its predecessors are assigned.
    n=len(Q)
    inv=[Q.index(i) for i in range(n)]
    test=[[] for _ in Q]
    for i in range(n):
        test[max(i,i^1,inv[i])].append((1<<i,(1<<(i^1))|(1<<inv[i])))
    counts=[0]*(n//2+1)
    def visit(j,x,r):
        if j==n:
            counts[r]+=1
            return
        for b in (0,1):
            y=x|(b<<j)
            if all(not y&a or y&c for a,c in test[j]):
                visit(j+1,y,r+(int(b!=((x>>(j-1))&1)) if j&1 else 0))
    visit(0,0,0)
    return counts


def spin(s,p,e,l,z,marks=False):
    total=0
    y=z+2
    for x in product([-1,1],repeat=len(l)):
        poly=[1]
        rises=falls=0
        for i,j in enumerate(p):
            a,b,c=x[i],x[j],x[s[i]]
            if a==c:
                u,v=-(-1)**e[j]*z**l[j]*a*b,y**l[j]
            elif a<c:
                u,v=0,2*y**(l[j]-1)
                rises+=1
            else:
                u,v=0,2*y**(l[j]-2)*(2*z*z+3*z+2)
                falls+=1
            if marks:
                u,v=u*a*b,v*a*b
            poly=[u*g+v*h for g,h in zip(poly+[0],[0]+poly)]
        assert rises==falls
        assert all(w%abs(y)**((j+1)//2)==0 for j,w in enumerate(poly)) if y else not any(poly[1:])
        total+=sum(poly)
    assert total%(1<<len(l))==0
    return total>>len(l)


def pf(M,q):
    n=len(M)
    v=1
    for i in range(0,n,2):
        j=next((j for j in range(i+1,n) if M[i][j]%q),None)
        if j is None:
            return 0
        if j!=i+1:
            M[i+1],M[j]=M[j],M[i+1]
            for row in M:
                row[i+1],row[j]=row[j],row[i+1]
            v=-v
        a=M[i][i+1]
        v=v*a%q
        inv=pow(a,-1,q)
        for r in range(i+2,n):
            for c in range(r+1,n):
                M[r][c]=(M[r][c]-(M[i][r]*M[i+1][c]-M[i][c]*M[i+1][r])*inv)%q
                M[c][r]=-M[r][c]
    return v


@lru_cache(None)
def ports(s,p,plane):
    m=len(s)
    E=[(i,m+j) for i in range(m) for j in (i,p[i],s[i])]
    inc=[[j for j,a in enumerate(E) if v in a] for v in range(2*m)]
    if plane:
        assert len(set(E))==len(E)
        yes,emb=nx.check_planarity(nx.Graph(E))
        assert yes
        for v,row in enumerate(inc):
            order=list(emb.neighbors_cw_order(v))
            row.sort(key=lambda j:order.index(sum(E[j])-v))
    ends=[tuple(3*v+inc[v].index(j) for v in a) for j,a in enumerate(E)]
    return tuple(E),inc,tuple(ends)


@lru_cache(None)
def form(E,ends):
    # Fundamental cycles with unique pivot edges.
    basis={}
    cycles=[]
    piv=[]
    for j,(i,k) in enumerate(E):
        w,x=(1<<i)^(1<<k),1<<j
        while w:
            t=w.bit_length()-1
            if t not in basis:
                basis[t]=(w,x)
                break
            a,b=basis[t]
            w,x=w^a,x^b
        if not w:
            cycles.append(x)
            piv.append(j)
    pairs=[(i,j) for i,(a,b) in enumerate(ends) for j,(c,d) in enumerate(ends) if a<c<b<d]
    def sign(x):
        return sum(1 for i,j in pairs if not x&((1<<i)|(1<<j)))%2
    # Symplectic elimination and a separate Walsh check on small cases.
    rows=[sum((sign(x^y)^sign(x)^sign(y)^sign(0))<<j for j,y in enumerate(cycles))
          for x in cycles]
    pivots={}
    for row in rows:
        while row:
            j=row.bit_length()-1
            if j not in pivots:
                pivots[j]=row
                break
            row^=pivots[j]
    r=len(pivots)
    def polar(a,b):
        return sign(a)^sign(b)^sign(0)^sign(a^b)
    vec=cycles.copy()
    dual=[1<<j for j in piv]
    pairs2=[]
    for i in range(0,r,2):
        u,v=next((a,b) for a in range(i,len(vec)) for b in range(a+1,len(vec))
                 if polar(vec[a],vec[b]))
        for x,y in [(i,u),(i+1,v)]:
            for V in (vec,dual):
                V[x],V[y]=V[y],V[x]
        for j in range(i+2,len(vec)):
            for a,b in [(i,i+1),(i+1,i)]:
                if polar(vec[j],vec[a]):
                    vec[j]^=vec[b]
                    dual[b]^=dual[j]
        pairs2.append((i,i+1))
    assert all((v&u).bit_count()%2==int(i==j)
               for i,v in enumerate(vec) for j,u in enumerate(dual))
    affine=0
    for v,u in zip(vec,dual):
        if sign(v)!=sign(0):
            affine^=u
    expansion=[(affine,(-1)**sign(0))]
    for i,j in pairs2:
        expansion=[(a^b,k*c) for a,k in expansion for b,c in
                   [(0,1),(dual[i],1),(dual[j],1),(dual[i]^dual[j],-1)]]
    if len(cycles)>12:
        return r,expansion,1<<(r//2)
    words=[0]
    for x in cycles:
        words.extend([w^x for w in words])
    vals=[(-1)**sign(w) for w in words]
    for i in range(len(cycles)):
        for k in range(len(vals)):
            if k&(1<<i):
                a,b=vals[k^(1<<i)],vals[k]
                vals[k^(1<<i)],vals[k]=a+b,a-b
    terms=[(sum(((k>>i)&1)<<j for i,j in enumerate(piv)),v) for k,v in enumerate(vals) if v]
    assert len(terms)==1<<r
    assert sorted(terms)==sorted((a,b*(len(words)>>(r//2))) for a,b in expansion)
    return r,expansion,1<<(r//2)


def matching(s,p,e,l,z,q,plane=False):
    E,inc,ends=ports(s,p,plane)
    r,terms,den=form(E,ends)
    if plane:
        assert not r
    A=(z+2)**2
    B=next((t for t in range(q) if (t*t-4*(z+2)*(2*z*z+3*z+2))%q==0 and (A+t)%q),None)
    if B is None or (z+2)%q==0:
        return None
    base=1
    entries=[]
    for i,row in enumerate(inc):
        if i<len(p):
            j=p[i]
            k,d=(z+2)**(l[j]-2),(-1)**e[j]*z**l[j]
            a=k*(A+B)%q
            base=base*a%q
        for u,v in ((0,1),(0,2),(1,2)):
            t=1
            if i<len(p):
                w=k*(A-B) if {row[u]%3,row[v]%3}=={0,2} else -d
                t=w*pow(a,-1,q)%q
            entries.append((3*i+u,3*i+v,-t if (u,v)==(0,2) else t))
    total=0
    for mask,coef in terms:
        M=[[0]*(6*len(p)) for _ in range(6*len(p))]
        for a,b,t in entries:
            M[a][b],M[b][a]=t,-t
        for i,(a,b) in enumerate(ends):
            v=(-1)**((mask>>i)&1)
            M[a][b],M[b][a]=v,-v
        total+=coef*(-1)**mask.bit_count()*pf(M,q)
    return r,total*base*pow(den<<len(p),-1,q)%q


def exact(s,p,e,l,plane,z,primes):
    value,modulus=0,1
    bound=(1<<(2*sum(l)))*z**sum(l)
    for q in primes:
        out=matching(s,p,e,l,z,q,plane)
        if out is None:
            continue
        value+=modulus*((out[1]-value)*pow(modulus,-1,q)%q)
        modulus*=q
        if modulus>bound:
            assert 0<=value<=bound
            return value
    raise ArithmeticError('insufficient CRT primes')


def case(s,p,e,l,plane=False,check=True):
    Q=layout(s,p,e,l)
    counts=direct(Q) if check else None
    if counts:
        for z in range(-2,len(counts)-2):
            expected=sum(c*z**i for i,c in enumerate(counts))
            assert spin(s,p,e,l,z)==spin(s,p,e,l,z,True)==expected
    checks=[]
    for z in (1,2,3,4):
        for prime in (101,103,107,109,113,127,131,137,139):
            out=matching(s,p,e,l,z,prime,plane)
            if out is not None:
                r,value=out
                assert value==spin(s,p,e,l,z)%prime,(s,p,e,l,z,prime,r,value)
                checks.append([z,prime,r,value])
                break
    assert len(checks)==4
    n=len(Q)
    G=nx.Graph((i,n+j) for i in range(n) for j in (i,i^1,Q[i]))
    planar=nx.check_planarity(G)[0]
    if plane:
        assert not planar
    values=[]
    if plane or len(Q)>=14:
        primes=[i for i in range(101,3000,2) if all(i%j for j in range(3,int(i**.5)+1,2))]
        for z in range(1,(n//2+2) if check else 2):
            v=exact(s,p,e,l,plane,z,primes)
            assert v==spin(s,p,e,l,z)
            if check:
                assert v==sum(a*z**j for j,a in enumerate(counts))
            values.append(v)
    return dict(s=s,p=p,e=e,l=l,Q=Q,coefficients=counts,checks=checks,
                SAT_planar=planar,CRT=values)


def near_top(s,p,e,z=1):
    """Sum free alternating phases without enumerating complete mark sets."""
    n=len(s)
    si=[s.index(i) for i in range(n)]
    pi=[p.index(i) for i in range(n)]
    cycles=[]
    unseen=set(range(n))
    while unseen:
        C=[]
        i=min(unseen)
        while i in unseen:
            unseen.remove(i)
            C.append(i)
            i=s[i]
        cycles.append(C)
    by_degree=[0]*(n+1)
    for mask in range(1<<n):
        D={i for i in range(n) if mask>>i&1}
        if (n-len(D))%2:
            continue
        a=(n-len(D))//2
        A={p[k] for i in D for k in (i,si[i])}
        want=A|{pi[i] for i in D}
        u=[None]*n
        free=[]
        factor=1
        for C in cycles:
            if D.intersection(C):
                i=min(D.intersection(C))
                u[i]=0
                for _ in range(len(C)-1):
                    i=s[i]
                    u[i]=0 if i in D else 1-u[si[i]]
                if any(u[j]+u[si[j]]!=int(j not in D) for j in C):
                    factor=0
            elif len(C)%2:
                factor=0
            elif want.intersection(C):
                free.append(C)
            else:
                factor*=2
        if not factor:
            continue
        for bits in product((0,1),repeat=len(free)):
            for C,phase in zip(free,bits):
                for k,i in enumerate(C):
                    u[i]=phase^(k%2)
            for local in product((0,1),repeat=len(D)):
                spin=dict(zip(sorted(D),local))
                weight=factor*(z+2)**(n-a-len(A))*z**a
                weight*=(-z)**(n-a-sum(not u[pi[i]] for i in D))
                row=[(1,1)]*n
                col=[(1,1)]*n
                for i in D:
                    b=spin[i]
                    if u[pi[i]]:
                        row[i]=col[i]=(1-b,b)
                        weight*=(-1)**b
                    else:
                        row[i],col[i]=(1,1+z*b),(1,1+z*(1-b))
                for j in A:
                    i=pi[j]
                    b=spin[j] if j in D else u[j]
                    assert b in (0,1)
                    d=(z+2)*(-1)**e[j]*(2*b-1)
                    M=((1,(z+d)//2),((z-d)//2,1))
                    weight*=sum(row[i][a1]*M[a1][a2]*col[s[i]][a2]
                                for a1,a2 in product((0,1),repeat=2))
                by_degree[a]+=weight
    if not n%2:
        expected=0 if any(len(C)%2 for C in cycles) else (1<<len(cycles))*(-z*z*(z+2))**(n//2)
        assert by_degree[n//2]==expected
    return by_degree


def physical_layers(Q,z):
    # Independent check. Evaluate ((z+2)T + (t-1)z uv^t) on actual wires.
    n=len(Q)//2
    inv=[Q.index(i) for i in range(2*n)]
    layers=[0]*(n+1)
    for x in range(1<<(2*n)):
        v=[1]
        for i in range(n):
            a=x>>(2*i)&3
            b=(x>>inv[2*i]&1)+2*(x>>inv[2*i+1]&1)
            t=1 if a in (0,3) else z*bool(a&b)
            w=z*(1,-1,-1,1)[a]*(1,0,0,-1)[b]
            if not t and not w:
                break
            v=[((z+2)*t-w)*g+w*h for g,h in zip(v+[0],[0]+v)]
        else:
            for j,vj in enumerate(v):
                layers[j]+=vj
    return layers


def correction(s,p,e,l):
    Q=layout(s,p,e,l)
    n=len(p)
    counts=direct(Q)
    weights=[0]*(1<<n)
    ordinary=(((1,0),(1,1)),((1,1),(0,1)))
    for state in product(*(range(4 if j==1 else 2) for j in l)):
        # Output matrices scaled to absorb denominator 3 per singleton.
        row=[]
        col=[]
        mat=[]
        for i,a in enumerate(state):
            if a<2:
                row.append((1,1+a))
                col.append((1,2-a))
                k=3**max(0,l[i]-2)
                d=(-1)**e[i]*(2*a-1)*(3 if l[i]==1 else 1)
                mat.append(((k,(k+d)//2),((k-d)//2,k)))
                if l[i]==2:
                    assert mat[-1]==ordinary[a^e[i]]
            else:
                row.append((int(a==2),int(a==3)))
                col.append(row[-1])
                v=1 if a==2 else -1
                mat.append(((v,-v),(-v,v)))
        w=1
        for i,j in enumerate(p):
            w*=sum(row[i][a]*mat[j][a][b]*col[s[i]][b] for a,b in product((0,1),repeat=2))
        weights[sum((v>=2)<<i for i,v in enumerate(state))]+=w
    den=3**l.count(1)
    assert sum(weights)==den*sum(counts),(s,p,e,l,counts,weights)
    layers=None
    if l.count(1)==n:
        layers=near_top(s,p,e)
        assert layers==[sum(w for i,w in enumerate(weights) if i.bit_count()==k)
                        for k in range(n+1)],(s,p,e,l,layers,weights)
    samples={}
    if layers:
        for z in range(1,2*n+2):
            got=near_top(s,p,e,z)
            assert sum(got)==(z+2)**n*sum(a*z**i for i,a in enumerate(counts))
            if n<=4 or z in (1,3):
                assert got==physical_layers(Q,z)
                samples[z]=got
    return dict(s=s,p=p,e=e,l=l,Q=Q,counts=counts,weights=weights,den=den,layers=layers,
                physical=samples)


def singletons():
    rows=[]
    for m in (2,3,4,5,6,7):
        s=tuple((i+1)%m for i in range(m))
        p=tuple((i-1)%m for i in range(m))
        if m>=3:
            for e in [(0,)*m,(1,)*m,tuple(i%2 for i in range(m))]:
                rows.append(correction(s,p,e,(1,)*m))
            if m<=5:
                rows.append(correction(s,p,(0,)*m,tuple(1+i%2 for i in range(m))))
        if m<=4:
            for p in permutations(range(m)):
                for s in permutations(range(m)):
                    if all(j!=i and j!=s[i] for i,j in enumerate(p)):
                        rows.append(correction(s,p,(0,)*m,(1,)*m))
    return rows


if __name__=='__main__':
    rows=[]
    for m in range(1,4):
        for s,p in product(permutations(range(m)),repeat=2):
            for e in product((0,1),repeat=m):
                rows.append(case(s,p,e,(2,)*m))
    for e in product((0,1),repeat=3):
        rows.append(case((1,2,0),(2,0,1),e,(2,3,2)))
    for m in (4,6,8,10,12):
        s=tuple((i+1)%m for i in range(m))
        p=tuple((i-1)%m for i in range(m))
        rows.append(case(s,p,tuple(i%2 for i in range(m)),(2,)*m,True,m==4))
    print(len(rows),sum(x['coefficients'] is not None for x in rows))
    print(sorted({c[2] for row in rows for c in row['checks']}))
    print(rows[-5])
    paths=[Path(__file__).resolve(),ROOT/'paper/split-pairs.md']
    extra=singletons()
    print(len(extra),next(r for r in extra if r['Q']==[3,4,5,0,1,2]))
    data=dict(rows=rows,extra=extra,sha256={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in paths})
    (ROOT/'results/split_pairs.json').write_text(json.dumps(data,indent=2)+'\n')
