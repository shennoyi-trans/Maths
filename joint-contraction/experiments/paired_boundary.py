"""Integer audit of paired boundary symmetry in cubic SAT networks."""
from collections import Counter
from itertools import product, combinations
from math import prod, comb
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
from random import Random
import json

ROOT = Path(__file__).resolve().parents[1]
WORDS = list(product(range(2), repeat=3))
EVEN = [x for x in WORDS if sum(x)%2==0]
PAIRS = list(product(range(2), repeat=2))


def local():
    left,right=Counter(),Counter()
    # Left ports are variables. Right ports are clauses requesting an external one.
    for x in product(PAIRS,repeat=3):
        if all(any(x[i][a] for i,a in enumerate(word)) for word in EVEN):
            left[x]+=1
    for vals in product(range(2),repeat=4):
        d=tuple(tuple(int(not any(v for v,w in zip(vals,EVEN) if w[i]==a))
                       for a in range(2)) for i in range(3))
        right[d]+=1
    return left,right


def sym(T):
    C=Counter()
    for x,w in T.items():
        C[tuple(sorted(map(sum,x)))]+=w
    return C,sum(w*prod(a-b for a,b in x) for x,w in T.items())


L,R=local()


def ok(x,d):
    return all(not v or u for row,col in zip(x,d) for u,v in zip(row,col))


@lru_cache(None)
def fits(d):
    return sum(w for x,w in L.items() if ok(x,d))


def edge_weights():
    out={}
    for a in product(range(3),repeat=3):
        out[a]=sum(prod((1,Q(sum(z),2),prod(z))[k] for z,k in zip(x,a)) for x in L)
    return out


M=edge_weights()


def blocks(p,t):
    b=len(p[0])
    hist=Counter()
    for rows in product(list(R),repeat=b):
        weight=prod(R[r] for r in rows)
        for i in range(b):
            d=tuple(rows[p[j][i]][j][::-1] if t>>(3*i+j)&1 else rows[p[j][i]][j] for j in range(3))
            weight*=fits(d)
        hist[sum(sum(map(sum,r)) for r in rows)]+=weight
    return hist


def averaged(p):
    b=len(p[0])
    r=Counter()
    for d,w in R.items():
        r[tuple(map(sum,d))]+=w
    hist=Counter()
    for rows in product(list(r),repeat=b):
        weight=prod(r[row] for row in rows)
        for i in range(b):
            weight*=M[tuple(rows[p[j][i]][j] for j in range(3))]
        hist[sum(map(sum,rows))]+=weight
    assert all(x.denominator==1 for x in hist.values())
    return Counter({j:int(x) for j,x in hist.items()})


def cnf(p,t):
    b=len(p[0])
    out=[]
    for i in range(b):
        for word in EVEN:
            out.append(tuple(6*i+2*j+a for j,a in enumerate(word)))
        for j in range(3):
            v=p[j][i]
            flip=t>>(3*i+j)&1
            for a in range(2):
                out.append((6*i+2*j+(a^flip),)+tuple(6*b+4*v+h for h,w in enumerate(EVEN) if w[j]==a))
    assert len(out)==10*b and all(len(set(row))==3 for row in out)
    assert Counter(i for row in out for i in row)==Counter({i:3 for i in range(10*b)})
    assert len({tuple(sorted(ab)) for row in out for ab in combinations(row,2)})==30*b
    return out


def direct(p,t):
    masks=[sum(1<<j for j in row) for row in cnf(p,t)]
    return sum(all(x&m for m in masks) for x in range(1<<(10*len(p[0]))))


def audit(p,full):
    b=len(p[0])
    mean=averaged(p)
    tested=[]
    for t in (range(1<<(3*b)) if full else [0,1,3,17]):
        raw=blocks(p,t)
        amt=(-2)**b*(-1)**t.bit_count()
        check=mean.copy()
        check[3*b]+=amt
        assert check==raw, (p,t,raw,mean)
        cnf(p,t)
        if b==1 or b==2 and t in [0,1]:
            assert sum(raw.values())==direct(p,t)
        tested.append(t)
    return dict(p=p,mean=dict(sorted(mean.items())),correction=(-2)**b,twists=tested)


def table():
    # Edges are ordered as 01,02,03,12,13,23. Last two clauses
    # read external bits and leave the two opposite edges 01,23 open.
    edges=list(combinations(range(4),2))
    T=[[0]*4 for _ in range(4)]
    for x in product(range(2),repeat=6):
        if not all(any(x[j]^int(i==v and j in (0,2,3,5))
                       for j,(u,v) in enumerate(edges) if i in (u,v)) for i in range(4)):
            continue
        for i,(a,b) in enumerate(PAIRS):
            if (a or x[1] or not x[2]) and (b or not x[3] or x[4]):
                T[i][2*x[0]+x[5]]+=1
    return T


def mul(A,B):
    return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]


def power(T,k):
    result=[[int(i==j) for j in range(len(T))] for i in range(len(T))]
    for _ in range(k):
        result=mul(result,T)
    return result


def transfer(T):
    r=[22,29,29,36]
    l=[16,13,13,16]
    d=[0,-1,1,0]
    for k in range(2,21):
        A=power(T,k)
        assert all(2*A[i][j]==29**(k-2)*r[i]*l[j]+(-1)**k*d[i]*d[j]
                   for i,j in product(range(4),repeat=2))
    left=sum(prod(r[PAIRS.index(v)] for v in x) for x in L)
    right=Counter()
    for x,w in R.items():
        right[sum(map(sum,x))]+=w*prod(sum(Q(l[j],2) for j,v in enumerate(PAIRS)
                                        if all(m>=n for m,n in zip(v,u))) for u in x)
    poly={k:int(left*x) for k,x in right.items()}
    assert sum(poly.values())==238253934962
    return poly


def kernel(T,k):
    A=power(T,k)
    return [[sum(row[h] for h,v in enumerate(PAIRS) if all(a>=b for a,b in zip(v,d)))
             for d in PAIRS] for row in A]


def extended(p,t,lengths,T):
    b=len(p[0])
    W=[kernel(T,k) for k in lengths]
    @lru_cache(None)
    def site(i,ds):
        return sum(prod(W[3*i+j][PAIRS.index(x[j])][PAIRS.index(ds[j])] for j in range(3))
                   for x in L)
    hist=Counter()
    for ys in product(list(R),repeat=b):
        term=prod(R[y] for y in ys)
        for i in range(b):
            ds=tuple(ys[p[j][i]][j][::-1] if t>>(3*i+j)&1 else ys[p[j][i]][j] for j in range(3))
            term*=site(i,ds)
        hist[sum(sum(map(sum,y)) for y in ys)]+=term
    return hist


def convolution(A,B):
    C=Counter()
    for i,x in A.items():
        for j,y in B.items():
            C[i+j]+=x*y
    return C


def extended_audit(p,T,poly):
    b=len(p[0])
    mean=Counter({0:1})
    for _ in range(b):
        mean=convolution(mean,poly)
    out=[]
    for lengths in ([2]*(3*b),[2+i%3 for i in range(3*b)]):
        for t in (range(8) if b==1 else [0,1,5]):
            hist=extended(p,t,lengths,T)
            check=Counter({i:x*29**(sum(lengths)-6*b) for i,x in mean.items()})
            check[3*b]+=(-2)**b*(-1)**(t.bit_count()+sum(lengths))
            assert hist==check
            out.append(dict(lengths=lengths,t=t,total=sum(hist.values()),middle=hist[3*b]))
    return out


def all_differences(T):
    # Actual paired channel W(x,d)=1[d <= x], then two SAT transfers.
    # W_t^mean + z times its signed part on each edge independently.
    # Check the coefficient of every edge subset, by univariate interpolation
    # in a different variable per edge (Walsh inversion).
    p=[[0,1],[1,0],[1,0]]
    cases=[]
    for k in [0,1,2]:
        vals=[extended(p,t,[k]*6,T) for t in range(64)]
        seen=[]
        for s in range(1,64):
            terms={j:sum((-1)**((s&t).bit_count())*v[j] for t,v in enumerate(vals)) for j in range(13)}
            assert all(x%64==0 for x in terms.values())
            terms={j:x//64 for j,x in terms.items() if x}
            if terms:
                seen.append([s,terms])
        assert seen==[[63,{6:4}]]
        cases.append(dict(k=k,nonconstant=seen,total=sum(vals[0].values())))
    return cases


def full_cnf(p,t,lengths):
    # One-based signed literals, with the last clauses marked on positions 1,2.
    n=len(p[0])
    rows=[]
    nxt=10*n+1
    for i in range(n):
        for w in EVEN:
            rows.append((tuple(6*i+2*j+a+1 for j,a in enumerate(w)),False))
        for j in range(3):
            pair=(6*i+2*j+1,6*i+2*j+2)
            for _ in range(lengths[3*i+j]):
                a,b,c,d,e,f=range(nxt,nxt+6)
                nxt+=6
                # 01 02 03 12 13 23. Signs at larger ends for 01,03,12,23.
                rows.extend((cl,False) for cl in [(a,b,c),(-a,d,e),(b,-d,f),
                            (-c,e,-f),(pair[0],b,-c),(pair[1],-d,e)])
                pair=a,f
            twist=t>>(3*i+j)&1
            offset=6*n+4*p[j][i]+1
            for h in range(2):
                rows.append(((pair[h^twist],)+tuple(offset+l for l,w in enumerate(EVEN)
                                                    if w[j]==h),True))
    N=nxt-1
    assert N==len(rows)==10*n+6*sum(lengths)
    assert all(len(set(map(abs,r)))==3 for r,_ in rows)
    assert Counter(abs(v) for row,_ in rows for v in row)==Counter({i:3 for i in range(1,N+1)})
    return rows


def eliminate(rows):
    # Kronecker substitution gives one integer per entry. Every final coefficient
    # is at most 2^N, so base 2^(N+1) suffices without roundoff.
    base=1<<(len(rows)+1)
    fs=[]
    for row,mark in rows:
        idx=tuple(sorted(map(abs,row)))
        vals=[]
        for bits in product((0,1),repeat=3):
            a,b,c=[bits[idx.index(abs(v))]^int(v<0) for v in row]
            vals.append(0 if not(a or b or c) else base if mark and not(b or c) else 1)
        fs.append((idx,vals))
    width=0
    while True:
        neighbors={}
        for idx,_ in fs:
            for i in idx:
                neighbors.setdefault(i,set()).update(idx)
        if not neighbors:
            break
        v=min(neighbors,key=lambda i:(len(neighbors[i]),i))
        scope=tuple(sorted(neighbors[v]-{v}))
        width=max(width,len(scope))
        sub=[(tuple((scope+(v,)).index(j) for j in idx),t) for idx,t in fs if v in idx]
        fs=[f for f in fs if v not in f[0]]
        vals=[]
        for bits in product((0,1),repeat=len(scope)):
            y=0
            for z in (0,1):
                xs=bits+(z,)
                a=1
                for idx,table0 in sub:
                    j=0
                    for i in idx:
                        j=2*j+xs[i]
                    a*=table0[j]
                    if not a:
                        break
                y+=a
            vals.append(y)
        fs.append((scope,vals))
    x=prod(t[0] for _,t in fs)
    hist=Counter()
    i=0
    while x:
        x,c=divmod(x,base)
        if c:
            hist[i]=c
        i+=1
    return hist,width


def independent(T):
    out=[]
    for b in [1,2,3]:
        p=[list(range(b)),[(i+1)%b for i in range(b)],[(i-1)%b for i in range(b)]]
        for lengths in ([0,1,2]*b,[2]*(3*b)):
            for t in (0,1):
                rows=full_cnf(p,t,lengths)
                hist,width=eliminate(rows)
                assert hist==extended(p,t,lengths,T)
                out.append(dict(b=b,t=t,lengths=lengths,N=len(rows),width=width,
                                coefficients=dict(hist),count=sum(hist.values())))
    return out


def core_audit():
    rng=Random(8071)
    out=[]
    for b in [1024,8192,65536]:
        last=list(range(b))
        rng.shuffle(last)
        # Fixed connected graph, first two colors already a Hamiltonian cycle.
        edges=[(i,b+j) for i in range(b) for j in (i,(i+1)%b,last[i])]
        draw=[rng.getrandbits(32) for _ in edges]
        for thresh in [35,45,50,55,65,80,100]:
            adj=[[] for _ in range(2*b)]
            for (a,c),x in zip(edges,draw):
                if x*100<thresh<<32:
                    adj[a].append(c)
                    adj[c].append(a)
            deg=list(map(len,adj))
            active=sum(deg)//2
            queue=[i for i,d in enumerate(deg) if d==1]
            for i in queue:
                if deg[i]!=1:
                    continue
                deg[i]=0
                for j in adj[i]:
                    if deg[j]:
                        deg[j]-=1
                        if deg[j]==1:
                            queue.append(j)
            left=set(range(2*b))
            largest=maxk=0
            while left:
                nodes=[left.pop()]
                for i in nodes:
                    for j in adj[i]:
                        if j in left:
                            left.remove(j)
                            nodes.append(j)
                largest=max(largest,len(nodes))
                maxk=max(maxk,sum(deg[i]==3 for i in nodes))
            out.append(dict(b=b,percent=thresh,retained=active,k=deg.count(3),
                            max_k=maxk,largest=largest))
    return out


def connected_sets(adj, limit):
    # Canonical spanning tree via ordered recursive DFS. Walk generation
    # with immediate pruning if a prefix cannot be a DFS traversal.
    def walk(seen,stack,ban):
        if not stack:
            yield tuple(sorted(seen))
            return
        v=stack[-1]
        skip=set()
        for u in sorted(adj[v]-seen-ban):
            if u>stack[0] and len(seen)<limit:
                yield from walk(seen|{u},stack+[u],ban|skip)
            skip.add(u)
        yield from walk(seen,stack[:-1],ban|skip)
    for v in range(len(adj)):
        if limit:
            yield from walk({v},[v],set())


def linked(adj,q,local,cap=None):
    # local(A) is the unnormalized series on A. Formal logs via P'=P(log P)'.
    base=local(())[0]
    logder=[Q(0)]*(q+1)
    count=0
    for S in connected_sets(adj,q if cap is None else cap):
        count+=1
        for j in range(len(S)+1):
            for A in combinations(S,j):
                P=[Q(x,base) for x in local(A)]
                assert P[0]==1
                D=[0]
                for i in range(1,q+1):
                    D.append(i*P[i]-sum(P[h]*D[i-h] for h in range(1,i)))
                    logder[i]+=(-1)**(len(S)-j)*D[i]
    Y=[Q(base)]
    for i in range(1,q+1):
        Y.append(sum(logder[j]*Y[i-j] for j in range(1,i+1))/i)
    assert all(x.denominator==1 for x in Y)
    return list(map(int,Y)),count


def colors_audit():
    # Independent three-color reconstruction, also at z != 1.
    weights=[1,-1,Q(1,2)]
    vectors=[[1,1,1,1],[1,1,1,0],[0,1,1,0]]
    for x in product(PAIRS,repeat=3):
        mean=Q(sum(L[tuple(v[::-1] if t else v for t,v in zip(bits,x))]
                   for bits in WORDS),8)
        assert mean==sum(w*prod(V[PAIRS.index(v)] for v in x)
                         for w,V in zip(weights,vectors))
    def site(c,z):
        a,h,d=zip(*[( (4,2,1),(3,1,0),(2,1,0) )[i] for i in c])
        return (5*prod(a)+2*z*sum(h[i]*a[i-1]*a[i-2] for i in range(3))
                +4*z**3*prod(h)+z**6*prod(d))
    triples=[t for t in product(range(3),repeat=3) if tuple(sorted(t))==t]
    table0=[site(t,1) for t in triples]
    assert table0==[545,384,272,272,192,136,193,136,96,68]
    cases=[]
    for b in [2,3,4,6,8,10]:
        p=[list(range(b)),[(i+1)%b for i in range(b)],[(i-1)%b for i in range(b)]]
        ng=[[row.index(i) for row in p] for i in range(b)]
        adj=[set() for i in range(b)]
        for row in ng:
            for v in row:
                adj[v].update(set(row)-{v})
        full=eliminate(full_cnf(p,1,[0]*(3*b)))[0] if b<=4 else (
            blocks(p,1) if b==6 else None)
        q=min(3,(b-1)//2)
        delta=min(Q(sum(0<sum(i in S for i in row)<3 for row in ng),k)
                  for k in range(1,b//2+1) for S in combinations(range(b),k))
        for z in ([0,1,2,3] if b<=6 else [1]):
            U={t:site(t,z) for t in product(range(3),repeat=3)}
            def value(c):
                return prod(weights[i] for i in c)*prod(U[tuple(c[i] for i in row)] for row in ng)
            direct=[Counter(),Counter()]
            for c in product(range(3),repeat=b):
                w=value(c)
                for i in (0,1):
                    direct[i][b-c.count(i)]+=w
            corr=-(-2)**b*z**(3*b)
            total=sum(direct[0].values())+corr
            assert total.denominator==1
            total=int(total)
            if full is not None:
                assert total==sum(x*z**k for k,x in full.items())
            if z!=1:
                continue
            low=corr
            for i in (0,1):
                def local(A):
                    y=[0]*(q+1)
                    for states in product(range(3),repeat=len(A)):
                        c=[i]*b
                        for j,k in zip(A,states):
                            c[j]=k
                        y[b-c.count(i)]+=value(c)
                    return y
                seq,count=linked(adj,q,local)
                assert seq==[direct[i][k] for k in range(q+1)]
                low+=sum(seq)
            # Any omitted coloring has >q deviations from both phases.
            # With neither majority, b <= 2a/delta + a as in Theorem 5.
            bits=max(1,min((delta*(q+1)).__ceil__(),(delta*b/(2+delta)).__ceil__()))
            assert (total-low)%(1<<bits)==0
            cases.append(dict(b=b,delta=str(delta),q=q,sets=count,guaranteed=bits,
                              total=total,truncated=low,vofdifference=(
                                  (abs(total-low)&-abs(total-low)).bit_length()-1 if total!=low else None)))
    return dict(table=table0,examples=cases)


if __name__=="__main__":
    assert sym(L)[1]==4 and sym(R)[1]==-4
    T=table()
    poly=transfer(T)
    assert T==[[6,5,5,6],[8,6,7,8],[8,7,6,8],[10,8,8,10]]
    records=[]
    for b in (1,2,3,4):
        p=[list(range(b)),[(i+1)%b for i in range(b)],[(i-1)%b for i in range(b)]]
        records.append(audit(p,b<=2))
        if b<=3:
            records[-1]['extended']=extended_audit(p,T,poly)
    print(T, poly, sum(poly.values()))
    data=dict(left=sym(L)[1],right=sym(R)[1],T=T,poly=poly,records=records,
              differences=all_differences(T),independent=independent(T),core=core_audit(),
              colors=colors_audit())
    print(data['differences'])
    files=[Path(__file__).resolve(),ROOT/'experiments/pair_search.cpp',ROOT/'paper/paired-boundary.md']
    data['sha256']={f.relative_to(ROOT).as_posix():sha256(f.read_bytes()).hexdigest() for f in files}
    (ROOT/'results/paired_boundary.json').write_text(json.dumps(data,indent=2)+'\n')
