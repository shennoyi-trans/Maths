"""Exact transfer, central extraction, and connected expanding compiler."""
from collections import Counter, deque
from itertools import product, permutations
from math import comb, isqrt
from hashlib import sha256
from pathlib import Path
import json
from central_truth import ROOT, COPY, ZERO, P, Q0, Q1, exact_rows, gate, fill, hist, mul

CAP=((1,2,3,0),(2,3,0,1))
A=(P,Q0)
B=(P,Q1)


def plus(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]


def mat(A,B):
    return [[plus(mul(A[i][0],B[0][j]),mul(A[i][1],B[1][j]))
             for j in range(2)] for i in range(2)]


def table(p,q):
    n=len(p)
    C=[[[0]*(1+(n+1)//3) for _ in range(2)] for _ in range(2)]
    for x in product((0,1),repeat=n):
        for t in range(2):
            L=[1-x[i]+x[p[i]]+(x[q[i]] if q[i] else t) for i in range(n)]
            if min(L):
                C[x[0]][t][L.count(3)]+=1
    return C


def legal(p,q):
    assert sorted(p)==sorted(q)==list(range(len(p)))
    assert all(len({i,a,b})==3 for i,(a,b) in enumerate(zip(p,q)))


def insert(p,q,arcs):
    # arcs are (row,colour,cell list), 0 and 1 for p and q
    R=[list(p),list(q)]
    for i,c,chain in arcs:
        for a,b in chain:
            n=len(R[0])
            old=R[c][i]
            R[c][i]=n
            R[1-c].extend(n+j for j in a)
            R[c].extend(n+j if j else old for j in b)
            i=n+b.index(0)
    legal(*R)
    return R


def verify_caps():
    T=table(*CAP)
    assert T==[[[2,1],[2,3]]]*2
    W=[]
    for cell in A,B:
        X=table(*cell)
        w=[0]
        for i in range(2):
            for j in range(2):
                w=plus(w,mul(T[0][i],X[i][j]))
        assert mat(mat(T,X),T)==[[mul(w,y) for y in row] for row in T]
        W.append(w)
    assert W==[[48,106,67,2],[44,102,67,2]]
    X,Y=table(*A),table(*B)
    for i,j in product(range(2),repeat=2):
        assert [u-v for u,v in zip(X[i][j],Y[i][j])]==[int(i==j),0,0]
    # Independent enumeration of the full 14-site open chain.
    a,b=CAP
    for cell,w in zip((A,B),W):
        p,q=insert(a,b,[(b.index(0),1,[cell,CAP])])
        assert table(p,q)==[[mul(w,y)+[0] for y in row] for row in T]
    return dict(cap=T,A=X,B=Y,W=W)


def frame(s):
    # Each grid point carries an 8-cycle, with its four directed
    # Margulis arcs leaving even sockets, entering odd sockets.
    H=[]
    for x,y in product(range(s),repeat=2):
        for j in range(4):
            a=4*(s*x+y)
            i,k=((x+2*y+j,y) if j<2 else (x,y+2*x+j-2))
            H.append((a+j,a+(j-1)%4,4*(s*(i%s)+k%s)+j))
    assert all(sorted(col)==list(range(len(H))) for col in zip(*H))
    return H


def colour(rows,owners):
    n=len(rows)
    assert sorted(owners)==list(range(n))
    left=[None]*n
    inc=[[] for _ in range(n)]
    for row,i in zip(rows,owners):
        assert len(set(row))==3 and i in row
        left[i]=[v for v in row if v!=i]
        for v in left[i]:
            inc[v].append(i)
    assert all(len(a)==2 for a in inc)
    p=[None]*n
    q=[None]*n
    for i in range(n):
        if p[i]!=None:
            continue
        j=i
        a=left[i][0]
        while p[j]==None:
            p[j]=a
            q[j]=sum(left[j])-a
            j=sum(inc[a])-j
            a=sum(left[j])-a
        assert j==i and a==p[i]
    legal(p,q)
    return p,q


def compile_base(src):
    rows,labels,zeros=exact_rows(src)
    if len(rows)%2:
        rows.append(rows[0])
    L=len(rows)
    s=isqrt((3*L-1)//4)+1
    H=frame(s)
    R=len(H)
    sources=[x for r in rows for x in r]
    extra=[]
    saved=[]
    for j in range(R):
        u=sources[j%len(sources)]
        w=len(labels)
        extra.append((u,w,w+1))
        labels.extend([None,None])
        saved.append(w+1)
    # Each symbol's old and fresh occurrences alternate until exhaustion.
    G=[[] for _ in labels]
    C=[]
    owners=[]
    def add(row,i):
        C.append(row)
        owners.append(i)
    for j,row in enumerate(rows+extra):
        for t in range(3):
            add([9*j+3*t+b for b in range(3)],9*j+4*t)
        for b,u in enumerate(row):
            a,d,c=[9*j+3*((b+t)%3)+b for t in (2,1,0)]
            G[u].append((a,d,c))
    cells=[]
    def cell(ports,Z,o):
        W=ZERO if Z else COPY
        start=9*(L+R)+5*len(cells)
        cells.append((start,ports,W))
        I=next(iter(idx for idx in permutations(range(5))
                if all(idx[k-int(k>o)] in W[k] for k in range(6) if k!=o)))
        for k,row in enumerate(W):
            add([start+i for i in row]+([ports[k]] if k<3 else []),
                ports[o] if k==o else start+I[k-int(k>o)])
    Z=set(zeros+saved)
    S=set(saved)
    for u,grp in enumerate(G):
        for v in grp:
            cell(v,u in Z,1)
        if u in S:
            continue
        if len(grp)>1:
            old=[v for v in grp if v[0]<9*L]
            new=[v for v in grp if v[0]>=9*L]
            assert len(new)>=len(old)
            grp=[a for pair in zip(old,new) for a in pair]+new[len(old):]
        for j,(a,d,c) in enumerate(grp):
            cell((a,d,grp[(j+1)%len(grp)][2]),False,0)
    ports=[[None]*3 for _ in H]
    for j,v in enumerate(H):
        for i,y in enumerate(v):
            ports[y][i]=G[saved[j]][0][i]
    for v in ports:
        cell(v,True,0)
    n=39*(L+R)
    assert len(C)==n
    p,q=colour(C,owners)
    k=R-(n//2)%2
    h=(n+2*k)//4
    assert 4*h==n+2*k and h>=k>0
    arcs=[]
    for j in range(k):
        i=9*(j+L)+4
        t=G[saved[j]][0][0]
        assert t in (p[i],q[i])
        arcs.append((i,int(q[i]==t)))
    return (p,q,arcs,h),(C,labels,G,cells,extra,L,R,s)


def query(spec,b):
    p,q,arcs,h=spec
    assert 0<=b<=h
    jobs=[]
    for j,(i,c) in enumerate(arcs):
        chain=[CAP]
        for a in range(j,h,len(arcs)):
            chain.extend([A if a<b else B,CAP])
        jobs.append((i,c,chain))
    return insert(p,q,jobs)


TRI=((1,2,0),(2,0,1))


def lifted(src):
    spec,meta=compile_base(src)
    p,q,arcs,h=spec
    C,labels,G,cells,extra,L,R,s=meta
    n=len(p)
    v=max(abs(i) for row in src for i in row)
    sol=[]
    for b in product((0,1),repeat=v):
        X=[0,*b]
        def lit(i):
            return X[abs(i)]^(i<0)
        yes=all(any(map(lit,row)) for row in src)
        for row in src:
            t=gate(*map(lit,row))
            if not t:
                break
            X.extend(t[0])
        assert yes==(len(X)==v+1+5*len(src))
        if not yes:
            continue
        vals=[lit(i) if i!=None else 0 for i in labels]
        for u,w,z in extra:
            vals[w]=1-vals[u]
        f=[None]*n
        for value,group in zip(vals,G):
            for a in group:
                for i in a:
                    f[i]=value
        for start,ports,W in cells:
            a=fill(W,[f[i] for i in ports])
            assert len(a)==1
            f[start:start+5]=a[0]
        assert all(sum(f[i] for i in row)==1 for row in C)
        assert all(not f[(p,q)[c][i]] for i,c in arcs)
        assert all(f[i]+f[p[i]]+f[q[i]]==1 for i in range(n))
        sol.append(''.join(map(str,b)))
    checks=[]
    for j in (0,h//2,h):
        a,d=query(spec,j)
        N=len(a)
        assert N==6*(n//3+len(arcs)+h)
        seen={0}
        todo=deque(seen)
        while todo:
            i=todo.popleft()
            for t in (a[i],d[i]):
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
        assert len(seen)==N
        checks.append(dict(j=j,defects=sum(a[d[i]]!=d[a[i]] for i in range(N)),
                           hash=sha256(json.dumps([a,d]).encode()).hexdigest()))
    return dict(src=src,solutions=sol,L=L,R=R,s=s,n=n,k=len(arcs),h=h,N=N,checks=checks)


def around_one(w):
    return [sum(comb(j,i)*a for j,a in enumerate(w) if j>=i) for i in range(len(w))]


def shifted_product(word):
    # Decompose each triangle into columns [1,1] and [1,2].
    # Actual T(1+t) = [[2+t,3+t],[2,3+2t]].
    pieces=[[[[2],[3,2]],[[2],[3,2]]],[[[0,1],[0,-1]],[[0],[0]]]]
    acc=[[ [0] for _ in range(2)] for _ in range(2)]
    for code in product(range(2),repeat=len(word)):
        if any(flag and cell!=TRI for flag,cell in zip(code,word)):
            continue
        X=[[[1],[0]],[[0],[1]]]
        for f,cell in zip(code,word):
            if cell==TRI:
                Y=pieces[f]
            else:
                Y=[[around_one(a) for a in row] for row in table(*cell)]
            X=mat(X,Y)
        for i,j in product(range(2),repeat=2):
            acc[i][j]=plus(acc[i][j],X[i][j])
    return acc


def trim(w):
    w=w[:]
    while len(w)>1 and not w[-1]:
        w.pop()
    return w


def fast_cycle(p,q,cell):
    # All p reads capped, q edges remain. Sum the two reader bits
    # per q-cycle transfer entry (one fresh bit per p read).
    V=table(*cell)
    at_total=cell==TRI
    if at_total:
        V=[[[sum(a)] for a in row] for row in V]
    assert V[0]==V[1]
    M=[]
    for i in range(2):
        row=[]
        for j in range(2):
            a=[0,0]
            for y in range(2):
                t=1-i+y+j
                if t:
                    a[int(t==3 and not at_total)]+=1
            row.append(mul(a,V[0][i]))
        M.append(row)
    used=set()
    total=[1]
    for i in range(len(q)):
        if i in used:
            continue
        X=[[[1],[0]],[[0],[1]]]
        while i not in used:
            used.add(i)
            X=mat(X,M)
            i=q[i]
        total=mul(total,plus(X[0][0],X[1][1]))
    return trim(total)


def check_sums(W):
    # Mixed/same-cell arrangements on 3-site base. The largest enumerated
    # instance has 17 sites. Larger interpolations use open matrices.
    p,q=TRI
    audits=[]
    for cell in CAP,TRI:
        true=hist(*insert(p,q,[(i,0,[cell]) for i in range(3)]))
        assert fast_cycle(p,q,cell)==(trim(true) if cell==CAP else [sum(true)])
        audits.append(true)
    for i in range(3):
        for c in (0,1):
            base=hist(*insert(p,q,[(i,c,[CAP])]))
            for cell,w in zip((A,B),W):
                full=hist(*insert(p,q,[(i,c,[CAP,cell,CAP])]))
                assert trim(full)==trim(mul(base,w))
                audits.append(full)
    assert table(*TRI)==[[[1,1],[2,1]],[[2,0],[1,2]]]
    words=0
    for m in range(1,4):
        for word in product((TRI,CAP),repeat=m):
            a,b=word[0]
            d=table(*insert(a,b,[(b.index(0),1,word[1:])]))
            r=shifted_product(word)
            for i,j in product(range(2),repeat=2):
                assert trim(around_one(d[i][j]))==trim(r[i][j])
            words+=1
    # 2 linear combinations suffice at each size. Actual convolution
    # of the binomial coefficients with a nonconstant outside polynomial.
    for h in [1,2,3,9,24,48]:
        val=[0]
        for j in range(h+1):
            w=[2,3,7]
            for c in range(h):
                w=mul(w,W[int(c>=j)])
            val=plus(val,[(-1)**(h-j)*comb(h,j)*a for a in w])
        assert trim(val)==mul([2,3,7],[4**h*comb(h,j) for j in range(h+1)])
    return dict(histograms=audits,words=words)


def main():
    cells=verify_caps()
    sources=[[(1,1,1)],[(1,1,1),(-1,-1,-1)],[(1,-2,3),(-1,-3,2),(1,2,-3)],
             [(1,-1,2),(-2,3,4),(4,1,-3)],[(1,1,i) for i in range(1,7)]]
    data=dict(local=cells,tests=check_sums(cells['W']),compiled=[lifted(src) for src in sources],
              sha256={n:sha256((Path(__file__).parent/n).read_bytes()).hexdigest()
                      for n in ['central_truth.py','expanding_truth.py']})
    (ROOT/'results/expanding_truth.json').write_text(json.dumps(data,indent=1)+'\n',encoding='utf8')
    print([(s['N'],len(s['solutions']),s['h']+1) for s in data['compiled']])


if __name__=='__main__':
    assert __debug__
    main()
