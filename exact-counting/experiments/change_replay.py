"""Verify the 56 directions without the search prime. Reconstruct entire small scalars."""
import json
from pathlib import Path
from itertools import product, permutations
from hashlib import sha256
from math import prod
from change_filter import ROOT, matrices, marked_pair, transform, add, mul, I, poly_mul, v2
from change_leading import inverse, word_rows


def directions(words,cols,m):
    # Obtain actual combinations for the 32 requested units. Check even omitted columns.
    output=m
    m<<=55
    W=word_rows(words,m)
    n=len(words)
    A=[[w[j] for j in cols]+[(int(r==s),0) for s in range(n)]
       for r,w in enumerate(W)]
    order=cols[:]
    def axpy(row,b,c):
        return [add(x,mul(y,c,m),m) for x,y in zip(row,b)]
    for i in range(n):
        v,r,j=min((min(v2(x),v2(y)),r,j) for r in range(i,n)
                   for j,(x,y) in enumerate(A[r][i:n],i))
        assert v<=55
        A[i],A[r]=A[r],A[i]
        order[i],order[j]=order[j],order[i]
        for a in A:
            a[i],a[j]=a[j],a[i]
        inv=inverse(tuple(x>>v for x in A[i][i]),m)
        A[i]=[mul(x,inv,m) for x in A[i]]
        for r in range(i+1,n):
            A[r]=axpy(A[r],A[i],tuple(-(x>>v) for x in A[r][i]))
    out=[]
    for j in range(64,96):
        t=[((1<<55)*int(a==j),0) for a in order]+[(0,0)]*n
        for i in range(n):
            a,b=A[i][i]
            assert b==0 and a.bit_count()==1
            assert all(x%a==0 for x in t[i])
            t=axpy(t,A[i],tuple(-(x//a) for x in t[i]))
        u=[(-x%m,-y%m) for x,y in t[n:]]
        assert not any(x or y for x,y in t[:n])
        u=[(x%output,y%output) for x,y in u]
        check=combine(W,u,output)
        assert check==[((1<<55)*int(i==j),0) for i in range(96)], (j,[(i,x) for i,x in enumerate(check) if any(x)])
        out.append(u)
    return out


def combine(rows,u,m):
    out=[(0,0)]*len(rows[0])
    for a,w in zip(u,rows):
        out=[add(x,mul(y,a,m),m) for x,y in zip(out,w)]
    return out


def exterior(q,C,W,m):
    # Remove the two wires entering site zero, and insert an arbitrary open
    # path just before it. Evaluate its environment directly on the remaining sites.
    n=len(q)
    succ=dict(zip(q,q[1:]+q[:1]))
    ext=[[(0,0)]*16 for _ in range(n+1)]
    direct=0
    for x in product(range(4),repeat=n):
        direct+=prod(C[4*x[i]+x[(i+1)%n]%2+2*(x[succ[i]]//2)]%m for i in range(n))
        for r in range(4):
            a=(1,0)
            j=0
            for i in range(n):
                red=(i+1)%n
                blue=succ[i]
                c=(x[red] if red else r)%2+2*((x[blue] if blue else r)//2)
                a=mul(a,W[4*x[i]+c],m)
                j+=int(x[i]!=c)
            k=4*r+x[0]
            ext[j][k]=add(ext[j][k],a,m)
    return ext,direct%m


def value(ext,path,d,m):
    z=(0,0)
    for j,row in enumerate(ext):
        if 0<=d-j<len(path):
            for a,b in zip(row,path[d-j]):
                z=add(z,mul(a,b,m),m)
    return z


def tests():
    path=ROOT/'results/change_leading.json'
    cert=json.loads(path.read_text())
    p=40
    m=1<<(p+110)
    words=cert['words']
    weights=directions(words,cert['cols'],m)
    W=transform(matrices()[0],4,m)
    G=[marked_pair(W,i,m) for i in (0,1)]
    # Independent of the choice of search prime. Rebuild every path polynomial.
    polynomials=[]
    for w in words:
        a=[[(i,0) for i in I]]
        for t in w:
            a=poly_mul(a,G[int(t)],m)
        polynomials.append(a)
    generators=[]
    for d in (0,16):
        u=[(sum(t[i][0] for t in weights[d:d+16:5])%m,
            sum(t[i][1] for t in weights[d:d+16:5])%m) for i in range(len(words))]
        generators.append(u)
    C=matrices()[0]
    records=[]
    # Recover the entire scalar using a product of n blocks and one fixed degree.
    flat=[sum(a,[]) for a in polynomials]
    for n in range(1,6):
        # Direct polynomial tests through order 5*n at a fixed surplus of
        # 40 bits. Recompute the same weights at the enlarged precision.
        M=1<<(110*n+p)
        W=transform(C,4,M)
        if n>1:
            weights=directions(words,cert['cols'],M)
            packets=[marked_pair(W,i,M) for i in (0,1)]
            flat=[]
            for w in words:
                a=[[(i,0) for i in I]]
                for s in w:
                    a=poly_mul(a,packets[int(s)],M)
                flat.append(sum(a,[]))
        lead=[]
        for t in weights:
            b=combine(flat,t,M)
            lead.append([b[i:i+16] for i in range(0,len(b),16)])
        # Subtract whole products in increasing degree, working on actual higher terms.
        pathpoly=[[(0,0)]*16 for _ in range(5*n+1)]
        t0=1<<(110*n)
        prefix=[[[(i,0) for i in I]]]
        for j in range(n):
            col=[]
            for r in range(15):
                col.append([(sum(lead[i][r][k][0] for i in (0,5,10,15))%M,
                             sum(lead[i][r][k][1] for i in (0,5,10,15))%M) for k in range(16)])
            prefix.append(poly_mul(prefix[-1],col,M)[:5*n+1])
        for s in range(n+1):
            j=4*n+s
            left=prefix[n-1-s] if s<n else [[(i,0) for i in I]]
            if s:
                col=[[(sum(lead[i][r][k][0] for i in (16,21,26,31))%M,
                         sum(lead[i][r][k][1] for i in (16,21,26,31))%M)
                       for k in range(16)] for r in range(15)]
                for _ in range(min(s,n-1)):
                    left=poly_mul(left,col,M)[:5*n+1]
            u=[((t0*I[i]-x)%M,(-y)%M) for i,(x,y) in enumerate(pathpoly[j])]
            assert all(x%(1<<(110*n-55*s))==0 for pair in u for x in pair)
            right=[combine([sum(a,[]) for a in lead[16*int(s==n):16*int(s==n)+16]],
                           [(x>>(55*n),y>>(55*n)) for x,y in u],M)]
            block=[right[0][i:i+16] for i in range(0,240,16)]
            pathpoly=[[add(x,y,M) for x,y in zip(a,b)] for a,b in
                      zip(pathpoly,poly_mul(left,block,M))]
        assert pathpoly==[[(int(i and j>=4*n)*t0,0) for i in I] for j in range(5*n+1)]
        for tail in permutations(range(1,n)):
            q=(0,)+tail
            env,truth=exterior(q,C,W,M)
            actual=value(env,pathpoly,5*n,M)
            assert actual==(truth*t0%M,0)
            if n==1:
                raw=[value(env,a,5,M) for a in polynomials]
                assert all(b==0 for a,b in raw)
                coeff=[mul(add(a,b,M),(1<<55,0),M) for a,b in zip(*generators)]
                assert combine([[a] for a in raw],coeff,M)==[actual]
            records.append([q,truth%(1<<p),actual[0]>>(110*n)])
    files=[Path(__file__).resolve(),path,ROOT/'experiments/change_leading.py',
           ROOT/'experiments/change_filter.py',ROOT/'experiments/two_track_band.py',
           ROOT/'experiments/two_track_dense.py',ROOT/'results/kernel_two_cycles.json']
    return dict(records=records,p=p,units=32,coefficients_n1=coeff,oracle_n1=raw,
                hashes={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    result=tests()
    print(len(result['records']),result['records'][-1])
    (ROOT/'results/change_replay.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
