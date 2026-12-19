"""Check the two-switch cancellation and generate a short integral query list."""
from itertools import product, permutations
from pathlib import Path
from hashlib import sha256
from math import prod, comb
import json
from two_track_band import matrices, transform, add, mul, mm, ROOT, I
from two_track_dense import filter_basis, invert, mul as imul, v2


def physical(q,C,m):
    n=len(q)
    out=[0]*16
    for s in product(range(4),repeat=n+1):
        k=4*((s[0]&1)+(s[q[0]]&2))+s[n]
        out[k]+=prod(C[4*s[i]+(s[i+1]&1)+(s[j]&2)]%m for i,j in zip(q,q[1:]+(n,)))
    return tuple(t%m for t in out)


def marked_pair(W,swap,m):
    A=[[(0,0)]*16 for _ in range(3)]
    for i,j,k in product(range(4),repeat=3):
        x,y=i%2,i//2
        a,b=j%2,j//2
        u,v=k%2,k//2
        # i,k external. j gives the two internal bits.
        edges=[(x+2*y,a+2*b),(a+2*b,u+2*v)] if not swap else [
            (x+2*b,a+2*v),(a+2*y,u+2*b)]
        d=sum(r!=s for r,s in edges)
        t=mul(*(W[4*r+s] for r,s in edges),m)
        A[d][4*i+k]=add(A[d][4*i+k],t,m)
    return A


def poly_mul(A,B,m):
    out=[[(0,0)]*16 for _ in range(len(A)+len(B)-1)]
    for j,a in enumerate(A):
        for k,b in enumerate(B):
            out[j+k]=[add(x,y,m) for x,y in zip(out[j+k],mm(a,b,m))]
    return out


def sub(A,B,m):
    return [[((x-u)%m,(y-v)%m) for (x,y),(u,v) in zip(a,b)] for a,b in zip(A,B)]


def flatten(A):
    return [v for a in A for z in a for v in z]


def weighted(rows,coeff,m):
    return [sum(t*x for t,x in zip(coeff,col))%m for col in zip(*rows)]


def solve(rows,target,m):
    # Row generators, simultaneous coordinate permutation, no division by a
    # nonunit in the ring. All congruence solves use the actual pivot valuation.
    n=len(rows)
    R=[a[:] for a in rows]
    t=target[:]
    U=[[int(i==j) for j in range(n)] for i in range(n)]
    ans=[0]*n
    keep=[]
    vs=[]
    while R:
        best=min((v2(x),i,j) for i,row in enumerate(R)
                 for j,x in enumerate(row) if x) if any(map(any,R)) else None
        if best is None:
            break
        v,i,j=best
        vs.append(v)
        a=R.pop(i)
        u=U.pop(i)
        # Its own original index is among the original generators.
        index=next(k for k,x in enumerate(u) if x and k not in keep)
        keep.append(index)
        inv=pow(a[j]>>v,-1,m)
        assert t[j]%(1<<v)==0
        z=(t[j]>>v)*inv%m
        t=[(x-z*y)%m for x,y in zip(t,a)]
        ans=[(x+z*y)%m for x,y in zip(ans,u)]
        for r,w in enumerate(R):
            if w[j]:
                z=(w[j]>>v)*inv%m
                R[r]=[(x-z*y)%m for x,y in zip(w,a)]
                U[r]=[(x-z*y)%m for x,y in zip(U[r],u)]
    assert not any(t) and weighted(rows,ans,m)==target
    assert set(i for i,t in enumerate(ans) if t).issubset(keep)
    return ans,keep,vs


def word_test(W,m,gmax):
    A,B=[marked_pair(W,i,m) for i in range(2)]
    D=sub(A,B,m)
    assert not any(flatten(D[:1]))
    assert all((x%16==0 and y%16==0) for a in D for x,y in a)
    assert [((x+u)%32,(y+v)%32) for (x,y),(u,v) in zip(*D[1:])]==[(16*i,0) for i in I]
    ident=[[(x,0) for x in I]]
    rows=[('',ident)]
    target=ident
    out=[]
    for g in range(1,gmax+1):
        target=poly_mul(target,D,m)
        rows=[(w+str(i),poly_mul(R,K,m)) for w,R in rows for i,K in enumerate((A,B))]
        coeff,keep,vs=solve([flatten(a) for _,a in rows],flatten(target),m)
        words=[(w,c) for (w,_),c in zip(rows,coeff) if c]
        assert not any(flatten(target[:g]))
        assert [tuple(sum(z)% (2<<(4*g)) for z in zip(*col)) for col in zip(*target)]==[
            (i<<(4*g),0) for i in I]
        if g<=5:
            full=[ident]
            for _ in range(g):
                full=[poly_mul(a,b,m) for a in full for b in (A,B)]
            assert weighted([flatten(a) for a in full],
                            [(-1)**i.bit_count() for i in range(2**g)],m)==flatten(target)
        rows=[rows[i] for i in keep]
        out.append(dict(g=g,retained=len(keep),queries=len(words),pivots=vs,
                        coeff=words if g==gmax else None))
    return dict(tables=[A,B],difference=D,steps=out)


def certificate(C):
    m=2**19
    qs=list(permutations(range(4)))
    V=[physical(q,C,m) for q in qs]
    assert all(all((x-y)%4==0 for x,y in zip(T,I)) for T in V)
    c,p=filter_basis([imul(T,invert(V[0],m),m) for T in V[1:]],19)
    masks=[sum(((x-y)>>18&1)<<j for j,(x,y) in enumerate(zip(p[18,i][1:],I[1:])))
           for i in range(15)]
    assert all(x.bit_length()==i+1 for i,x in enumerate(masks))
    targets=[]
    for i in range(16):
        t=[(1<<18)*int(j==i) for j in range(16)]
        z,_,vs=solve([list(a) for a in V],t,m)
        targets.append(z)
    assert vs[-1]<=18
    return dict(permutations=qs,matrices=V,levels=c[-1],masks=[hex(x) for x in masks],
                span=vs,unit_weights=targets)


def main():
    C,J=matrices()
    m=2**56
    W=transform(C,4,m)
    G=[physical(q,C,4*m) for q in [(0,1),(1,0)]]
    D=[(x-y)%m for x,y in zip(*G)]
    assert [x%32 for x in D]==[16*int(i+j==3) for i,j in product(range(4),repeat=2)]
    for s in (0,1):
        R=marked_pair(W,s,m)
        assert [tuple(sum(z)%m for z in zip(*col)) for col in zip(*R)]==transform(G[s],4,m)
    cert=certificate(C)
    word=word_test(W,m,10)
    print(cert['masks'],cert['span'])
    print([(x['g'],x['retained'],x['queries']) for x in word['steps']])
    files=[Path(__file__).resolve(),ROOT/'experiments/two_track_band.py',
           ROOT/'experiments/two_track_dense.py',ROOT/'results/kernel_two_cycles.json']
    return dict(modulus=m,physical_pair=G,word=word,certificate=cert,
                hashes={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/change_filter.json').write_text(json.dumps(main(),indent=2)+'\n',encoding='utf8')
