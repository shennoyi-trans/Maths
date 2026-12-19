"""Open polynomial path span over F2. The variables z and w are independent."""
from itertools import permutations
from pathlib import Path
from hashlib import sha256
import json

ROOT=Path(__file__).resolve().parents[1]
# Slots 0..3 for diagonal, 4 for 00->11, 5 for 11->00.
# A polynomial is encoded as a bit string, bit i+stride*j for z^i w^j.
def extend(row,side,s):
    a,b,c,d,e,f=row
    if side==0:
        return (a^(e<<1), b, c, d^(d<<s)^(f<<1), (a<<1)^e^(e<<s), f^(d<<1))
    return (a,b^(f<<1),c^(e<<1),d^(d<<s),e^(c<<1),f^(b<<1))


def direct(q,s):
    ans=[0]*6
    for t in range(1<<len(q)):
        for e in range(4):
            x,y=e&1,e>>1
            p=r=0
            for i in range(len(q)):
                p|=x<<i
                x^=(t>>i)&1
            for i in q:
                r|=y<<i
                y^=(t>>i)&1
            if t&(r^p):
                continue
            if t.bit_count()%2:
                assert e in (0,3)
            j=e if t.bit_count()%2==0 else (4+e//3)
            cnt=(p&r&~t).bit_count()
            for b in range(cnt+1):
                if not (b&~cnt):
                    ans[j]^=1<<(t.bit_count()+s*b)
    return tuple(ans)


def reduce_row(p,v,u):
    while any(v):
        k=max((a.bit_length(),i) for i,a in enumerate(v))
        if k not in p:
            return k,v,u
        w,z=p[k]
        v=tuple(x^y for x,y in zip(v,w))
        u^=z
    return None,v,u


def span(n):
    s=n+1
    basis=[]
    dims=[]
    for i in range(4,n+1):
        p={}
        if i==4:
            cand=[(q,direct(q,s)) for q in permutations(range(4))]
        else:
            cand=[(q+(i-1,) if not bit else (i-1,)+q,extend(v,bit,s))
                  for q,v in basis for bit in range(2)]
        basis=[]
        for q,v in cand:
            k,w,u=reduce_row(p,v,1<<len(basis))
            if k:
                p[k]=w,u
                basis.append((q,v))
        dims.append(len(basis))
    def solve(f,h):
        # z^f w^h I
        x=1<<(f+s*h)
        k,v,u=reduce_row(p,(x,x,x,x,0,0),0)
        if k:
            return None
        return [i for i in range(len(basis)) if u>>i&1]
    return dims,basis,solve


def replay(q):
    # Independent check via ordinary four-by-four composition with partial
    # transpose on blue. Coefficients stored as sets of exponent pairs.
    end=len(q)
    sides=[]
    while end>4:
        assert end-1 in (q[0],q[-1])
        side=q[0]==end-1
        q=q[1:] if side else q[:-1]
        sides.append(side)
        end-=1
    W=[set() for _ in range(16)]
    for i,v in zip((0,5,10,15,3,12),direct(q,5)):
        W[i]={(a,b) for a in range(5) for b in range(5) if v>>(a+5*b)&1}
    def flip(M):
        return [M[4*((i&1)+(j&2))+(j&1)+(i&2)] for i in range(4) for j in range(4)]
    U=[set() for _ in range(16)]
    for i in (0,5,10,15):
        U[i].add((0,0))
    for i in (3,12):
        U[i].add((1,0))
    U[15].add((0,1))
    for side in reversed(sides):
        A,B=(flip(W),flip(U)) if side else (W,U)
        M=[set() for _ in range(16)]
        for h,terms in enumerate(B):
            for a,b in terms:
                for i in range(4):
                    M[4*i+h%4]^={(x+a,y+b) for x,y in A[4*i+h//4]}
        W=flip(M) if side else M
    return W


def proof():
    dims,basis,solve=span(30)
    checks=0
    for q in permutations(range(5)):
        for side in (0,1):
            r=(5,)+q if side else q+(5,)
            assert direct(r,7)==extend(direct(q,7),side,7)
            checks+=1
    cert={}
    for j in (2,3):
        f=10-2*j
        ids=solve(f,j)
        assert ids
        rows=[basis[i][0] for i in ids]
        W=[set() for _ in range(16)]
        for q in rows:
            assert sorted(q)==list(range(30))
            R=replay(q)
            for i in range(16):
                W[i]^=R[i]
        assert W==[{(f,j)} if i%5==0 else set() for i in range(16)]
        print(j,len(rows),flush=True)
        cert[j]=dict(z=f,w=j,orders=rows)
    return dict(dims=dims,checks=checks,certificates=cert,
                sha256=sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/collision_paths.json').write_text(json.dumps(proof())+'\n',encoding='utf8')
