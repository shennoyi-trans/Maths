"""Search for equal-length leading matrices using two choices of paired C."""
from change_filter import *


def rank_scan(h=11,n=11,p=1000003):
    # Split prime reducing omega to a primitive cube root. Good only for lower ranks.
    o=next(pow(x,(p-1)//3,p) for x in range(2,100) if pow(x,(p-1)//3,p)!=1)
    assert (o*o+o+1)%p==0
    import numpy as np
    W=transform(matrices()[0],4,p)
    T=[np.array([[x+o*y for x,y in a] for a in marked_pair(W,i,p)],dtype=np.int64).reshape(3,4,4)%p for i in range(2)]
    basis=np.zeros((1,h+1,4,4),dtype=np.int64)
    basis[0,0]=np.eye(4,dtype=np.int64)
    words=['']
    for j in range(n):
        A=np.zeros((2,len(basis),h+1,4,4),dtype=np.int64)
        for k in range(3):
            for i,b in enumerate(T):
                A[i,:,k:]+=basis[:,:h+1-k]@b[k]
        A=A.reshape(-1,(h+1)*16)%p
        tags=[w+str(i) for i in (0,1) for w in words]
        U=A.copy()
        piv=[]
        for k in range(A.shape[1]):
            z=len(piv)
            candidates=np.flatnonzero(U[z:,k])
            if not len(candidates):
                continue
            r=candidates[0]+z
            U[[z,r]]=U[[r,z]]
            A[[z,r]]=A[[r,z]]
            tags[z],tags[r]=tags[r],tags[z]
            U[z:,k:]=(U[z:,k:]-U[z:,k,None]*(U[z,k:]*pow(int(U[z,k]),-1,p)%p))%p
            piv.append(k)
        print(j+1,len(piv),[sum(k//16==d for k in piv) for d in range(h+1)],flush=True)
        words=tags[:len(piv)]
        basis=A[:len(piv)].reshape(-1,h+1,4,4)
    return words,piv


def inverse(x,m):
    a,b=x
    z=pow(a*a-a*b+b*b,-1,m)
    return ((a-b)*z%m,-b*z%m)


def word_rows(words,m):
    W=transform(matrices()[0],4,m)
    A,B=[marked_pair(W,i,m) for i in (0,1)]
    out=[]
    for w in words:
        T=[[(x,0) for x in I]]
        for s in w:
            T=poly_mul(T[:6],(A,B)[int(s)],m)[:6]
        out.append(sum(T,[]))
    return out


def losses(rows,h):
    # Diagonalize over the unramified quadratic extension. Complete
    # pivoting uses only the valuation of the smallest entry.
    n=len(rows)
    A=[r[:] for r in rows]
    m=1<<h
    V=[]
    for i in range(n):
        v,r,s=min((min(v2(x),v2(y)),r,s) for r in range(i,n)
                  for s,(x,y) in enumerate(A[r]) if s>=i)
        assert v<h
        V.append(v)
        A[i],A[r]=A[r],A[i]
        for row in A:
            row[i],row[s]=row[s],row[i]
        inv=inverse(tuple(x>>v for x in A[i][i]),m)
        for r in range(i+1,n):
            z=mul(tuple(-(x>>v) for x in A[r][i]),inv,m)
            for j in range(i,n):
                A[r][j]=add(A[r][j],mul(z,A[i][j],m),m)
            assert A[r][i]==(0,0)
    return V


def checks():
    tags,piv=rank_scan(5,7)
    assert len(tags)==56 and piv[24:]==list(range(64,96))
    A=word_rows(tags,1<<128)
    cert=[]
    for n in (40,56):
        profile=losses([[A[i][k] for k in piv[:n]] for i in range(n)],128)
        cert.append(profile)
        print(n,profile,flush=True)
    files=[Path(__file__).resolve(),ROOT/'experiments/change_filter.py',
           ROOT/'experiments/two_track_band.py',ROOT/'experiments/two_track_dense.py',
           ROOT/'results/kernel_two_cycles.json']
    return dict(words=tags,cols=piv,smith=cert,
                hashes={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/change_leading.json').write_text(json.dumps(checks(),indent=2)+'\n',encoding='utf8')
