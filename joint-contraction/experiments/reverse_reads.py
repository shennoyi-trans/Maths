"""Readers first. Exact rational checks for the full catalogue, Python + NumPy."""
from fractions import Fraction as Fr
from math import gcd
from collections import Counter
from hashlib import sha256
import json
import numpy as np
from closed_reads import ROOT, gate, labels, transfer, determinants, rank


def det(P):
    return P[...,0,0]*P[...,1,1]-P[...,0,1]*P[...,1,0]


def adj(P):
    return P[...,::-1,::-1].swapaxes(-1,-2)*np.array([[1,-1],[-1,1]])


def line(v):
    x,y=map(int,v)
    g=gcd(x,y)*(1 if x>0 or (x==0 and y>0) else -1)
    return x//g,y//g


V=np.array([gate(*k) for k in labels],dtype=np.int64)
assert V.min()>=0 and V.max()<=16
full=determinants(V)!=0
S=transfer(V[full],True)
Y=S.reshape(-1,2,2,2,2)
A=Y[:,:,:,0,:]
p=Y[:,:,:,1,0]
H=p.transpose(0,2,1)
f=det(H)
D=A[:,:,:,0]-A[:,:,:,1]
assert (Y[:,:,:,1,1]==p).all() and p.min()>0 and A.min()>=0 and S.max()<=32
assert (f!=0).all() and (det(D)!=0).all()
assert (determinants(transfer(V[full],False))!=0).all()
U=adj(H)[:,None]@A
T=[Fr(1,4),Fr(1,2),Fr(1),Fr(2)]
d=(1,-1)
qs={t:set() for t in T}
ranks=[rank(r.tolist()) for r in S]
assert Counter(ranks)=={2:16,3:1586}
for i,k in enumerate(ranks):
    if k==2:
        h=det(A[i])
        assert (h!=0).all()
        q=[Fr(int(x),int(h[0])) for x in adj(A[i,0])@p[i,0]]
        assert all(list(B@np.array(q,dtype=object))==list(z) for B,z in zip(A[i],p[i]))
        qs[sum(q)].add(line(adj(A[i,0])@p[i,0]))
assert [qs[t] for t in T]==[{(3,-4),(4,-3)},{(1,-2),(2,-1)},{(1,1)},{(1,1)}]
ratios=sorted({Fr(int(b),int(a)) for a,b in p.sum(2)})
assert len(ratios)==52
def factors():
    for r in ratios:
        M=r.denominator*A+r.numerator*p[:,:,:,None]
        assert (det(M)!=0).any(1).all()
        yield M


def rows(t):
    a,b=t.numerator,t.denominator
    Q=a*U[:,0,0]-b*U[:,0,1]
    Z=a*U[:,1,0]-b*U[:,1,1]
    W=b*Q+a*Z
    assert Q.any(1).all() and W.any(1).all()
    assert ((Q[:,0]!=Q[:,1])|(Z[:,0]!=Z[:,1])).all()
    return Q,Z,W


def candidates(t,case):
    if case=='Q':
        Q,Z,W=rows(t)
        tests=W[Q[:,0]==Q[:,1]]
    else:
        Q,Z,_=rows(Fr(0))
        W=t.denominator*Q+t.numerator*Z
        tests=Q[W[:,0]==W[:,1]]
    pairs=set()
    for L in {line(z) for z in tests}:
        assert L[0]!=L[1]
        for (a,b),(c,e) in zip(p.sum(2),p@np.array(L)):
            if c:
                pairs.add((Fr(int(b),int(a)),Fr(int(e),int(c))))
            else:
                assert e
    return sorted(pairs)


J=np.einsum('iayx,iaj->ixyj',A,adj(H))
tr=J[:,:,0,0]+J[:,:,1,1]
slope=tr[:,0]-tr[:,1]


def scan(t,case):
    found=set()
    exact=0
    pairs=candidates(t,case)
    for r,a in pairs:
        assert r!=a and max(abs((a+r).numerator),(a+r).denominator)<10**9
        C=J*r.denominator+(r.numerator*f)[:,None,None,None]*np.eye(2,dtype=np.int64)
        h=-((a+r).numerator*f+tr[:,1]*(a+r).denominator)
        k=slope*(a+r).denominator
        assert not ((k==0)&(h==0)).any()
        P=(C[:,0]*(h%1009)[:,None,None]+C[:,1]*((k-h)%1009)[:,None,None])%1009
        for i in np.flatnonzero((det(P)%1009==0)&(k!=0)):
            Z=C[i,0].astype(object)*int(h[i])+C[i,1].astype(object)*int(k[i]-h[i])
            if det(Z):
                continue
            exact+=1
            x=line(Z[:,0] if Z[:,0].any() else Z[:,1])
            l=Z[0] if Z[0].any() else Z[1]
            n=line([l[1],-l[0]])
            if case=='D':
                x,n=n,x
            if n[0]*n[1]>=0 or (t<1 and x[0]*x[1]>=0):
                continue
            found.add((x,n))
    return dict(ratios=len(pairs),singular=exact,lines=sorted(found))


def check(t,case):
    rec=scan(t,case)
    hits=[]
    for x,n in rec['lines']:
        assert n!=d or x not in qs[t],(case,t,x,n)
        assert max(map(abs,x+n))<10**5
        for M in factors():
            a,b=M@np.array(n),M@np.array(x)
            mask=(det(a)==0)&((a[:,:,0]*a[:,:,1]<0).any(1))&(det(b)==0)
            if t<1:
                mask&=(b[:,:,0]*b[:,:,1]<0).any(1)
            for i in np.flatnonzero(mask):
                hits.append((x,n,int(i)))
    print(case,t,rec['ratios'],rec['singular'],len(rec['lines']),len(hits),hits[:3],flush=True)
    assert not hits
    return rec


def suffix():
    frontier={(d,q) for t in T for q in qs[t]}
    edges=[]
    for depth in range(2):
        seen=set()
        for r,M in zip(ratios,factors()):
            X=M[:,1]@adj(M[:,0])
            def ok(v):
                a=X@v
                return a[:,0]*v[1]==a[:,1]*v[0]
            for n,z in sorted(frontier):
                assert max(map(abs,n+z))<=20
                for i in np.flatnonzero(ok(n)&ok(z)):
                    C=M[i,0] if det(M[i,0]) else M[i,1]
                    a,b=line(adj(C)@n),line(adj(C)@z)
                    assert depth==0 and z==(1,1)
                    seen.add((a,b))
                    edges.append((int(i),r,a,b))
        frontier=seen
        assert len(seen)==[18,0][depth]
    assert len(edges)==22
    return edges


def cross(edges):
    total=0
    hits=[]
    for i,r,n,z in edges:
        second=np.flatnonzero(p.sum(2)[:,1]*r.denominator==p.sum(2)[:,0]*r.numerator)
        for t in T[2:]:
            Q,Z,W=rows(t)
            L,R,_=rows(Fr(0))
            for j in second:
                def resp(v,Q,Z):
                    a,b=(Q@H[j]).T
                    c,e=(Z@H[j]).T
                    x,y=A[i]@v,p[i]*sum(v)
                    q=a[:,None,None]*x+b[:,None,None]*y
                    h=c[:,None,None]*x+e[:,None,None]*y
                    return (2*t.denominator*q+t.numerator*h.sum(2,keepdims=True)).reshape(len(A),4)
                u,v=resp(n,L,R),resp(z,Q,Z)
                total+=len(u)
                assert max(abs(u).max(),abs(v).max())<10**9
                ok=np.ones(len(u),dtype=bool)
                for a in range(4):
                    for b in range(a):
                        ok&=u[:,a]*v[:,b]==u[:,b]*v[:,a]
                for m in np.flatnonzero(ok):
                    hits.append((i,r,n,z,t,int(j),int(m),u[m].tolist(),v[m].tolist()))
    assert total==2050560 and not hits
    return total


def direct(edges):
    """Raw physical matrices, no row changes. First reader supplies two tests."""
    from itertools import product,permutations
    from random import Random
    rng=Random(4483)
    def sample():
        return rng.randrange(len(A))
    special=[i for i,k in enumerate(ranks) if k==2]
    records=[]
    def trial(R,E,pi):
        k=len(R)
        # pi maps exporter positions to reader positions
        words=list(product(range(2),repeat=k))
        def mul(seq):
            Z=np.eye(2,dtype=object)
            for j,a,z in seq:
                Z=Z@Y[j,a,:,z,:]
            return Z
        left={(c,w):mul(zip(R,w,[c]+[1]*(k-1))) for c in range(2) for w in words}
        table=[]
        for a in words:
            right={w:mul(zip(E,a,[w[j] for j in pi])) for w in words}
            for c,x,y in product(range(2),repeat=3):
                T0=sum(np.outer(left[c,w][:,x],right[w][y,:]) for w in words)
                table.append(T0.reshape(-1).tolist())
            if rank(table)==4:
                break
        assert rank(table)==4
        records.append(dict(readers=R,exporters=E,pi=pi,rows=len(table)))
    for k in range(2,6):
        for pi in permutations(range(k)):
            E=[sample() for _ in pi]
            E[pi.index(0)]=rng.choice(special)
            trial([sample() for _ in pi],E,pi)
    for i,r,n,z in edges:
        second=np.flatnonzero(p.sum(2)[:,1]*r.denominator==p.sum(2)[:,0]*r.numerator)
        trial([sample(),int(rng.choice(second))],[171,i],(0,1))
    return records


if __name__=='__main__':
    records={case+str(t):check(t,case) for case in ['D','Q'] for t in T}
    edges=suffix()
    out=dict(sieve=records,steps=[(i,str(r),a,b) for i,r,a,b in edges],
             crossed=cross(edges),raw=direct(edges),
             catalogue=[u for u,keep in zip(labels,full) if keep])
    files=['reverse_reads','closed_reads','ring_response','cycle_pins','joint_scalar','one_switch']
    out['sources']={f:sha256((ROOT/'experiments'/(f+'.py')).read_bytes()).hexdigest() for f in files}
    (ROOT/'results/reverse_reads.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print('crossed',out['crossed'],'direct',len(out['raw']))
