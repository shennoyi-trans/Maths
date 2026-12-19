"""All support sizes in a single precision band, with exact Eisenstein arithmetic."""
from itertools import combinations, permutations, product
from hashlib import sha256
from pathlib import Path
import json
from two_track_dense import ROOT, block, exact_mul, I, V

H=(1,1,1,1,1,-1,1,-1,1,1,-1,-1,1,-1,-1,1)
# Z[w]/(1+w+w^2)
def mul(x,y,m):
    a,b=x
    c,d=y
    return ((a*c-b*d)%m,(a*d+b*c-b*d)%m)


def add(x,y,m):
    return ((x[0]+y[0])%m,(x[1]+y[1])%m)


def kron(S,m):
    return [mul(S[2*(i>>1)+(j>>1)],S[2*(i&1)+(j&1)],m)
            for i,j in product(range(4),repeat=2)]


def mm(A,B,m):
    out=[]
    for i,j in product(range(4),repeat=2):
        z=(0,0)
        for k in range(4):
            z=add(z,mul(A[4*i+k],B[4*k+j],m),m)
        out.append(z)
    return out


def transform(T,k,m):
    t=exact_mul(exact_mul(H,T),H)
    assert all(x%k==0 for x in t)
    Y=[(x//k%m,0) for x in t]
    S=kron([(1,0),(1,0),(0,-1),(1,1)],m)
    adj=kron([(1,1),(-1,0),(0,1),(1,0)],m)
    assert mm(adj,S,m)==[(-3*x%m,0) for x in I]
    return [mul((pow(-3,-1,m),0),x,m) for x in mm(adj,mm(Y,S,m),m)]


def band(q,W,L,h,chosen):
    m=1<<h
    n=len(q)
    blue=dict(zip(q,q[1:]+q[:1]))
    out=[(0,0)]*(n+1)
    counts=[0]*(n+1)
    # Deviations of a track are transitions where its bit changes.
    def runs(order,D):
        a=[0]*n
        for i,j in zip(order,order[1:]):
            a[j]=a[i]^(i in D)
        assert a[order[-1]]==(order[-1] in D)
        return a
    for j in range(min(n+1,h)):
        for T in combinations(range(n),j):
            for tag in product((1,2,3),repeat=j):
                red_changes={i for i,t in zip(T,tag) if t&1}
                blue_changes={i for i,t in zip(T,tag) if t&2}
                if len(red_changes)%2 or len(blue_changes)%2:
                    continue
                x=runs(list(range(n)),red_changes)
                y=runs(q,blue_changes)
                for start in range(4):
                    counts[j]+=1
                    states=[start^(a+2*b) for a,b in zip(x,y)]
                    poly=[(1,0)]
                    for i,r in enumerate(states):
                        c=(states[(i+1)%n]&1)+(states[blue[i]]&2)
                        a=W[4*r+c]
                        b=L[4*r+c] if chosen>>i&1 else (0,0)
                        t=[(0,0)]*(len(poly)+1)
                        for l,z in enumerate(poly):
                            t[l]=add(t[l],mul(z,a,m),m)
                            t[l+1]=add(t[l+1],mul(z,b,m),m)
                        poly=t
                    out=[add(x,y,m) for x,y in zip(out,poly)]
    assert all(not z[1] for z in out)
    return [z[0] for z in out],counts


def matrices():
    A,B=[block(q) for q in [(0,3,4,2,1),(1,2,4,3,0)]]
    C,D=exact_mul(A,B),exact_mul(B,A)
    return C,tuple(x-y for x,y in zip(C,D))


def checks():
    path=ROOT/'results/two_track_dense.json'
    prev=json.loads(path.read_text())['switch']['mixed']
    C,J=matrices()
    h=8
    W=transform(C,4,1<<h)
    L=transform(J,256,1<<h)
    assert all((x%4,y%4)==(a,0) for (x,y),a in zip(W,I))
    assert [(x%4,y%4) for x,y in L[::5]]==[(1,2),(0,0),(0,0),(3,2)]
    assert all(not (x%2 or y%2) for i,(x,y) in enumerate(L) if i%5)
    trials=[]
    for record in prev['cases']:
        q=record['q']
        n=len(q)
        for chosen in sorted({0,(1<<n)-1,1,(1<<n)-2,0x55&((1<<n)-1)}):
            direct=[0]*(n+1)
            for mask,t in enumerate(record['differences']):
                if not mask&~chosen:
                    j=mask.bit_count()
                    direct[j]=(direct[j]+(t>>(6*j)))%256
            for r in (2,3,5,8):
                z,count=band(q,W,L,r,chosen)
                assert z==[x%(1<<r) for x in direct]
            trials.append([q,chosen,direct])
    large=[]
    for n in (10,16,25):
        q=list(range(0,n,2))+list(range(1,n,2))
        z,count=band(q,W,L,3,(1<<n)-1)
        assert z[0]%4==0
        from math import comb
        assert all(z[k]%4==(2*comb(n,k) if k%2==0 else 0)%4 for k in range(1,n+1))
        large.append([q,z,count])
    return dict(W=W,L=L,trials=trials,large=large,
                hashes={str(f.relative_to(ROOT)):sha256(f.read_bytes()).hexdigest()
                        for f in [path,Path(__file__).resolve(),ROOT/'experiments/two_track_dense.py']})


if __name__=='__main__':
    assert __debug__
    data=checks()
    print(len(data['trials']),data['large'][-1])
    (ROOT/'results/two_track_band.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
