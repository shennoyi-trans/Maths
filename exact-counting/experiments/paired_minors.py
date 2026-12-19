"""One inverse for all paired updates. Evaluate at a single field point
for finite tests, retaining the dummy by two independent specializations."""
from itertools import permutations,combinations
from hashlib import sha256
from pathlib import Path
import json
from alternating_minors import minors
from parity_layer import fm,ROOT


def reduce_matrix(M,inv=False):
    n=len(M)
    A=[r[:] + ([int(i==j) for j in range(n)] if inv else []) for i,r in enumerate(M)]
    v=1
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None:
            return 0,None
        A[i],A[j]=A[j],A[i]
        v=fm(v,A[i][i])
        d=next(x for x in range(1,8) if fm(x,A[i][i])==1)
        A[i]=[fm(d,x) for x in A[i]]
        for j in range(n):
            if i!=j and A[j][i]:
                A[j]=[a^fm(A[j][i],b) for a,b in zip(A[j],A[i])]
    return v,[r[n:] for r in A] if inv else None


def sparse(q,x,y):
    n=len(q)
    N=2*n+2
    D=[[0]*N for _ in range(N)]
    # Order is top n, top dummy, bottom n, bottom dummy.
    D[n][-1]=1
    for i in range(n):
        D[i][i]=1
        if i+1<n:
            D[i][i+1]=1
            D[i][n+2+i]=x
    for h,i in enumerate(q):
        row=D[n+1+i]
        row[n+1+i]=1
        if h:
            row[n+1+q[h-1]]=1
            row[q[h-1]]=1
        else:
            row[n]=1
        D[-1][i]=1
    D[-1][n]=y
    return D


def kernel(q,x,y):
    n=len(q)
    D=sparse(q,x,y)
    v,Q=reduce_matrix(D,True)
    if not v:
        return None
    cols=[[i]+([i-1] if i else []) for i in range(n)]
    for i in range(n):
        h=q.index(i)
        cols.append([n+1+i]+([n+1+q[h+1]] if h+1<n else []))
    idx=list(range(n))+list(range(n+1,2*n+1))
    K=[[int(i==j)^Q[idx[i]][c[0]]^(Q[idx[i]][c[1]] if len(c)>1 else 0)
        for j,c in enumerate(cols)] for i in range(2*n)]
    return v,K


def run():
    count=0
    example=None
    for n in range(2,6):
        for tail in permutations(range(1,n)):
            q=(0,)+tail
            for x in range(2,8):
                options=[]
                for y in range(1,8):
                    z=kernel(q,x,y)
                    if z:
                        options.append((y,*z))
                    if len(options)==2:
                        break
                if len(options)==2:
                    break
            assert len(options)==2
            if n==5:
                example=dict(q=q,x=x,data=options,first_sparse=sparse(q,x,options[0][0]))
            for j in range(n+1):
                for T in combinations(range(n),j):
                    idx=T+tuple(n+i for i in T)
                    vs=[]
                    for y,v,K in options:
                        z=reduce_matrix([[K[i][h] for h in idx] for i in idx])[0]
                        vs.append(fm(v,z))
                    y0,y1=[w[0] for w in options]
                    p=minors(q,sum(1<<i for i in T))
                    b=0
                    for i in reversed(range(p.bit_length())):
                        b=fm(b,x)^((p>>i)&1)
                    assert fm(y0^y1,b)==fm(y0,vs[1])^fm(y1,vs[0])
                    count+=1
    files=[Path(__file__).resolve(),ROOT/'experiments/alternating_minors.py',ROOT/'experiments/parity_layer.py']
    print(count)
    return dict(checks=count,example=example,hashes={f.name:sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/paired_minors.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
