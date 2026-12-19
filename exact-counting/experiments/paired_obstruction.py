"""Quartic resultant certificates for the single-index principal-minor test."""
from itertools import combinations
from pathlib import Path
from functools import reduce
from hashlib import sha256
import json
from signed_central import paired,determinant,ROOT
from parity_layer import fm
from paired_minors import reduce_matrix
from alternating_minors import minors


def binary(q,T,x,border):
    n=len(q)
    if border:
        bits=minors(q,sum(1<<i for i in T))
        return reduce(lambda z,i:fm(z,x)^int(i),bin(bits)[2:],0)
    A=[[0]*(2*n) for _ in range(2*n)]
    for i in range(n):
        A[i][i]=A[n+i][n+i]=int(i not in T)
        for j in range(n):
            A[i][n+j]=x*int(i<j)
            A[n+j][i]=int(q.index(i)<q.index(j))
    return reduce_matrix(A)[0]


def certificate(q,field=7,border=False):
    x=1 if field==7 else 3
    I=(1,2,3,4)
    C={T:paired(q,T,x)%7 if field==7 else binary(q,T,x,border)
       for r in range(4) for T in combinations(I,r)}
    def mul(*args):
        return reduce((lambda a,b:a*b%7) if field==7 else fm,args,1)
    def add(*args):
        return sum(args)%7 if field==7 else reduce(lambda a,b:a^b,args,0)
    def neg(x):
        return -x%7 if field==7 else x
    c=C[()]
    a={i:C[i,] for i in I}
    p={(i,j):add(mul(a[i],a[j]),neg(mul(c,C[i,j]))) for i,j in combinations(I,2)}
    t={}
    for i,j,k in combinations(I,3):
        u=add(mul(C[i,j,k],c,c),neg(mul(a[i],a[j],a[k])),
              mul(p[i,j],a[k]),mul(p[i,k],a[j]),mul(p[j,k],a[i]))
        v=mul(p[i,j],p[j,k],p[i,k])
        t[i,j,k]=(u,v)
    def pair(left,right,d):
        a,b=left
        e,f=right
        h=mul(b,f,d,d)
        return [1,neg(mul(a,e,d)),
                mul(add(mul(a,a,f),mul(e,e,b),neg(mul(add(1,1),b,f))),d,d),
                neg(mul(a,e,d,h)),mul(h,h)]
    X=pair(t[1,2,3],t[1,3,4],p[2,4])
    Y=pair(t[1,2,4],t[2,3,4],p[1,3])
    M=[[0]*s+a+[0]*(3-s) for a in [X,Y] for s in range(4)]
    z=determinant(M)%7 if field==7 else reduce_matrix(M)[0]
    return dict(q=q,field=field,border=border,x=x,C=list(C.values()),
                pairs=list(p.values()),triangles=list(t.values()),X=X,Y=Y,resultant=z)


def main():
    cases=[certificate((0,1,3,4,2,5)),certificate((0,6,1,4,2,3,5),8)]
    from random import Random
    rng=Random(1906)
    for _ in range(100):
        q=tuple(rng.sample(range(8),8))
        case=certificate(q,8,True)
        if case['resultant'] and case['C'][0]:
            cases.append(case)
            break
    assert len(cases)==3 and all(t['C'][0] and t['resultant'] for t in cases)
    print(cases)
    files=[Path(__file__).resolve()]+[ROOT/'experiments'/f for f in
        ['alternating_minors.py','signed_central.py','paired_minors.py','parity_layer.py']]
    return dict(cases=cases,hashes={f.name:sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/paired_obstruction.json').write_text(json.dumps(main(),indent=1)+'\n',encoding='utf8')
