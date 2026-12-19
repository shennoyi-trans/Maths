"""Full shared-row Cauchy deformation on capped reads. Rational coefficient checks."""
from expanding_truth import CAP, TRI, insert, table, hist, plus, mul, ROOT, trim
from joint_scalar import channel
from fractions import Fraction as F
from math import prod
from functools import lru_cache
from itertools import product
from hashlib import sha256
from pathlib import Path
import json

EIGHT=((1,0,3,2,5,6,7,4),(2,3,1,4,6,7,0,5))
SEVEN=((1,2,3,0,5,6,4),(2,3,4,1,6,0,5))
TYPES=(CAP,EIGHT,None,SEVEN)
# The outgoing word y_j appears once as a column, the incoming bit is x_j.
def value(a,z):
    return sum(v*z**i for i,v in enumerate(a))


@lru_cache(None)
def responses(cell,z):
    if cell is None:
        return [[1,0],[0,1]]
    return [[value(w,z) for w in row] for row in table(*cell)]


def pair(cell,z):
    if cell==SEVEN:
        return (1,1),(6+9*z+z*z,6+11*z+7*z*z)
    if cell==CAP:
        return (1,1),(2+z,2+3*z)
    assert cell==EIGHT
    return (5+3*z,5+4*z),(2+z,2+3*z)


def matrix(L,T):
    return channel(L,T,0)


def row(a,b,f,z):
    # physical literals (!a,b,y), affine extension in y only
    return (1-f)*[0,1,1][1-a+b]+f*[1,1,z][1-a+b]


def small(p,cells,L,T,z):
    n=len(p)
    V=[responses(cell,z) for cell in cells]
    W=matrix(L,T)
    out=0
    for y in product(range(2),repeat=n):
        f=[sum(W[i%L][k]*y[p[i-i%L+k]] for k in range(L)) for i in range(n)]
        for x in product(range(2),repeat=n):
            out+=prod(V[i][y[i]][x[i]]*row(x[i],x[(i+1)%n],f[i],z) for i in range(n))
    return out


def mm(A,B):
    return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def compressed(p,cells,L,T,z):
    n=len(p)
    W=matrix(L,T)
    bad=[j for j,c in enumerate(cells) if c is None]
    out=0
    for flags in product(range(2),repeat=len(bad)):
        fixed=dict(zip(bad,flags))
        g=[]; h=[]
        for i,c in enumerate(cells):
            a,b=pair(c,z) if c else ([int(fixed[i]==k) for k in range(2)],)*2
            g.append(a);h.append(b)
        R=[[1,0],[0,1]]
        for start in range(0,n,L):
            S=[[0,0],[0,0]]
            for y in product(range(2),repeat=L):
                a=prod(g[p[start+k]][y[k]] for k in range(L))
                if not a:
                    continue
                U=[[a,0],[0,a]]
                for j in range(L):
                    f=sum(w*b for w,b in zip(W[j],y))
                    U=mm(U,[[h[start+j][x]*row(x,t,f,z) for t in range(2)] for x in range(2)])
                S=[[b+c for b,c in zip(u,v)] for u,v in zip(S,U)]
            R=mm(R,S)
        out+=R[0][0]+R[1][1]
    return out


def restore(seq):
    # Newton interpolation at consecutive integer points
    a=[0]
    w=[1]
    while seq:
        a=plus(a,[x*seq[0] for x in w])
        w=[F(x,len(w)) for x in mul(w,[-(len(w)-1),1])]
        seq=[c-b for b,c in zip(seq,seq[1:])]
    return trim(a)


def main():
    assert table(*SEVEN)==[[[6,9,1],[6,11,7]]]*2
    assert table(*EIGHT)==[[mul(a,b)+[0] for b in ([2,1],[2,3])] for a in ([5,3],[5,4])]
    q=(1,2,3,0)
    cases=[]
    for cells in [(CAP,CAP,EIGHT,EIGHT),(CAP,EIGHT,None,EIGHT),(CAP,None,None,None),
                  (SEVEN,CAP,EIGHT,CAP)]:
        for p in [(2,3,0,1),(3,0,1,2)]:
            D=4*3
            Z=4+sum(len(c[0])//3+1 for c in cells if c)
            tests=[]
            for z in range(Z+1):
                vals=[]
                for t in range(D+1):
                    a=small(p,cells,2,t,z)
                    b=compressed(p,cells,2,t,z)
                    assert a==b
                    vals.append(a)
                v=restore(vals)
                assert all(value(v,i)==x for i,x in enumerate(vals))
                tests.append(v+[0]*(D+1-len(v)))
            coeff=[restore(list(r)) for r in zip(*tests)]
            assert all([value(a,z) for a in coeff]==w for z,w in enumerate(tests))
            if cells.count(None)==3:
                full=hist(*insert(p,q,[(p.index(0),0,[CAP])]))
                assert trim(full)==coeff[0]
            cases.append(dict(p=p,cells=[TYPES.index(c) for c in cells],Z=Z,D=D,
                              total=str(value(coeff[0],1)),T5_z2=str(compressed(p,cells,2,5,2)),
                              coeff_by_T=[[str(v) for v in a] for a in coeff]))
    assert cases[0]['T5_z2']!=cases[1]['T5_z2']
    assert [int(a['total']) for a in cases[-2:]]==[1564768,1566576]
    # independent packet with every row depending on the same four sources
    tests=[]
    for b in (0,1,3):
        for L in (4,):
            for z in (1,2,-1):
                p=(2,3,0,1)
                cells=(EIGHT,CAP,EIGHT,CAP)
                t=1+2*L*b
                x=small(p,cells,L,t,z)
                assert x==compressed(p,cells,L,t,z)
                tests.append([L,t,z,str(x)])
    print([(a['total'],a['T5_z2']) for a in cases])
    record=dict(cases=cases,extra=tests,sha256={n:sha256((Path(__file__).parent/n).read_bytes()).hexdigest()
                    for n in ('dense_caps.py','expanding_truth.py','joint_scalar.py')})
    (ROOT/'results/dense_caps.json').write_text(json.dumps(record,indent=1)+'\n',encoding='utf8')


if __name__=='__main__':
    assert __debug__
    main()
