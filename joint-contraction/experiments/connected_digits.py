"""Exact connected logarithm and interpolation, checked against signed full blocks."""
from cycle_digits import ROOT,W,M,whole,bits,nbr,inc,common,exact,touching,n
from itertools import product
from math import prod,comb
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from collections import Counter
import json


def run(a,b,p):
    assert all((r&a).bit_count()%2==0 for r in inc)
    X=5*p
    Y=10*p
    def mul(A,B):
        c=Counter()
        for (i,j),x in A.items():
            for (k,l),y in B.items():
                if i+k<X and j+l<=Y:
                    c[i+k,j+l]+=x*y
        return {k:v for k,v in c.items() if v}
    def series(P,log):
        c=Counter() if log else Counter({(0,0):1})
        x={(0,0):1}
        den=1
        for h in range(1,X):
            x=mul(x,P)
            if not x:
                break
            den*=h
            for k,v in x.items():
                c[k]+=v*Q((-1)**(h+1),h) if log else v*Q(1,den)
        return {k:v for k,v in c.items() if v}
    # Omit fixed singletons where all representatives are occupied.
    cells=M+[1<<v for v in bits(whole&~touching(a)&~(M[0]|M[1]))]
    N=len(cells)
    graph=[sum(1<<j for j,m in enumerate(cells) if any(nbr[v]&m for v in bits(t))) for t in cells]
    def reach(A):
        return A|sum(1<<j for j,r in enumerate(graph) if r&A)
    def conn(A):
        cur=A&-A
        while True:
            more=reach(reach(cur))&A
            if more==cur:
                return cur==A
            cur=more
    states=[]
    for m,w in zip(M,W):
        assert (b&w).bit_count()%2
        opts=[(0,1,0,0,1)]
        for i,y in enumerate((a,a^w)):
            ok=m&~touching(y)
            f=ok
            while f:
                h=f.bit_count()
                opts.append((f,(-1)**i,int(h>1),h*int(h>1),0))
                f=(f-1)&ok
        states.append(opts)
    for m in cells[2:]:
        states.append([(0,1,0,0,0),(0,1,0,0,1),(m,1,1,1,0)])
    ordinary=[sum(t*(-1)**int(f<(1<<n))*common(f,b) for f,t,d,j,z in states[i] if not d and not z)
              for i in range(2)]+[1]*(N-2)
    C=Counter()
    for config in product(*states):
        k=sum(x[2] for x in config)
        j=sum(x[3] for x in config)
        if k>=X or j>Y:
            continue
        F=sum(x[0] for x in config)
        A=sum(x[2]<<i for i,x in enumerate(config))
        r=sum(1 for x in config[:2] if x[0])
        e=sum((nbr[v]&F).bit_count() for v in bits(F))//2
        cost=2*F.bit_count()-e-2*r
        assert cost>=0
        z=sum(x[4] for x in config)
        v=(-1)**((F%(1<<n)).bit_count())*prod(x[1] for x in config)*common(F,b)*(1<<cost)
        C[A,j,z]+=v
    def evaluate(z):
        B=prod(z+x for x in ordinary)
        logvals=[]
        for mask in range(1<<N):
            R=Counter()
            for (A,j,l),v in C.items():
                if not A&~mask:
                    R[A.bit_count(),j]+=v*z**l
            assert R.pop((0,0))==B
            logvals.append(Counter(series({h:Q(v,B) for h,v in R.items() if v},True)))
        for i in range(N):
            for mask in range(1<<N):
                if mask>>i&1:
                    for k,v in logvals[mask^(1<<i)].items():
                        logvals[mask][k]-=v
        L=Counter()
        for mask,R in enumerate(logvals):
            if not conn(mask):
                assert not any(R.values())
            else:
                L.update(R)
        val=sum(series(L,False).values())*B
        assert val.denominator==1
        return int(val)
    start=5
    sample=[evaluate(z) for z in range(start,start+N+1)]
    v=sum(x*(-1)**i*comb(start+i-1,i)*comb(start+N,N-i) for i,x in enumerate(sample))
    v*=(-1)**(n+(a&b).bit_count())
    target=sum(exact(a^x,b) for x in (0,*W,W[0]^W[1]))
    assert target%16==0 and (v-target//16)%(1<<p)==0
    return dict(a=a,b=b,p=p,ordinary=ordinary,sample=sample,value=v,full=target//16,
                disconnected=sum(not conn(x) for x in range(1,1<<N)))


if __name__=='__main__':
    assert __debug__
    tests=[run(a,b,p) for a,b,p in product([11294552,90180288,90201280],
           [1|(1<<15),1|(1<<15)|(1<<28)|(1<<13)],[1,3])]
    print([(r['ordinary'][:2],r['value'],r['full'],r['disconnected']) for r in tests])
    res=dict(tests=tests,hashes={k:sha256((ROOT/'experiments'/(k+'.py')).read_bytes()).hexdigest()
                               for k in ('connected_digits','cycle_digits')})
    (ROOT/'results/connected_digits.json').write_text(json.dumps(res,indent=2)+'\n',encoding='utf8')
