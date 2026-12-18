"""Independent exact checks of the fixed, unscaled pole reduction."""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json
import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
T,z=sp.symbols('T z')


def binary(x,mod):
    a,b=sp.cancel(x).as_numer_denom()
    assert int(b)%2==1
    return int(a)*pow(int(b),-1,mod)%mod


def coeffs(f,n):
    p,q=map(lambda w:sp.Poly(w,z),sp.cancel(f).as_numer_denom())
    assert q.nth(0)
    out=[]
    for j in range(n):
        out.append((p.nth(j)-sum(out[h]*q.nth(j-h) for h in range(j)))/q.nth(0))
    return out


def kernel(x,y):
    return 1 if x==y else T/(T+x-y)


def probe_pair(d,n):
    # The 2n columns are a,b. Lower slots of p use a, upper slots
    # use b; in the opposite packet their roles are exchanged.
    P=0
    for bits in product((0,1),repeat=2*n):
        a,b=bits[:n],bits[n:]
        block=1
        for lo,hi in [(a,b),(b,a)]:
            for x in range(n):
                block*=sum(kernel(x,j)*lo[j]+kernel(x,d+j)*hi[j] for j in range(n))
        P+=block
    return sp.cancel(P)


def old(d,masks):
    # Three binary clauses on a triangle. Six matching equality ports
    # on the other side use their own two low-half packets of size three.
    # Variables on clause ports 0..5 occur as x,y,y,z,z,x.
    batches=[[0,1,2],[3,4,5],[0,2,4],[1,3,5]]
    # Common denominator of a three-slot packet per row.
    den=sp.Poly((T**2-1)*(T**2-4),T)
    numer=[[sp.Poly(sp.cancel(den.as_expr()*kernel(i,j)),T)
            for j in range(3)] for i in range(3)]
    G=sp.Poly(0,T)
    for X in product((0,1),repeat=6):
        V=[sum((numer[i][j] for j in range(3) if X[b[j]]),sp.Poly(0,T))
           for b in batches for i in range(3)]
        f=1
        for idx,neg in enumerate(masks):
            x,y=V[2*idx:2*idx+2]
            f*=den**2-(x if neg&1 else den-x)*(y if neg&2 else den-y)
        for i,j in [(6,11),(7,9),(8,10)]:
            x,y=V[i],V[j]
            f*=x*y+(den-x)*(den-y)
        G+=f
    count=sum(all((X[i]^int(bool(neg&1))) or (X[(i+1)%3]^int(bool(neg&2)))
                  for i,neg in enumerate(masks)) for X in product((0,1),repeat=3))
    result=sp.cancel(G.as_expr()/den.as_expr()**12)
    assert result.subs(T,0)==count and d>=3
    return result,count


def verify(d,p,masks,probes):
    G,count=old(d,masks)
    mod=1<<p
    out=[]
    true=coeffs(G.subs(T,d*(1+z)),p)
    assert all(binary(a,mod)%(1<<i)==0 for i,a in enumerate(true))
    for k,P in enumerate(probes,1):
        # Direct derivative of the regular numerator at the original T=d.
        raw=sp.cancel((T-d)**k*G*P/T)
        # Derivatives of a quotient via the Leibniz rule on den*raw=num.
        A,B=map(lambda s:sp.Poly(s,T),raw.as_numer_denom())
        deriv=[]
        for j in range(k):
            part=sum(sp.binomial(j,h)*B.diff((T,j-h)).eval(d)*deriv[h] for h in range(j))
            deriv.append((A.diff((T,j)).eval(d)-part)/B.eval(d))
        residue=deriv[-1]/sp.factorial(k-1)
        U=coeffs(z**k*P.subs(T,d*(1+z))/(1+z),k)
        assert U[0]==1
        v=(binary(residue,mod)-sum(o['b']*binary(U[k-1-i],mod)
                                   for i,o in enumerate(out)))%mod
        assert v==binary(true[k-1],mod)
        out.append(dict(k=k,residue=str(residue),u=[binary(a,mod) for a in U],b=v))
    recovered=sum((-1)**i*o['b'] for i,o in enumerate(out))%mod
    assert recovered==count
    return dict(masks=masks,p=p,d=d,expected=count,recovered=recovered,steps=out)


def inventory(r,a):
    d=1<<(a-1)
    labels=list(product(range(r),repeat=a))
    def ends(A,B,j):
        return (tuple((B if j>>i&1 else A)[i] for i in range(a)),
                tuple((A if j>>i&1 else B)[i] for i in range(a)))
    C=Counter()
    for A,B in product(labels,repeat=2):
        for j in range(2*d):
            x,y=ends(A,B,j)
            C[x,y]+=1
            C[ends(A,B,j^d)]+=1
            # Physical slot j in the first links to physical slot j xor d
            # in the opposite packet with the high-bit convention reversed.
            A1,B1=ends(A,B,d)
            assert ends(A1,B1,j^d)==(x,y)
    assert set(C.values())=={4*d} and len(C)==r**(2*a)
    return dict(r=r,a=a,probes=sum(C.values())//2,load=4*d)


if __name__=='__main__':
    d,p=4,4
    singleton=1+T/(T-d)
    pair=probe_pair(d,1)
    probes=[singleton,pair,sp.cancel(pair*singleton),probe_pair(d,2)]
    tests=[verify(d,p,m,probes) for m in [(0,0,0),(0,1,3),(1,1,1)]]
    src=Path(__file__).resolve()
    data=dict(status='exact derivative vs triangular recovery and separate label audit',
              tests=tests,inventory=[inventory(2,3),inventory(3,3),inventory(2,5)],
              sha256={src.relative_to(ROOT).as_posix():sha256(src.read_bytes()).hexdigest()})
    (ROOT/'results/fixed_pole_count.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    print([(c['expected'],[x['b'] for x in c['steps']]) for c in tests])
    print(data['inventory'])
