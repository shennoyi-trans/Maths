"""Verify signed stationary changes at the counting point and on dense packets."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
from math import prod, comb
from pathlib import Path
from random import Random
import json
from cycle_pins import cycles, trace, bit, direct_polynomial, MOD, subsets
from joint_scalar import channel, residue

ROOT=Path(__file__).resolve().parents[1]


def pairing(pi,q):
    w=[0]*len(pi)
    for orbit in cycles(pi):
        t=next((k for k,i in enumerate(orbit) if not q[i]),0)
        path=orbit[t:]+orbit[:t]
        free=False
        for i in path:
            if q[i] and free:
                w[i]=1
                free=False
            else:
                free=bool(q[i])
    return w


def residual(pi,q,w):
    return sum(abs(q[i]-w[i]-w[j]) for i,j in enumerate(pi))


def feasible(pi,tau,q,S,U):
    if S&U:
        return False
    return all(not bit(S,i) or not bit(S|U,j) or bit(S,j)==1-q[j]
               for i,j in enumerate(tau))


def cost(tau,q,S):
    return sum((bit(S,i)^bit(S,j))!=q[j] for i,j in enumerate(tau))


def support():
    summary=Counter()
    for n in range(3,6):
        Z=range(n)
        der=[p for p in permutations(Z) if all(i!=p[i] for i in Z)]
        for pi,tau in product(der,repeat=2):
            if any(x==y for x,y in zip(pi,tau)):
                continue
            summary['wirings']+=1
            for q in product(range(2),repeat=n):
                w=pairing(pi,q)
                J=residual(pi,q,w)
                assert J==sum(q)-2*sum(w)
                summary['wirings_times_signs']+=4**n
                summary['sign_patterns']+=1
                for S in range(1<<n):
                    K=cost(tau,q,S)
                    marked=sum(q[j]*(1-2*bit(S,j)) for j in Z)
                    err=sum(bit(S,i)*((bit(S,i)^bit(S,j))!=q[j]) for i,j in enumerate(tau))
                    assert K==marked+2*err
                    U=sum(bit(S,i)<<j for i,j in enumerate(pi))
                    summary['binary_tests']+=1
                    if not feasible(pi,tau,q,S,U):
                        continue
                    d=n-2*S.bit_count()
                    assert K<=J+2*d
                    if all(q):
                        assert d==K
                    summary['passing']+=1
                    summary['saturation']+=int(d==0)
                    summary['sharp_J_positive']+=int(K==J+2*d and J>0)
    return summary


def transfer(net,W,H,w):
    pi,tau,b,c,a=net
    n=len(pi)
    q=[0]*n
    for i,j in enumerate(tau):
        q[j]=a[j]^b[i]
    assert all(w[pi[i]]==w[j] for i in range(n) for j in range(n) if W[i][j])
    E=residual(pi,q,w)
    lam=max([0]+[w[j]+1-q[j] for j in range(n)])
    mu=max(0,-min(w))
    base=[(1-c[i]+(2*c[i]-1)*sum(x*y for x,y in zip(row,a)))%MOD for i,row in enumerate(W)]
    C=[[(2*c[i]-1)*v*(1-2*a[j]) for j,v in enumerate(row)] for i,row in enumerate(W)]
    def weight(S,U):
        return trace(tau,a,b,base,S,U)
    # A. Direct physical assignments.
    exact=0
    for X in range(1<<n):
        value=1
        for i,j in enumerate(tau):
            if bit(X,i)==a[i] and bit(X,j)==b[i]:
                f=1-c[i]+(2*c[i]-1)*sum(v*bit(X,k) for k,v in enumerate(W[i]))
                value=value*(1-f)%MOD
        exact+=value
    # B. Enumerate selected rows. Accumulate routings by their actual unions.
    layers=Counter()
    counts=Counter()
    for S in range(1<<n):
        coeff={0:1}
        for i in range(n):
            if not bit(S,i):
                continue
            dest=Counter()
            for U,v in coeff.items():
                for j,x in enumerate(C[i]):
                    if x:
                        dest[U|1<<j]+=x*v
            coeff=dest
        for U,y in coeff.items():
            v=y*weight(S,U)%MOD
            if not v:
                continue
            assert feasible(pi,tau,q,S,U)
            rho=S.bit_count()-U.bit_count()
            d=n-S.bit_count()-U.bit_count()
            K=cost(tau,q,S)
            assert K<=E+2*lam*d+2*mu*rho
            if all(q):
                assert K==d-rho
            layers[d,rho]+=v
            counts['nonzero']+=1
            counts['repeated']+=int(rho>0)
            counts['repeated_in_band']+=int(rho>0 and d<=H)
    assert (sum(layers.values())-exact)%MOD==0
    # C. Propagate on stationary cycles. Recover U from the defect positions.
    orbits=list(cycles(tau))
    band=Counter()
    limit=min(n,E+2*lam*H+2*mu*n)
    for k in range(limit+1):
        for errors in combinations(range(n),k):
            for starts in product((0,1),repeat=len(orbits)):
                S=0
                for orbit,x in zip(orbits,starts):
                    value=x
                    for i in orbit:
                        S|=value<<i
                        value^=q[tau[i]]^(i in errors)
                    if value!=x:
                        break
                else:
                    for d in range(H+1):
                        rho=2*S.bit_count()+d-n
                        if rho<0 or k>E+2*lam*d+2*mu*rho:
                            continue
                        for defects in combinations([j for j in range(n) if not bit(S,j)],d):
                            U=((1<<n)-1)^S^sum(1<<j for j in defects)
                            v=weight(S,U)
                            if not v:
                                continue
                            # Mobius extraction. One word for all rows, including repetitions.
                            y=sum((-1)**((U^B).bit_count())*prod(
                                sum(x*bit(B,j) for j,x in enumerate(row))
                                for i,row in enumerate(C) if bit(S,i))
                                for B in subsets(U))
                            band[d,rho]+=v*y
    for d,rho in set(band)|set(layers):
        if d<=H:
            assert (band[d,rho]-layers[d,rho])%MOD==0
    if all(W[i][j]==int(pi[i]==j) for i in range(n) for j in range(n)):
        assert [layers[n-2*i,0]%MOD for i in range(n//2+1)]==[v%MOD for v in direct_polynomial(net)]
    covered=coverage(net,W,H)
    assert covered=={(d,r):y%MOD for (d,r),y in layers.items() if abs(d-r)<=H and y%MOD}
    return dict(signs=q,weights=w,H=H,totals=counts,exact=exact%MOD,
                layers=[[d,r,v%MOD] for (d,r),v in sorted(layers.items()) if v%MOD])


def coverage(net,W,H):
    """Propagate the equalities of the stationary spin. Sum all union sizes."""
    pi,tau,b,c,a=net
    n=len(pi)
    base=[(1-c[i]+(2*c[i]-1)*sum(x*y for x,y in zip(row,a)))%MOD for i,row in enumerate(W)]
    C=[[(2*c[i]-1)*v*(1-2*a[j]) for j,v in enumerate(row)] for i,row in enumerate(W)]
    allowed=H+2*sum(b[i]==a[j] for i,j in enumerate(tau))
    orbits=list(cycles(tau))
    result=Counter()
    for k in range(min(n,allowed)+1):
        for equal in combinations(range(n),k):
            for starts in product(range(2),repeat=len(orbits)):
                S=0
                for path,x in zip(orbits,starts):
                    y=x
                    for i in path:
                        S|=y<<i
                        y^=int(i not in equal)
                    if y!=x:
                        break
                else:
                    if abs(n-2*S.bit_count())>H:
                        continue
                    pins={}
                    for i,j in enumerate(tau):
                        if bit(S,i):
                            if pins.setdefault(i,a[i])!=a[i] or pins.setdefault(j,b[i])!=b[i]:
                                break
                    else:
                        free=[i for i in range(n) if i not in pins]
                        for vals in product(range(2),repeat=len(free)):
                            X={**pins,**dict(zip(free,vals))}
                            A=sum((X[j]!=a[j])<<j for j in range(n))
                            other=prod(1-base[i]*int(X[i]==a[i] and X[j]==b[i])
                                       for i,j in enumerate(tau) if not bit(S,i))
                            for B in subsets(A):
                                value=other*prod(-sum(x*bit(B,j) for j,x in enumerate(row))
                                                 for i,row in enumerate(C) if bit(S,i))
                                for j in range(A.bit_count()-B.bit_count()+1):
                                    size=B.bit_count()+j
                                    result[n-S.bit_count()-size,S.bit_count()-size]+=(
                                        value*(-1)**j*comb(A.bit_count()-B.bit_count(),j))
    return {key:y%MOD for key,y in result.items() if y%MOD}


def top_layer():
    n=8
    pi=[(i+1)%n for i in range(n)]
    tau=[(i-1)%n for i in range(n)]
    net=pi,tau,[1]*n,[0]*n,[0]*n
    kernel=channel(n,1,1)
    W=[[residue(kernel[i][pi.index(j)],MOD) for j in range(n)] for i in range(n)]
    assert all(v for row in W for v in row)
    predicted=Counter()
    for parity in range(2):
        rows=list(range(parity,n,2))
        cols=list(range(1-parity,n,2))
        for targets in product(cols,repeat=len(rows)):
            predicted[len(rows)-len(set(targets))]+=prod(W[i][j] for i,j in zip(rows,targets))
    totals=coverage(net,W,0)
    assert {r:v%MOD for r,v in predicted.items()}=={r:v for (d,r),v in totals.items() if r==d}
    assert totals[3,3] and sum(totals.values())%MOD == sum(
        prod(sum(W[i][j] for j in range(1-p,n,2)) for i in range(p,n,2))
        for p in range(2))%MOD
    return dict(n=n,W=W,totals=[totals[i,i] for i in range(4)])


def fixtures():
    rng=Random(371)
    cases=[]
    for n in (4,6,8):
        pi=[(i+1)%n for i in range(n)]
        for mode in range(4):
            tau=[(i-1)%n for i in range(n)] if mode%2 else [i^(n//2) for i in range(n)] if n!=6 else [(i+3)%n for i in range(n)]
            q=[[1]*n,[int(i%4<2) for i in range(n)],
               [rng.randrange(2) for _ in pi],[int(i%3==0) for i in range(n)]][mode]
            a,c=([rng.randrange(2) for _ in pi] for _ in range(2))
            b=[a[j]^q[j] for j in tau]
            w=pairing(pi,q)
            if all(q):
                w=[0]*n
            if mode==3 and n==6:
                w=[0,1,-1,1,0,0]
                assert residual(pi,q,w)==0
            net=pi,tau,b,c,a
            for t,z in [(0,0),(1,1),(3,-1)]:
                W=[[0]*n for _ in pi]
                kernel=channel(8,t,z)
                for g in set(w):
                    ids=[i for i,j in enumerate(pi) if w[j]==g]
                    for h,i in enumerate(ids):
                        for l,k in enumerate(ids):
                            W[i][pi[k]]=residue(kernel[h][l],MOD)
                            if t:
                                assert W[i][pi[k]]
                out=transfer(net,W,2,w)
                cases.append(dict(net=net,t=t,z=z,**out))
    assert sum(x['totals']['repeated_in_band'] for x in cases)>0
    return cases


if __name__=='__main__':
    out=dict(support=support(),checks=fixtures(),saturation=top_layer())
    names=['signed_balance','cycle_pins','joint_scalar']
    out['hashes']={k:sha256((ROOT/'experiments'/(k+'.py')).read_bytes()).hexdigest() for k in names}
    print(out['support'],len(out['checks']),sum(x['totals']['repeated_in_band'] for x in out['checks']))
    (ROOT/'results/signed_balance.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
