"""Exact integer checks for common-parameter dense profiles.

Run from the research root with python -B experiments/dense_common_cauchy.py.
The normalisation is removed only in the integer checks and restored
when computing 2-adic valuations. No files from the width proof change.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import comb, factorial, lcm, prod
from pathlib import Path
import json

from joint_scalar import channel, forward

ROOT = Path(__file__).resolve().parents[1]


def val(x):
    assert x
    if isinstance(x,F):
        return val(x.numerator)-val(x.denominator)
    return (abs(x)&-abs(x)).bit_length()-1


def multiply(A,B,cap):
    C=Counter()
    for i,a in A.items():
        for j,b in B.items():
            if i+j<=cap:
                C[i+j]+=a*b
    return {k:v for k,v in C.items() if v}


def one_packet(L,rows,cap,words=False,T=None,H=None):
    """Positive unit rows at rows, unrestricted unary equality elsewhere.
    Bits are paired with the same slots in a companion packet of unary
    equalities. Thus the marginal on this packet is independent bits.
    """
    if T is None:
        T=2*L+1
        H=lcm(*range(1,3*L+2))
        raw=channel(L,1,1)
        C=raw[0][0]*T
        assert val(C)==val(H)==L.bit_length()
    else:
        raw=None
    kernel=[[H//(T+x-y) for y in range(L)] for x in rows]
    for x,row in zip(rows,kernel):
        assert all(z*(T+x-y)==H for y,z in enumerate(row))
        if raw is not None:
            assert all(F(z,H)*C==raw[x][y] for y,z in enumerate(row))
    total=Counter()
    full=Counter()
    for bits in product((0,1),repeat=L):
        poly={0:1}
        mult={(0,)*L:1}
        for x,row in zip(rows,kernel):
            p=x%2
            factor={0:sum(a*b for a,b in zip(row[1-p::2],bits[1-p::2]))}
            for b,c in enumerate(forward(row[p::2])):
                assert c>0 and val(c)==val(H)+b+val(factorial(b))
                factor[b+1]=c*sum(comb(j,b)*z for j,z in enumerate(bits[p::2]))
            assert sum(factor.values())==sum(a*b for a,b in zip(row,bits))
            poly=multiply(poly,factor,cap)
            if words:
                tmp=Counter()
                for k,v in mult.items():
                    for j,a in factor.items():
                        dest=list(k)
                        if j:
                            dest[p*L//2+j-1]+=1
                        if v*a:
                            tmp[tuple(dest)]+=v*a
                mult=tmp
        total.update(poly)
        full.update(mult)
    if words:
        check=Counter()
        for key,coeff in full.items():
            w=sum((i%(L//2)+1)*n for i,n in enumerate(key))
            if w<=cap:
                check[w]+=coeff
        assert total==check
    return total,full


def audit_packet(L):
    rows=tuple(range(L))
    cap=L*L//2
    totals,full=one_packet(L,rows,cap,True)
    by_weight=Counter()
    low={}
    for k,a in full.items():
        w=sum((i%(L//2)+1)*b for i,b in enumerate(k))
        by_weight[w]+=1
        low[w]=min(val(a),low.get(w,val(a)))
    assert len(full)==comb(L,L//2)**2
    assert all(val(a)>=low[w] for w,a in totals.items())
    return dict(L=L,words=len(full),weights=[
        dict(weight=w,words=by_weight[w],least=low[w],joint=val(a),
             extra=val(a)-low[w]) for w,a in sorted(totals.items())])


def leading(L,h,r):
    """One full negative pair and one short positive pair per label pair.
    Cross-check the short leading kernel by exact differentiation.
    """
    n=2*h
    t=n+1
    assert h%4==0 and t<L
    unit=channel(L,t,0)[0][t]
    assert val(unit)==0
    grid=range(-L,L)
    H=lcm(*range(1,4*h+1))
    c0=prod(-j for j in grid if j)
    for x,y in product(range(n),repeat=2):
        derivative=F(2*L*prod(t-j for j in grid if j not in (t,y-x)),c0)
        assert derivative==F(2*L,t+x-y)*unit
    # The short real prefix uses precisely the first h differences.
    # Its normalized kernel is H/(n+1+x-y), not the T=2L+1 kernel.
    totals,full=one_packet(n,tuple(range(n)),n*h,True,T=n+1,H=H)
    target=2*((h//2)**2+h//4)
    def chosen(k):
        return all(sum(k[p*h:p*h+h:2])==h//4 and
                   all(k[j]+k[j+1]==1 for j in range(p*h,p*h+h,2))
                   for p in (0,1))
    vals=[v for k,v in full.items() if chosen(k)]
    assert len(vals)==comb(h//2,h//4)**2 and 0<sum(vals)<=totals[target]
    assert sum(totals.values())<=2**n*(n*H)**n
    # Two independent ordered stocks with the same unordered pair.
    merged=multiply(totals,totals,2*target)
    assert merged[2*target]>totals[target]**2
    assert val(2**t*(2-unit)**(L-t))==t
    copies=r*r
    v=copies*(t+n*val(2*L*unit/H))+comb(r,2)*val(merged[2*target])+r*val(sum(totals.values()))
    return dict(groups=r,L=L,h=h,t=t,order=n*copies,weight_per_edge=2*target,
                selected_words=len(vals)**(r*(r-1)),profile_valuation=v,
                pair_integer=str(merged[2*target]),unit=str(unit),
                selected_max_valuation=max(map(val,vals)))


def stock(r,a,h):
    # Four packets. Pair corresponding slots of each sign packet and its
    # companion via an Eq2 column with the same complete label.
    L=1<<a
    assert 2*h+1<L
    allwords=list(product(range(r),repeat=a))
    histogram=Counter()
    by_pair=Counter()
    for x,y in product(allwords,repeat=2):
        for j in range(L):
            row=tuple((y if j>>i&1 else x)[i] for i in range(a))
            col=tuple((x if j>>i&1 else y)[i] for i in range(a))
            histogram[row,col]+=2+2*(j<2*h)
            if j==0 and x[0]!=y[0]:
                by_pair[tuple(sorted((x[0],y[0])))]+=1
    assert set(histogram.values())=={2*(L+2*h)}
    assert set(by_pair.values())=={2*r**(2*a-2)}
    return dict(r=r,a=a,h=h,ports=sum(histogram.values()),padded=4*L*len(histogram),label_pairs=len(histogram),
                packet_pairs_per_crossing_pair=next(iter(by_pair.values())))


if __name__=="__main__":
    data=dict(packet=[audit_packet(n) for n in [2,4,8]],
              leading=[leading(16,4,3),leading(32,4,4)],
              inventory=[stock(3,4,4),stock(2,5,4)],
              status="finite integer checks")
    data["sha256"]={str(p.relative_to(ROOT).as_posix()):sha256(p.read_bytes()).hexdigest()
                    for p in [Path(__file__).resolve(),ROOT/"experiments/joint_scalar.py",
                              ROOT/"sources/openai_quantitative_contraction.tex"]}
    (ROOT/"results/dense_common_cauchy.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
    for row in data["packet"]:
        print(row["L"],row["words"],max(t["extra"] for t in row["weights"]))
    print(data["inventory"])
    print(data["leading"])
