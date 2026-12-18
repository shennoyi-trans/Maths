"""Integral merged pole, including both signs, singleton slots and Eq2."""
from itertools import product
from pathlib import Path
from random import Random
from hashlib import sha256
from collections import Counter
import json
from one_pole import Ring

ROOT=Path(__file__).resolve().parents[1]


def check(L,slots,negative):
    d=L//2
    where={x:j for j,x in enumerate(slots) if x is not None}
    assert len(where)==8
    m=sum(j%d==j%L and slots[j+d] is not None for j in where.values())
    incidence=Counter()
    for b,j in where.items():
        incidence[j//L,j%d]^=1<<(b%4)
    # Direct GF(2) kernel enumeration, independent of the cycle search.
    free=sum(all((a&v).bit_count()%2==0 for v in incidence.values()) for a in range(16))
    p=free.bit_length()-1
    r=Ring(d,8,2*m+11)
    plus=r.add
    mul=r.mul
    t=plus(r.one,r.z)
    answer=r.zero
    for bits in product((0,1),repeat=4):
        rows=[]
        for b in range(8):
            j=where[b]
            opposite=slots[j^d]
            scale=r.one if opposite is None else (r.z if j%L<d else plus(t,r.one))
            u=r.zero
            for k in range((j//L)*L,(j//L+1)*L):
                if slots[k] is None or not bits[slots[k]%4]:
                    continue
                u=plus(u,t if abs(k-j)==d else mul(scale,r.entry(k-j)))
            rows.append((plus(scale,u,-1),u))
        a,b,c,e,x,y,z,w=rows
        def eq(A,B):
            return plus(mul(A[0],B[0]),mul(A[1],B[1]))
        clause=r.zero
        for i,j in product((0,1),repeat=2):
            if (i^negative) or (j^negative):
                clause=plus(clause,mul(c[i],e[j]))
        answer=plus(answer,mul(mul(mul(a[1],b[1]),clause),mul(eq(x,z),eq(y,w))))
    res=0
    for i,x in enumerate(answer):
        assert x%(1<<min(8,max(0,i-2*m+p)))==0
        res=(x-res)%r.mod
        for precision in range(1,9):
            if i>=2*m-p+precision-1:
                assert ((-1)**(m+i)*res)%(1<<precision)==1-negative
        if i==2*m-1 and p:
            extracted=res%(1<<p)
            actual=((-1)**(m+1)*extracted)%(1<<p)
            assert actual==1-negative
    if p:
        return dict(m=m,p=p,answer=actual,coefficient=extracted,C=answer)


if __name__=='__main__':
    rng=Random(333)
    histogram=Counter()
    examples={}
    for L in (2,4,8):
        for size in (8,16):
            for _ in range(160):
                slots=list(range(8))+[None]*(size-8)
                rng.shuffle(slots)
                for negative in (0,1):
                    x=check(L,slots,negative)
                    if x:
                        key=f"{x['m']},{x['p']},{negative}"
                        histogram[key]+=1
                        examples.setdefault(key,dict(L=L,slots=slots,**x))
    out=dict(status='finite merged integral coefficient and slope',series_cases=3*2*160*2,
             tested_precisions=list(range(1,9)),count=sum(histogram.values()),
             histogram=dict(sorted(histogram.items())),examples=examples,
             sha256={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()
                     for p in [Path(__file__).resolve(),ROOT/'experiments/one_pole.py']})
    (ROOT/'results/merged_top.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(out['count'],dict(sorted(histogram.items())))
