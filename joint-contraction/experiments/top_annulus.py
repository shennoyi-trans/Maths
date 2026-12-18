"""Independent Laurent constant terms and signed rational pole sums."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
from random import Random
import json
from shift_residues import test

ROOT=Path(__file__).resolve().parents[1]


def val(x):
    if not x:
        return None
    def v(n):
        return (abs(n)&-abs(n)).bit_length()-1
    return v(x.numerator)-v(x.denominator)


def rank(L,slots,H):
    row=defaultdict(int)
    sizes=Counter()
    for j,b in enumerate(slots):
        if b is not None:
            key=(j//L,j%H)
            row[key]^=1<<(b%4)
            sizes[key]+=1
    pivots={}
    for v in row.values():
        while v:
            bit=v.bit_length()-1
            if bit not in pivots:
                pivots[bit]=v
                break
            v^=pivots[bit]
    return 4-len(pivots),max(sizes.values())


def annulus(L,slots,negative,j,p,newton=False):
    H=1<<j
    # pi^2=2, represent X^m coefficients as integers times pi^(m mod 2).
    mod=1<<p
    one={0:1}
    def add(A,B,c=1):
        v=Counter(A)
        for m,x in B.items():
            v[m]=(v[m]+c*x)%mod
        return {m:x for m,x in v.items() if x}
    def times(A,B):
        v=Counter()
        for m,x in A.items():
            for n,y in B.items():
                if abs(m+n)<2*p:
                    v[m+n]+=x*y<<(m&n&1)
        return {m:x%mod for m,x in v.items() if x%mod}
    def neg(A):
        return add(one,A,-1)
    def kernel(e):
        if e==0:
            return one
        odd=e//(1<<val(e))
        inside=e%(1<<j)==0
        ratio=odd if inside else pow(odd,-1,mod)
        gap=abs(2*val(e)-2*j+1)
        return {(-n if inside else n):((1 if inside else -1)*pow(ratio,n,mod)
                 <<(n*gap//2))%mod for n in range(int(not inside),(2*p-1)//gap+1)}
    rows=[[] for _ in range(8)]
    if newton and H<L:
        for i,x in enumerate(slots):
            if x is None:
                continue
            for base in range(2*H):
                indices=list(range(i//L*L+base,(i//L+1)*L,2*H))
                values=[kernel(k-i) for k in indices]
                # All tiles are checked, including diagonal/local tiles.
                b=0
                while values:
                    delta=values[0]
                    assert all(2*val(v)+(m%2)>=max(3*b,abs(m)) for m,v in delta.items())
                    for index,k in enumerate(indices):
                        y=slots[k]
                        if y is not None and index>=b:
                            rows[x].append((y%4,{m:(v*comb(index,b))%mod for m,v in delta.items()}))
                    b+=1
                    values=[add(v,u,-1) for u,v in zip(values,values[1:])]
    for i,x in enumerate(slots):
        if x is not None and (not newton or H==L):
            for k,y in enumerate(slots):
                if y is not None and i//L==k//L:
                    rows[x].append((y%4,kernel(k-i)))
    def eq(x,y):
        return add(times(x,y),times(neg(x),neg(y)))
    ans=0
    for bits in product(range(2),repeat=4):
        vals=[]
        for row in rows:
            f={}
            for b,g in row:
                if bits[b]:
                    f=add(f,g)
            vals.append(f)
        a,b,c,d,u,v,w,z=vals
        cl=neg(times(c,d)) if negative else neg(times(neg(c),neg(d)))
        ans+=times(times(times(a,b),cl),times(eq(u,w),eq(v,z))).get(0,0)
    return ans%mod


def audit(L,slots,negative):
    p=7
    case=test(L,slots,negative,p)
    residues={item['t']:Q(item['rational']) for item in case['coefficients']}
    rows=[]
    for j in range(L.bit_length()):
        H=1<<j
        k,m=rank(L,slots,H)
        required=k if m<=2 else (k+1)//2
        A=case['answer']+sum((z for t,z in residues.items() if t%H==0),Q(0))
        v=val(A)
        assert v is None or v>=required
        target=(A.numerator*pow(A.denominator,-1,1<<p))%(1<<p)
        assert target==annulus(L,slots,negative,j,p)
        assert target==annulus(L,slots,negative,j,p,True)
        if H==1:
            assert A==case['infinity']
        if H==L//2:
            both=-residues.get(H,0)-residues.get(-H,0)
            assert both.denominator%2==1
            assert (both.numerator-both.denominator*case['answer'])%(1<<k)==0
        rows.append(dict(j=j,kernel=k,bound=required,valuation=v,A=str(A),mod128=target))
    return dict(L=L,slots=slots,negative=negative,rows=rows)


if __name__=='__main__':
    rng=Random(130)
    samples=[(4,[0,1,4,5,2,3,6,7]),(8,[0,1,2,3,4,5,6,7])]
    for L in (2,4,8):
        for length in (8,16):
            for _ in range(3):
                s=list(range(8))+[None]*(length-8)
                rng.shuffle(s)
                samples.append((L,s))
    data=[audit(L,s,negative) for L,s in samples for negative in (0,1)]
    out=dict(status='finite Laurent, exact residue, and nullity checks',tests=data,
             sha256={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()
                     for p in [Path(__file__).resolve(),ROOT/'experiments/shift_residues.py']})
    (ROOT/'results/top_annulus.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(len(data),sum(len(c['rows']) for c in data),
          Counter(c['rows'][-2]['kernel'] for c in data))
