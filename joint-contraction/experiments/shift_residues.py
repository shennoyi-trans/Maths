"""Rational and modular residue recovery for signed, subdivided CNF.
No imports from the other deformation implementations.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from hashlib import sha256
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parents[1]


def v2(x):
    assert x
    x=abs(x)
    return (x&-x).bit_length()-1


def prepare(n,mod):
    def ring(x):
        if mod is None:
            return Q(x)
        if isinstance(x,Q):
            assert x.denominator%2
            return x.numerator*pow(x.denominator,-1,mod)%mod
        return x%mod
    def plus(p,q):
        return tuple(ring(a+b) for a,b in zip(p,q))
    def times(p,q):
        return tuple(ring(sum(p[i]*q[j-i] for i in range(j+1))) for j in range(n))
    def scale(p,c):
        return tuple(ring(c*a) for a in p)
    return ring,plus,times,scale


def test(L,slots,negative,precision=9):
    # Two variables x,y and clauses x, y, (x or y) or (not x or not y).
    # Row indices 0..3 are clause ports and 4..7 are variable ports.
    # Paired Eq2 columns agree on x0, x1, x2, x3 across both sets.
    assert len(slots)%L==0
    assert sorted(i for i in slots if i is not None)==list(range(8))
    a=L.bit_length()-1
    M=8
    pairs=[{} for _ in range(M)]
    for j,x in enumerate(slots):
        if x is not None:
            for b,y in enumerate(slots):
                if y is not None and b//L==j//L:
                    pairs[x][b-j]=y%4
    hits=Counter(d for row in pairs for d in row if d)
    def direct(T):
        result=0
        for X in product(range(2),repeat=4):
            vals=[sum(X[y]*(1 if d==0 or T is None else Q(T,T-d))
                      for d,y in row.items()) for row in pairs]
            A,B,C,D,U,V,W,Z=vals
            clause=1-C*D if negative else 1-(1-C)*(1-D)
            result+=A*B*clause*(U*W+(1-U)*(1-W))*(V*Z+(1-V)*(1-Z))
        return result

    def coefficient(t,m,alpha,scaled,mod=None):
        i=v2(t)
        ring,plus,times,scale=prepare(m,mod)
        zero=(0,)*m
        one=(1,)+(0,)*(m-1)
        def linear(b,c):
            return (b,c)[:m]+(0,)*max(m-2,0)
        def quotient(d,factor):
            return tuple(ring(Q(factor*(-alpha)**j,(t-d)**(j+1))) for j in range(m))
        total=zero
        for X in product(range(2),repeat=4):
            vals=[]
            for row in pairs:
                hit=t in row
                B=linear(0,alpha) if hit else scale(one,1<<(a-i) if scaled else 1)
                Y=zero
                for d,y in row.items():
                    if not X[y]:
                        continue
                    if t==d:
                        p=linear(t,alpha)
                    else:
                        # Normalize rational series before modular conversion.
                        f=alpha if hit else B[0]
                        p=tuple(ring(f*(t*Q((-alpha)**j,(t-d)**(j+1))+
                                        (alpha*Q((-alpha)**(j-1),(t-d)**j) if j else 0)))
                                for j in range(m))
                        if hit:
                            p=(0,)+p[:-1]
                    Y=plus(Y,p)
                vals.append((Y,plus(B,scale(Y,-1))))
            A,B,C,D,U,V,W,Z=vals
            def eq(p,q):
                return plus(times(p[0],q[0]),times(p[1],q[1]))
            clause=zero
            for y,z in product(range(2),repeat=2):
                if (y ^ negative) or (z ^ negative):
                    clause=plus(clause,times(C[1-y],D[1-z]))
            total=plus(total,times(times(A[0],B[0]),times(clause,times(eq(U,W),eq(V,Z)))))
        return times(total,quotient(0,1<<i if scaled else 1))[-1]
    answer=direct(0)
    assert answer==1-negative
    infinity=direct(None)
    rational=Q(infinity)
    records=[]
    for t,m in sorted(hits.items()):
        i=v2(t)
        b=(a+1)*(m-1)+(a-i)*(M-m)+i
        value=coefficient(t,m,1,False)
        scaled=coefficient(t,m,2*L,True)
        residue=coefficient(t,m,2*L,True,1<<(precision+b))
        assert value*(1<<b)==scaled
        assert scaled.numerator*pow(scaled.denominator,-1,1<<(precision+b))%(1<<(precision+b))==residue
        rational-=value
        records.append(dict(t=t,m=m,b=b,residue=residue,rational=str(value)))
    assert rational==answer
    top=max(x['b'] for x in records)
    num=(infinity<<top)-sum(x['residue']<<(top-x['b']) for x in records)
    assert num%(1<<top)==0 and (num>>top)%(1<<precision)==answer
    return dict(L=L,slots=slots,negative=negative,answer=int(answer),infinity=infinity,
                p=precision,coefficients=records)


if __name__=='__main__':
    data=[test(L,slots,neg) for L,slots in
          [(4,[0,1,2,3,4,5,6,7]),(8,[0,5,2,7,4,1,6,3]),
           (8,[0,None,5,2,None,None,7,None,None,3,1,None,4,6,None,None])]
          for neg in (0,1)]
    p=Path(__file__).resolve()
    out=dict(status='finite rational and modular verification',tests=data,
             sha256={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()})
    (ROOT/'results/shift_residues.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print([(t['L'],t['infinity'],t['answer'],len(t['coefficients'])) for t in data])
