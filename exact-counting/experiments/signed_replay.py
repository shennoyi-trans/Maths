"""Integral central extraction and independent replay of short path selectors."""
from signed_paths import ROOT, direct
from signed_central import paired
from itertools import permutations,combinations
from math import comb
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import json


def path(q):
    # Independent enumeration with 3 local choices at each site:
    # empty, flip, double. Crossings counted by rank of selected flips.
    from itertools import product
    P=defaultdict(int)
    for choices in product(range(3),repeat=len(q)):
        for s in range(4):
            x=s&1
            y=s>>1
            legal=True
            before={}
            for i,h in enumerate(choices):
                if h==2 and not x:
                    legal=False
                    break
                if h==1:
                    before[i]=x
                    x^=1
            if not legal:
                continue
            used=0
            sign=1
            for i in q:
                if choices[i]==2 and not y:
                    break
                if choices[i]==1:
                    if before[i]!=y:
                        break
                    sign*=(-1)**((used>>i).bit_count())
                    used|=1<<i
                    y^=1
            else:
                P[choices.count(1),choices.count(2),4*s+x+2*y]+=sign
    return {i:a for i,a in P.items() if a}


def shift(m,k,j):
    H=2*m+6
    f=2*(H-k+j)
    b=H-j
    # selectors in the order P, Z4, Z4W, Z6 plus a scalar Z2W2
    # obtained from the same P by adding the other three diagonal units
    # or, equivalently, use additional copies of P since P^2=P as a projector.
    count=b//2
    odd=b%2
    rest=f-2*count-4*odd
    assert count>=1 and rest>=4 and rest%2==0
    use6=int(rest%4!=0)
    assert rest>=6*use6
    use4=(rest-6*use6)//4
    blocks=(count,use4,odd,use6)
    pad=12*H-m-sum(a*d for a,d in zip(blocks,[4,4,5,6]))
    assert pad>=0 and 2*count+4*use4+4*odd+6*use6==f
    assert 2*count+odd==b and f+2*b==4*H-2*k
    return blocks,pad


def reconstruct(m,P):
    H=2*m+6
    value=0
    for k in range(m+1):
        for j in range(k+1):
            blocks,pad=shift(m,k,j)
            f=2*(H-k+j)
            b=H-j
            # Apply the coefficient test to the entire polynomial after shift.
            y=sum(a*comb(v+b,H) for (u,v),a in P.items() if u+f+2*(v+b)==4*H)
            value+=(-1)**j*comb(H+1,j)*y
    assert value==sum(a for (u,v),a in P.items() if not v)
    return value


def determinant_test():
    # 12 sites, H=1. Degree two in x is extracted by exact integer
    # interpolation using forward differences and signed Stirling numbers.
    from fractions import Fraction
    data=[]
    for q in [tuple(range(12)),(1,0,7,4,6,3,11,8,9,2,10,5)]:
        n=len(q)
        vals=[sum(paired(q,[i],x) for i in range(n)) for x in range(n+1)]
        A=vals[:]
        basis=[Fraction(1)]
        out=0
        for i in range(n+1):
            if len(basis)>2:
                out+=A[0]*basis[2]
            A=[b-a for a,b in zip(A,A[1:])]
            basis=[(a-i*b)/(i+1) for a,b in zip([Fraction(0)]+basis,basis+[Fraction(0)])]
        P=direct(q)
        expect=sum(a*b for (f,b,h),a in P.items() if h==0 and f+2*b==4)
        assert out==expect
        data.append(dict(q=q,values=vals,result=expect))
    return data


def run():
    f=ROOT/'results/signed_central.json'
    record=json.loads(f.read_text())
    for name,h in record['hashes'].items():
        assert sha256((ROOT/'experiments'/name).read_bytes()).hexdigest()==h
    num=0
    for block in record['selectors']:
        v=defaultdict(int)
        for q,c in block['terms']:
            num+=1
            for i,a in path(q).items():
                v[i]+=a*c
        assert {i:a for i,a in v.items() if a}=={
                (block['z'],block['w'],5*s):block['multiplier'] for s in block['entries']}
    tests=[]
    for m in range(1,7):
        vals=[]
        for q in permutations(range(m)):
            p={(u,v):a for (u,v,h),a in direct(q).items() if h==0}
            vals.append(reconstruct(m,p))
        tests.append(dict(m=m,orders=len(vals),minimum=min(vals),maximum=max(vals)))
    # Real whole exterior, direct enumeration for the constant CNF instance.
    q=record['cases'][0]['blue']
    P={(u,v):a for (u,v,h),a in direct(q).items() if h==0}
    z=reconstruct(len(q),P)
    assert z==record['cases'][0]['scale']
    sizes=[]
    for case in record['cases']:
        m=case['m']
        H=2*m+6
        pads=[shift(m,k,j)[1] for k in range(m+1) for j in range(k+1)]
        sizes.append(dict(m=m,N=12*H,H=H,smallest_padding=min(pads),largest_padding=max(pads)))
    det=determinant_test()
    files=[f,Path(__file__).resolve()]
    print(num,tests,z,sizes,det)
    return dict(replayed_terms=num,exteriors=tests,constant=z,parameters=sizes,central_determinants=det,
                hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/signed_replay.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
