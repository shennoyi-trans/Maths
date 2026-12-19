"""Integer polynomial and signed boundary checks on the unshuffled compiler."""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json
from protected_turns import ROOT,build,solutions,coeff


def raw(n,clauses):
    d=build(n,clauses)
    t=d['t']
    edges=[(i,j,w=='B') for i,j,w in d['edges'] if w!='opp']
    # Normalize A by 3 and remove all turns/opposite scalars.
    out=[Counter() for _ in range(1<<n)]
    for spin in range(1<<(t-1)):
        bits=(spin<<1)|(((spin<<1)^((1<<t)-1))<<t)
        exponent=parity=0
        for i,j,b in edges:
            if ((bits>>i)^(bits>>j))&1:
                exponent+=1+b
                parity+=b
        out[spin%len(out)][exponent]+=(-1)**parity
    return [dict(sorted((k,v) for k,v in row.items() if v)) for row in out]


def factor(r,s):
    p=Counter()
    # (-z^2)^r (z^2 (1-z^2)^2 (1-z^4))^s
    for j in range(2*s+1):
        for h in range(s+1):
            p[2*r+2*s+2*j+4*h]+=(-1)**(r+j+h)*comb(2*s,j)*comb(s,h)
    return dict(sorted((k,v) for k,v in p.items() if v))


def occurrence_detail():
    data={}
    for x,y in product([0,1],repeat=2):
        row=Counter()
        for h,p,q in product([0,1],repeat=3):
            a=(h^x)+(h^y)+(x^p)+(p^1)+(y^q)+(q^1)
            b=h+(p^1)+(q^1)
            row[a+2*b]+=(-1)**b
        z={k:v for k,v in sorted(row.items()) if v}
        assert z==(factor(0,1) if x+y<2 else {})
        data[str(x)+str(y)]=dict(raw=dict(sorted(row.items())),net=z)
    return data


def run():
    rows=[]
    tested=0
    for n,c in [(0,[]),(1,[[]]),(2,[[1]]),(1,[[1],[-1]]),(3,[[1,-2,3]]),
                (2,[[1,-2],[-1]]),(2,[[1,1]]),(2,[[1,-1]]),(1,[[1],[1],[1]])]:
        r=len(c)
        s=sum(map(len,c))
        t=1+n+r+3*s
        good=solutions(n,c)
        poly=factor(r,s)
        out=raw(n,c)
        for x,p in enumerate(out):
            assert p==(poly if x in good else {})
            tested+=1
        scale=3**(2*t+2*r+6*s)*(-6)**t
        assert scale*sum(v*(-2)**k for k,v in poly.items())==coeff(n,c)
        rows.append(dict(n=n,clauses=c,solutions=good,factor=poly,spin_assignments=2**(t-1)))
    print(tested, sum(row['spin_assignments'] for row in rows))
    files=[Path(__file__).resolve(),*(ROOT/'experiments'/f for f in
             ['protected_turns.py','routing_blocks.py','signed_central.py','signed_paths.py'])]
    return dict(tested=tested,rows=rows,occurrence=occurrence_detail(),
                hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/spin_fugacity.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
