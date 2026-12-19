"""Compressed actual integer queries for a two-site exterior and H=2."""
from signed_paths import ROOT,span,extend,direct
from itertools import combinations, product
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
from math import comb
import json


def main():
    basis,solve=span(6)
    weights={}
    for f in [2,4]:
        d,terms=solve(f,2,[0])
        for q,u in terms:
            weights[q]=weights.get(q,0)+Fraction(u,d)
    weights={q:v for q,v in weights.items() if v}
    check={}
    rows=[]
    for q,w in weights.items():
        p=direct(q)
        for i in range(6,22):
            q=(i,)+q
            p=extend(p,1)
        for idx,v in p.items():
            check[idx]=check.get(idx,0)+v*w
        rows.append((q,p,w))
    assert {i:v for i,v in check.items() if v}=={(2,2,0):1,(4,2,0):1}
    out=[]
    for ext in [(0,1),(1,0)]:
        U=direct(ext)
        data=[]
        total=0
        for q,p,w in rows:
            full=ext+tuple(i+2 for i in q)
            v=0
            for (a,b,h),r in U.items():
                if h not in (0,4):
                    continue
                for (c,d,i),s in p.items():
                    if i!=(5 if h==4 else 0) or a+c+2*(b+d)!=8:
                        continue
                    v+=r*s*comb(b+d,2)
            total+=w*v
            data.append(dict(blue=full,num=w.numerator,den=w.denominator,answer=v))
        assert total==(2 if ext==(0,1) else 1)
        out.append(dict(red_length=24,exterior=ext,queries=data,value=int(total)))
    # Cross-check one nonzero query per exterior by the two comparison minors.
    for e in out:
        example=next(t for t in e['queries'] if t['answer'])
        q=example['blue']
        c=0
        blue=[q.index(i) for i in range(24)]
        for A in combinations(range(24),4):
            for D in product(*(range(i+1,j+1) for i,j in zip(A,A[1:]+(23,)))):
                e0=len(set(A)&set(D))
                if e0<2:
                    continue
                u=[blue[i] for i in A]
                v=[blue[i] for i in D]
                if sorted(sum(x<y for x in u) for y in v)!=[1,2,3,4]:
                    continue
                c+=(-1)**sum(r>s for a in [u,v] for r,s in combinations(a,2))*comb(e0,2)
        assert c==example['answer']
        example['minor_sum']=c
    print(len(basis),len(rows),[(z['value'],next(t['minor_sum'] for t in z['queries'] if 'minor_sum' in t)) for z in out])
    files=[Path(__file__).resolve(),ROOT/'experiments/signed_paths.py']
    return dict(examples=out,hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/signed_basis.json').write_text(json.dumps(main(),indent=1)+'\n',encoding='utf8')
