"""Exhaustive support and row tests of the shifted correction identity."""
from itertools import product, combinations
from math import comb, prod
from hashlib import sha256
from pathlib import Path
from joint_row_masks import MOD, ONE, add, scale, times, forms, local, crossing

import json

ROOT = Path(__file__).resolve().parents[1]


def subsets(S):
    return [a for i in range(len(S)+1) for a in combinations(S,i)]


def test(t):
    W = forms(t)
    slots = tuple(range(4))
    sets = subsets(slots)
    bits = {a:tuple(int(x in a) for x in slots) for a in sets}
    full, base, diff = {}, {}, {}
    for b in sets:
        for x in slots:
            p = add(local(W,x,bits[b]),crossing(W,x,bits[b]))
            l = {k:v for k,v in p.items() if k[0]==0}
            full[x,b] = p
            base[x,b] = l
            diff[x,b] = add(p,l,-1)
            assert all(d>=1 for d,w,k in diff[x,b])
    coeff = {}
    collisions = 0
    for S in sets:
        table = {A:times(*(diff[x,A] for x in S)) for A in sets}
        for A in sets:
            p = {}
            for U in subsets(A):
                p = add(p,table[U],(-1)**(len(A)-len(U)))
            assert not p or len(A)<=len(S)
            assert all(d>=len(S) for d,w,k in p)
            coeff[S,A] = p
            collisions+=int(bool(p) and len(A)<len(S))
        for b in sets:
            q = {}
            for A in subsets(b):
                q = add(q,coeff[S,A])
            assert q==table[b]
    # Shifted baseline, masks and support reconstruction for all row bits.
    checks=0
    for b in sets:
        for Y in product((0,1),repeat=4):
            def affine(x,z):
                return z if Y[x] else add(ONE,z,-1)
            actual=times(*(affine(x,full[x,b]) for x in slots))
            total={}
            for S in sets:
                sign=prod(2*Y[x]-1 for x in S)
                rest=times(*(affine(x,base[x,b]) for x in slots if x not in S))
                support={}
                for A in subsets(b):
                    support=add(support,coeff[S,A])
                total=add(total,times(rest,support),sign)
            assert total==actual
            checks+=1
    return dict(t=t,comparisons=checks,active=sum(bool(p) for p in coeff.values()),
                strict_support_drop=collisions,
                digest=sha256(str([(s,a,sorted(p.items())) for (s,a),p in coeff.items()]).encode()).hexdigest())


if __name__=='__main__':
    data=dict(status='finite shifted correction check',tests=[test(t) for t in [1,-1,3]])
    data['sha256']={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()
                    for p in [Path(__file__).resolve(),ROOT/'experiments/joint_row_masks.py',
                              ROOT/'experiments/joint_scalar.py']}
    print(data)
    (ROOT/'results/joint_shift_window.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
