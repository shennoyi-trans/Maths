"""Recover several ternary digits by changing rows on one fixed ring."""
from collections import Counter
from itertools import product, combinations, permutations
from math import prod
from functools import cache
from hashlib import sha256
import json
from ternary_ring import ROOT, matrix, cases, skeleton, compile_ring, expand, truth, WORDS, GAP
from uniform_ring import cnf_count
from one_ring_middle import row

PAD = {'': '1564230', GAP: '0245613', WORDS[0,0]: '1256034',
       WORDS[0,1]: '1540632', WORDS[1,0]: '1360524', WORDS[1,1]: '1345062'}
BASIS = ('0234561','0235614','1204563','1205634')
PAIRS = list(product(BASIS, repeat=2))
BITS = list(product(range(2),repeat=3))


@cache
def table(w, u):
    a,b = matrix(w),matrix(u)
    return tuple(sum(row(x,j,k,1)*a[2*j+y]*b[2*k+z] for j,k in product(range(2),repeat=2))
                 for x,y,z in BITS)


def ideal(w):
    if not w:
        return (1,1,1,0)
    if w == GAP:
        return (1,)*4
    (bad,direction), = [k for k,v in WORDS.items() if v == w]
    return tuple((-1)**(j if direction else i) *
                 (not ((i if direction else j) and (j if direction else i) == bad))
                 for i,j in product(range(2),repeat=2))


def inverse(a, mod):
    h = len(a)
    b = [list(r)+[int(i==j) for j in range(h)] for i,r in enumerate(a)]
    for j in range(h):
        k = next(i for i in range(j,h) if b[i][j]%3)
        b[j], b[k] = b[k], b[j]
        iv = pow(b[j][j],-1,mod)
        b[j] = [x*iv%mod for x in b[j]]
        for i in range(h):
            if i != j:
                b[i] = [(x-b[i][j]*t)%mod for x,t in zip(b[i],b[j])]
    return [r[h:] for r in b]


def basis(mod):
    # Greedily find eight row tensors independent modulo three.
    pivots, keys = {}, []
    for w in PAIRS:
        v = list(table(*w))
        for i, x in enumerate(v):
            x = v[i]%3
            if x:
                if i not in pivots:
                    pivots[i] = [t*x%3 for t in v]
                    keys.append(w)
                    break
                v = [(y-x*z)%3 for y,z in zip(v,pivots[i])]
    assert len(keys)==8
    cols = list(zip(*(table(*w) for w in keys)))
    return keys, inverse(cols,mod)


def solve(pair, keys, inv, mod):
    w, u = pair
    default = (PAD[w], PAD[u])
    sign = (-1)**sum(z in (WORDS[0,0],WORDS[0,1]) for z in pair)
    target = tuple(sign*(-1)**(1+x)*ideal(w)[2*x+y]*ideal(u)[2*x+z] for x,y,z in BITS)
    delta = [a-b for a,b in zip(target, table(*default))]
    assert all(x%3==0 for x in delta)
    c = [sum(x*y for x,y in zip(delta,r))%mod for r in inv]
    assert all(x%3==0 for x in c)
    assert all((sum(x*table(*p)[i] for x,p in zip(c,keys))-d)%mod==0
               for i,d in enumerate(delta))
    return default, sign, [(p,x) for p,x in zip(keys,c) if x]


def recover(phi, h, raw=False):
    reads = compile_ring(phi, skeleton(phi))
    mod = 3**h
    keys, inv = basis(mod)
    specs = [solve(tuple(w for _,w in r),keys,inv,mod) for r in reads]
    idx = [[4*x[i]+2*x[r[0][0]]+x[r[1][0]] for i,r in enumerate(reads)]
           for x in product(range(2), repeat=len(reads))]
    baseline, acc, count = None, [0]*h, Counter()
    digest = sha256()
    for k in range(min(len(reads)+1,h)):
        for sel in combinations(range(len(reads)),k):
            for alts in product(*(specs[i][2] for i in sel)):
                weight = prod(c for _,c in alts)%mod
                if not weight:
                    continue
                assert weight % 3**k == 0
                routes = [a for a,_,_ in specs]
                for i,(p,_) in zip(sel,alts):
                    routes[i] = p
                tables = [table(*p) for p in routes]
                z = sum(prod(t[j] for t,j in zip(tables,ii)) for ii in idx)
                count[k] += 1
                acc[k] = (acc[k]+weight*z)%mod
                if k <= 1 or count[k] <= 4:
                    padded = [[(t,w) for (t,_),w in zip(r,p)] for r,p in zip(reads,routes)]
                    rows, ports, pi = expand(padded)
                    edges = sorted(tuple(sorted(edge)) for edge in rows)
                    if baseline is None:
                        baseline = edges
                    assert edges == baseline and len(rows)==30*len(phi)
                    if raw and count[k]==1:
                        assert cnf_count(ports)[0]==z
                digest.update(json.dumps([routes,weight,z]).encode())
    ans = sum(acc)*prod(sign for _,sign,_ in specs)%mod
    assert ans == truth(phi)%mod
    return dict(h=h,phi=phi,terms=dict(count),sums=acc,sign=prod(s for _,s,_ in specs),
                answer=ans,exact=truth(phi),raw_cnf_queries=len(count) if raw else 0,
                queries_sha256=digest.hexdigest())


def main():
    assert __debug__
    keys, inv = basis(3**24)
    for pair in product(PAD, repeat=2):
        solve(pair,keys,inv,3**24)
    records = [recover(phi,h,i==42 and h==3)
               for i,phi in enumerate(cases()) if i in (0,1,42,512,513)
               for h in ([1,2,3,4] if i==42 else [2,3] if i!=513 else [2])]
    print([(r['h'],r['terms'],r['sums'],r['answer']) for r in records])
    hashes = {p:sha256((ROOT/'experiments'/p).read_bytes()).hexdigest()
              for p in ('ternary_lift.py','ternary_ring.py','one_ring_middle.py','uniform_ring.py')}
    result = dict(basis={w:matrix(w) for w in BASIS}, row_basis=keys,
                  padded={w:[v,matrix(v)] for w,v in PAD.items()},
                  pairs_checked_mod_3_to_24=len(PAD)**2, tests=records, source=hashes)
    (ROOT/'results/ternary_lift.json').write_text(json.dumps(result, indent=2)+'\n',encoding='utf8')


if __name__ == '__main__':
    main()
