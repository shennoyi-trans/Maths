"""Independent physical replay at L=8. Explicit joint permutations, no mode split."""
from itertools import permutations, product
from math import lcm, prod
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json
from four_passage import sym_weights

ROOT=Path(__file__).resolve().parents[1]
words=list(product(range(2),repeat=4))
# Literal test with the first argument negated.
def pair(x,y):
    return int((not x[0] or x[1] or y[0]) and (not x[1] or x[0] or y[1]))


def chain(x,y,swap):
    return sum(pair(a,x)*pair(y[::-1] if swap else y,a) for a in product(range(2),repeat=2))


def physical_table():
    out={}
    for y in words:
        # Pre-sum over all x, classifying the product by actual descent set.
        h={}
        for x in words:
            d=tuple(i for i in range(4) if x[i]>x[(i+1)%4])
            h[d]=h.get(d,0)+chain(x[::2],y[::2],False)*chain(x[1::2],y[1::2],True)
        out[y]=list(h.items())
    return out


def run(t):
    # Build the rational matrix independently by cancellation on the full grid.
    D=prod(-i for i in range(-8,8) if i)
    K=[[Q(prod(t-u for u in range(-8,8) if u!=j-i),D) for j in range(8)] for i in range(8)]
    den=lcm(*(a.denominator for row in K for a in row))
    weights=[[int(a*den) for a in row] for row in K]
    G=[g for g in permutations(range(4)) if (g[0]-g[2])%4==2]
    assert len(G)==8
    h=physical_table()
    total=[0]*128
    for y in product(range(2),repeat=8):
        f=[sum(a*b for a,b in zip(row,y)) for row in weights]
        index=0
        for first in (0,4):
            for a,b in product(G,repeat=2):
                I=[first+i for i in a]
                J=[4-first+i for i in b]
                def read(rows,cols):
                    return sum(c*den**(2-len(d))*prod(f[rows[i]] for i in d)
                               for d,c in h[tuple(y[j] for j in cols)])
                total[index]+=read(I,J)*read(J,I)
                index+=1
    ans=Q(sum(total),len(total)*den**4)
    a,b,c=sym_weights(t,8)
    assert ans==(a+148*c)/16
    return dict(t=t,distinct=len(set(total)),count=len(total),mean=str(ans),
                common_denominator=den**4,numerators=total)


if __name__=='__main__':
    assert __debug__
    data=[run(t) for t in (0,1,9)]
    print([(q['t'],q['distinct'],q['mean']) for q in data])
    rec=dict(tests=data,sha256={p:sha256((Path(__file__).parent/p).read_bytes()).hexdigest()
                              for p in ('passage_placements.py','four_passage.py')})
    (ROOT/'results/passage_placements.json').write_text(json.dumps(rec,indent=1)+'\n',encoding='utf8')
