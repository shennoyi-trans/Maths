"""Check the actual/shifted matching construction on every 8-point block."""
from hashlib import sha256
from itertools import product
from pathlib import Path
from fractions import Fraction
from collections import Counter
import json
from joint_scalar import channel

ROOT = Path(__file__).resolve().parents[1]


def match(points):
    if not points:
        yield frozenset()
        return
    a,*rest = points
    for j,b in enumerate(rest):
        for m in match(rest[:j]+rest[j+1:]):
            yield m | {(a,b)}


def connected(edges):
    seen={0}
    for _ in range(8):
        for a,b in edges:
            if a in seen or b in seen:
                seen.update((a,b))
    return len(seen)==8


def scalar(C,F,c):
    # Shifted Eq2 rows are affine evaluations, not fixed equality tests.
    z=0
    for bits in product((0,1),repeat=8):
        p=1
        for a,b in C:
            p*=1-c*c*bits[a]*bits[b]
        for a,b in F:
            x,y=c*bits[a],c*bits[b]
            p*=x*y+(1-x)*(1-y)
        z+=p
    return z


def run():
    C=frozenset((i,i+1) for i in range(0,8,2))
    all_m=list(match(list(range(8))))
    cycles=[F for F in all_m if connected(C|F)]
    assert len(all_m)==105 and len(cycles)==48
    counts=Counter(sum(not (D&F) for F in cycles) for D in all_m)
    assert min(counts)>0
    assert all(sum((a,b) in F for F in cycles)==8
               for a in range(8) for b in range(a+1,8) if (a,b) not in C)
    assert all(scalar(C,F,1)==7 for F in cycles)
    c=channel(16,9,0)[0][9]
    values={scalar(C,F,c) for F in cycles}
    assert len(values)==1
    v=next(iter(values))
    assert isinstance(v,Fraction) and v.numerator%2==v.denominator%2==1
    # A forbidden partial matching can always be extended within the block.
    return dict(forbidden=len(all_m),cycles=len(cycles),valid_counts=dict(sorted(counts.items())),
                c=str(c),shifted_value=str(v),binary_value=7)


if __name__=='__main__':
    out=run()
    out['status']='finite matching and shifted background check'
    out['sha256']={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()
                   for p in [Path(__file__).resolve(), ROOT/'experiments/joint_scalar.py']}
    (ROOT/'results/joint_shift_matching.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(out)
