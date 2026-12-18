"""Two separated negative cycles. Verify exact coset cancellations at zero twist."""
from itertools import product
from hashlib import sha256
from pathlib import Path
from collections import Counter
import json

ROOT=Path(__file__).resolve().parents[1]
# Each side has vertices 0:2 and 2:4 of squares, 4:8 of an outer cycle.
# Attach to outer vertices so the two squares have disjoint neighbours.
edges=[(i,j) for a in (0,2) for i in (a,a+1) for j in (a,a+1)]
edges.extend((i,i+4) for i in range(4))
edges.extend((j+4,j) for j in range(4))
edges.extend((4+i,4+((i+t)%4)) for i in range(4) for t in (0,1))
inc=[sum(1<<e for e,(i,j) in enumerate(edges) if i==a or j+8==a) for a in range(16)]
assert all(x.bit_count()==3 for x in inc)
# Build all cycles by restricting successive vertex parities.
basis=[1<<i for i in range(24)]
for row in inc:
    piv=next((x for x in basis if (x&row).bit_count()%2),0)
    if piv:
        basis=[x^piv if (x&row).bit_count()%2 else x for x in basis if x!=piv]
cycles=[0]
for v in basis:
    cycles += [x^v for x in cycles]
W=[0,15,240,255]
assert all(w in cycles for w in W) and len(cycles)==512
reps=sorted(x for x in cycles if x==min(x^w for w in W))
for a,b in product([0,1,8,9],[2,3,10,11]):
    neighbors=lambda i:{j for j in range(16) if i!=j and inc[i]&inc[j]}
    A,B=neighbors(a),neighbors(b)
    assert not A&B and b not in A
    left=A|B
    while left:
        j=next(i for i in left if len(neighbors(i)&left)<2)
        left.remove(j)
def free(J):
    return sum(1<<i for i,r in enumerate(inc) if not J&r)
blanks={x:free(x) for x in cycles}


def solve(sign):
    rows=[[(j,(sign>>e)&1) for e,(c,j) in enumerate(edges) if c==i] for i in range(8)]
    Z=sum(all(any(((X>>j)&1)!=b for j,b in row) for row in rows) for X in range(256))
    # Three states on variables. Sum all compatible equal clause spins locally.
    U=[0]*65536
    for y in product((-1,0,1),repeat=8):
        common=sum(1<<(j+8) for j,t in enumerate(y) if t>=0)
        a={common:1<<(2*common.bit_count())}
        for i,row in enumerate(rows):
            c=sum(y[j]>=0 for j,b in row)
            good=all(y[j]==-1 or y[j]==b for j,b in row)
            mult=-(1+int(c==3 and good))
            new={}
            for f,w in a.items():
                if good:
                    new[f]=w
                # Do the division globally to allow c=3.
                new[f|1<<i]=(w*mult*4)>>c
                assert (new[f|1<<i]<<c)==w*mult*4
            a=new
        for f,w in a.items():
            U[f]+=w
    for j in range(16):
        for i in range(65536):
            if i>>j&1:
                U[i]+=U[i^(1<<j)]
    assert all(x%4==1 for x in U)
    values={x:(-1)**((sign&x).bit_count())*U[blanks[x]] for x in cycles}
    assert sum(values.values())==Z*Z*256
    neg=[w for w in (15,240) if (w&sign).bit_count()%2]
    vals=[sum(values[x^w] for w in W) for x in reps]
    guaranteed=[x for x in reps if any(all(x&inc[j]&~w for j in range(16) if inc[j]&w) for w in neg)]
    assert all(not vals[reps.index(x)] for x in guaranteed)
    assert len(guaranteed)==128-128*7**len(neg)//8**len(neg)
    assert all(v%(4<<len(neg))==0 for v in vals)
    if not neg:
        assert all(v%8==4 for v in vals)
    good=sum(1<<j for j in range(16) if j<8 or sign&inc[j] in (0,inc[j]))
    for x,v in zip(reps,vals):
        pred=all(((blanks[x]^blanks[x^w])&good).bit_count()%2 for w in neg)
        assert pred==((v//(4<<len(neg)))%2)
    return dict(sign=sign,Z=Z,negative=neg,structural_zeros=len(guaranteed),
                sharp=sum(v%(8<<len(neg))!=0 for v in vals),
                zeros=vals.count(0),sums=vals)


if __name__=='__main__':
    assert __debug__
    data=[solve(s) for s in [0,1,17,0x6e2911]]
    print([(r['Z'],r['structural_zeros'],r['zeros'],r['sharp']) for r in data])
    out=dict(edges=edges,representatives=reps,results=data,sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    (ROOT/'results/negative_rings.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
