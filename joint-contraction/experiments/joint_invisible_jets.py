"""Check every shifted pair of slots in the affine-mask construction."""
from itertools import product
from hashlib import sha256
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parents[1]


def check(a):
    L=1<<a
    masks=[sum(1<<x for x in range(L) if ((x&v).bit_count()+e)%2)
           for v,e in product(range(L),range(2))]
    assert len(set(masks))==2*L
    assert 2*sum(b.bit_count() for b in masks)==2*L**2
    offsets={}
    for t in range(-L,L):
        if t==0:
            continue
        count=0
        for x in range(L):
            y=x+t
            missed=sum((b>>x)&1 for b in masks if not (0<=y<L and b>>y&1))
            assert missed==(L//2 if 0<=y<L else L)
            count+=missed
        assert count==L*(L+abs(t))//2
        offsets[t]=count
    return dict(a=a,L=L,suite_edges=2*L**2,minimum=min(offsets.values()),
                nodes=len(offsets),missed_by_shift=offsets)


if __name__=='__main__':
    counts=[sum(bool(x and y and ((x^flip) or (y^flip)))
                for x,y in product(range(2),repeat=2)) for flip in (0,1)]
    assert counts==[1,0]
    records=[check(i) for i in range(1,8)]
    p=Path(__file__).resolve()
    out=dict(status='finite affine masks and gadget truth tables',gadget=counts,
             runs=records,sha256={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()})
    print(counts,[(r['L'],r['minimum'],r['nodes']) for r in records])
    (ROOT/'results/joint_invisible_jets.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
