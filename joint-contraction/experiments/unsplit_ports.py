"""Original-basis finite checks of thin open patches and mixed reset cells."""
from itertools import product, combinations
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parents[1]


def check_patch(c,v,edges):
    n=c+v
    deg=[sum(i in e for e in edges) for i in range(n)]
    assert max(deg)<=3
    for m in range(1,1<<n):
        assert 15*sum((m>>i&m>>j&1) for i,j in edges)<16*m.bit_count()
    inds=[i for i in range(n) for _ in range(3-deg[i])]
    s=len(inds)
    # Each open clause leg can use forbidden value zero by reindexing it.
    # Each variable can gauge one internal occurrence independently.
    fixed={next(k for k,e in enumerate(edges) if x in e) for x in range(c,n)}
    positions=[k for k in range(len(edges)) if k not in fixed]
    tests=0
    for values in product((0,1),repeat=len(positions)):
        b=[0]*len(edges)
        for k,x in zip(positions,values):
            b[k]=x
        table=[]
        for mask in range(1<<s):
            w=0
            for bits in range(1<<v):
                if any(i>=c and ((mask>>j)^(bits>>(i-c)))&1 for j,i in enumerate(inds)):
                    continue
                sat={i for j,i in enumerate(inds) if i<c and mask>>j&1}
                for k,(i,x) in enumerate(edges):
                    if (bits>>(x-c)&1)!=b[k]:
                        sat.add(i)
                w^=int(len(sat)==c)
            if w:
                table.append(mask)
        assert table
        for side in range(1,1<<(s-1)):
            # Over F2 a nonzero matrix has rank one iff its support is a rectangle.
            assert len({x&side for x in table})*len({x&~side for x in table})>len(table)
            tests+=1
    return dict(c=c,v=v,edges=edges,legs=s,signs=1<<len(positions),tests=tests)


def mix():
    tree=[(0,1,304),(0,2,298),(0,3,292),(0,4,260),(1,5,260),(1,6,772),
          (6,7,1028),(6,8,644),(6,9,260),(6,10,260),(9,11,260)]
    def val(m,y,z):
        w=[(m>>j)&1 for j in range(12)]+[y]
        for h,(b,c) in enumerate(((1,56),(21,56))):
            u=w[h*6:]
            for j,k in enumerate((2,4,5,0,3,1)):
                if not u[j] and u[j+1]==(b>>j&1) and (z if h and j==2 else u[k])==(c>>j&1):
                    return 0
        return 1
    seen={0}
    for i,j,m in tree:
        assert i in seen and j not in seen and not ((m>>i|m>>j)&1)
        seen.add(j)
        a,b,c,d=[val(m+(x<<i)+(y<<j),1,1) for x,y in product((0,1),repeat=2)]
        assert abs(a*d-b*c)==1
    assert len(seen)==12
    for j,m,r in [(0,276,0),(11,260,0),(11,388,1),(8,1540,2)]:
        assert not (m>>j&1)
        for x,y,z in product((0,1),repeat=3):
            assert val(m+(x<<j),y,z)==(True if not r else x or (y if r==1 else z))
    return tree


if __name__=='__main__':
    assert __debug__
    tests=[]
    for m in range(1,512):
        edges=[(i,3+j) for i,j in product(range(3),repeat=2) if m>>(i*3+j)&1]
        if not (5<=len(edges)<=6):
            continue
        seen={0}
        for i in range(6):
            for x,y in edges:
                if x in seen or y in seen:
                    seen.update([x,y])
        if len(seen)==6:
            tests.append(check_patch(3,3,edges))
    print(len(tests),sum(t['signs'] for t in tests),sum(t['tests'] for t in tests))
    out=dict(patches=tests,mixed=mix(),sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    (ROOT/'results/unsplit_ports.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
