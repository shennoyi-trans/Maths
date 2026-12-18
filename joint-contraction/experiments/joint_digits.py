"""Check the two-line certificates over the integers. Low bit comes first."""
from collections import Counter
from itertools import product, permutations
from ternary_ring import effective,route
from hashlib import sha256
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
F=(1,1,1,0)
G=(0,1,1,-1)
I=(1,0,0,1)
def kron(a,b):
    return tuple(a[2*(i%2)+j%2]*b[2*(i//2)+j//2] for i,j in product(range(4),repeat=2))


def mul(a,b):
    return tuple(sum(a[4*i+k]*b[4*k+j] for k in range(4)) for i,j in product(range(4),repeat=2))


def load():
    return [json.loads(line) for line in (ROOT/'results/joint_paths.jsonl').read_text().splitlines()]


def unpack(w):
    n,kind,j,f=w['witness']
    assert n==13 and kind==f==0
    paths=[[n,*range(j)], [n+1,*range(j,n)]]
    assert sorted(w['rows'])==sorted((1<<a)|(1<<b) for p in paths for a,b in zip(p,p[1:]))
    assert all(not r>>i&1 for i,r in enumerate(w['rows']))
    return n,j


def direct(w):
    n,j=unpack(w)
    out=[0]*16
    for x in range(1<<(n+2)):
        v=1
        for i,r in enumerate(w['rows']):
            v*=((5,-1),(-2,0))[x>>i&1][int(bool(r&x))]
            if not v:break
        if v:
            for s in range(4):
                if (s&1 and x>>(j-1)&1) or (s&2 and x>>(n-1)&1):continue
                out[4*s+(x>>n)] += v
    return tuple(out)


def norm(a,m):
    t=pow(a[0],-1,m)
    return tuple(x*t%m for x in a)


def flatten(a):
    return [[a[4*(i+2*k)+j+2*l] for k,l in product(range(2),repeat=2)]
            for i,j in product(range(2),repeat=2)]


def mixed(a):
    # Main diagonal vector at local index 00 is a unit pivot.
    m=flatten(norm(a,9))
    return tuple((m[i][j]-m[i][0]*m[0][j])%9//3 for i,j in product(range(1,4),repeat=2))


def rank(a):
    rows=[]
    for vec in a:
        v=list(vec)
        for i,r in rows:
            v=[(x-v[i]*y)%3 for x,y in zip(v,r)]
        if any(x%3 for x in v):
            i=next(j for j,x in enumerate(v) if x%3)
            rows.append((i,[x*v[i]%3 for x in v]))
    return len(rows)


def main():
    assert __debug__
    ws=[w for w in load() if 'witness' in w]
    assert len(ws)==56
    a=[direct(w) for w in ws]
    assert all(norm(t,3)==kron(I,I) for t in a)
    for w,t in zip(ws,a):
        w.update(matrix=t,interaction=mixed(t))
    def level(v):return rank([v[i:i+3] for i in range(0,9,3)])
    dims={}
    for size in (2,5):
        group=[norm(w['matrix'],9) for w in ws if w['witness'][2]==size]
        v=[[((x-y)%9)//3 for x,y in zip(t,group[0])] for t in group]
        dims[size]=(len(v),rank(v))
    assert dims=={2:(32,15),5:(24,15)}
    counts=Counter(level(mixed(t)) for t in a)
    assert counts=={1:24,2:31,3:1}
    tests=[effective(w) for w in ('02341','03412','12340','14302')]
    assert rank(tests)==4
    def valuation(t):
        assert t%2
        i=0
        while t%3==0:
            i+=1
            t//=3
        return i
    support={(t[0],t[j]) for t in a for j in (4,8)}
    vals=Counter(valuation(c) for _,c in support)
    singles={}
    for k in range(2,7):
        singles[k]=0
        for p in permutations(range(k)):
            path=[k,*range(1,k),0]
            if any(i in path[e:e+2] for i,e in enumerate(p)):
                continue
            singles[k]+=1
            r=effective(''.join(map(str,p)))
            assert r not in (I,(2,0,0,2))
    assert effective('1254063')==I
    summary=dict(affine=dims,mixed_rank=counts,probes=tests,valuation=vals,
                 test_support=len(support),single_paths=singles)
    print(summary)
    files=['results/joint_paths.jsonl','experiments/joint_digits.py','experiments/joint_paths.cpp',
           'experiments/ternary_ring.py','experiments/one_ring_middle.py']
    result=dict(summary=summary,witnesses=ws,source={
        f:sha256((ROOT/f).read_bytes()).hexdigest() for f in files})
    (ROOT/'results/joint_digits.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')


if __name__=='__main__':
    main()
