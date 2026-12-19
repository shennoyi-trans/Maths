"""Check inter-bin inversion signs and full-precision central answers."""
from signed_paths import ROOT,direct
from itertools import combinations,permutations
from pathlib import Path
from hashlib import sha256
from math import comb
from random import Random
import json


def inv(xs):
    return sum(x>y for i,x in enumerate(xs) for y in xs[i+1:])


def split(q,S,a,b):
    pos={i:j for j,i in enumerate(q)}
    cell={i:(i//a,pos[i]//b) for i in S}
    row=sorted(S)
    blue=sorted(S,key=pos.get)
    cnt={}
    for v in cell.values():
        cnt[v]=cnt.get(v,0)+1
    cross=sum(t*u for (r,c),t in cnt.items() for (h,d),u in cnt.items() if r<h and c>d)
    local_r=sum(inv([cell[i][1] for i in row if cell[i][0]==r]) for r,_ in {(r,0) for r,c in cnt})
    local_b=sum(inv([cell[i][0] for i in blue if cell[i][1]==c]) for _,c in {(0,c) for r,c in cnt})
    inside=sum(inv([i for i in blue if cell[i]==v]) for v in cnt)
    assert cross+local_r+local_b+inside==inv(blue)
    return (-1)**(cross+local_r+local_b+inside)


def flips(q,S):
    x=y=0
    r={}
    for i in range(len(q)):
        r[i]=x
        x^=i in S
    c=0
    for i in q:
        if i in S:
            if y!=r[i]:
                return None
            y^=1
        else:
            c+=r[i]*y
    assert x==y==0
    return c


def central(q,k,j):
    rows=[]
    for l in range(k-j+1):
        subtotal=0
        cnt=0
        for s in combinations(range(len(q)),2*l):
            S=set(s)
            h=flips(q,S)
            if h is not None:
                cnt+=1
                subtotal+=split(q,S,3,4)*comb(h,k-l)*comb(k-l,j)
        rows.append([l,cnt,subtotal])
    return rows


def run():
    tests=0
    for n in range(1,7):
        for q in permutations(range(n)):
            for F in range(1<<n):
                split(q,{i for i in range(n) if F>>i&1},2,3)
                tests+=1
    rng=Random(74)
    for n in (71,193,418):
        for _ in range(50):
            q=rng.sample(range(n),n)
            S=set(rng.sample(range(n),rng.randrange(n+1)))
            split(q,S,rng.randint(1,n),rng.randint(1,n))
            tests+=1
    samples=[]
    for sample in json.loads((ROOT/'results/signed_replay.json').read_text())['central_determinants']:
        q=sample['q']
        rows=central(q,2,1)
        assert sum(r[-1] for r in rows)==sample['result']
        samples.append(dict(q=q,rows=rows))
    q=[4,2,9,6,13,1,14,7,0,3,12,5,11,10,8]
    P=direct(q)
    for k,j in [(5,2),(5,3),(7,4),(8,4)]:
        rows=central(q,k,j)
        assert sum(r[-1] for r in rows)==sum(v*comb(b,j) for (a,b,h),v in P.items() if not h and a+2*b==2*k)
        samples.append(dict(q=q,k=k,j=j,rows=rows))
    print(tests,[x['rows'] for x in samples])
    files=[Path(__file__).resolve(),ROOT/'experiments/signed_paths.py',ROOT/'results/signed_replay.json']
    return dict(tests=tests,samples=samples,hashes={f.name:sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/signed_bins.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
