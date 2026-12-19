"""Replay actual enlarged cyclic permutations for the central moment reduction."""
from collision_paths import ROOT, direct, extend
from alternating_minors import gap_count, residual
from hashlib import sha256
from itertools import permutations
from pathlib import Path
from math import comb
import json


def close(q,s):
    a,_,c,_,_,_=direct(q,s)
    return a^c


def blocks(q,s):
    seq=[]
    while len(q)>4:
        x=len(q)-1
        assert x in (q[0],q[-1])
        b=q[0]==x
        q=q[1:] if b else q[:-1]
        seq.append(b)
    w=direct(q,s)
    for side in reversed(seq):
        w=extend(w,side,s)
    return w


def times(a,b):
    out=0
    while a:
        out^=b<<(a.bit_length()-1)
        a^=1<<(a.bit_length()-1)
    return out


def weights(k):
    # Shift by 3k-j collisions. Solve the lower triangular system on e.
    z=[]
    for e in range(k+1):
        z.append((int(e==0)+sum(a*comb(3*k+e-j,3*k) for j,a in enumerate(z)))%2)
    return z


def main():
    f=ROOT/'results/collision_paths.json'
    data=json.loads(f.read_text(encoding='utf8'))
    assert sha256((ROOT/'experiments/collision_paths.py').read_bytes()).hexdigest()==data['sha256']
    s=37
    seen={}
    for j in ('2','3'):
        for q in data['certificates'][j]['orders']:
            seen[tuple(q)]=blocks(q,s)
    orders=[tuple(q) for q in data['certificates']['2']['orders']+data['certificates']['3']['orders']]
    masks=[]
    for tail in permutations(range(1,6)):
        q=(0,)+tail
        out=0
        # The current bit is determined by the same two red-pinned states
        # even for a nonscalar open query table.
        a,_,c,_,e,_=direct(q,s)
        for i,path in enumerate(orders):
            b,_,d,_,_,g=seen[path]
            x=times(a,b)^times(c,d)^times(e,g)
            out|=((x>>(6+3*s))&1)<<i
        ans=out.bit_count()%2
        assert ans==gap_count(q,1)
        masks.append(dict(blue=q,answers=hex(out),target=ans))
    # Larger original graphs, using the combined polynomial for each path.
    extra=[]
    for n in (12,18):
        k=n//6
        orders2=[tuple(range(n)),tuple(range(1,n,2))+tuple(range(0,n,2))]
        if n==18:
            orders2.append((8,9,5,10,3,14,2,13,11,16,1,4,7,17,0,15,12,6))
        for q in orders2:
            s=6*n+1
            v=close(q,s)
            moments=[]
            for j in range(k+1):
                a=v<<(4*k+2*j+(3*k-j)*s)
                r=0
                for h in range(6*k+1):
                    if not (3*k&~h):
                        r^=(a>>(12*k-2*h+h*s))&1
                moments.append(r)
            assert sum(x*y for x,y in zip(weights(k),moments))%2==gap_count(q,k)
            c=[(v>>(2*k-2*i+i*s))&1 for i in range(k+1)]
            assert all(sum(comb(i,h)*z for i,z in enumerate(c))%2==residual(q,k,h)
                       for h in range(1,k+1))
            assert moments==[sum(comb(3*k+i-j,3*k)*z for i,z in enumerate(c))%2
                             for j in range(k+1)]
            extra.append(dict(q=q,c=c,moments=moments,weights=weights(k),target=gap_count(q,k)))
    assert extra[-1]['target']==1 and extra[-1]['moments'][0]==0 and extra[-1]['moments'][2]==1
    for k in range(1,101):
        a=weights(k)
        assert a==[comb(3*k+1,j)%2 for j in range(k+1)]
        assert all(sum(x*comb(3*k+e-j,3*k) for j,x in enumerate(a))%2==int(e==0)
                   for e in range(k+1))
    print(len(masks),len(orders),len(seen),extra)
    files=[f,Path(__file__).resolve(),ROOT/'experiments/alternating_minors.py']
    return dict(masks=masks,extra=extra,queries=len(orders),distinct=len(seen),
                hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/collision_replay.json').write_text(json.dumps(main(),indent=1)+'\n',encoding='utf8')
