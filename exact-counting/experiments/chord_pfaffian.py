"""Independent signed pairing recursion on the actual port graph for (17)."""
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
from itertools import permutations
import json
from chord_cancellation import direct, sign, rank

ROOT = Path(__file__).resolve().parents[1]


def verify(p):
    k = len(p)
    ports = 6*k
    graph = [[] for _ in range(ports)]
    chord = []
    def add(i,j,w,d):
        if i>j:
            i,j = j,i
        graph[i].append((j,w,d))
    for j in range(2*k):
        a = 3*j
        for x,y in [(0,1),(0,2),(1,2)]:
            add(a+x,a+y,sign(y-x==2),j%2)
        add(a+2,(a+3)%ports,1,0)
    for i,r in enumerate(p):
        a,b = sorted([6*i+4,6*r+1])
        chord.append((a,b))
        add(a,b,1,0)
    @lru_cache(None)
    def pf(mask):
        if mask==0:
            return (1,)+(0,)*k
        a = (mask&-mask).bit_length()-1
        m = mask^(1<<a)
        out = [0]*(k+1)
        for b,w,d in graph[a]:
            if m>>b & 1:
                v = pf(m^(1<<b))
                coef = w*sign((m&((1<<b)-1)).bit_count())
                for i in range(k+1-d):
                    out[i+d] += coef*v[i]
        return tuple(out)
    crosses = [sum(int((a<c<b)^(a<d<b))<<j for j,(c,d) in enumerate(chord))
               for a,b in chord]
    layers = [[0]*(k+1) for _ in range(k+1)]
    mobius = [sign(sum(((crosses[i] & mask).bit_count()) for i in range(k) if mask>>i&1)//2)
              for mask in range(1<<k)]
    for i in range(k):
        for S in range(1<<k):
            if S>>i & 1:
                mobius[S] -= mobius[S^(1<<i)]
    nz = 0
    for S,v in enumerate(mobius):
        if not v:
            continue
        nz += 1
        r = rank([row&S for j,row in enumerate(crosses) if S>>j&1])
        assert abs(v)==1<<(S.bit_count()-r//2)
        mask = (1<<ports)-1
        for j,(a,b) in enumerate(chord):
            if S>>j&1:
                v *= sign((mask&((1<<b)-(2<<a))).bit_count())
                mask ^= (1<<a)|(1<<b)
        for i,c in enumerate(pf(mask)):
            layers[S.bit_count()][k-i] += v*c
    F = direct(p)[0]
    assert [sum(x) for x in zip(*layers)]==F
    for h in range(1,k+1):
        assert all((sum(x)-f)%(1<<h)==0 for x,f in zip(zip(*layers[:2*h-1]),F))
    return dict(p=p,F=F,nz=nz,layers=layers)


def run():
    assert __debug__
    graphs = [verify(p) for k in range(1,7) for p in permutations(range(k))
              if k<=4 or all(x not in (i,(i+1)%k) for i,x in enumerate(p))]
    graphs += [verify((2,3,4,6,7,0,1,5))]
    sources = [Path(__file__),ROOT/'experiments/chord_cancellation.py',ROOT/'paper/chord-cancellation.md']
    data = dict(count=len(graphs),precisions=sum(len(r["p"]) for r in graphs),
                nonzero=sum(r["nz"] for r in graphs),examples=graphs,
                sources={x.name:sha256(x.read_bytes()).hexdigest() for x in sources})
    print(data['count'],data['precisions'],data['nonzero'])
    (ROOT/'results/chord_pfaffian.json').write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='utf8')


if __name__=='__main__':
    run()
