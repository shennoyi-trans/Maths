"""Exact cycle moments with fixed connections and locally shuffled orders."""
from collections import Counter
from hashlib import sha256
from itertools import permutations,product
from math import factorial,prod
from pathlib import Path
import json
from mixed_routing import ROOT,routing
from routing_blocks import build,contract


def cyc(p):
    seen=set()
    c=0
    for i in range(len(p)):
        if i not in seen:
            c+=1
            while i not in seen:
                seen.add(i)
                i=p[i]
    return c


def check(d):
    n=factorial(d-1)
    count=0
    for X in permutations(range(d)):
        mass=0
        for tail in permutations(range(1,d)):
            order=(0,)+tail
            p=[0]*d
            for i,a in enumerate(order):
                p[a]=X[order[i-1]]
            mass+=1<<cyc(p)
        assert mass==n*(2+sum(i!=a for i,a in enumerate(X)))
        count+=n
    return count


def windows(groups):
    n=sum(map(len,groups))
    assert sorted(a for g in groups for a in g)==list(range(n))
    hist=Counter()
    for ordered in product(*(permutations(g) for g in groups)):
        q=sum(ordered,())
        hist[len(routing(q,(1<<(n+1))-1))]+=1
    mass=sum((1<<(k-1))*v for k,v in hist.items())
    count=sum(hist.values())
    cap=prod(len(g)+2 for g in groups)
    assert mass<=count*cap
    return dict(groups=groups,hist=hist,mass=mass,orders=count,cap=cap)


def run():
    tested=sum(check(d) for d in range(1,7))
    patterns=[[[0,2,4],[1,3,5]],[[7,4,0],[6],[1,3,2,5]],
              [[3,7,0,9],[2,6,5],[1,4,8]],
              [[0,2,4,6,8],[1,3,5,7,9]],[[0,1,2,3],[4,5,6,7]]]
    examples=[windows(g) for g in patterns]
    d=build(1,[[1],[-1]])
    words=[d['words'][i] for i in d['red_order']]
    q=[d['red_order'].index(i) for i in d['blue_order']]
    assert [i for i,u in enumerate(q) if words[u]=='turn'][1:3]==[8,10]
    before=contract(words,q)
    q[8],q[10]=q[10],q[8]
    after=contract(words,q)
    assert before[0]==0 and after[0]!=0
    witness=dict(clauses=[[1],[-1]],swap=[8,10],before=before,after=after)
    print(tested,examples)
    files=[Path(__file__).resolve(),*(ROOT/'experiments'/f for f in
               ['mixed_routing.py','routing_blocks.py','signed_central.py','signed_paths.py',
                'signed_bins.py','disagreement_cycles.py'])]
    return dict(moment_tests=tested,examples=examples,witness=witness,
                hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/routing_windows.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
