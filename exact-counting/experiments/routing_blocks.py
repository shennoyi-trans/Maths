"""Full signed scalar after exact local cancellations, with prescribed block orders."""
from collections import Counter
from hashlib import sha256
from itertools import permutations, product
from math import factorial
from pathlib import Path
from random import Random
import json

from signed_central import Q, build
from mixed_routing import ROOT, inv, routing, literal
from signed_paths import direct

WORDS={'pair':(1,0),'single':(0,),**Q}


def table(q):
    t=direct(q)
    return tuple(sum(v for (k,b,h),v in t.items() if not b and i==h) for i in range(6))


TAB={w:table(q) for w,q in WORDS.items()}
TURN={'pair','turn'}
DIAG={'A','B','opp'}
assert TAB['pair']==(1,0,0,1,2,2)
assert all(TAB[w][1:3]==(0,0) for w in TURN)
assert all(TAB[w][4:]==(0,0) for w in DIAG)


def expand(words,q):
    offset=[]
    n=0
    for w in words:
        offset.append(n)
        n+=len(WORDS[w])
    return [offset[i]+k for i in q for k in WORDS[words[i]]]


def contract(words,q):
    n=len(q)
    U=[i for i,w in enumerate(words) if w=='single']
    T=sum(1<<i for i,w in enumerate(words) if w in TURN) | (1<<n)
    base=len(routing(q,T))
    total=visits=0
    for flags in product([0,1],repeat=len(U)):
        mask=T+sum(bit<<i for i,bit in zip(U,flags))
        cycles=routing(q,mask)
        assert len(cycles)<=base+sum(flags)
        # Use a parity graph to impose pins and the forced inequalities.
        adj=[[] for _ in range(2*n+3)]
        def join(a,b,p):
            adj[a].append((b,p))
            adj[b].append((a,p))
        pin=2*n+2
        join(2*n,pin,0)
        join(2*n+1,pin,0)
        for L in cycles:
            for v in L[1:]:
                join(L[0],v,0)
        for i,w in enumerate(words):
            if w=='opp' or (w=='single' and not (mask>>i&1)):
                join(2*i,2*i+1,1)
        ok=True
        color={}
        component={}
        f=-1
        for root in reversed(range(pin+1)):
            if root in color:
                continue
            todo=[root]
            color[root]=0
            component[root]=f
            f+=1
            while todo:
                a=todo.pop()
                for b,p in adj[a]:
                    c=color[a]^p
                    if b in color:
                        ok &= color[b]==c
                    else:
                        color[b]=c
                        component[b]=component[root]
                        todo.append(b)
        if not ok:
            continue
        for spin in range(1<<f):
            visits+=1
            def head(a):
                c=component[a]
                return color[a]^(spin>>c&1 if c>=0 else 0)
            weight=1
            flip=set()
            for i,w in enumerate(words):
                x,Y=head(2*i),head(2*i+1)
                if mask>>i&1:
                    if x!=Y:
                        flip.add(i)
                    h=4+x if x!=Y else 3*x
                else:
                    h=x+2*Y
                weight*=TAB[w][h]
            phase=sum(head(L[0]) for L in cycles)
            phase+=sum(head(2*i+1) for i in range(n) if mask>>i&1)
            assert (-1)**phase==(-1)**inv([i for i in q if i in flip])
            total+=weight*(-1)**phase
    assert visits<=2**(base-1)*3**len(U)
    return total,visits,base


def run():
    rng=Random(197)
    trials=Counter()
    for m in range(1,6):
        for q in permutations(range(m)):
            for words in product(['pair','single'],repeat=m):
                ans,visits,base=contract(words,q)
                assert ans==sum(sign for *_,sign in literal(expand(words,q)))
                trials['pairs_and_singles']+=1
    for _ in range(160):
        m=rng.randint(1,5)
        q=rng.sample(range(m),m)
        words=rng.choices(list(WORDS),k=m)
        actual=expand(words,q)
        if len(actual)>14:
            continue
        assert contract(words,q)[0]==sum(sg for *_,sg in literal(actual))
        trials['mixed']+=1
    distribution=[]
    for m in range(9):
        hist=Counter(len(routing(q,(1<<(m+1))-1)) for q in permutations(range(m)))
        mass=sum(k*(1<<(c-1)) for c,k in hist.items())
        assert 2*mass==factorial(m)*(m+3 if m else 2)
        distribution.append(dict(turns=m,hist=hist,mass=mass,orders=factorial(m)))
    formulas=[]
    for case in json.loads((ROOT/'results/signed_central.json').read_text(encoding='utf8'))['cases']:
        d=build(case['n'],case['clauses'])
        words=[d['words'][i] for i in d['red_order']]
        q=[d['red_order'].index(i) for i in d['blue_order']]
        assert expand(words,q)==case['blue']
        total,visits,base=contract(words,q)
        assert base==2*d['t']+1 and visits==1<<(d['t']-1)
        assert total==case['scale']*case['count']
        formulas.append(dict(sites=d['m'],cycles=base,visits=visits,total=total,count=case['count']))
    files=[Path(__file__).resolve(),ROOT/'results/signed_central.json',
           *(ROOT/'experiments'/f for f in ['signed_central.py','mixed_routing.py',
             'disagreement_cycles.py','signed_bins.py','signed_paths.py'])]
    print(trials,distribution,formulas)
    return dict(tables=TAB,tests=trials,distribution=distribution,formulas=formulas,
                hashes={f.name:sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/routing_blocks.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
