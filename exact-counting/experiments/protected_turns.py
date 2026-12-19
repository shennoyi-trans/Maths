"""Exact protected-turn contractions and recovery tests at fixed wiring."""
from collections import Counter
from hashlib import sha256
from itertools import product, permutations
from math import factorial
from pathlib import Path
import json

from routing_blocks import ROOT, build, expand, contract, inv


def cycles(q):
    seen=set()
    ans=[]
    for i in range(len(q)):
        if i in seen:
            continue
        L=[]
        while i not in seen:
            seen.add(i)
            L.append(i)
            i=q[i]
        ans.append(L)
    return ans


def fixed(q,x):
    return all(((x>>i)^(x>>p))&1==0 for i,p in enumerate(q))


def coeff(n,clauses):
    r=len(clauses)
    s=sum(map(len,clauses))
    t=1+n+r+3*s
    return 3**(2*t)*(-6)**t*(-36)**r*(-135*54**2)**s


def solutions(n,clauses):
    return [x for x in range(1<<n) if all(
        any(((x>>(abs(i)-1))&1)==(i>0) for i in c) for c in clauses)]


def physical(n,clauses,q,twist=0):
    # Index the intervals by the original spin labels. Only the turn *ending*
    # the first interval of each variable pair changes its blue slot.
    d=build(n,clauses)
    t=d['t']
    intervals=[0,t]
    protected=[]
    for i in range(n):
        a=i+1+(t if twist>>i&1 else 0)
        protected.append(a)
        intervals.extend([a,(a+t)%(2*t)])
    intervals.extend(range(n+1,t))
    intervals.extend(range(t+n+1,2*t))
    assert sorted(intervals)==list(range(2*t))
    red={i:[] for i in intervals}
    blue={i:[] for i in intervals}
    for h,(i,j,w) in enumerate(d['edges'],2*t):
        red[i].append(h)
        blue[j].append(h)
        assert w==d['words'][h]
    sub=dict(zip(protected,(protected[i] for i in q)))
    ro=[h for i in intervals for h in red[i]+[i]]
    bo=[h for i in intervals for h in blue[i]+[sub.get(i,i)]]
    pos={h:i for i,h in enumerate(ro)}
    words=[d['words'][h] for h in ro]
    order=[pos[h] for h in bo]
    sites=expand(words,order)
    assert sorted(sites)==list(range(d['m']))
    return words,order,sites


def check(n,clauses,q,twist):
    words,order,sites=physical(n,clauses,q,twist)
    ans,v,c=contract(words,order)
    sol=solutions(n,clauses)
    use=[x for x in sol if fixed(q,x^twist)]
    sign=(-1)**inv(q)
    assert ans==coeff(n,clauses)*len(use)*sign,(n,clauses,q,twist,ans,use)
    assert v==1<<(len(clauses)+3*sum(map(len,clauses))+len(cycles(q)))
    return dict(n=n,clauses=clauses,q=q,twist=twist,sign=sign,sites=len(sites),
                visits=v,cycles=c,solutions=sol,retained=use,scalar=ans)


def table_checks():
    tested=0
    for n in range(1,8):
        mass=[Counter() for _ in range(1<<n)]
        signed=[0]*(1<<n)
        for q in permutations(range(n)):
            a=len(cycles(q))
            sign=(-1)**inv(q)
            assert sign==(-1)**(n-a)
            for x in range(1<<n):
                if fixed(q,x):
                    mass[x][a]+=1
                    signed[x]+=sign
                tested+=1
        for x,p in enumerate(mass):
            k=x.bit_count()
            assert signed[x]==int(k<2 and n-k<2)
            assert sum(p.values())==factorial(k)*factorial(n-k)
            assert p[1]==factorial(n-1)*int(k in (0,n))
            assert sum(v*2**a for a,v in p.items())==factorial(k+1)*factorial(n-k+1)
            assert p[n]==1
    return tested


def labelled(n):
    # Fully physical equality instance. Includes the turn order in the query.
    rows=[]
    leaves=0
    for q in permutations(range(n)):
        a=len(cycles(q))
        diagonal=[]
        for u,v in product(range(1<<n),repeat=2):
            cs=[[i+1 if mask>>i&1 else -i-1] for mask in (u,v) for i in range(n)]
            d=check(n,cs,q,0)
            assert d['scalar']==coeff(n,cs)*(-1)**inv(q)*int(u==v and fixed(q,u))
            if d['scalar']:
                diagonal.append(u)
            leaves+=d['visits']
        assert len(diagonal)==2**a
        rows.append(dict(q=q,support=diagonal,rank=len(diagonal)))
    return dict(n=n,queries=len(rows)*4**n,leaves=leaves,rows=rows)


def run():
    tests=table_checks()
    samples=[]
    physical_tests=0
    for n,cs in [(3,[]),(3,[[1,-2,3]]),(3,[[1],[-2]]),(2,[[1],[-1]]),
                 (3,[[]]),(3,[[1,1]]),(4,[[1,-2],[3]])]:
        for q in permutations(range(n)):
            for twist in (0,(1<<n)-2):
                d=check(n,cs,q,twist)
                physical_tests+=1
                if q==tuple(range(1,n))+(0,):
                    samples.append(d)
    equality=[labelled(n) for n in (1,2)]
    files=[Path(__file__).resolve(),*(ROOT/'experiments'/f for f in
        ['routing_blocks.py','signed_central.py','signed_paths.py','signed_bins.py',
         'mixed_routing.py','disagreement_cycles.py'])]
    print(tests,physical_tests,equality)
    return dict(tested=tests,physical_tests=physical_tests,equality=equality,samples=samples,
                hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/protected_turns.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
