"""All-shift component test and exact checks of stopped walk expectations."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
from math import factorial
from pathlib import Path
from random import Random
import json
from balanced_label_audit import root

ROOT=Path(__file__).resolve().parents[1]


def components(E,rows,cols,slots,L,t):
    sizes=[1]*(rows+cols)
    parent=list(range(len(sizes)))
    def find(x):
        while x!=parent[x]:
            parent[x]=parent[parent[x]]
            x=parent[x]
        return x
    hits=0
    for x,e in enumerate(slots):
        if e is None or (x+t)//L!=x//L or slots[x+t] is None:
            continue
        hits+=1
        i=find(E[e][0])
        j=find(rows+E[slots[x+t]][1])
        if i!=j:
            if sizes[i]<sizes[j]:
                i,j=j,i
            sizes[i]+=sizes[j]
            parent[j]=i
    return hits,max(sizes)


def fixture(n,r,a,seed):
    rng=Random(seed)
    clauses,E,p,q=root(n,rng)
    M=len(E)
    L=1<<a
    words=list(product(range(r),repeat=a))
    D=len(words)**2
    for _ in range(100):
        A=[rng.choice(words) for _ in range(p)]
        B=[rng.choice(words) for _ in range(q)]
        groups=defaultdict(list)
        for e,(x,y) in enumerate(E):
            groups[A[x],B[y]].append(e)
        potential=D*sum(len(es)**2 for es in groups.values())-M*M
        if potential<=6*M*D:
            break
    assert potential<=6*M*D
    H=(3*M//(D*L))*L
    assert max(map(len,groups.values()))<=H
    slots=[]
    classes=defaultdict(list)
    for typ in product([(i,j) for i in range(r) for j in range(i,r)],repeat=a):
        copies=1<<sum(i==j for i,j in typ)
        for _ in range(H//copies):
            for s in range(L):
                x=tuple(t[(s>>i)&1] for i,t in enumerate(typ))
                y=tuple(t[1-((s>>i)&1)] for i,t in enumerate(typ))
                classes[x,y].append(len(slots))
                slots.append(None)
    assert len(classes)==D and all(len(v)==H for v in classes.values())
    assert len(slots)==H*D<=3*M
    for i in range(a):
        for side in range(2):
            loads=Counter()
            for key,es in groups.items():
                loads[key[side][i]]+=len(es)
            assert max(loads.values())*r<=3*M
    out=[]
    for shuffled in (False,True):
        slots=[None]*len(slots)
        for key,es in groups.items():
            pos=classes[key][:]
            if shuffled:
                rng.shuffle(pos)
            for s,e in zip(pos,es):
                slots[s]=e
        assert sorted(e for e in slots if e is not None)==list(range(M))
        all_t={t:components(E,p,q,slots,L,t) for t in range(-L,L) if t}
        out.append(dict(shuffled=shuffled,shift_hits_and_max=all_t,
                        peak=max(v[1] for v in all_t.values()),
                        slot_digest=sha256(str(slots).encode()).hexdigest()))
    return dict(n=n,r=r,a=a,seed=seed,M=M,H=H,scaled_potential=potential,
                max_load=max(map(len,groups.values())),tests=out)


def exact():
    # Subdivided two-literal clause with two degree-one variables,
    # both directions through the same permutation.
    E=[(0,3),(1,3),(0,4),(2,4)]
    owner=defaultdict(list)
    for e,pair in enumerate(E):
        for v in pair:
            owner[v].append(e)
    L=4
    depth=3
    # Constant symbols on both coordinates for the permutation test.
    N=8
    histories=Counter()
    def walk(t,edge,side,pairs,k):
        fixed=dict(pairs)
        assert edge not in fixed.values()
        for pos in range(N):
            if pos in fixed:
                continue
            j=pos+(t if side==0 else -t)
            if j//L!=pos//L:
                continue
            step=pairs+((pos,edge),)
            if j in fixed:
                histories[tuple(sorted(step))]+=1
                continue
            seen={v for _,e in step for v in E[e]}
            for arrival in range(len(E)):
                if arrival==edge or arrival in fixed.values():
                    continue
                new=step+((j,arrival),)
                if seen.intersection(E[arrival]) or k==depth:
                    histories[tuple(sorted(new))]+=1
                    continue
                v=E[arrival][1-side]
                for nxt in owner[v]:
                    if nxt!=arrival:
                        walk(t,nxt,1-side,new,k+1)
    for t,e,side in product(range(-L,L),range(4),range(2)):
        if t:
            walk(t,e,side,(),1)

    def count(slots):
        loc={e:i for i,e in enumerate(slots)}
        def go(t,e,side,seen,used,k):
            assert e not in used
            pos=loc[e]
            j=pos+(t if side==0 else -t)
            if j//L!=pos//L or slots[j]>=4:
                return 0
            f=slots[j]
            seen=seen.union(E[e])
            if f in used or seen.intersection(E[f]) or k==depth:
                return 1
            return sum(go(t,g,1-side,seen.union(E[f]),used|{e,f},k+1)
                       for g in owner[E[f][1-side]] if g!=f)
        return sum(go(t,e,side,set(),set(),1)
                   for t,e,side in product(range(-L,L),range(4),range(2)) if t)
    def numerator(prefix):
        s=0
        for assignments,mult in histories.items():
            if any((pos<len(prefix) and prefix[pos]!=e) or
                   (pos>=len(prefix) and e in prefix) for pos,e in assignments):
                continue
            left=sum(pos>=len(prefix) for pos,e in assignments)
            s+=mult*factorial(N-len(prefix)-left)
        return s
    prefix=()
    trace=[]
    for i in range(N+1):
        vals=[count(prefix+p) for p in permutations(sorted(set(range(N))-set(prefix)))]
        assert sum(vals)==numerator(prefix)
        mu=Fraction(sum(vals),len(vals))
        trace.append(str(mu))
        if i<N:
            choices=[(numerator(prefix+(j,)),j) for j in range(N) if j not in prefix]
            assert sum(z for z,j in choices)==sum(vals)
            best,obj=min(choices)
            assert Fraction(best,factorial(N-i-1))<=mu
            prefix+=(obj,)
    return dict(permutations=factorial(N),distinct_events=len(histories),
                expected=trace,chosen=prefix,certificates=count(prefix))


if __name__=='__main__':
    out=dict(status='finite all-shift packing and conditional-expectation checks',
             exact=exact(),cases=[fixture(8192,2,3,736),fixture(32768,2,4,348)])
    out['sha256']={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()
                   for p in [Path(__file__).resolve(),ROOT/'experiments/balanced_label_audit.py']}
    (ROOT/'results/shift_packing.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(out['exact'])
    print([(c['M'],[x['peak'] for x in c['tests']]) for c in out['cases']])
