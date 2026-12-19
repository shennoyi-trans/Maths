"""Dense reference windows and a family requiring many windows."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import permutations
import json
from math import comb
from pathlib import Path
from random import Random

from mixed_routing import ROOT, literal, routing, blue_turn, inv, markword, bins, split_sign


def Q(C,A):
    return inv(markword(C,A))&1


def expansion(q,T,R):
    n=len(q)
    C=routing(q,T)
    # F alone need not close. Use the same cycle order even for off-shell terms.
    C=[L for L in C if len(L)>3]+[L for L in C if len(L)<=3]
    groups=bins(C,3)
    base=Q(C,R)
    linear=[Q(C,R^(1<<i))^base^Q(C,1<<i) for i in range(n)]
    answer=Counter()
    stats=Counter()
    # Eliminate the two outgoing wire toggles at each site independently.
    # No chord test has yet been imposed.
    for F in range(1<<n):
        h=F.bit_count()
        E=F^R
        phase=base+sum(linear[i] for i in range(n) if F>>i&1)
        phase+=int(split_sign(groups,F)<0)
        z={}
        free=[]
        possible=True
        for L in C:
            t=0
            pin=None
            for a in L:
                z[a]=t
                if a>=2*n:
                    if pin is not None and pin!=t:
                        possible=False
                    pin=t
                t^=E>>(a//2)&1
            if t:
                possible=False
            if pin is None:
                free.append(L)
            elif pin:
                for a in L:
                    z[a]^=1
        if not possible:
            continue
        assert phase%2==Q(C,E)
        for k in range(1<<len(free)):
            H=z.copy()
            for j,L in enumerate(free):
                for a in L:
                    H[a]^=(k>>j)&1
            fail=sum((H[2*i]==H[2*i+1])<<i for i in range(n))
            if fail&F&~R:
                continue
            violations=2*h+(fail&R).bit_count()
            stats['candidates']+=1
            if violations>3*h:
                assert fail&E
                stats['cut']+=1
                continue
            j=(fail&R&~F).bit_count()
            corr=sum((-1)**k*comb(j,k) for k in range(min(j,h)+1))
            assert corr==int(not (fail&E))
            if not corr:
                stats['inversion']+=1
                continue
            sign=phase+sum(H[a]*blue_turn(a,T) for a in H)+sum(H[L[0]] for L in C)
            answer[h]+=(-1)**sign*corr
            stats['accepted']+=1
    return answer,stats


def run():
    rng=Random(810)
    stats=Counter()
    witness=None
    for n in range(1,7):
        for q in permutations(range(n)):
            walks=list(literal(q))
            for R in ((1<<n)-1,rng.getrandbits(n)):
                T=rng.getrandbits(n+1)
                ans,s=expansion(q,T,R)
                direct=Counter()
                for S,x,y,sign in walks:
                    E=((x^y)&T)|(S&~T)
                    direct[(R^E).bit_count()]+=sign
                assert dict(ans)==dict(direct)
                stats.update(s)
                stats['windows']+=1
                if s['inversion'] and s['cut'] and witness is None:
                    witness=dict(q=q,T=T,R=R,counts=s,answer=sorted(ans.items()))
    family=[]
    for j in range(1,8):
        q=[i^1 for i in range(2*j)]
        walks=list(literal(q))
        assert len(walks)==(3**j+(-1)**j)//2
        assert all(sg==1 for _,_,_,sg in walks)
        if j<=4:
            for T in range(1<<(2*j)):
                freq=Counter(((x^y)&T)|(S&~T) for S,x,y,sg in walks)
                assert max(freq.values())<=2**j
        family.append(dict(pairs=j,walks=len(walks)))
    files=[Path(__file__).resolve(),*(ROOT/'experiments'/f for f in
                 ['mixed_routing.py','disagreement_cycles.py','signed_bins.py','signed_paths.py'])]
    print(stats,witness,family)
    return dict(stats=stats,witness=witness,family=family,
                hashes={f.name:sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/routing_balls.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
