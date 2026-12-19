"""Compare literal signs, exact sixth-root partial sums and surviving supports."""
from itertools import product
from collections import Counter
from hashlib import sha256
from pathlib import Path
from random import Random
import json
from protected_turns import ROOT,solutions


def add(u,v):
    return u[0]+v[0],u[1]+v[1]


def times(u,v):
    x,y=u
    a,b=v
    return x*a-y*b,x*b+y*a-y*b


def w(k):
    return [(1,0),(0,1),(-1,-1)][k%3]


def local(bits,signs):
    missing=[i for i,b in enumerate(bits) if b<0]
    raw=(0,0)
    for fill in product([0,1],repeat=len(missing)):
        t=list(bits)
        for i,x in zip(missing,fill):
            t[i]=x
        if len({a^b for a,b in zip(t,signs)})>1:
            raw=add(raw,w(sum(t)))
    ell=sum(b for b in bits if b>=0)
    ans=w(ell+2*len(missing))
    if len(missing)%2:
        ans=tuple(-x for x in ans)
    for u in (0,1):
        if all(b<0 or b==u^s for b,s in zip(bits,signs)):
            ans=add(ans,tuple(-x for x in w(ell+sum(u^signs[i] for i in missing))))
    assert raw==ans
    kills=(len(missing)>=2 and len({signs[i] for i in missing})==2) or (
            not missing and len({a^b for a,b in zip(bits,signs)})==1)
    assert (ans==(0,0))==kills
    return ans


L={(b,s):local(b,s) for b in product([-1,0,1],repeat=3) for s in product([0,1],repeat=3)}


def check(n,seq,neg):
    occ=[[j for j,i in enumerate(seq) if i==v] for v in range(n)]
    signs=[tuple(neg>>j&1 for j in row) for row in occ]
    cs=[[(seq[j]+1)*(-1)**(neg>>j&1) for j in range(i,i+3)] for i in range(0,3*n,3)]
    count=len(solutions(n,cs))
    full=Counter(sum(int(not all(((x>>(abs(i)-1))&1)==(i>0) for i in c))<<j
                     for j,c in enumerate(cs)) for x in solutions(n,cs))
    total=(0,0)
    allowed=survive=0
    for mask in range(1<<n):
        if any(len(rest)>=2 and len(set(rest))==2 for rest in
               [[s for j,s in zip(row,ss) if not mask>>(j//3)&1] for row,ss in zip(occ,signs)]):
            assert not full[mask]
            continue
        allowed+=1
        acc=(0,0)
        for sub in range(1<<n):
            if sub&~mask:
                continue
            term=(1,0)
            for row,ss in zip(occ,signs):
                bits=tuple((sub>>(j//3)&1) if mask>>(j//3)&1 else -1 for j in row)
                term=times(term,L[bits,ss])
            acc=add(acc,term)
        assert acc[1]==0
        assert acc[0]==(-3)**(n-mask.bit_count())*full[mask]
        survive+=int(acc[0]!=0)
        total=add(total,times(((-1)**(n-mask.bit_count())*3**mask.bit_count(),0),acc))
    assert total==(3**n*count,0)
    return dict(clauses=cs,count=count,allowed=allowed,survive=survive,
                by_all_true={str((1<<n)-1-k):v for k,v in full.items()})


def run():
    rng=Random(92)
    rows=[]
    stats=Counter()
    for n in range(3,9):
        for j in range(14):
            seq=[i for i in range(n) for i in (i,(i+1)%n,(i+2)%n)]
            neg=sum(1<<(3*i) for i in range(n))
            if j:
                rng.shuffle(seq)
                neg=rng.getrandbits(3*n)
            d=check(n,seq,neg)
            stats.update(tests=1,allowed=d['allowed'],survive=d['survive'],all=2**n)
            if not j:
                rows.append(d)
    print(stats)
    print([(len(d['clauses']),d['allowed'],d['survive']) for d in rows])
    files=[Path(__file__).resolve(),ROOT/'experiments/protected_turns.py']
    return dict(stats=stats,windows=rows,local_checks=len(L),
                hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/clause_support.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
