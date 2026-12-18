"""Integer audit for Sections 6-7 of multiscale-filter.md."""
import json
from collections import Counter
from hashlib import sha256
from pathlib import Path
from exterior_completion import cycles,perm_bits

ROOT=Path(__file__).resolve().parents[1]


def bits(mask):
    while mask:
        a=mask & -mask
        yield a.bit_length()-1
        mask-=a


def subsets(mask):
    s=mask
    while True:
        yield s
        if not s:
            return
        s=(s-1)&mask


def fwt(v):
    v=list(v)
    h=1
    while h<len(v):
        for j in range(0,len(v),2*h):
            for i in range(j,j+h):
                v[i],v[i+h]=v[i]+v[i+h],v[i]-v[i+h]
        h*=2
    return v


def maskof(s):
    return sum(1<<i for i in set(s))


def audit(p,q,expected):
    n=len(p)
    end=1<<n
    allbits=end-1
    pi=[p.index(i) for i in range(n)]
    qi=[q.index(i) for i in range(n)]
    P,Q=perm_bits(p),perm_bits(q)
    ok=[not (x&~(P[x]|Q[x])) for x in range(end)]
    solutions=[x for x in range(end) if ok[x]]
    assert expected==len(solutions)
    starts=[x&~P[x] for x in range(end)]
    w=Counter(starts[x] for x in solutions)
    fw=fwt(w[i] for i in range(end))
    assert fw[0]==expected
    numbers=Counter()
    cc=list(cycles(p))
    def backward(i):
        j=i
        while True:
            yield j
            j=pi[j]
            if i==j:
                return
    paths=[list(backward(t)) for t in range(n)]
    guards=[maskof([pi[t],p[t],qi[p[t]],pi[q[t]]]) for t in range(n)]
    conflicts=[maskof([t,pi[t],qi[t],p[t],qi[p[t]],q[t],pi[q[t]]]) for t in range(n)]
    for t,g in enumerate(guards):
        assert not g&(1<<t) and not g&~conflicts[t]
    # Eliminate an independent set. Evaluate all exterior assignments,
    # including inconsistent ones, without a call to the solution oracle.
    group=0
    for t in range(n):
        if not conflicts[t]&group:
            group|=1<<t
    assert group.bit_count()*7>=n
    exterior=allbits^group
    untouched=allbits^(group|P[group]|Q[group])
    hist=Counter()
    fibers=Counter(x&exterior for x in solutions)
    for e in subsets(exterior):
        allowed=not (e&untouched&~(P[e]|Q[e]))
        free=0
        for t in bits(group):
            a=bool((P[e]|Q[e])>>t&1)
            b=not ((e&~Q[e])>>p[t]&1 or (e&~P[e])>>q[t]&1)
            assert (e&guards[t])!=guards[t] or (a and b)
            allowed &= a or b
            free+=a and b
        assert fibers[e]==(int(allowed)<<free)
        if allowed:
            hist[free]+=1
    for precision in range(1,group.bit_count()+2):
        low=sum(m<<f for f,m in hist.items() if f<precision)
        assert (expected-low)%(1<<precision)==0
        numbers['low_bits']+=1
    numbers['exteriors']+=1<<exterior.bit_count()
    for x in solutions:
        start=starts[x]
        gaps={}
        runs=[]
        for C in cc:
            if not maskof(C)&x:
                runs.append(maskof(C))
        for i in bits(start):
            gap=0
            for j in paths[pi[i]]:
                if x>>j&1:
                    break
                gap|=1<<j
            gaps[i]=gap
            runs.append(gap)
        assert sum(runs)==allbits^x
        for a in subsets(start):
            z=x|sum(gaps[i] for i in bits(a))
            assert ok[z] and starts[z]==start^a
            numbers['deleted_subsets']+=1
        # Small thresholds check the reconstruction even though they
        # need not pay the global entropy cost of Lemma 9.
        for L,M in [(2,3),(3,5)]:
            U=sum(r for r in runs if r.bit_count()>=M)
            mid=sum(r for r in runs if L<=r.bit_count()<M)
            if not U:
                continue
            candidates=[t for t in bits(U) if (U>>p[t]&1) and not (mid>>qi[p[t]]&1)]
            keep=[]
            for t in candidates:
                if all(qi[p[t]]!=v and qi[p[v]]!=t for v in keep):
                    keep.append(t)
            assert len(keep)*3>=len(candidates)
            for S in subsets(maskof(keep)):
                filled=x|U
                record=[]
                for t in bits(S):
                    length=0
                    for j in paths[qi[p[t]]]:
                        if (x|U)>>j&1:
                            break
                        length+=1
                        filled|=1<<j
                    assert length<L
                    record.append(length)
                y=filled&~S
                assert ok[y] and U&~y==S
                recovered=y&~U
                for t,length in zip(bits(U&~y),record):
                    recovered &= ~maskof(paths[qi[p[t]]][:length])
                assert recovered==x
                numbers['decoded']+=1
                numbers['nonempty_side_records']+=int(any(record))
        for t,g in enumerate(guards):
            if g&x==g:
                y=x^(1<<t)
                assert ok[y] and starts[y]^start==1<<p[t]
                numbers['direct_flips']+=1
            B=3
            z=x
            for a in bits(g|(1<<t)):
                path=paths[a][:B]
                if len(paths[a])>B and not x&maskof(path):
                    break
                for v in path:
                    if x>>v&1:
                        break
                    z|=1<<v
            else:
                y=z^(1<<t)
                assert ok[y] and ok[z] and starts[y]^starts[z]==1<<p[t]
                numbers['suffix_pairs']+=1
    for s,b in w.items():
        # Every deleted subset has the asserted minimum multiplicity.
        d={}
        for i in bits(s):
            d[i]=next(j for j,v in enumerate(paths[pi[i]],1) if s>>v&1)
        for a in subsets(s):
            mult=w[s^a]
            for i in bits(a):
                mult*=d[i]-1
            assert mult>=b
    # Independent full spectrum comparison. Use all masks through n=8
    # and selected masks at larger n, including all but one and all sites.
    blocked=[]
    for t,g in enumerate(guards):
        blocked.append({x for x in solutions if x&g==g})
    probes=range(1,end) if n<=8 else sorted({allbits,allbits//3,allbits*2//3}|
                                        {allbits^(1<<i) for i in range(n)})
    sparse=[]
    for D in probes:
        available=allbits
        removed=set()
        chosen=[]
        for i in bits(D):
            t=pi[i]
            if available>>t&1:
                chosen.append(t)
                available&=~conflicts[t]
                removed.update(blocked[t])
        assert len(chosen)*7>=D.bit_count()
        remaining=[x for x in solutions if x not in removed]
        res=sum((-1)**((starts[x]&D).bit_count()) for x in remaining)
        assert res==fw[D]
        numbers['masks']+=1
        numbers['removed']+=len(removed)
        if D==allbits:
            sparse=[chosen,len(remaining),res]
    return dict(p=p,q=q,Z=expected,max_fiber=max(w.values()),checks=dict(numbers),
                full_mask=sparse,independent=group,free=dict(hist),
                spectrum_hash=sha256(str(fw).encode()).hexdigest())


def paired_survivors(n,twist):
    p=[i^1 for i in range(n)]
    q=[((i+2)%n)^(twist if i>=n-2 else 0) for i in range(n)]
    P,Q=perm_bits(p),perm_bits(q)
    end=1<<n
    feasible=[x for x in range(end) if not x&~(P[x]|Q[x])]
    constants=[x for x in feasible if P[x]==x]
    records=Counter()
    for s in range(end):
        if (s|P[s]|Q[s]).bit_count()!=3*s.bit_count():
            continue
        fibers=Counter(x&~s for x in feasible)
        shown=[x&~s for x in constants if not Q[x]&s]
        assert len(shown)==len(set(shown))==1<<(n//2-s.bit_count())
        assert all(fibers[e]==1 for e in shown)
        records[s.bit_count(),sum(v==1 for v in fibers.values())]+=1
    return dict(n=n,twist=twist,sets=sum(records.values()),
                distribution=[[a,b,m] for (a,b),m in sorted(records.items())])


if __name__=='__main__':
    src=ROOT/'results/multiscale_filter.json'
    prior=json.loads(src.read_text())
    cases=[audit(r['p'],r['q'],r['count']) for r in prior['dense']['cases']]
    # Disconnected control with whole zero cycles.
    cases.append(audit([1,2,0,4,5,3],[2,0,1,5,3,4],25))
    counts=sum((Counter(x['checks']) for x in cases),Counter())
    print(len(cases),counts)
    print(cases[-2])
    files=[src,Path(__file__).resolve(),ROOT/'experiments/exterior_completion.py',
           ROOT/'paper/multiscale-filter.md']
    controls=[paired_survivors(n,t) for n in range(4,15,2) for t in (0,1)]
    print('paired independent sets',sum(c['sets'] for c in controls))
    out=dict(cases=cases,checks=counts,controls=controls,sha256={
        f.relative_to(ROOT).as_posix():sha256(f.read_bytes()).hexdigest() for f in files})
    (ROOT/'results/start_cancellation.json').write_text(json.dumps(out,indent=2)+'\n')
