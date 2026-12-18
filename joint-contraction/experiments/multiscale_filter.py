"""Exact finite checks for multiscale-filter.md. No asymptotic solver required."""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations,product,permutations
from math import comb,prod
from pathlib import Path
from hashlib import sha256
from random import Random
import json
from phase_bins import ROOT,table,polynomial,sparsify,paired
from exterior_completion import cycles,mult,layers


def dfs(b,edges):
    adj=[set() for _ in range(b)]
    for a,c in edges:
        adj[a].add(c)
        adj[c].add(a)
    seen=set()
    tree=[]
    order=[]
    stack=[(None,0)]
    while stack:
        u,v=stack.pop()
        if v in seen:
            continue
        seen.add(v)
        order.append(v)
        if u is not None:
            tree.append((u,v))
        stack.extend((v,w) for w in sorted(adj[v]-seen,reverse=True))
    assert len(order)==b
    return order,tree


def thin(order,edges,ids,D,use_barrier,signs=None):
    # IDs are physical edge occurrences. Tie breaking can split a vertex.
    where={v:i for i,v in enumerate(order)}
    incidences=sorted((where[v],i,j) for i in ids for j,v in enumerate(edges[i]))
    cell={(i,j):pos//D for pos,(_,i,j) in enumerate(incidences)}
    reps={}
    projected=[]
    adj=defaultdict(set)
    for i in ids:
        u,v=cell[i,0],cell[i,1]
        lifts=[(u,v)] if signs is None else [(2*u+j,2*v+(j^signs[i])) for j in (0,1)]
        for a,c in lifts:
            a,c=sorted((a,c))
            if a!=c:
                projected.append((a,c))
                reps.setdefault((a,c),i)
                adj[a].add(c)
                adj[c].add(a)
    chosen=[]
    cert=[]
    if use_barrier:
        unseen=set(adj)
        while unseen:
            group=[min(unseen)]
            unseen.remove(group[0])
            for v in group:
                for u in sorted(adj[v]&unseen):
                    group.append(u)
                    unseen.remove(u)
            group.sort()
            ren={v:i for i,v in enumerate(group)}
            E=[(ren[a],ren[c]) for a,c in projected if a in ren]
            W,data=sparsify(len(group),E)
            cert.append(dict(vertices=group,certificate=data))
            chosen.extend(reps[group[a],group[c]] for a,c in W)
    else:
        # Full quotient, ratio one. Only for small finite audits.
        chosen=list(reps.values())
    assert set(chosen)<=set(ids)
    chosen=set(chosen)
    if signs is None and D>=64 and use_barrier:
        assert D*len(chosen)<=32*len(ids)
    if signs is not None and D>=256 and use_barrier:
        assert D*len(chosen)<=64*len(ids)+16*D
    return sorted(chosen),cert


def graph(b,offset):
    triples=[(i,(i+1)%b,(i+offset)%b) for i in range(b)]
    edges=[e for t in triples for e in combinations(t,2) if e[0]!=e[1]]
    order,T=dfs(b,edges)
    return triples,edges,order,T


@lru_cache(None)
def beta(j,k):
    if j==0:
        return 1
    return 0 if j<=k else (-1)**(j-k)*comb(j-1,k)


@lru_cache(None)
def filter_value(N,k,q):
    return sum(comb(N,j)*beta(j,k) for j in range(min(N,q)+1))


def small(b,offset,D):
    triples,edges,order,T=graph(b,offset)
    levels=[list(range(len(edges)))]
    while levels[-1]:
        nxt,_=thin(order,edges,levels[-1],D,False)
        if len(nxt)>=len(levels[-1]):
            break
        levels.append(nxt)
    records=[]
    full=0
    for c in product(range(3),repeat=b):
        KT=sum(c[i]!=c[j] for i,j in T)
        seq=tuple(sum(c[edges[e][0]]!=c[edges[e][1]] for e in ids) for ids in levels)
        assert all(a<=17*D*max(KT,t) for a,t in zip(seq,seq[1:]))
        exact=prod([2,-2,1][v] for v in c)*prod(table[tuple(c[i] for i in t)] for t in triples)
        assert not exact%(1<<(b+seq[0]))
        P=polynomial(c,triples)
        assert sum(P)==exact
        records.append((KT,seq,P,c))
        full+=exact>>b
    if b<=4:
        perms=[[(i-d)%b for i in range(b)] for d in [0,1,offset]]
        for twist in [0,1]:
            value=sum(paired.eliminate(paired.full_cnf(perms,twist,[0]*(3*b)))[0].values())
            assert value==full+(-1)**twist*(-2)**b
    tests=[]
    witness=None
    for k in range(min(8,b)+1):
        # Exhaustive tight caps at each layer, to force real overflows
        # even with graphs too small to activate the asymptotic cap.
        caps=[max(seq[i] for t,seq,P,c in records if t<=k and seq[i+1]<=k)
              for i in range(len(levels)-1)]
        assert all(q<=17*D*k for q in caps)
        total=0
        overflow=Counter()
        for t,seq,P,c in records:
            if t>k:
                continue
            factors=[filter_value(n,k,q) for n,q in zip(seq,caps)]
            f=prod(factors)*int(seq[-1]<=k)
            assert f==int(seq[0]<=k)
            for i,(n,q) in enumerate(zip(seq,caps)):
                if n>q and factors[i] and seq[-1]<=k:
                    killer=max(j for j,x in enumerate(seq) if x>k)
                    assert killer>i and not factors[killer]
                    overflow[i]+=1
                    if witness is None or abs(factors[i])>max(map(abs,witness['factors'])):
                        witness=dict(k=k,c=c,counts=seq,caps=caps,factors=factors,killer=killer)
            total+=sum(P[:k+1])*f
        assert not total%(1<<b)
        assert (full-(total>>b))%(1<<(k+1))==0
        tests.append(dict(k=k,caps=caps,overflows=dict(overflow),filtered=total>>b))
    return dict(b=b,offset=offset,D=D,tree=T,levels=levels,full=full,
                tests=tests,witness=witness,colourings=len(records))


def large():
    b=80
    triples,edges,order,T=graph(b,17)
    ids=list(range(len(edges)))
    nxt,cert=thin(order,edges,ids,64,True)
    rng=Random(20261216)
    patterns=Counter()
    for t in range(250):
        for changes in [1,2,4,8,16]:
            changed=set(rng.sample(T,changes))
            c=[0]*b
            for u,v in T:
                c[v]=(c[u]+(rng.randint(1,2) if (u,v) in changed else 0))%3
            n=sum(c[u]!=c[v] for u,v in edges)
            m=sum(c[edges[j][0]]!=c[edges[j][1]] for j in nxt)
            assert n<=17*64*max(changes,m)
            patterns[changes,n,m]+=1
    return dict(b=b,offset=17,size=len(ids),chosen=nxt,cert=cert,patterns=len(patterns),
                trials=sum(patterns.values()))


def inversion():
    count=0
    for n in range(13):
        for k in range(n+1):
            f=sum(sum((-1)**(len(S)-a)*comb(len(S),a) for a in range(min(k,len(S))+1))
                  for j in range(n+1) for S in combinations(range(n),j))
            assert f==filter_value(n,k,n)==int(n<=k)
            count+=1
    assert filter_value(2,1,2)==0
    bad=sum(comb(2,i)*comb(2,j)*beta(i,1)*beta(j,1)
            for i in range(3) for j in range(3-i))
    assert bad==-1
    return dict(tests=count,total_degree_counterexample=bad)


def flip_setup(p,q):
    # Keep all but one edge of every p-cycle, then connect these paths.
    n=len(p)
    edges=list(enumerate(p))+list(zip(q,p))
    cs=list(cycles(p))
    path=[i for C in cs for i in C[:-1]]
    comp={i:j for j,C in enumerate(cs) for i in C}
    for i in range(n,2*n):
        a,b=map(comp.get,edges[i])
        if a!=b:
            comp={v:(a if c==b else c) for v,c in comp.items()}
            path.append(i)
    if len(path)<n-1:
        return None
    order,T=dfs(n,[edges[i] for i in path])
    gauge=[0]*n
    for a,b in T:
        gauge[b]=1^gauge[a]
    signs=[1^gauge[a]^gauge[b] for a,b in edges]
    assert all(signs[i]==0 for i in path)
    return edges,cs,path,order,signs


def return_poly(p,q,cs,x):
    A,E,R=(1,1,0,1),(-1,-1,0,0),(1,0,-1,0)
    total=[1]
    for C in cs:
        mats=[(1,0,0,1)]
        for i in C:
            base=E if not x[p[i]] else A
            real=E if x[q[i]] else A
            if x[i]:
                base,real=mult(R,base),mult(R,real)
            diff=tuple(a-b for a,b in zip(real,base))
            if any(diff):
                out=[mult(z,base) for z in mats]+[(0,)*4]
                for j,z in enumerate(mats):
                    out[j+1]=tuple(a+b for a,b in zip(out[j+1],mult(z,diff)))
                mats=out
            else:
                mats=[mult(z,base) for z in mats]
        tr=[z[0]+z[3] for z in mats]
        out=[0]*(len(total)+len(tr)-1)
        for i,a in enumerate(total):
            for j,b in enumerate(tr):
                out[i+j]+=a*b
        total=out
    return total


def dense(p,q,D=6):
    n=len(p)
    setup=flip_setup(p,q)
    if setup is None:
        # Split components and convolve at the caller when needed.
        return None
    edges,cs,path,order,signs=setup
    levels=[list(range(2*n))]
    while levels[-1]:
        nxt,_=thin(order,edges,levels[-1],D,False,signs)
        if len(nxt)>=len(levels[-1]):
            break
        levels.append(nxt)
    rows=[]
    for x in product(range(2),repeat=n):
        bad=[int(x[u]==x[v]) for u,v in edges]
        tree=sum(bad[j] for j in path)
        seq=tuple(sum(bad[j] for j in ids) for ids in levels)
        assert all(a<=17*D*max(tree,b) for a,b in zip(seq,seq[1:]))
        h=n-2*sum(x)
        coeff=return_poly(p,q,cs,x)
        if sum(coeff):
            assert sum(bad[:n])==sum(bad[n:])==h
        rows.append((tree,seq,h,coeff))
    truth=layers(p,q)
    found={}
    repaired=0
    killed=0
    for h in range(n%2,n+1,2):
        k=2*h
        caps=[max((s[i] for t,s,_,_ in rows if t<=k and s[i+1]<=k),default=0)
              for i in range(len(levels)-1)]
        assert all(a<=17*D*k for a in caps)
        value=0
        for t,s,hh,coeff in rows:
            if hh!=h or t>k:
                continue
            f=int(s[-1]<=k)*prod(filter_value(a,k,c) for a,c in zip(s,caps))
            assert f==int(s[0]<=k)
            partial=sum(coeff[:h+1])
            assert partial*f==sum(coeff)
            repaired+=int(partial!=sum(coeff))
            killed+=1-f
            value+=f*partial
        if value:
            found[(n-h)//2]=value
    assert truth['coefficients']==found
    return dict(p=p,q=q,cycles=len(cs),sizes=list(map(len,levels)),D=D,
                coeff=found,repair=repaired,killed=killed,count=truth['count'])


def dense_tests():
    cases=[]
    rng=Random(285)
    for n in range(3,6):
        for p,q in product(permutations(range(n)),repeat=2):
            if all(len({i,p[i],q[i]})==3 for i in range(n)):
                cases.append(dense(p,q))
    for n in range(6,13):
        p=list(range(n))
        q=p.copy()
        for j in range(4):
            while True:
                rng.shuffle(p)
                rng.shuffle(q)
                if all(len({i,p[i],q[i]})==3 for i in range(n)) and flip_setup(p,q):
                    break
            cases.append(dense(tuple(p),tuple(q)))
        if not n%2:
            cases.append(dense(tuple(i^1 for i in range(n)),tuple((i+2)%n for i in range(n))))
    return dict(cases=cases,total=len(cases),words=sum(2**len(c['p']) for c in cases),
                repair=sum(c['repair'] for c in cases),killed=sum(c['killed'] for c in cases))


def large_signed():
    n=192
    p=[(i+1)%n for i in range(n)]
    q=[(i+17)%n for i in range(n)]
    edges,_,path,order,signs=flip_setup(p,q)
    ids=list(range(2*n))
    chosen,cert=thin(order,edges,ids,256,True,signs)
    assert len(chosen)*2<=len(ids)
    # Check every cut of each small lifted component at full precision.
    from fractions import Fraction
    tests=0
    for block in cert:
        w=block['certificate']['weights']
        for x in product((0,1),repeat=len(block['vertices'])):
            cost=sum(Fraction(v) for a,b,v,_ in w if x[a]!=x[b])
            # Reconstruct the projected multigraph from physical occurrences.
            where={v:i for i,v in enumerate(order)}
            inc=sorted((where[v],i,j) for i in ids for j,v in enumerate(edges[i]))
            cell={(i,j):pos//256 for pos,(_,i,j) in enumerate(inc)}
            y=dict(zip(block['vertices'],x))
            count=0
            for i in ids:
                for j in range(2):
                    u,v=2*cell[i,0]+j,2*cell[i,1]+(j^signs[i])
                    if u in y:
                        count+=y[u]!=y[v]
            assert count<=cost<=5*count
            tests+=1
    return dict(n=n,offset=17,size=len(ids),chosen=chosen,cert=cert,lifted_cuts=tests)


if __name__=='__main__':
    data=dict(inversion=inversion(),small=[],dense=dense_tests(),signed=large_signed())
    print({k:v for k,v in data['dense'].items() if k!='cases'},data['signed']['lifted_cuts'])
    for b,offset,D in [(3,1,4),(4,2,5),(6,3,5),(7,3,7),(8,3,7),(9,4,7)]:
        record=small(b,offset,D)
        print(b,list(map(len,record['levels'])),record['witness'],flush=True)
        data['small'].append(record)
    data['large']=large()
    print('large',data['large']['chosen'])
    files=[Path(__file__).resolve(),ROOT/'experiments/phase_bins.py',
           ROOT/'experiments/paired_boundary.py',ROOT/'paper/multiscale-filter.md',
           ROOT/'experiments/exterior_completion.py']
    data['sha256']={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in files}
    (ROOT/'results/multiscale_filter.json').write_text(json.dumps(data,indent=2)+'\n')
