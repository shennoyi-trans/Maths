"""Literal-sign slices on a directed Euler tour. All arithmetic is integral."""
from collections import Counter
from hashlib import sha256
from math import prod
from pathlib import Path
import json
from ternary_ring import injection, matrix, truth
from ternary_tour import L
from joint_digits import direct, load

ROOT=Path(__file__).resolve().parents[1]


def layout(phi):
    n=len(phi)
    adj=[{i for i,c in enumerate(phi) if any(abs(t)==v+1 for t in c)} for v in range(n)]
    assert all(len(a)==3 for a in adj)
    match=injection(adj)
    first=injection([a-{m} for a,m in zip(adj,match)])
    second=[next(iter(a-{m,f})) for a,m,f in zip(adj,match,first)]
    assert sorted(second)==list(range(n))
    adj=[[n+f,n+s] for f,s in zip(first,second)]+[[] for _ in phi]
    for i,j in enumerate(match):
        adj[n+j]=[i,i]
    path=[]
    stack=[0]
    while stack:
        u=stack[-1]
        if adj[u]:stack.append(adj[u].pop())
        else:path.append(stack.pop())
    path.reverse()
    assert len(path)==4*n+1 and path[0]==path[-1]
    visits=[[] for _ in range(2*n)]
    for i,v in enumerate(path[:-1]):
        visits[v].append(i)
    partner=[None]*(4*n)
    for i,j in visits:
        partner[i],partner[j]=j,i
        assert (i-j)%2==0
    # Variable reader order is first matching, then second.
    pos=[next(i for i in visits[v] if path[i+1]==n+cols[v])
         for cols in [first,second] for v in range(n)]
    assert sorted(pos)==list(range(0,4*n,2))
    return match,first,second,path,partner,pos


def make_phi(abc,s):
    n=len(abc[0])
    a=[[] for _ in range(n)]
    for i,cols in enumerate(abc):
        for v,c in enumerate(cols):
            a[c].append((-1)**s[n*i+v]*(v+1))
    return a


def bit(z,i):
    return z>>i&1


def weights(n,abc,base):
    # Precontract the true matched clause positions. For arbitrary Y bits,
    # each clause independently contributes either 1 (spin zero) or
    # -1 times two pins at X, when both of its other literals fail.
    match,first,second=abc
    inv=[match.index(c) for c in range(n)]
    return [(first.index(c),n+second.index(c),inv[c],base[inv[c]]) for c in range(n)]


def grouped(wiring,y,x):
    return prod(t[sum(bit(y,s)<<j for j,s in enumerate(ys))*(1<<len(xs))
                  +sum(bit(x,s)<<j for j,s in enumerate(xs))]
                for ys,xs,t in wiring)


def residual(n,wiring,provider,scale):
    # Independent elimination of X_1,X_2 at all allowed pairs (X,Y).
    # Return the unnormalized scalar for all 4^n literal choices by a
    # signed enumeration of selected clauses and free bits.
    # The matching L crosses the two visits.
    full=(1<<(2*n))-1
    out=[0]*(full+1)
    for y in range(full+1):
        yswap=(y>>n)|((y&((1<<n)-1))<<n)
        x=yswap
        while True:
            factor=prod(L[2*bit(x,i)+bit(yswap,i)] for i in range(2*n))
            f=factor*grouped(wiring,y,x)
            if f:
                masks=[0]
                for a,b,v,pin in provider:
                    if bit(x,v)==bit(x,n+v)==pin:
                        masks += [u|(1<<a)|(1<<b) for u in masks]
                for mask in masks:
                    free=full^mask
                    s=free
                    delta=f*(-1)**(mask.bit_count()//2)
                    while True:
                        out[(y&mask)|s]+=delta
                        if not s:break
                        s=(s-1)&free
            if not x:break
            x=(x-1)&yswap
    assert all(x%scale==0 for x in out)
    return [x//scale for x in out]


def difference(values,n):
    out=[]
    for y in range(1<<n):
        out.append(sum((-1)**i.bit_count()*values[i+(y<<n)] for i in range(1<<n)))
    return out


def slice_rhs(n,base,wiring,y2):
    fixed=sum(t<<i for i,t in enumerate(base))
    x=fixed|(fixed<<n)
    ans=0
    for a in range(1<<n):
        y=a|(y2<<n)
        ans+=(-1)**a.bit_count()*prod(L[2*bit(x,i)+bit(y,i)] for i in range(2*n))*grouped(wiring,y,x)
    return (-1)**n*ans


def physical(n,seed):
    # Mix one- and two-read replacements. Randomize the paired positions.
    from random import Random
    rng=Random(seed)
    ids=list(range(2*n))
    rng.shuffle(ids)
    result=[]
    pair=[w for w in load() if 'witness' in w][seed%56]
    result.append((ids[:2],ids[:2],direct(pair)))
    for i in ids[2:]:
        w=rng.choice(['','120','0231','1254063','02341','03412'])
        a,b,c,d=matrix(w)
        result.append(([i],[i],(a+c,b+d,a,b)))
    return result


def run(phi):
    n=len(phi)
    match,first,second,path,partner,pos=layout(phi)
    abc=match,first,second
    diag=[([i],[i],(1,0,0,1) if i<n else (4,0,0,1)) for i in range(2*n)]
    stats=Counter()
    digest=sha256()
    for j in range(1<<n):
        base=[bit(j,i) for i in range(n)]
        prov=weights(n,abc,base)
        ideal=residual(n,diag,prov,4**n)
        ref=[truth(make_phi(abc,base+[bit(s,i) for i in range(2*n)])) for s in range(4**n)]
        assert ref==ideal
        assert difference(ref,n)==[(-1)**(n+j.bit_count())*int(y==j) for y in range(1<<n)]
        stats['truth_checks']+=len(ref)
        digest.update(json.dumps(ref).encode())
        if j in (0,1,(1<<n)-1):
            for seed in range(3):
                w=physical(n,seed)
                a=residual(n,w,prov,1)
                assert difference(a,n)==[slice_rhs(n,base,w,y) for y in range(1<<n)]
                if not j:
                    for y,r in enumerate(difference(a,n)):
                        assert r%((-6)**y.bit_count())==0
                        assert (r//((-6)**y.bit_count()))%2
                stats['physical_slice_entries']+=1<<n
                digest.update(json.dumps(a).encode())
    return dict(n=n,match=match,first=first,second=second,tour=path,partner=partner,
                positions=pos,checks=dict(stats),digest=digest.hexdigest())


if __name__=='__main__':
    assert __debug__
    records=[run([[1,2,3]]*3),run([[i+1 for i in range(4) if i!=j] for j in range(4)])]
    print([r['checks'] for r in records])
    scripts=['literal_slice','ternary_ring','ternary_tour','joint_digits','one_ring_middle']
    data=dict(cases=records,source={p:sha256((ROOT/'experiments'/(p+'.py')).read_bytes()).hexdigest()
                                  for p in scripts})
    (ROOT/'results/literal_slice.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
