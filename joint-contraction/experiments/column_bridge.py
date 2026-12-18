"""Exact modular tests of the packet substitution in column-bridge.md."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import comb, prod
from pathlib import Path
import json
from joint_scalar import channel, residue

ROOT = Path(__file__).resolve().parents[1]


def mul(f, g, mod):
    out = Counter()
    for u, a in f.items():
        for v, b in g.items():
            key = tuple(sorted(u+v))
            out[key] = (out[key] + a*b) % mod
    return {s:v for s,v in out.items() if v}


def kernel(L,t,z,P,groups):
    h = 2*(t & -t)
    T = t+2*L*z
    M = 1<<P
    assert len(groups)==h
    grid = range(-L,L)
    A = Fraction(prod(T-j for j in grid),prod(-j for j in grid if j))
    direct = [[residue(w,M) for w in row] for row in channel(L,t,z)]
    K = {}
    for p,q in product(range(h), repeat=2):
        if groups[p] == groups[q^(h//2)]:
            continue
        s = T+p-q
        assert s%h
        for d in range(P-1):
            for e in range(P-1-d):
                k = residue(A/s * (-1)**d * comb(d+e,d) * Fraction(h,s)**(d+e), M)
                assert k % (1<<(1+d+e))==0
                if k:
                    K.setdefault((p,d),{})[((q,e),)] = k
    n = 0
    for x,y in product(range(L), repeat=2):
        j,p = divmod(x,h)
        k,q = divmod(y,h)
        if groups[p] != groups[q^(h//2)]:
            total = sum(v*j**d*k**e for (u,d),row in K.items() if u==p
                        for ((w,e),),v in row.items() if w==q)
            assert total%M==direct[x][y]
            n+=1
    return direct,K,n


def audit(t,z,P,groups,pairs,signs,owner=None):
    # Eight ports, two binary clauses and two degree-two variable equalities.
    # The first two row owners are clauses. Classify the wiring separately.
    L = 8
    h = 2*(t & -t)
    mod = 1<<P
    W,K,checked = kernel(L,t,z,P,groups)
    if owner is None:
        owner = [(x,x+4) for x in range(4)]
    assert sorted(sum((list(p) for p in pairs),[]))==list(range(L))
    assert sorted(sum((list(p) for p in owner),[]))==list(range(L))
    idx = {x:g for g,ports in enumerate(owner) for x in ports}
    is_sat = all((idx[x]<2)!=(idx[y]<2) for x,y in pairs)
    distinct = is_sat and len({tuple(sorted((idx[x],idx[y]))) for x,y in pairs})==4
    rowg = [groups[x%h] for x in range(L)]
    colg = [groups[(y%h)^(h//2)] for y in range(L)]
    assert all(rowg[x]==rowg[y] for x,y in owner)
    assert all(colg[x]==colg[y] for x,y in pairs)
    def tensor(j,x,y):
        if j>=2:
            return int(x==y)
        return int((x^signs[2*j]) or (y^signs[2*j+1]))
    allowed = [y for y in product((0,1),repeat=L)
               if all(tensor(j,y[x],y[w]) for j,(x,w) in enumerate(owner))]
    # Contract direct row forms on the original tensors, separately from
    # the mode extraction below.
    direct = 0
    tables = {}
    for bits in product((0,1),repeat=4):
        X = {i:b for pair,b in zip(pairs,bits) for i in pair}
        vals = [sum(w*X[y] for y,w in enumerate(row))%mod for row in W]
        def multilinear(j,x,y):
            if j>=2:
                return x*y+(1-x)*(1-y)
            return 1-(x if signs[2*j] else 1-x)*(y if signs[2*j+1] else 1-y)
        direct += prod(multilinear(j,vals[x],vals[y]) for j,(x,y) in enumerate(owner))
    # One independent table per group, with a local sum over both kinds
    # of physical bits. Keep the source moments as a function of gamma.
    for g in set(groups):
        rows = [x for x in range(L) if rowg[x]==g]
        cols = [pair for pair in pairs if colg[pair[0]]==g]
        words = set(tuple(y[x] for x in rows) for y in allowed)
        tables[g] = []
        for bits in product((0,1),repeat=len(cols)):
            X = {i:b for pair,b in zip(cols,bits) for i in pair}
            f = Counter()
            for word in words:
                poly = {():1}
                for x,b in zip(rows,word):
                    j,p = divmod(x,h)
                    local = sum(W[x][y]*X[y] for y in X)
                    factor = {():local if b else 1-local}
                    for u,d in K:
                        if u==p:
                            factor[((u,d),)] = (2*b-1)*j**d
                    poly = mul(poly,factor,mod)
                f.update(poly)
            moments = {(q,e):sum((y//h)**e*X[y] for y in X if y%h==q)%mod
                       for q in range(h) if groups[q^(h//2)]==g for e in range(P)}
            tables[g].append((f,moments))
    cache = {}
    def group(g,beta,gamma):
        key = g,beta,gamma
        if key not in cache:
            cache[key] = sum(f[beta]*prod(m[v] for v in gamma) for f,m in tables[g])%mod
        return cache[key]
    menus = [set(b for f,_ in tables[g] for b in f) for g in tables]
    combined = 0
    stats = Counter()
    for betas in product(*menus):
        beta = sum(betas,())
        cost = sum(d+1 for _,d in beta)
        if cost>=P:
            continue
        hub = {():1}
        for u in beta:
            hub = mul(hub,K[u],mod)
            if not hub:
                break
        for gamma,w in hub.items():
            combined_weight = cost+sum(e+1 for _,e in gamma)
            assert combined_weight<2*P
            assert w % (1<<(combined_weight-len(beta)))==0
            factors = [group(g,b,tuple(v for v in gamma if groups[v[0]^(h//2)]==g))
                       for g,b in zip(tables,betas)]
            c = w*prod(factors)%mod
            combined += c
            stats["hub_terms"] += 1
            if c and gamma:
                stats["nonlocal_terms"] += 1
                stats["max_order"] = max(stats["max_order"],len(beta))
    assert direct%mod==combined%mod
    return dict(t=t,z=z,P=P,groups=groups,pairs=pairs,owner=owner,signs=signs,ports=checked,
                sat=is_sat,distinct=distinct,
                direct=direct%mod,hub=combined%mod,**stats)


def stock(load, a, u):
    free = 1<<(a-u)
    n = {k:(v+free-1)//free for k,v in load.items() if v}
    levels = [sum(n.values())]
    while n and len(next(iter(n))[0])>0:
        out = Counter()
        for (x,y),v in n.items():
            p,q,i,j = x[:-1],y[:-1],x[-1],y[-1]
            w = n.get((p+(j,),q+(i,)),0)
            if i==j:
                out[p,q] += (v+1)//2
            elif i<j or w==0:
                out[p,q] += max(v,w)
        n = out
        levels.append(sum(n.values()))
    return levels[::-1]


def stock_tests():
    # Independently enumerate all depth-two binary trees of symbol pairs
    # (including diagonal pairs), then solve minimum cover by subset DP.
    words = list(product(product(range(2),repeat=2),repeat=2))
    menus = set()
    for root,left,right in product(product(range(2),repeat=2),repeat=3):
        mask = 0
        for i,j in product(range(2),repeat=2):
            pair = (left,right)[i]
            key = ((root[i],pair[j]),(root[1-i],pair[1-j]))
            mask |= 1<<words.index(key)
        menus.add(mask)
    @lru_cache(None)
    def optimum(mask):
        if not mask:
            return 0
        bit = mask & -mask
        return 1+min(optimum(mask & ~m) for m in menus if m&bit)
    hist = Counter()
    for mask in range(1<<16):
        load = {k:1 for j,k in enumerate(words) if mask>>j&1}
        actual = stock(load,2,2)[0]
        assert actual == optimum(mask)
        hist[actual]+=1
    gap = []
    for u in range(2,13):
        fixed = Counter()
        load = {}
        for bits in product(range(2),repeat=u):
            p = (0,)+bits[:-1]
            x = tuple(2*j+k for j,k in zip(p,bits))
            y = tuple(2*j+1-k for j,k in zip(p,bits))
            assert all(i!=j for i,j in zip(x,y))
            load[x,y] = 18*(1<<u)
            orbit = tuple(tuple(sorted(ij)) for ij in zip(x,y))
            fixed[orbit] = max(fixed[orbit],18)
        levels = stock(load,2*u,u)
        assert levels == [18<<j for j in range(u+1)]
        assert sum(fixed.values()) == 18<<(u-1)
        gap.append(dict(u=u,prefix=levels[0],fixed=sum(fixed.values()),levels=levels))
    return dict(histogram=dict(sorted(hist.items())),gap=gap)


def arbitrary_graph_law(r):
    # Enumerate both ends of the same edge, including the role coin.
    observed = [Counter(),Counter()]
    for x,v,z,w,y,coin in product(*([range(r)]*5),range(2)):
        left,right = ((x,v),(z,w)) if coin else ((z,w),(x,v))
        chosen = left if left[0]>=r//2 else right
        for counts,row in zip(observed,((x,v),(z,w))):
            counts[row,(y,chosen[1])] += 1
    assert observed[0]==observed[1]
    amp = observed[0]
    total = 2*r**5
    fixed = Counter()
    for ((x,v),(y,w)),m in amp.items():
        p = Fraction(3 if x>=r//2 else 1,4)
        assert Fraction(m,total)==(p*(v==w)/r+(1-p)/r**2)/r**2
        key = (tuple(sorted((x,y))),tuple(sorted((v,w))))
        fixed[key] = max(fixed[key],m*2**((x!=y)+(v!=w)))
    ratio = Fraction(sum(fixed.values()),total)
    assert ratio==1+Fraction(r-1,4*r)
    scaled = {k: v*16 for k,v in amp.items()}
    levels = stock(scaled,4,2)
    assert levels[0] == total
    return dict(r=r,seed_cases=total,cells=len(amp),prefix=levels,
                static_ratio=str(ratio))


def main():
    checks = 0
    for L in (4,8,16,32):
        for t in range(1,L):
            h = 2*(t&-t)
            for z in (-1,1):
                _,_,n = kernel(L,t,z,12,list(range(h)))
                checks += n
    cases = []
    for groups in ((0,1,2,3),(0,0,1,1),(0,1,1,0)):
        pairs = [(x,x+4) for x in range(4)]
        if groups==(0,0,1,1):
            pairs = [(0,1),(4,5),(2,3),(6,7)]
        if groups==(0,1,1,0):
            pairs = [(0,3),(4,7),(1,2),(5,6)]
        for signs in [(0,0,0,0),(1,0,1,1),(0,1,0,1)]:
            for t,z in [(2,1),(-2,-1)]:
                cases.append(audit(t,z,10,groups,pairs,signs))
    for groups,owner,pairs in [
        ((0,0,1,1),[(0,4),(2,6),(1,5),(3,7)],[(0,1),(4,5),(2,3),(6,7)]),
        ((0,1,0,1),[(0,2),(1,3),(4,6),(5,7)],[(0,4),(2,6),(1,5),(3,7)]),
        ((0,0,0,1),[(0,1),(2,6),(4,5),(3,7)],[(1,5),(0,3),(2,4),(6,7)]),
        ((0,0,0,1),[(4,5),(3,7),(0,1),(2,6)],[(1,5),(0,3),(2,4),(6,7)])]:
        for signs in product((0,1),repeat=4):
            cases.append(audit(2,1,9,groups,pairs,signs,owner))
            assert cases[-1]['sat']
    assert sum(x['distinct'] for x in cases)==32
    print(checks,len(cases),sum(x['hub_terms'] for x in cases),
          sum(x.get('nonlocal_terms',0) for x in cases),max(x.get('max_order',0) for x in cases))
    paths = [Path(__file__).resolve(),ROOT/'experiments/joint_scalar.py',
             ROOT/'paper/column-bridge.md', ROOT/'sources/openai_quantitative_contraction.tex']
    out = dict(crossings=checks,cases=cases,stock=stock_tests(),
               laws=[arbitrary_graph_law(r) for r in (2,4,8)],sha256={
        p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in paths})
    (ROOT/'results/column_bridge.json').write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__':
    main()
