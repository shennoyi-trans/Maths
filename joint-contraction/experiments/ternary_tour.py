"""One-query lifting by an alternating cycle and a triangular matching."""
from collections import Counter
from itertools import product
from math import prod
import json
from hashlib import sha256
from ternary_ring import ROOT, matrix, route, inspect, truth, cases, injection
from uniform_ring import cnf_count

LETTERS = ('024153','024513','025413')
F, L = (1,1,1,0), (-1,6,0,-2)
I = (1,0,0,1)


def mul(a,b,m):
    return tuple((a[2*i]*b[j]+a[2*i+1]*b[2+j])%m for i,j in product(range(2),repeat=2))


def norm(a,m):
    t = pow(next(x for x in a if x%3),-1,m)
    return tuple(x*t%m for x in a)


def transpose(a):
    return a[0],a[2],a[1],a[3]


def instructions(h):
    m = 3**h
    letters = [matrix(w) for w in LETTERS]
    todo, words = [I], {I:()}
    for a in todo:
        for i,b in enumerate(letters):
            v = norm(mul(a,b,m),m)
            if v not in words:
                words[v] = words[a]+(i,)
                todo.append(v)
    assert len(words)==24*(m//3)**3
    return words


def tour(phi):
    # Duplicate a perfect matching. Exchange one duplicate per component
    # for a neutral link to the next component if necessary.
    n = len(phi)
    edges = [(abs(t)-1,n+c,(1,0,1,1) if t>0 else (1,1,1,0))
             for c,cl in enumerate(phi) for t in cl]
    groups = [{v} for v in range(2*n)]
    for v,w,_ in edges:
        merged = groups[v] | groups[w]
        for u in merged:
            groups[u] = merged
    reps = sorted({min(g) for g in groups})
    labels = {(v,w):mat for v,w,mat in edges}
    right = injection([[w for v,w in labels if v==j] for j in range(n)])
    exchange = {v:reps[i-1] for i,v in enumerate(reps)} if len(reps)>1 else {}
    for v,w in enumerate(right):
        if v in exchange:
            edges.append((v,right[exchange[v]],None))
        else:
            edges.append((v,w,labels[v,w]))
    adj = [[] for _ in range(2*n)]
    for j,(v,w,_) in enumerate(edges):
        adj[v].append((w,j))
        adj[w].append((v,j))
    walk,used,stack = [],set(),[(0,None)]
    while stack:
        v,_ = stack[-1]
        if adj[v]:
            w,j = adj[v].pop()
            if j not in used:
                stack.append((w,j))
                used.add(j)
        else:
            walk.append(stack.pop())
    walk.reverse()
    assert len(walk)==4*n+1 and walk[0][0]==walk[-1][0]
    return [(walk[i][0], edges[j][2]) for i,(_,j) in enumerate(walk[1:])]


def program(phi,m):
    # Each visit uses one site X and one reader Y, joined by a weighted
    # equality. The two visits of v exchange their matched readers.
    walk = tour(phi)
    n = len(phi)
    visits = [[] for _ in range(2*n)]
    links = []
    for i,(v,mat) in enumerate(walk):
        a = 4 if v<n else -4
        diag = I if visits[v] else (1,0,0,pow(a,-1,m))
        visits[v].append(i)
        external = (1,)*4 if mat is None else mat if v<n else transpose(mat)
        links.append((diag, external))
    partner = [None]*len(walk)
    for i,j in visits:
        partner[i],partner[j] = j,i
    return walk,links,partner


def synth(target,words,h):
    m = 3**h
    def invertible(a):
        return tuple(LETTERS[j] for j in words[norm(a,m)])
    if target != (1,)*4:
        w = invertible(mul((0,1,1,-1),target,m))
    else:
        gaps = ('0231',)*((h+2)//3)
        a = I
        for g in gaps:
            a = mul(a,matrix(g),m)
        r,b,c,d = a
        assert r%3 and (r*d-b*c)%m==0
        # F * left turns the first column into (r,r).
        left = (1,0,-c*pow(r,-1,m),1)
        right = (1,1-b*pow(r,-1,m),0,1)
        w = invertible(left)+gaps+invertible(right)
    actual = F
    for g in w:
        actual = mul(actual,matrix(g),m)
    scale = actual[0]
    assert scale%3 and actual == tuple(x*scale%m for x in target)
    return w, scale


def check(phi,h,words,raw):
    m = 3**h
    walk,links,partner = program(phi,m)
    q = len(walk)
    rows = [[] for _ in walk]
    scale, totals = 1, Counter()
    for i,pair in enumerate(links):
        for t,target in zip((i,(i+1)%q),pair):
            word,factor = synth(target,words,h)
            scale = scale*factor%m
            totals[''.join(map(str,target))]+=1
            for w in reversed(word):
                base = len(rows)
                rows.extend([[t if z==len(w) else base+z for z in pair]
                             for pair in route(w)])
                t = base
            rows[partner[i]].append(t)
    ports = inspect(rows,[1]*len(rows))['ports']
    z = 0
    for bits in product(range(2),repeat=(q if q<=16 else len(phi)*2)):
        x = bits if q<=16 else [bits[v] for v,_ in walk]
        z += prod(L[2*x[partner[i]]+x[i]]*a[3*x[i]]*b[2*x[i]+x[(i+1)%q]]
                  for i,(a,b) in enumerate(links))
    expected = truth(phi)
    assert z%m == expected%m
    raw_count = None
    if raw:
        raw_count,width = cnf_count(ports)
        assert raw_count%m == scale*z%m
    return dict(phi=phi,h=h,sites=len(rows),expected=expected,scale=scale,
                residue=z*scale%m,raw_count=raw_count,width=width if raw else None,
                routing_sha256=sha256(json.dumps(rows).encode()).hexdigest())


def main():
    assert __debug__
    records, sizes = [], []
    for h in (1,2,3):
        words = instructions(h)
        sizes.append([h,len(words),max(map(len,words.values()))])
        for i,phi in enumerate(cases()):
            if i in (0,1,42,512,513):
                r = check(phi,h,words,i==42)
                print(h,i,r['sites'],r['expected'],r['scale'],r['residue'],flush=True)
                records.append(r)
    hashes = {p:sha256((ROOT/'experiments'/p).read_bytes()).hexdigest()
              for p in ('ternary_tour.py','ternary_ring.py','one_ring_middle.py','uniform_ring.py')}
    result = dict(generators={w:matrix(w) for w in LETTERS}, diameters=sizes,
                  checks=records,source=hashes)
    (ROOT/'results/ternary_tour.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')


if __name__ == '__main__':
    main()
