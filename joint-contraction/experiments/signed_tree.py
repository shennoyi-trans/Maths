"""Compare joint physical summation with a tree carrying the closing wires."""
from math import prod
from itertools import product
from hashlib import sha256
from pathlib import Path
from random import Random
import json
from signed_chains import physical, factor, cauchy, interp, ROOT


def run(seed, t, z):
    rng = Random(seed)
    # Four alternating cycles, three tree bonds (0,1,2), two collapsed chains.
    # Last output and first input have labels 2*j and 2*j+1 respectively.
    cycles = [[0,7], [2,1], [4,3,6,9], [8,5]]
    links = [(3,), (7,1), (0,4,6), (1,3), (6,2)]
    r = [physical(w,z) for w in links]
    ft = [factor(s,z) for s in r]
    assert list(map(len,ft)) == [2,2,2,1,1]
    edges = []
    paths = []
    inc = {}
    cuts = []
    for cy in cycles:
        if rng.randrange(2):
            cy.reverse()
        k = rng.randrange(len(cy))
        cy = cy[k:]+cy[:k]
        for x,y in zip(cy,cy[1:]+cy[:1]):
            j = len(edges)
            edges.append((x,y))
            inc[x,1] = inc[y,0] = j
            if y == cy[0]:
                cuts.append(j)
            else:
                paths.append((x,y,j))
    signs = rng.randrange(1<<len(edges))
    # Connected bags, contracted along forest paths or bonds.
    bags = [{j} for j in range(10)]
    joins = [(i,j) for i,j,_ in paths]+[(2*j,2*j+1) for j in range(3)]
    rng.shuffle(joins)
    for x,y in joins:
        a,b = [next(u for u in bags if v in u) for v in (x,y)]
        if len(a)+len(b)<=4 and rng.randrange(3):
            bags.remove(b)
            a.update(b)
    owner = {v:i for i,b in enumerate(bags) for v in b}
    tree = [[] for _ in bags]
    for x,y in joins:
        i,j = owner[x],owner[y]
        if i != j:
            tree[i].append(j)
            tree[j].append(i)
    packets = [[inc[v,1] for v in sorted(b)] for b in bags]
    cache = []
    for p in packets:
        table = {}
        for word in product((0,1),repeat=len(p)):
            fs = []
            for i,e in enumerate(p):
                f = sum(cauchy(4,t,i,h)*x for h,x in enumerate(word))
                fs.append(1-f if signs >> e & 1 else f)
            table[word] = fs
        cache.append(table)
    direct = 0
    for x in product((0,1),repeat=len(edges)):
        f = {}
        for p,tab in zip(packets,cache):
            f.update(zip(p,tab[tuple(x[j] for j in p)]))
        direct += prod(interp(a[2*x[inc[2*j,0]]+x[inc[2*j,1]]],
                              f[inc[2*j+1,0]],f[inc[2*j+1,1]]) for j,a in enumerate(r))

    # A remote index is named by wire j if tail even (head needs y),
    # or by wire j if tail odd (head needs x). Other indices stay private.
    # Use ('b',j) for a chain bond. Each name occurs twice or is local.
    def local(i):
        p = packets[i]
        touched = sorted({v//2 for v in bags[i] if v//2 < 3})
        crossing = [j for j,(a,b) in enumerate(edges)
                    if (a in bags[i]) != (b in bags[i])]
        outward = [10+j for j in touched if (2*j in bags[i]) != (2*j+1 in bags[i])]
        table = {}
        for bb in product((0,1),repeat=len(touched)):
            terms = dict(zip(touched,bb))
            for xx,fs in cache[i].items():
                x = dict(zip(p,xx))
                for yy in product((0,1),repeat=len(p)):
                    y = dict(zip(p,yy))
                    wt = prod(g if e else 1-g for g,e in zip(fs,yy))
                    if not wt:
                        continue
                    fixed = {10+j:bit for j,bit in terms.items() if 10+j in outward}
                    incoming = []
                    for j in crossing:
                        tail,head = edges[j]
                        if tail in bags[i]:
                            fixed[j] = y[j] if tail%2==0 else x[j]
                        else:
                            incoming.append(j)
                    for bits in product((0,1),repeat=len(incoming)):
                        row = dict(fixed)
                        for j,bit in zip(incoming,bits):
                            row[j] = bit
                            (y if edges[j][1]%2 else x)[j] = bit
                        val = wt
                        for v in bags[i]:
                            w = y if v%2 else x
                            val *= ft[v//2][terms.get(v//2,0)][v%2][2*w[inc[v,0]]+w[inc[v,1]]]
                        key = tuple(sorted(row.items()))
                        table[key] = table.get(key,0)+val
        return table

    sizes = []
    def message(i,parent):
        # Symmetric difference of boundary names routes all closures
        # through their unique paths in the tree.
        a = local(i)
        for j in tree[i]:
            if j == parent:
                continue
            c = message(j,i)
            out = {}
            for k,v in a.items():
                for l,w in c.items():
                    both = dict(k+l)
                    if len(both) != len(set(k+l)):
                        continue
                    key = tuple(sorted(set(k)^set(l)))
                    out[key] = out.get(key,0)+v*w
            a = out
        boundary = [j for j,_ in next(iter(a))]
        assert len(boundary)<=2 and len(set(boundary)&set(cuts))<=1
        sizes.append(len(boundary))
        return a
    val = message(0,None)
    assert len(val)==1 and val[()] == direct*(1<<len(links))
    return dict(seed=seed, signs=signs, t=t,z=z, packets=packets, edges=edges,
                cuts=cuts, sizes=sizes, value=str(direct))


if __name__=="__main__":
    assert __debug__
    cases = [run(i,t,z) for i in range(12) for t,z in [(0,1),(9,1),(-5,2)]]
    assert max(max(c['sizes']) for c in cases)==2
    print(len(cases), sum(c['sizes'].count(2) for c in cases))
    sources = {p:sha256((Path(__file__).parent/p).read_bytes()).hexdigest()
               for p in ['signed_chains.py','signed_tree.py']}
    (ROOT/'results/signed_tree.json').write_text(json.dumps(dict(cases=cases,sources=sources),
                                                 indent=2)+'\n', encoding='utf8')
