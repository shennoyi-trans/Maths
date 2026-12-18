"""Cycle conditioning, soft conflicts and unsigned matching checks. Standard library."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
from random import Random
import json

from loop_precision import ROOT, messages, color_sum, scalar, inverse


def cycles(sig, rho):
    n = len(sig)
    cycle = [-1]*(2*n)
    slots = []
    rev = inverse(sig)
    for v in range(n):
        if cycle[v] >= 0:
            continue
        seq = []
        while cycle[v] < 0:
            w = rho[v]
            cycle[v] = cycle[n+w] = len(slots)
            seq.extend((v, n+w))
            v = rev[w]
        slots.append(seq)
    return slots, cycle


def port_layout(edges):
    """For a cubic simple root graph orient each of its line triangles cyclically."""
    adj = {}
    for i, pair in enumerate(edges):
        for v in pair:
            adj.setdefault(v, []).append(i)
    ins, outs = [[] for _ in edges], [[] for _ in edges]
    n = 0
    for line in adj.values():
        assert len(line) == 3
        for a,b in zip(line, line[1:]+line[:1]):
            outs[a].append(n)
            ins[b].append(n)
            n += 1
    sig, rho = [-1]*n, [-1]*n
    for (a,b),(c,d) in zip(outs, ins):
        sig[a],sig[b],rho[a],rho[b] = c,d,d,c
    slots, labels = cycles(sig,rho)
    roots = [edges[next(i for i,E in enumerate(outs) if seq[0] in E)] for seq in slots]
    simple = {tuple(sorted((labels[i],labels[n+i]))) for i in range(n)}
    assert simple == {(a,b) for a,b in combinations(range(len(roots)),2)
                      if set(roots[a]) & set(roots[b])}
    return sig,rho,roots


def matching_subset(roots, allowed, deg, weights, mod, use_completion):
    """Return the activity polynomial. No asymptotic solver assumed in this test."""
    vertices = sorted({v for i in allowed for v in roots[i]})
    ans = Counter()
    if not use_completion:
        def walk(queue, k, w):
            if not queue:
                ans[k] = (ans[k]+w)%mod
                return
            i, *rest = queue
            walk(rest,k,w)
            walk([j for j in rest if set(roots[i]).isdisjoint(roots[j])],
                 k+deg[i],w*weights[i]%mod)
        walk(sorted(allowed),0,1)
        return ans
    # Pad an odd graph by one isolated vertex. Add weight 1 for every pair.
    if len(vertices)%2:
        vertices.append(-1)
    real = {tuple(sorted(roots[i])):i for i in allowed}
    def walk(V,k,t,w):
        if not V:
            copies = prod(range(1,len(vertices)-2*t,2))
            ans[k] = (ans[k]+w*pow(copies,-1,mod))%mod
            return
        for j in range(1,len(V)):
            rest = V[1:j]+V[j+1:]
            walk(rest,k,t,w)
            i = real.get(tuple(sorted((V[0],V[j]))))
            if i is not None:
                walk(rest,k+deg[i],t+1,w*weights[i]%mod)
    walk(vertices,0,0,1)
    return ans


def contract(d,sig,rho,h,roots=None):
    """Split by the exact change set, then by the set of internal clean conflicts."""
    n = len(sig)
    seqs, lab = cycles(sig,rho)
    m = 1<<h
    assert d['m']%(32*m)==0
    L = d['L']
    units = [[(x//(x&-x))%m if x else 0 for x in row] for row in L]
    u,q = units[3][0],units[0][3]
    gamma = 2*units[3][3]*pow(u*q,-1,m)%m
    deg = list(map(len,seqs))
    answer = [0]*(2*n+1)
    stats = Counter()
    for b in range(0,min(2*h,2*n+1),2):
        for changes in combinations(range(2*n),b):
            cc = Counter(lab[i] for i in changes)
            if any(v%2 for v in cc.values()):
                continue
            for choices in product(range(2), repeat=len(cc)):
                fixed = {}
                for r,bit in zip(cc,choices):
                    for j,v in enumerate(seqs[r]):
                        old = bit
                        bit ^= int(v in changes)
                        fixed[v] = old*2+bit if j%2==0 else old+2*bit
                shift = sum(x!=0 for x in fixed.values())
                clean = set(range(len(seqs)))-cc.keys()
                weight = {r:pow(u*q,deg[r]//2,m) for r in clean}
                constant = 1<<(b//2)
                must = set()
                mult = Counter()
                for i in range(n):
                    a,t = i,n+i
                    x,y = fixed.get(a),fixed.get(t)
                    if x is None and y is None:
                        mult[tuple(sorted((lab[a],lab[t])))] += 1
                    elif x is not None and y is not None:
                        constant *= units[x][y]*(2 if x==y==3 else 1)
                    else:
                        r = lab[a if x is None else t]
                        z = y if x is None else x
                        if z in (1,2):
                            must.add(r)
                            constant *= (units[3][z]*pow(u,-1,m) if x is None
                                         else units[z][3]*pow(q,-1,m))
                        elif z == 3:
                            constant *= q if x is None else u
                            weight[r] = weight[r]*gamma%m
                    constant %= m
                if not constant:
                    continue
                stats['strata'] += 1
                stats['forced'] += bool(must)
                if roots is None:
                    for bits in product(range(2), repeat=len(clean-must)):
                        sel = must | {v for v,x in zip(sorted(clean-must),bits) if x}
                        e = sum(v for (i,j),v in mult.items() if i in sel and j in sel)
                        k = shift+sum(deg[r] for r in sel)
                        answer[k] += constant*pow(gamma,e,m)*prod(weight[r] for r in sel)
                    continue
                # Every selected endpoint incident to an internal edge is exceptional.
                for j in range(min(len(clean),2*(h-1-b//2))+1):
                    for chosen in combinations(sorted(clean),j):
                        T = set(chosen)
                        internal = {(a,t) for a,t in mult if a in T and t in T}
                        if {i for edge in internal for i in edge} != T:
                            continue
                        e = sum(mult[i] for i in internal)
                        fixed_w = constant*pow(gamma,e,m)*prod(weight[r] for r in T)%m
                        if not fixed_w:
                            continue
                        forced = must-T
                        pinned = T|forced
                        if any(a in pinned and t in pinned and (a,t) not in internal
                               for a,t in mult):
                            continue
                        fixed_w = fixed_w*prod(weight[r] for r in forced)%m
                        if not fixed_w:
                            continue
                        occupied = {v for i in pinned for v in roots[i]}
                        allowed = [r for r in clean-pinned if occupied.isdisjoint(roots[r])]
                        off = shift+sum(deg[r] for r in pinned)
                        poly = matching_subset(roots,allowed,deg,weight,m,True)
                        assert poly == matching_subset(roots,allowed,deg,weight,m,False)
                        for k,w in poly.items():
                            answer[off+k] += fixed_w*w
                        stats['matching_calls'] += 1
                        stats['with_internal_conflict'] += bool(T)
    return [x%m for x in answer],stats


def main():
    d = messages(48)
    cases = []
    stats = Counter()
    def check(s,r,roots=None):
        n = len(s)
        h = 12*n+1
        assert d['m']%(1<<(h+2*n)) == 0
        direct,_ = color_sum(d,n,s,r)
        ref = [(x>>i)%(1<<h) for i,x in enumerate(direct)]
        got,st = contract(d,s,r,h,roots)
        assert got==ref
        z = pow(d['beta'],n,1<<h)*sum(x<<i for i,x in enumerate(got))%(1<<h)
        assert z==scalar(s,r)
        for p in (1,2,3):
            assert contract(d,s,r,p,roots)[0]==[x%(1<<p) for x in ref]
        cases.append(dict(sigma=s,rho=r,Z=z,D=got,precision=h,stats=st,roots=roots))
        stats.update(st)
    for n in range(1,5):
        for s,r in product(permutations(range(n)), repeat=2):
            check(s,r)
    rng = Random(225)
    for n in (5,6):
        for _ in range(3):
            check(rng.sample(range(n),n),rng.sample(range(n),n))
    # The doubled triangle of root vertices is not needed. A triangle as root
    # gives a triangle as line graph, with two matching ports per cycle.
    check([1,2,0],[1,2,0],[(0,1),(1,2),(0,2)])
    # On K4 and K3,3 compare the accelerated matching route with independent
    # enumeration of all clean choices at each permitted transition set.
    larger = []
    for edges in [list(combinations(range(4),2)),list(product(range(3),range(3,6)))]:
        s,r,roots = port_layout(edges)
        for h in (1,2,3):
            a,st = contract(d,s,r,h,roots)
            assert a==contract(d,s,r,h)[0]
            larger.append(dict(sigma=s,rho=r,roots=roots,precision=h,D=a,stats=st))
            stats.update(st)
    sources = [Path(__file__).resolve(), ROOT/'experiments/loop_precision.py',
               ROOT/'experiments/boundary_cycles.py', ROOT/'paper/loop-interaction.md']
    out = dict(cases=cases,larger=larger,stats=stats,
               sha256={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()
                       for p in sources if p.exists()})
    (ROOT/'results/loop_interaction.json').write_text(json.dumps(out,indent=2)+'\n')
    print(len(cases),len(larger),stats)


if __name__=='__main__':
    main()
