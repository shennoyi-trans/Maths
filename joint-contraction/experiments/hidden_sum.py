"""Exact checks for hidden-sum.md. Run with python -B experiments/hidden_sum.py."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
import json
from joint_scalar import channel, residue
from math import prod, lcm
from random import Random

ROOT = Path(__file__).resolve().parents[1]
BITS = list(product(range(2), repeat=3))
F = ((0, 0, 1), (1, 1, 0))


def gate(f, a, b, c):
    return sum((x, y, z) not in f and (a or b or x) and (c or y or z)
               for x, y, z in BITS)


def det(m):
    return m[0][0]*m[1][1]-m[1][0]*m[0][1]


def classify():
    counts = Counter()
    for f in combinations(BITS, 2):
        for alpha, beta in product(range(2), range(4)):
            T = [[sum(t not in f and not (A and t[0] == alpha)
                      and not (B and 2*t[1]+t[2] == beta) for t in BITS)
                  for B in (0, 1)] for A in (0, 1)]
            d = det(T)
            counts[d] += 1
            by_row = f[0][0] != f[1][0]
            hits = sum(2*t[1]+t[2] == beta for t in f)
            assert (d == 0) == (hits == 2 or (by_row and hits == 0))
    assert all(gate(F, a, b, c) == (1+(a or b))*(2+c) for a, b, c in BITS)
    return dict(determinants=dict(sorted(counts.items())), total=sum(counts.values()))


def deform():
    # One hidden copy of the seven-packet construction. Type 0 has the
    # two external gates. Types 1 and 2 exclude their respective words.
    def bad(t, f):
        return (f[0] if t[0] else 1-f[0])*(f[1] if t[1] else 1-f[1])*(
            f[2] if t[2] else 1-f[2])

    out = []
    for shift, zeta in ((0, 0), (1, 0), (1, 1)):
        W = channel(16, shift, zeta)
        g = {v: [sum(W[i][j]*v[j] for j in range(3)) for i in range(3)]
             for v in BITS}
        T = [[0, 0], [0, 0]]
        for x, y, z in product(BITS, repeat=3):
            weight = (1-bad(F[0], g[y]))*(1-bad(F[1], g[z]))
            for i, j, k in zip(g[x], g[y], g[z]):
                weight *= i*j*k+(1-i)*(1-j)*(1-k)
            u = W[0][0]*x[0]
            v, w = [W[i][0]*x[1]+W[i][9]*x[2] for i in (0, 9)]
            for A, B in product(range(2), repeat=2):
                T[A][B] += weight*(1-A*(1-u))*(1-B*(1-v)*(1-w))
        d = det(T)
        if shift == 0:
            assert T == [[6, 4], [3, 2]]
        def valuation(x):
            assert x and x.denominator % 2
            return (x.numerator & -x.numerator).bit_length()-1
        first = min(valuation(x) for row in T for x in row if x)
        second = valuation(d)-first if d else None
        assert (first, second) == {(0,0):(0,None), (1,0):(3,None), (1,1):(3,12)}[shift,zeta]
        if zeta:
            # Independent degree-one elimination, including the non-unit pivot.
            a,b = T[0]
            c,e = T[1]
            assert valuation(a)==first and valuation(e-c*(b/a))==second
        out.append(dict(T=shift+32*zeta, matrix=[[str(q) for q in row] for row in T],
                        mod65536=[[residue(q,65536) for q in row] for row in T],
                        determinant=str(d), smith=[first,second]))
    return out


def small():
    # A small test of the contraction, with no packet labels needed.
    n = 4
    right = []
    for i in range(2):
        p = 6*i
        right += [(p,p+1,p+2),(p+3,p+4,p+5),(p,p+2,p+3),(p+1,p+4,p+5)]
    order = [(0,1,6),(3,4,9),(7,8,2),(10,11,5)]
    assert sorted(sum(order,()))==list(range(3*n))
    out = []
    for broken in (0,1,3,5,15):
        clauses = [(c,(0,0,0)) for c in right]
        words = []
        for k,(a,b,c) in enumerate(order):
            x = 3*n+3*k
            f = ((0,0,0), (1,1,0)) if broken>>k&1 else F
            words.append(f)
            clauses += [((a,b,x),(0,0,0)), ((c,x+1,x+2),(0,0,0)),
                        ((x,x+1,x+2),f[0]), ((x,x+1,x+2),f[1])]
        assert Counter(v for cl,_ in clauses for v in cl)==Counter({i:3 for i in range(6*n)})
        assert all(len(set(cl))==3 for cl,_ in clauses)
        # Direct model counter: branch, simplify and count unmentioned bits.
        def count(cs, rem):
            if not cs:
                return 1<<rem
            cl, _ = min(cs,key=lambda t:len(t[0]))
            if not cl:
                return 0
            v = cl[0]
            total = 0
            for val in (0,1):
                sub = []
                for p,f in cs:
                    if v not in p:
                        sub.append((p,f))
                    else:
                        i = p.index(v)
                        if f[i]==val:
                            sub.append((p[:i]+p[i+1:],f[:i]+f[i+1:]))
                total += count(sub,rem-1)
            return total
        full = count(clauses,6*n)
        contracted = 0
        for bits in product(range(2),repeat=3*n):
            if all(any(bits[j] for j in cl) for cl in right):
                contracted += prod(gate(f,*(bits[j] for j in abc))
                                   for f,abc in zip(words,order))
        # Sum over one channel per broken gate, keeping the same bit at both ends.
        by_channel = []
        for h in range(1<<broken.bit_count()):
            mask = dict(zip((k for k in range(n) if broken>>k&1),
                            ((h>>j)&1 for j in range(broken.bit_count()))))
            term = 1
            for i in range(2):
                s = 0
                for bits in product(range(2),repeat=6):
                    local = dict(zip(range(6*i,6*i+6),bits))
                    if not all(any(local[j] for j in cl) for cl in right if cl[0] in local):
                        continue
                    w = 1
                    for k,(a,b,c) in enumerate(order):
                        if a in local:
                            e = local[a] or local[b]
                            w *= int(e==mask[k]) if k in mask else 1+e
                        if c in local:
                            w *= gate(words[k],mask[k],0,local[c]) if k in mask else 2+local[c]
                    s += w
                term *= s
            by_channel.append(term)
        assert full == contracted == sum(by_channel)
        out.append(dict(broken=broken,count=full,terms=by_channel))
    return out


def paired():
    forbidden = ((0,0,0),(0,1,1))
    m = [[gate(forbidden,1-A,0,1-B) for B in range(2)] for A in range(2)]
    assert m == [[6,5],[4,3]] and det(m)==-2
    def mul(P,Q):
        return [[sum(P[i][k]*Q[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    C = mul([[12,30],[30,30]],[[1,2],[2,2]])
    def cycle_count(pi):
        left = set(range(len(pi)))
        result = 1
        while left:
            j = min(left)
            power = [[1,0],[0,1]]
            while j in left:
                left.remove(j)
                j = pi[j]
                power = mul(power,C)
            result *= power[0][0]+power[1][1]
        return result
    def accepted(bits):
        a,b,c,x,y,z,u,v,w = bits
        return (a or b or x) and (c or y or z) and (x,y,z) not in forbidden and (
            a or b or u) and (not c or v or w) and (u,v,w) not in forbidden
    weight = Counter(t[:3] for t in product(range(2),repeat=9) if accepted(t))
    assert all(weight[a,b,c]==(30 if a or b else 12) for a,b,c in BITS)
    totals = {}
    for n in range(1,5):
        perms = list(permutations(range(n)))
        # Sum raw nine-variable sets. For n<=2 use direct bit enumeration.
        checked = Counter()
        for pi,rho in product(perms,repeat=2):
            value = cycle_count(pi)
            if n<=2:
                direct = sum(1 for t in product(range(2),repeat=9*n)
                             if all(accepted(t[9*i:9*i+9]) and
                                    (t[9*i] or t[9*pi[i]+1] or t[9*rho[i]+2])
                                    for i in range(n)))
            else:
                direct = sum(prod(weight[b] for b in t) for t in product(BITS,repeat=n)
                             if all(t[i][0] or t[pi[i]][1] or t[rho[i]][2] for i in range(n)))
            assert direct==value
            checked[value]+=1
        totals[n]=dict(sorted(checked.items()))
    return dict(single=m, transfer=C, histograms=totals)


def placement():
    rng = Random(4317)
    audits = []
    for g,m in ((2,3),(4,9),(8,33)):
        n = g*g*m*128
        pi,rho = list(range(n)),list(range(n))
        rng.shuffle(pi)
        rng.shuffle(rho)
        # Work with the actual triple of endpoint labels at each residual clause.
        classes = Counter((i%g,pi[i]%g,rho[i]%g) for i in range(n))
        loads = [[0]*g for _ in range(g)]
        leftover = 0
        for triple,d in classes.items():
            block = 3*(d//(3*g))
            extra = d-g*block
            leftover += extra
            for i in triple:
                for h in range(g):
                    loads[i][h] += block+extra*(h==0)
        target = 9*n//(g*g)
        assert leftover<3*g**4 and target%m==0
        for row in loads:
            assert all(0<=a<=target and (target-a)%3==0 for a in row)
            assert sum((target-a)//3 for a in row)==2*n//g
        audits.append(dict(g=g,m=m,n=n,external=loads,target=target,leftover=leftover))
    return audits


def precision():
    # Independent reconstruction from nonnegative matrix products modulo small j.
    A = [[(1<<143)+5,-(1<<211)-1],[13,1<<199]]
    B = [[-49,(1<<173)-3],[1<<90,1<<80]]
    exact = sum(A[i][j]*B[j][i] for i,j in product(range(2),repeat=2))
    x,mod = 0,1
    for h in range(2,1025):
        y = sum((A[i][j]%h)*(B[j][i]%h) for i,j in product(range(2),repeat=2))
        new = lcm(mod,h)
        # Generalized CRT with tiny incremental factors.
        x += mod*next(t for t in range(new//mod) if (x+mod*t-y)%h==0)
        mod = new
    if x*2>mod:
        x-=mod
    assert x==exact
    return dict(signed=str(x),modulus_bits=mod.bit_length())


def restrictions():
    # Check the explicit minors with all unselected incident external
    # variables at one. For the paired family even a single residual
    # clause (a,b,c) in the local index is allowed.
    out = []
    for paired_case in (False, True):
        n = 9 if paired_case else 6
        bad = ((0,0,0),(0,1,1)) if paired_case else F
        def ok(bits):
            a,b,c = bits[:3]
            for off in range(3,n,3):
                x,y,z = bits[off:off+3]
                if (x,y,z) in bad or not (a or b or x) or not ((c^(off==6)) or y or z):
                    return 0
            return int(bool(a or b or c))
        hits = 0
        for mask in range(1,(1<<n)-1):
            def opposite(i,j):
                return ((mask>>i)^(mask>>j))&1
            good = 0
            for off in range(3,n,3):
                x,y,z = range(off,off+3)
                for i,others in [(x,(0,1)),(2,(y,z)),(x,(y,z))]:
                    # First gate, second gate, then private clause.
                    if not any(opposite(i,j) for j in others):
                        continue
                    j = next(j for j in others if opposite(i,j))
                    k = next(k for k in others if k!=j)
                    t = [1]*n
                    t[k]=0
                    if others==(0,1):
                        t[y],t[z] = 0,int(paired_case)
                    elif i==2:
                        t[x] = int(paired_case or j==z)
                    else:
                        t[2] = int(off==3)
                        if not paired_case:
                            t[k] = int(k==z)
                    mat = [[ok([a if p==i else b if p==j else bit
                                for p,bit in enumerate(t)]) for b in range(2)] for a in range(2)]
                    assert abs(det(mat))==1, (mask,i,j,t,mat)
                    hits += 1
                    good += 1
            assert good
        out.append(dict(variables=n,cuts=(1<<n)-2,minors=hits))
    return out


if __name__ == "__main__":
    output = dict(classification=classify(), deformation=deform(), counts=small(), paired=paired(),
                  placement=placement(),precision=precision(),restrictions=restrictions())
    print(output['classification'], [t['count'] for t in output['counts']])
    print(output['paired'])
    files = [Path(__file__).resolve(),ROOT/'experiments/joint_scalar.py',
             ROOT/'paper/hidden-sum.md']
    output['sha256'] = {f.relative_to(ROOT).as_posix():sha256(f.read_bytes()).hexdigest()
                        for f in files}
    (ROOT/'results/hidden_sum.json').write_text(json.dumps(output,indent=2)+'\n')
