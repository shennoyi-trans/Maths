"""Check two independent contractions of the paired cubic count."""
from itertools import product
from hashlib import sha256
from collections import Counter
from pathlib import Path
from random import Random
import json

ROOT = Path(__file__).resolve().parents[1]


def bit(x,i):
    return x>>i&1


def parity_count(vertices,edges):
    adj = {v:[] for v in vertices}
    for i,j,p in edges:
        adj[i].append((j,p))
        adj[j].append((i,p))
    vals = {}
    count = 1
    for start in adj:
        if start in vals:
            continue
        count *= 2
        vals[start] = 0
        stack = [start]
        while stack:
            i = stack.pop()
            for j,p in adj[i]:
                if j not in vals:
                    vals[j] = vals[i]^p
                    stack.append(j)
                elif vals[i]^vals[j]!=p:
                    return 0
    return count


def paired(clauses):
    n = len(clauses)
    edges = [(n+i,x,b) for i,C in enumerate(clauses) for x,b in C]
    assert all(sum(x==j for i,x,b in edges)==3 for j in range(n))
    sols = []
    A = {}
    for t in range(1<<n):
        bad = sum(int(all(bit(t,j)==b for j,b in C))<<i for i,C in enumerate(clauses))
        if not bad:
            sols.append(t)
        s = bad
        while True:
            A[t+(s<<n)] = (-1)**s.bit_count()
            if not s:
                break
            s = (s-1)&bad
    direct = Counter()
    for x,a in A.items():
        for y,b in A.items():
            direct[x^y] += a*b
    marginal = Counter()
    stats = Counter()
    for d in range(1<<(2*n)):
        ones = {j for j in range(2*n) if bit(d,j)}
        pins = {}
        xor = []
        rest = []
        conflict = False
        for i,x,b in edges:
            if i in ones and x in ones:
                xor.append((i,x,1-b))
            elif i in ones or x in ones:
                j,p = (x,b) if i in ones else (i,0)
                if pins.setdefault(j,p)!=p:
                    conflict = True
                    break
            else:
                rest.append((i,x,b))
        orientations = 0 if conflict else parity_count(ones,xor)
        val = 0
        if orientations:
            free = [j for j in range(2*n) if j not in ones and j not in pins]
            total = 0
            for word in product((0,1),repeat=len(free)):
                pins.update(zip(free,word))
                total += all(not pins[i] or pins[x]==b for i,x,b in rest)
            assert total>0
            val = orientations*total*(-1)**(d>>n).bit_count()
        assert direct[d] == val
        marginal[d% (1<<n)] += val
        stats['killed' if not val else 'live'] += 1
    assert marginal==Counter(x^y for x in sols for y in sols)
    for s in range(1<<n):
        def ok(t,C):
            a = [bit(t,j)^b for j,b in C if bit(s,j)]
            u = any(bit(t,j)^b for j,b in C if not bit(s,j))
            return u or len(set(a))==2
        assert marginal[s]==sum(all(ok(t,C) for C in clauses) for t in range(1<<n))
    return dict(n=n,clauses=clauses,Z=len(sols),stats=stats,marginal=[marginal[i] for i in range(1<<n)])


def ring(q,rng):
    # Edge number 3i is a link and numbers 3i+1,3i+2 form a parallel pair.
    edges = []
    for i in range(q):
        edges.extend([(2*i+1,2*((i+1)%q)),(2*i,2*i+1),(2*i,2*i+1)])
    triple = [[3*i,3*i+1,3*((i+1)%q)+2] for i in range(q)]
    b = [(rng.randrange(2),rng.randrange(2)) for e in edges]
    p = [1^a^c for a,c in b]
    formulas = [[(x,b[e][0]),(y,b[e][1]),(2*q+(e//3-(e%3==2))%q,int(e%3!=0))]
                for e,(x,y) in enumerate(edges)]
    active = 0
    for w in range(1<<q):
        active += parity_count(range(2*q),[(x,y,p[e]) for e,(x,y) in enumerate(edges)
                              if bit(w,formulas[e][-1][0]-2*q)==formulas[e][-1][1]])
    # Enumerate the even sets by edge parity propagation, then compare to Walsh weights.
    one = [set() for _ in range(q)]
    accepted = [0,0]
    ans = 0
    for h in (0,1):
        for a in product((0,1),repeat=q):
            J = [v for i in range(q) for v in (h,a[i],a[i]^h)]
            assert all(sum(J[e] for e,xy in enumerate(edges) if j in xy)%2==0 for j in range(2*q))
            v = (-1)**sum(t*u for t,u in zip(p,J))
            for i,(l,r,s) in enumerate(triple):
                f = 4*(not (J[r] or J[s]))+2*(not J[l])
                if f:
                    one[i].update(j for j,x in enumerate(J) if x)
                v *= f
            accepted[h] += int(v!=0)
            ans += v
    assert min(map(len,one)) == 3*q and accepted==[2**q,0]
    # Trace transfer after removing h=1. Divide each factor by 2 locally.
    A,B,C,D = 1,0,0,1
    for i in range(q):
        s = (-1)**(p[3*i+1]+p[3*i+2])
        A,B,C,D = 3*A+s*B,A+s*B,3*C+s*D,C+s*D
    assert ans==active<<q and A+D==active
    if q<=5:
        mask = (1<<(2*q))-1
        def sat(x):
            return all(any(bit(x,j)!=c for j,c in row) for row in formulas)
        assert active==sum(sat(t) and sat(t^mask) for t in range(1<<(3*q)))
    return dict(q=q,signs=b,accepted=accepted,count=active,ordinary=q<=5)


if __name__=='__main__':
    assert __debug__
    rng = Random(724634)
    data = []
    for n in range(3,7):
        for k in range(6):
            offsets = rng.sample(range(n),3)
            clauses = [[((i+j)%n,rng.randrange(2) if k else 0) for j in offsets] for i in range(n)]
            data.append(paired(clauses))
    rings = [ring(q,rng) for q in range(3,12) for _ in range(4)]
    print(len(data),sum(t['stats']['killed'] for t in data),sum(t['stats']['live'] for t in data),len(rings))
    out = dict(paired=data,rings=rings,sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    (ROOT/'results/double_spin.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
