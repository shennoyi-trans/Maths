"""Exact checks for paper/cycle-pins.md. Run from the research root."""
from collections import Counter
from hashlib import sha256
from itertools import product, combinations
from math import prod
from pathlib import Path
import json

from joint_scalar import channel, residue

ROOT = Path(__file__).resolve().parents[1]
MOD = 1 << 112


def bit(x, i):
    return (x >> i) & 1


def subsets(x):
    s = x
    while True:
        yield s
        if not s:
            return
        s = (s-1) & x


def vertices(mask, tau):
    return mask | sum(bit(mask,i) << j for i,j in enumerate(tau))


def cover_formula(w, eligible, A, tau):
    # Independent subsets of the induced graph remaining after deleting N[C].
    C = vertices(A, tau)
    forbidden = C
    edges = []
    for i,j in enumerate(tau):
        if bit(eligible,i):
            endpoints = (1 << i) | (1 << j)
            edges.append(endpoints)
            if not endpoints & ~C and not bit(A,i):
                return 0
            if endpoints & C:
                forbidden |= endpoints
    I = sum((-1)**z.bit_count() for z in subsets(w & ~forbidden)
            if all(e & ~z for e in edges))
    return I * (-1)**(w.bit_count()-C.bit_count())


def covers():
    tests = zeros = multi = 0
    for n in range(2,9):
        tau = list(range(1,n))+[0]
        for w in range(1 << n):
            maxe = sum((bit(w,i) & bit(w,j)) << i for i,j in enumerate(tau))
            for elig in subsets(maxe):
                for A in subsets(elig):
                    vals = [(-1)**extra.bit_count() for extra in subsets(elig ^ A)
                            if vertices(A|extra,tau) == w]
                    assert sum(vals) == cover_formula(w,elig,A,tau)
                    tests += 1
                    zeros += int(bool(vals) and not sum(vals))
                    multi += int(len(vals)>1)
    return dict(checks=tests, multiple_covers=multi, cancellations=zeros)


def cycles(tau):
    seen = set()
    for i in range(len(tau)):
        if i not in seen:
            cycle = []
            while i not in seen:
                cycle.append(i)
                seen.add(i)
                i = tau[i]
            assert i == cycle[0]
            yield cycle


def trace(tau, a, b, baseline, S, U):
    total = 1
    for orbit in cycles(tau):
        M = [[1,0],[0,1]]
        for i in orbit:
            def f(x,y):
                D = int(x == a[i] and y == b[i])
                return (0 if bit(U,i) and x == a[i] else
                        -D if bit(S,i) else 1-baseline[i]*D)
            M = [[sum(M[x][z]*f(z,y) for z in (0,1)) % MOD
                  for y in (0,1)] for x in (0,1)]
        total *= M[0][0]+M[1][1]
    return total % MOD


def trial(t, z, signs):
    # Two packets, each has three rows, with holes and true matching bits.
    n = 6
    tau = [1,2,0,4,5,3]
    pi = [4,5,3,0,1,2]
    a,b,c = [[bit(signs,3*i+j) for i in range(n)] for j in range(3)]
    W = [[0]*n for _ in range(n)]
    kernel = channel(8,t,z)
    for rows,slots in [((0,1,2),(0,1,4)),((3,4,5),(2,7,3))]:
        for i,x in zip(rows,slots):
            for j,y in zip(rows,slots):
                W[i][pi[j]] = residue(kernel[x][y],MOD)
    def failure(i,x):
        return (1-c[i]+(2*c[i]-1)*sum(W[i][j]*bit(x,j) for j in range(n))) % MOD
    def pin(i,x):
        return bit(x,i) == a[i] and bit(x,tau[i]) == b[i]
    direct = [0]*(n+1)
    for x in range(1 << n):
        p = [1]
        for i in range(n):
            f = failure(i,x)*pin(i,x)
            p = [(y+f*w) % MOD for y,w in zip(p+[0],[0]+p)]
        direct = [(y+w) % MOD for y,w in zip(direct,p)]
    total = sum(v*(-1)**i for i,v in enumerate(direct)) % MOD
    pins = [0]*(n+1)
    words = set()
    for S in range(1 << n):
        p = [-1]*n
        for i,j in enumerate(tau):
            if bit(S,i):
                if p[i] not in (-1,a[i]) or p[j] not in (-1,b[i]):
                    break
                p[i],p[j] = a[i],b[i]
        else:
            words.add(tuple(p))
            pins[S.bit_count()] += sum(prod(failure(i,x) for i in range(n) if bit(S,i))
                                       for x in range(1 << n)
                                       if all(y == -1 or bit(x,j) == y for j,y in enumerate(p)))
    assert [v%MOD for v in pins] == direct
    signed = 0
    for p in words:
        w = sum((v!=-1) << i for i,v in enumerate(p))
        elig = sum((p[i]==a[i] and p[j]==b[i]) << i for i,j in enumerate(tau))
        for A in subsets(elig):
            g = cover_formula(w,elig,A,tau)
            if g:
                signed += g*sum(prod(1-failure(i,x) for i in range(n) if bit(A,i))
                                for x in range(1 << n)
                                if all(v==-1 or bit(x,j)==v for j,v in enumerate(p)))
    assert signed % MOD == total
    r = sum(v << i for i,v in enumerate(a))
    baseline = [failure(i,r) for i in range(n)]
    layers = Counter()
    for S in range(1 << n):
        coeff = {0:1}
        for i in range(n):
            if bit(S,i):
                out = Counter()
                for U,y in coeff.items():
                    for j,v in enumerate(W[i]):
                        if v:
                            out[U|1<<j] += y*v*(2*c[i]-1)*(1-2*a[j])
                coeff = out
        for U,v in coeff.items():
            h = trace(tau,a,b,baseline,S,U)
            if h and v%MOD:
                assert not S & U
                d = n-S.bit_count()-U.bit_count()
                g = sum(bit(S,i) and b[i]!=a[j] for i,j in enumerate(tau))
                assert sum(bit(S,i)!=bit(S,j) for i,j in enumerate(tau)) <= 2*(d+g)
                layers[d] += h*v
    assert sum(layers.values()) % MOD == total
    if t == z == 0:
        assert total == sum(all(not (pin(i,x) and bit(x,pi[i])==c[i]) for i in range(n))
                            for x in range(1 << n))
    return dict(t=t,z=z,signs=signs,words=len(words),total=total,
                neg_v_coeffs=direct,slack={k:x%MOD for k,x in layers.items()})


def encode(clauses):
    N = len(clauses)
    n = 12*N
    pi = [6*(i//6)+(i+1)%6 for i in range(n)]
    tau = [-1]*n
    b,c = [0]*n,[0]*n
    def triangle(v, triple):
        for x,y in zip(triple,triple[1:]+triple[:1]):
            tau[6*v+x] = 6*v+y
            b[6*v+x] = (x^y)&1
    ports = {}
    for v in range(2*N):
        # Positive phase x_v selects even sites. Even is needed when
        # satisfying value is 1, i.e. the forbidden value is 0.
        even = sum(1 for cl in clauses for i,t in cl if i==v and t==0) if v<N else 3
        if even in (0,3):
            j = int(even==3)
            triple = [j,j+2,j+4]
        else:
            j = int(even==1)
            triple = [j,(j+3)%6,(j+1)%6]
        triangle(v,triple)
        for parity in (0,1):
            ports[v,parity] = [6*v+i for i in range(parity,6,2) if i not in triple]
    for j,cl in enumerate(clauses):
        c[6*(N+j)] = 1
        for v,t in cl:
            x,y = ports[v,t].pop(),ports[N+j,0].pop()
            tau[x],tau[y] = y,x
            b[x],b[y] = 1,1
    assert all(not items for items in ports.values())
    assert sorted(tau)==sorted(pi)==list(range(n))
    assert all(len({i,tau[i],pi[i]})==3 for i in range(n))
    assert all(len(o)==6 for o in cycles(pi))
    assert all(len(o) in (2,3) for o in cycles(tau))
    assert sum(c)==N
    return pi,tau,b,c


def four(clauses):
    N = len(clauses)
    n = 8*N
    pi = [4*(i//4)+(i+1)%4 for i in range(n)]
    tau, b, c = [-1]*n,[0]*n,[0]*n
    incoming = [[] for _ in range(2*N)]
    # Test fixtures have the identity matching as first occurrence.
    for j,cl in enumerate(clauses):
        assert cl[0][0] == j
        for vertex,polarity in ((j,cl[0][1]),(j+N,0)):
            for offset in (0,2):
                i = 4*vertex+offset+polarity
                incoming[vertex].append(i)
                tau[i^1] = i^3
        c[4*(N+j)] = 1
    for j,cl in enumerate(clauses):
        for k,(v,t) in enumerate(cl[1:]):
            i = 4*(N+j)+2*k
            tau[i] = incoming[v].pop()
            b[i] = 1 ^ t ^ (tau[i]&1)
        for k in (0,2):
            i = 4*j+k+cl[0][1]
            tau[i] = incoming[N+j].pop()
            b[i] = 1
    assert sorted(pi)==sorted(tau)==list(range(n))
    assert all(len({i,pi[i],tau[i]})==3 for i in range(n))
    assert all(len(o)==4 for o in cycles(pi))
    return pi,tau,b,c


def two(clauses):
    N = len(clauses)
    n = 8*N
    pi = [i^1 for i in range(n)]
    b,c,tau = [0]*n,[0]*n,[-1]*n
    # Each external arc has its tail site as ID.
    target = {}
    for j,cl in enumerate(clauses):
        assert cl[0][0] == j
        c[4*(N+j)] = 1
        for k,(v,t) in enumerate(cl[1:]):
            i = 4*(N+j)+2*k
            target[i] = v
            b[i] = 1 ^ t ^ clauses[v][0][1]
        for k in (0,2):
            i = 4*j+k
            target[i] = j+N
            b[i] = 1
    out = [[4*v,4*v+2] for v in range(2*N)]
    stack = [(0,None)]
    walk = []
    while stack:
        v,edge = stack[-1]
        if out[v]:
            x = out[v].pop()
            stack.append((target[x],x))
        else:
            stack.pop()
            if edge is not None:
                walk.append(edge)
    walk.reverse()
    assert len(walk) == 4*N
    for k,i in enumerate(walk):
        successor = walk[(k+1)%len(walk)]
        assert target[i] == successor//4
        tau[i] = successor ^ 2
        tau[i+1] = i ^ 3
    assert sorted(tau)==list(range(n))
    assert all(len({i,pi[i],tau[i]})==3 for i in range(n))
    return pi,tau,b,c


def flipped(net):
    pi,tau,b,c = net
    inv = [tau.index(j) for j in range(len(pi))]
    new = [inv[p] for p in pi]
    assert len(list(cycles(new))) == 1
    for i in range(len(pi)):
        # Check the actual forbidden literal triples in physical variable IDs.
        assert sorted([(i,0),(tau[i],b[i]),(pi[i],c[i])]) == sorted(
            [(tau[i],b[i]),(tau[inv[i]],0),(tau[new[i]],c[i])])
    return new,inv,[0]*len(b),c,b


def all_layers(net):
    # Enumerate every independent subset of the pi cycles, compute (11)
    # with exact integer matrices, including its entire signed middle.
    pi,tau,b,c,*aa = net
    a = aa[0] if aa else [0]*len(pi)
    baseline = [int(c[i]==a[j]) for i,j in enumerate(pi)]
    def words(S, avail):
        if not avail:
            yield S
            return
        i = (avail & -avail).bit_length()-1
        avail ^= 1 << i
        yield from words(S,avail)
        yield from words(S|1<<i,avail & ~(1<<pi[i]) & ~(1<<pi.index(i)))
    layers = [0]*(len(pi)//2+1)
    checks = 0
    tr = list(cycles(tau))
    for S in words(0,(1<<len(pi))-1):
        U = sum(bit(S,i) << j for i,j in enumerate(pi))
        assert not U&S
        # The transfer below inserts -D. Keep just the row slope here.
        v = prod((2*c[i]-1)*(1-2*a[j]) for i,j in enumerate(pi) if bit(S,i))
        for orbit in tr:
            A,B,C,D = 1,0,0,1
            for i in orbit:
                if bit(U,i):
                    if a[i]:
                        B = D = 0
                    else:
                        A = C = 0
                x,y = (B,D) if a[i] else (A,C)
                if bit(S,i):
                    A = B = C = D = 0
                else:
                    A = B = A+B
                    C = D = C+D
                    x *= baseline[i]
                    y *= baseline[i]
                if b[i]:
                    B -= x
                    D -= y
                else:
                    A -= x
                    C -= y
                if not (A or B or C or D):
                    break
            v *= A+D
            if not v:
                break
        layers[S.bit_count()] += v
        checks += 1
    return dict(layers=layers,checks=checks,count=sum(layers))


def direct_polynomial(net):
    # Independent truth-table elimination. Each factor is a degree-one
    # polynomial in the marker on (matching literal - reference literal).
    pi,tau,b,c,*aa = net
    a = aa[0] if aa else [0]*len(pi)
    tables = []
    for i,j in enumerate(pi):
        f = {}
        for x,y,z in product(range(2),repeat=3):
            d = int(x==a[i] and y==b[i])
            ref = int(c[i]==a[j])
            f[x,y,z] = [1-d*ref,d*(ref-int(c[i]==z))]
        tables.append(((i,tau[i],j),f))
    while any(v for v,_ in tables):
        groups = {i:[(v,f) for v,f in tables if i in v] for v,_ in tables for i in v}
        i = min(groups,key=lambda i:len(set(k for v,f in groups[i] for k in v)))
        kept = tuple(sorted(set(k for v,f in groups[i] for k in v)-{i}))
        tables = [(v,f) for v,f in tables if i not in v]
        out = {}
        for key in product(range(2),repeat=len(kept)):
            values = dict(zip(kept,key))
            for x in (0,1):
                values[i] = x
                z = [1]
                for v,f in groups[i]:
                    z = convolution(z,f[tuple(values[k] for k in v)])
                out[key] = [u+w for u,w in zip(out.get(key,[0]*len(z)),z)]
        tables.append((kept,out))
    z = [1]
    for _,f in tables:
        z = convolution(z,f[()])
    assert not any(z[len(pi)//2+1:])
    return z[:len(pi)//2+1]


def convolution(p,q):
    z = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            z[i+j] += x*y
    return z


def compare():
    clauses = [[((j+k)%3,bit(73,3*j+k)) for k in range(3)] for j in range(3)]
    net = two(clauses)
    x,y = all_layers(net),all_layers(flipped(net))
    assert x['layers']==direct_polynomial(net)
    assert y['layers']==direct_polynomial(flipped(net))
    assert x['count']==y['count'] and x['layers'][-1]==original(clauses)
    assert y['layers'][-1]==(-1)**sum(net[2])
    return dict(before=x,after=y,original=original(clauses),net=net)



def top(pi,tau,b,c,a=None):
    # No use of the input clauses or weights of the independent-set gadget.
    # Restrict to exact covers by {row,matching column}, then take the
    # actual ordered transfer product at the unique compatible assignment.
    n = len(pi)
    if a is None:
        a = [0]*n
    orbits = list(cycles(pi))
    total = positive = negative = 0
    for phase in range(1 << len(orbits)):
        S = sum((bit(phase,i)^(j&1)) << site for i,o in enumerate(orbits)
                for j,site in enumerate(o))
        U = sum(bit(S,i) << site for i,site in enumerate(pi))
        assert S^U == (1 << n)-1
        value = 1
        for i,j in enumerate(tau):
            D = (not bit(U,i) and (bit(U,j)^a[j])==b[i])
            value *= (-(2*c[i]-1)*(1-2*a[pi[i]])*D if bit(S,i) else 1-int(c[i]==a[pi[i]])*D)
            if not value:
                break
        total += value
        positive += int(value>0)
        negative += int(value<0)
    return total,positive,negative


def original(clauses):
    return sum(all(any(bit(x,v)!=t for v,t in cl) for cl in clauses)
               for x in range(1 << len(clauses)))


def reduction():
    summary = Counter()
    rows = []
    for N, samples in ((3,512),(4,48),(5,24),(6,8)):
        for i in range(samples):
            signs = i if N==3 else (i*15173+317) % (1 << (3*N))
            clauses = [[((j+k)%N,bit(signs,3*j+k)) for k in range(3)] for j in range(N)]
            pi,tau,b,c = encode(clauses)
            count = original(clauses)
            t,p,m = top(pi,tau,b,c)
            assert count == t
            assert top(*four(clauses)) == (t,p,m)
            net = two(clauses)
            assert top(*flipped(net))[0] == (-1)**sum(net[2])
            if N==3 and i in (0,73,175,511):
                assert top(*net) == (t,p,m)
            summary[N] += 1
            rows.append([N,signs,count,p,m])
    return dict(tests_per_construction=dict(summary),sites_per_phase=[4,6],
                two_site_unflipped=4,two_site_flipped=sum(summary.values()),
                phase_assignments_each=sum(v*4**k for k,v in summary.items()),
                cancellations=sum(m for _,_,_,_,m in rows),examples=rows[::73],
                digest=sha256(json.dumps(rows).encode()).hexdigest())


def reference_check():
    n = 4
    tau,pi = [1,2,3,0],[2,3,0,1]
    count = 0
    for signs in (0, 417, 552, 3049, 4095):
        a,b,c = [[bit(signs,3*i+j) for i in range(n)] for j in range(3)]
        def term(X,r,special=-1):
            p = [1]
            for i,j in enumerate(pi):
                d = bit(X,i)==a[i] and bit(X,tau[i])==b[i]
                if i==special:
                    p = convolution(p,[-d*(1-2*int(c[i]==bit(r,j)))])
                else:
                    h = int(c[i]==bit(r,j))
                    p = convolution(p,[1-d*h,d*(h-int(c[i]==bit(X,j)))])
            return p
        def add_sum(rows):
            return list(map(sum,zip(*rows)))
        Z = [add_sum(term(X,r) for X in range(16)) for r in range(16)]
        assert len(set(map(sum,Z)))==1
        expected = []
        for X in range(16):
            p = [1]
            for i,j in enumerate(pi):
                if bit(X,i)==a[i] and bit(X,tau[i])==b[i]:
                    p = convolution(p,[1,-1 if bit(X,j)==c[i] else 1])
                else:
                    p = convolution(p,[2,0])
            expected.append(p)
        assert add_sum(expected)==add_sum(Z)
        for r in range(16):
            for s in range(16):
                current = r
                differences = [[0]*n]
                for i,j in enumerate(pi):
                    if bit(r^s,j):
                        differences.extend(term(x,current,i) for x in range(16))
                        current ^= 1<<j
                changes = add_sum(differences)
                assert all(sum(Z[s][:k+1])-sum(Z[r][:k+1])==changes[k] for k in range(n))
                count += n
    return dict(signings=5,reference_pairs=5*256,prefix_checks=count)


def walsh():
    # K3,3. All 512 signings and all 8 clause-deletion choices.
    tests = cancelled = 0
    for signs in range(512):
        clauses = [[(k,bit(signs,3*i+k)) for k in range(3)] for i in range(3)]
        summed = 0
        for A in range(8):
            by_parity = Counter()
            for choices in product((0,3,5,6),repeat=3):
                if any(row & A for row in choices):
                    continue
                H = sum(bit(mask,i) << (3*i+j) for j,mask in enumerate(choices) for i in range(3))
                by_parity[choices[0]^choices[1]^choices[2]] += (-1)**((signs & H).bit_count())
            # Negative four-cycles detect every negative cycle of K_{r,3}.
            live = [i for i in range(3) if not bit(A,i)]
            neg = any(sum(bit(signs,3*i+j) for i in pair for j in cols)%2
                      for pair in combinations(live,2) for cols in combinations(range(3),2))
            for boundary, value in by_parity.items():
                expected = 0 if neg else (-1)**sum(bit(signs,3*i) for i in live if bit(boundary,i))*(
                    1 << max(0,2*(len(live)-1)))
                assert value == expected
                tests += 1
                cancelled += int(neg)
                summed -= value*(-8)**A.bit_count()
        assert summed == 64*original(clauses)
    return dict(signings=512,checks=tests,cancellations=cancelled)


if __name__ == '__main__':
    files = ['experiments/cycle_pins.py','experiments/joint_scalar.py','paper/cycle-pins.md',
             'paper/cycle-pins-zh.md','paper/paired-requests.md','paper/multiscale-filter.md','paper/exterior-completion.md',
             'sources/openai_quantitative_contraction.tex']
    results = dict(covers=covers(),walsh=walsh(),references=reference_check(),reduction=reduction(),flip=compare(),
                   packets=[trial(t,z,s) for t,z in ((0,0),(1,1),(-3,1),(2,3))
                            for s in (0,12345,121577,262143)],
                   sha256={f:sha256((ROOT/f).read_bytes()).hexdigest() for f in files})
    (ROOT/'results/cycle_pins.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
    print(results['covers'],results['walsh'],results['reduction'])
    print('Packet totals:',[r['total'] for r in results['packets']])
