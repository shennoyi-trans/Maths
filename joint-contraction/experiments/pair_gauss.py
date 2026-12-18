"""Integer checks for paper/pair-gauss.md, run with Python 3.10+."""
from itertools import product, combinations, permutations
from math import comb, prod, factorial
from random import Random
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
from functools import lru_cache
import json
from split_pairs import direct
from loop_precision import messages, support_sum, incidence
from joint_scalar import channel, child, oracle, direct as packet_direct, bit_code, forward, ways
from joint_scalar import residue

ROOT = Path(__file__).resolve().parents[1]


def gauss(n, f):
    # Recover quadratic ANF, then eliminate pairs by summing one bit and
    # substituting the forced affine value of its mate.
    c = f(0)
    a = [f(1 << i) ^ c for i in range(n)]
    edges = {(i,j) for i,j in combinations(range(n),2)
             if f((1 << i)|(1 << j)) ^ a[i] ^ a[j] ^ c}
    remain = set(range(n))
    while edges:
        i,j = min(edges)
        L,M = [],[]
        for e in list(edges):
            if i in e or j in e:
                edges.remove(e)
                if e != (i,j):
                    (L if i in e else M).append(sum(e)-(i if i in e else j))
        remain.difference_update((i,j))
        c ^= a[i] & a[j]
        for u in L:
            a[u] ^= a[j]
            for v in M:
                if u == v:
                    a[u] ^= 1
                else:
                    edges.symmetric_difference_update([tuple(sorted((u,v)))])
        for v in M:
            a[v] ^= a[i]
    r = n-len(remain)
    return (0 if any(a[i] for i in remain) else (-1)**c << (n-r//2)),r


def slices(Q):
    m = len(Q)//2
    poly, layers = [0]*(m+1), [0]*(m+1)
    largest = erased = 0
    for mask in range(1 << m):
        A = [i for i in range(m) if not mask >> i & 1]
        D = [i for i in range(m) if mask >> i & 1]
        # Each bit is a form with constant bit zero (LSB) and one variable.
        k,d = len(A),len(D)
        X = {i:2 << j for j,i in enumerate(A)}
        wire = [X[t//2] ^ (1-(t&1)) if t//2 in X else 0 for t in Q]
        piv = {}
        def reduce_row(v):
            for j in sorted(piv,reverse=True):
                if v & j:
                    v ^= piv[j]
            return v
        for i in D:
            v = reduce_row(wire[2*i]^wire[2*i+1])
            if v == 1:
                break
            if v:
                piv[1 << (v.bit_length()-1)] = v
        else:
            base = [2 << i for i in range(k) if 2 << i not in piv]
            def reduce_form(v):
                w = reduce_row(v)
                return (w&1)+sum(2 << j for j,u in enumerate(base) if w&u)
            wire = list(map(reduce_form,wire))
            X = {i:reduce_form(u) for i,u in X.items()}
            fields = {}
            for i in D:
                f = wire[2*i]
                fields[f>>1] = fields.get(f>>1,0)+(-1)**(f&1)
            odd = [u for u,w in fields.items() if u and w]
            assert all(u.bit_count()==1 and abs(fields[u])==1 for u in odd)
            assert len(odd)<=min(d,k//2)
            largest = max(largest,len(odd))
            def word(x):
                def bit(v):
                    return (v & (2*x+1)).bit_count() & 1
                a = list(map(bit,wire))
                q = sum(1+a[2*i]+bit(X[i])*(a[2*i]+a[2*i+1]) for i in A)%2
                return q,sum(a[2*i] for i in D),sum(a[2*i]*a[2*i+1] for i in A)
            brute = 0
            for x in range(1 << len(base)):
                q,h,j = word(x)
                w = (-1)**q * 3**(d-h)
                brute += w
                for l in range(j+1):
                    layers[l] += (w << d) * 3**(m-j) * comb(j,l)*4**l*(-1)**(j-l)
            total = 0
            free = [1 << i for i in range(len(base)) if 1 << i not in odd]
            for bits in product((0,1),repeat=len(odd)):
                offset = sum(a*u for a,u in zip(bits,odd))
                def phase(x):
                    return word(offset+sum(u for i,u in enumerate(free) if x>>i&1))[0]
                g,r = gauss(len(free),phase)
                erased += int(g==0)
                h = word(offset)[1]
                total += g * 3**(d-h)
                for t in range(d+1):
                    coeff = sum(comb(h,l)*comb(d-h,t-l)*(-1)**l for l in range(t+1))
                    poly[k+t] += g*coeff << (2*d-t)
            assert total == brute
    assert all(w%(1 << m)==0 for w in poly+layers)
    return [w >> m for w in poly],[w >> m for w in layers],largest,erased


def routing(edges):
    # A visit is an incidence of J. Its successor is the next incidence
    # at the same vertex. The output slot is the opposite input slot.
    visits = list(sum(edges,()))
    s = []
    for i,v in enumerate(visits):
        j = (i+1)%len(visits)
        while visits[j]!=v:
            j = (j+1)%len(visits)
        assert i//2 != j//2
        s.append(j)
    return s


def physical(s):
    Q = []
    for i in range(0,len(s),2):
        Q.extend([3*i+2,3*i+4])
        for j in (i,i+1):
            t = s[j^1]
            Q.extend([6*(t//2)+3+2*(t%2),3*i+j%2])
    assert sorted(Q)==list(range(len(Q)))
    assert all(j//2!=t//2 for j,t in enumerate(Q))
    assert all(Q[j]//2!=Q[j+1]//2 for j in range(0,len(Q),2))
    return Q


def matrices(z):
    def T(a,b,x,y):
        return 1 if a==b else z*(a*x+b*y)
    def M(a,b,x,y):
        return sum(T(a,c,e,x)*T(b,d,f,y)*T(e,f,c,d)
                   for c,d,e,f in product(range(2),repeat=4))
    m = [[M(i//2,i%2,j//2,j%2) for j in range(4)] for i in range(4)]
    def gauge(X):
        g = [[X[i//2][j//2]*X[i%2][j%2] for j in range(4)] for i in range(4)]
        return [[sum(g[i][a]*m[a][b]*g[b][j] for a,b in product(range(4),repeat=2))
                 for j in range(4)] for i in range(4)]
    g = gauge([[1,1],[0,-1]])
    u,v,r = z*z+8*z+8,-z*z-6*z-4,z*(3*z+2)
    assert g==[[u,-4*z*(z+1),-4*z*(z+1),2*z*z*(z+1)],[v,0,r,0],
               [v,r,0,0],[z*z+4*z+2,0,0,0]]
    if z==1:
        assert gauge([[1,1],[1,-1]]) == [[104,-20,-20,4],[-4,-20,0,4],
                                         [-4,0,-20,4],[0,0,0,4]]
    return m,g


def contract(s,mat,limit=None):
    value = 0
    for x in product(range(2),repeat=len(s)):
        if limit is not None and sum(x[i]!=x[j] for i,j in enumerate(s))>limit:
            continue
        value += prod(mat[2*x[s[i+1]]+x[s[i]]][2*x[i]+x[i+1]] for i in range(0,len(s),2))
    return value


def check_graph(edges,truth):
    s = routing(edges)
    Q = physical(s)
    b = len(edges)
    counts = direct(Q) if truth else None
    indep = sum(all(not (x>>i & x>>j & 1) for i,j in edges)
                for x in range(1 << (1+max(sum(edges,())))))
    values = {}
    for z in (range(-1,3*b+1) if b<=5 else (-1,0,1,2)):
        M,G = matrices(z)
        v = contract(s,G)
        assert v==contract(s,M)
        if counts:
            assert v==sum(a*z**i for i,a in enumerate(counts))
        values[z] = v
    assert values[-1]==indep and (values[1]-indep)%2==0
    sinks = 0
    for x in product(range(2),repeat=b):
        out = [x[s[2*i]//2]+x[s[2*i+1]//2] for i in range(b) if x[i]]
        if all(out):
            sinks += (-1)**sum(out)
    assert (sinks-values[1])%5==0
    # Also test the fixed D formula by direct computation on the live bits.
    S = 0
    for y in product(range(2),repeat=b):
        S += (-1)**sum(y[i//2]*y[j//2] for i,j in enumerate(s))*3**(b-sum(y))
    checks = []
    for p in range(1,b//2+2):
        v = contract(s,matrices(1)[1],4*(p-1))
        assert (values[1]-v)%2**p==0
        checks.append(v)
        if counts:
            for h in (0,1,2,3):
                z = (1 << (h+1))-1
                assert (contract(s,matrices(z)[1],4*(p-1)) -
                        sum(a*z**i for i,a in enumerate(counts)))%(2**((h+1)*p))==0
    return dict(edges=edges,Q=Q,visits=s,counts=counts,values=values,independent=indep,
                mod5_signed=sinks,scaled_middle=S,low_words=checks)


def certify(masks,levels,q):
    P = [1]*len(masks)
    log = []
    for g in levels:
        k = [(w&g).bit_count() for w in masks]
        cert = sum(a*comb(t,q) for a,t in zip(P,k))
        log.append(cert)
        if cert:
            return log,None
        P = [a*sum((-1)**j*comb(t,j) for j in range(q)) for a,t in zip(P,k)]
        assert all(a in (0,1) for a in P)
    assert P==[int(not x) for x in masks]
    return log,sum(P)


def walsh(x):
    a = x[:]
    for j in range((len(a)-1).bit_length()):
        for i in range(len(a)):
            if not (i >> j & 1):
                k = i ^ (1 << j)
                a[i],a[k] = a[i]+a[k],a[i]-a[k]
    return a


def shifts(x,y):
    a = walsh([u*v for u,v in zip(walsh(x),walsh(y))])
    assert all(v%len(a)==0 for v in a)
    return [v//len(a) for v in a]


def packet(t,z,p):
    W = channel(8,t,z)
    mod = 1 << p
    tables = [[child(W,j,bits,mod) for bits in product(range(2),repeat=2)] for j in range(2)]
    total = 0
    stats = []
    for a in range(min(p,17)):
        for b in range(min(p-a,17)):
            # Unranking at both ends includes zeros for invalid codes.
            x,y = [],[]
            for i,j in product(bit_code(4,a),bit_code(4,b)):
                if None in (i,j):
                    x.append(0)
                    y.append(0)
                else:
                    x.append(oracle(tables[0],i,j,mod))
                    y.append(oracle(tables[1],j,i,mod))
            d = [u%mod for u in shifts(x,y)]
            if len(x)<=32:
                assert d==[sum(v*y[k^i] for i,v in enumerate(x))%mod for k in range(len(x))]
            total += d[0]
            if any(d):
                stats.append([a,b,len(x),sum(bool(v) for v in d),d[0]])
    assert total%mod==packet_direct(W,mod)
    return dict(t=t,z=z,p=p,value=total%mod,profiles=stats,
                full=sum(n==k and n>=4 for a,b,n,k,v in stats),
                nontrivial=sum(n>=4 for a,b,n,k,v in stats))


def dense():
    # Two bundles share linear measurements across the two halves.
    def phase(i):
        return (-1)**((i & (i>>5) & 31).bit_count())
    F = [phase(i)*(1+2*((i&0b1010010010).bit_count()%2)) for i in range(1024)]
    G = [phase(i)*(1+4*((i&0b0110100010).bit_count()%2)) for i in range(1024)]
    A = shifts(F,G)
    assert A==[sum(v*G[i^j] for i,v in enumerate(F)) for j in range(1024)]
    assert sum(map(bool,A))==4
    return [[i,v] for i,v in enumerate(A) if v]


def ring():
    W = channel(8,1,1)
    mod = 1 << 48
    codes = list(product(bit_code(4,2),repeat=2))
    # Independent physical coefficient extraction with one indeterminate
    # per incoming column, using the first and second Newton directions.
    def physical_end(p,bits):
        rows = []
        for w in W[p::2]:
            y = w[p::2]
            c = sum(v*x for v,x in zip(w[1-p::2],bits))
            rows.append((c,y[0],y[1]-y[0]))
        def pol(a,b):
            e,f,g,h = [v+a*s+b*t for v,s,t in rows]
            return (1-((1-e)*f if p==0 else e*(1-f)))*(g*h+(1-g)*(1-h))
        # Degree at most four, exact centered formula.
        a = (16*(pol(-1,0)+pol(1,0))-pol(-2,0)-pol(2,0)-30*pol(0,0))/24
        b = (8*(pol(0,1)-pol(0,-1))-pol(0,2)+pol(0,-2))/12
        assert a>0 and b>0
        return [a,b]
    for p,bits in product(range(2),product(range(2),repeat=4)):
        physical_end(p,bits)
    def end(p,words):
        data = []
        for bits in words:
            table,_ = child(W,p,bits,mod)  # zip on the four columns
            modes = [sum(comb(i,j)*v for i,v in enumerate(bits)) for j in range(4)]
            assert [table.get(k,0)%mod for k in bit_code(4,2)]==[residue(x,mod) for x in physical_end(p,bits)]
            data.append((table,modes))
        return [oracle(data,*((i,j) if not p else (j,i)),mod) for i,j in codes]
    y = end(1,[bits*2 for bits in product(range(2),repeat=2)])
    x = [end(0,[(u,a,v,a) for a in range(2)]) for u,v in product(range(2),repeat=2)]
    A = []
    def rational_end(p,words):
        out = [0]*4
        for w in words:
            coeff = physical_end(p,w)
            modes = [sum(w)**2,sum(i*v for i,v in enumerate(w))]
            for i,j in product(range(2),repeat=2):
                out[2*i+j] += coeff[j]*modes[i] if p else coeff[i]*modes[j]
        return out
    y0 = rational_end(1,[bits*2 for bits in product(range(2),repeat=2)])
    x0 = [rational_end(0,[(u,a,v,a) for a in range(2)]) for u,v in product(range(2),repeat=2)]
    rational = []
    for d in range(4):
        row = [sum(v*y[i^d] for i,v in enumerate(z))%mod for z in x]
        exact = [sum(v*y0[i^d] for i,v in enumerate(z)) for z in x0]
        assert all(0<v*7**7<2**312 and (v*7**7).denominator==1 for v in exact)
        assert row==[residue(v,mod) for v in exact]
        rational.append([int(v*7**7) for v in exact])
        A.append([row[:2],row[2:]])
    def val(v):
        assert v%mod
        return (v&-v).bit_length()-1
    V = [[list(map(val,r)) for r in G] for G in A]
    assert V==[[[17,16],[15,14]],[[17,15],[14,15]],[[18,17],[16,15]],[[18,20],[15,16]]]
    # For n=4 use more than 48 total bits, via integer lifts after
    # entrywise removal of a common factor 2^14.
    scaled = [[[x>>14 for x in row] for row in G] for G in A]
    histogram = {}
    for n in range(1,9):
        for w in product((0,2,3),repeat=n):
            P = [[1,0],[0,1]]
            for d in w:
                P = mm(P,scaled[d])
            trace = P[0][0]+P[1][1]
            assert val(trace)==sum(V[d][1][1]-14 for d in w)
            if n<=4:
                raw = sum(prod(scaled[d][bits[i-1]][bits[i]] for i,d in enumerate(w))
                          for bits in product((0,1),repeat=n))
                assert raw==trace
            histogram[n] = histogram.get(n,0)+1
    return dict(mod=mod,transfer=A,valuation=V,verified=histogram,numerators=rational,denominator=7**7)


def growing():
    rows = []
    for L in (4,8,16,32,64):
        W = channel(L,1,1)
        m = L//2
        den = factorial(L)*factorial(L-1)
        odd = den//(den&-den)
        for i,w in enumerate(W):
            assert all(v<0 and (v*odd).denominator==1 for v in w)
            D = 1+2*L+i-i%2
            for k,v in enumerate(forward(w[i%2::2])):
                assert v<0 and v==w[i%2]*(2**k)*factorial(k)/prod(D-2*j for j in range(1,k+1))
        s = sum(ways(m,j)*ways(m,m-j) for j in range(m+1))
        B = (s-1).bit_length()
        assert 2*s>1 << B
        rows.append(dict(L=L,lists=s,bits=B,minimum_overlap=2*s-(1<<B)))
    return rows


def bands():
    rows = []
    for n in range(1,5):
        d = messages(2*n+3)
        L = d['L']
        for s,r in product(permutations(range(n)), repeat=2):
            ref,_ = support_sum(d,n,incidence(s,r))
            vals = []
            for h in range(1,min(n,3)+1):
                out = [0]*(2*n+1)
                for x in product(range(4),repeat=n):
                    y = [0]*n
                    for i,u in enumerate(x):
                        y[s[i]] |= u&2
                        y[r[i]] |= u&1
                    if sum(a in (1,2) for a in (*x,*y))>2*h-2:
                        continue
                    k = 2*n-x.count(0)-y.count(0)
                    doubles = sum((u==v==3)<<i for i,(u,v) in enumerate(zip(x,y)))
                    for F in range(1<<n):
                        if F.bit_count()>=h or doubles^F:
                            continue
                        value = 1
                        for i,(u,v) in enumerate(zip(x,y)):
                            if (F>>i&1) or u in (1,2) or v in (1,2):
                                value *= L[u][v]
                            else:
                                value *= L[u][0]*L[0][v]
                        out[k] += value
                assert all((a-b)%(1<<(k+h))==0 for k,(a,b) in enumerate(zip(out,ref)))
                vals.append([(a>>k)%(1<<h) for k,a in enumerate(out)])
            rows.append(dict(s=s,r=r,bands=vals))
    return rows


def hierarchy():
    # One circuit with two changes allowed, pairings of visits at a half turn.
    # A fixed pair of adjacent visits cannot be the two visits at one site.
    b = 96
    n = 2*b
    words = [0,(1<<n)-1]
    for i,j in combinations(range(n),2):
        w = (1<<j)-(1<<i)
        words.extend([w,w^((1<<n)-1)])
    masks = [w & (w >> b) & ((1 << b)-1) for w in words]
    q = (len(words)-1).bit_length()+2+(b+1).bit_length()
    def parts(order):
        levels = []
        while len(order)>q:
            a = (len(order)+1)//2
            levels.append(sum(1 << j for j in order[a:]))
            order = order[:a]
        # Split the exact bottom level so no group has size q.
        levels.extend(1 << j for j in order)
        return list(reversed(levels))
    order = list(range(b))
    bad,_ = certify(masks,parts(order),q)
    assert bad[-1]>0
    Random(171).shuffle(order)
    levels = parts(order)
    good,count = certify(masks,levels,q)
    assert count==masks.count(0)
    return dict(b=b,words=len(words),q=q,failed=bad,passed=good,order=order,count=count)


def greedy():
    # Distinct labelled tests, including repeated forbidden events.
    # 257 distinct singleton failure patterns, one clean pattern and
    # 80 dense patterns from 4 circuit bits and 5 single interval labels.
    rng = Random(311)
    words = list(product(range(16),range(5)))
    def visit(w,v):
        x,t = w
        return (x >> (v%4) & 1) ^ (t==v//4)
    tests = [(rng.randrange(20),rng.randrange(20)) for _ in range(257)]
    masks = [sum((visit(w,i)&visit(w,j)) << k for k,(i,j) in enumerate(tests))
             for w in words]
    masks += [0]+[1 << i for i in range(len(tests))]
    h = (len(masks)-1).bit_length()
    # binomial-basis expansion of the power by finite differences
    diff = [i**h for i in range(h+1)]
    onto = []
    while diff:
        onto.append(diff[0])
        diff = [b-a for a,b in zip(diff,diff[1:])]
    powers = [sum(onto[j]*comb(t,j) for j in range(h+1)) for t in range(len(tests)+1)]
    assert powers==[i**h for i in range(len(tests)+1)]
    audit = []
    @lru_cache(None)
    def compile_list(G):
        if len(G)<=16*h:
            return tuple(int(all(not (w>>i&1) for i in G)) for w in masks)
        A = ()
        bits = sum(1 << i for i in G)
        K = [(w&bits).bit_count() for w in masks]
        for t in range((len(G)+1)//2):
            P = compile_list(A)
            weights = [v*powers[k] for v,k in zip(P,K)]
            score,i = max((sum(a for w,a in zip(masks,weights) if w>>i&1),-i)
                          for i in G if i not in A)
            assert score*len(G)>=sum(k*v for k,v in zip(K,weights))
            A += (-i,)
        P = compile_list(A)
        worst = max((k for v,k in zip(P,K) if v),default=0)
        assert 1<=worst<=4*h
        audit.append([len(G),worst])
        rest = bits ^ sum(1 << i for i in A)
        out = tuple(v*sum((-1)**j*comb((w&rest).bit_count(),j) for j in range(4*h+1))
                    for v,w in zip(P,masks))
        assert out==tuple(int(k==0) for k in K)
        return out
    P = compile_list(tuple(range(len(tests))))
    assert sum(P)==1
    return dict(h=h,domain=len(masks),tests=len(tests),calls=compile_list.cache_info().misses,
                survivors=sum(P),levels=audit)


def mm(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]


def wrap(D):
    T = [[1]*4,[0,1,0,1],[0,0,1,1],[1]*4]
    def f(a,b,x,y):
        return sum(T[2*a+c][2*e+x]*T[2*b+d][2*g+y]*D[2*e+g][2*c+d]
                   for c,d,e,g in product(range(2),repeat=4))
    return [[f(i//2,i%2,j//2,j%2) for j in range(4)] for i in range(4)]


def mult(A,B):
    a,b = A
    c,d = B
    return (a*c+1001*b*d,a*d+b*c)


def sub(A,B):
    return (A[0]-B[0],A[1]-B[1])


def interpolate(b):
    # Exact arithmetic in Q(sqrt(1001)) via Newton divided differences.
    half = Fraction(1,2)
    roots = [(1,0),(-5,0),(21*half,half),(21*half,-half)]
    def power(A,n):
        v = (1,0)
        for _ in range(n):
            v = mult(v,A)
        return v
    def target(A):
        v = (0,0)
        for c in (-11,247,1189,-1860):
            v = sub(mult(v,A),(-c,0))
        return v
    def node(roots,k):
        v = (1,0)
        for a,i in zip(roots,k):
            v = mult(v,power(a,i))
        return v
    K = [k for k in product(range(b+1),repeat=4) if sum(k)==b]
    x = [node(roots,k) for k in K]
    y = [node(list(map(target,roots)),k) for k in K]
    assert len(set(x))==len(K)==comb(b+3,3)
    for j in range(1,len(K)):
        for i in range(len(K)-1,j-1,-1):
            a,t = sub(x[i],x[i-j])
            den = a*a-1001*t*t
            y[i] = mult(sub(y[i],y[i-1]),(Fraction(a,den),Fraction(-t,den)))
    coeff = [y[-1]]
    for i in range(len(K)-2,-1,-1):
        coeff = [sub(u,mult(x[i],v)) for u,v in zip([y[i]]+coeff,coeff+[(0,0)])]
    assert all(not v for u,v in coeff)
    return [u for u,v in coeff]


def ordinary(edges,expected):
    s = routing(edges)
    b = len(edges)
    coeff = interpolate(b)
    T = [[1]*4,[0,1,0,1],[0,0,1,1],[1]*4]
    X = [[1,1,1,1],[0,-1,0,-1],[0,0,-1,-1],[0,0,0,1]]
    M = wrap(T)
    assert M==matrices(1)[0]
    D = T
    vals = []
    combined = [[0]*4 for i in range(4)]
    for j in range(len(coeff)):
        F = wrap(D)
        vals.append(contract(s,F))
        if j<4:
            G = mm(mm(X,F),X)
            for i,k in product(range(4),repeat=2):
                combined[i][k] += (-1860,1189,247,-11)[j]*G[i][k]
        D = mm(D,M)
    assert combined==[[85,0,0,0],[-185,0,85,0],[-185,85,0,0],[275,0,0,0]]
    assert sum(x*y for x,y in zip(vals,coeff))==expected*85**b
    return dict(edges=edges,counts=vals,coefficients=list(map(str,coeff)),recovered=expected)


if __name__=='__main__':
    old = json.loads((ROOT/'results/split_pairs.json').read_text())
    rows = []
    for x in old['extra']:
        if x['layers'] is None:
            continue
        a,l,b,e = slices(x['Q'])
        assert a==x['counts'] and l==x['layers']
        rows.append(dict(Q=x['Q'],counts=a,layers=l,max_odd=b,zero_gauss=e))
    assert len(rows)==101
    for m in (2,3):
        for Q in permutations(range(2*m)):
            if all(i//2!=j//2 for i,j in enumerate(Q)):
                a,l,b,e = slices(Q)
                assert a==direct(Q)
                rows.append(dict(Q=Q,counts=a,layers=l,max_odd=b,zero_gauss=e))
    graphs = [check_graph(tuple((i,(i+1)%n) for i in range(n)),n<=3) for n in range(2,8)]
    graphs += [check_graph(tuple(combinations(range(4),2)),False),
               check_graph(((0,1),(0,1),(1,2),(2,0)),False)]
    assert graphs[1]['mod5_signed']==5
    h = hierarchy()
    g = greedy()
    signed = dense()
    cycle = ring()
    grow = growing()
    print(grow)
    packets = [packet(t,z,p) for t,z in ((1,0),(1,1),(-3,2),(5,-1)) for p in (9,24,48)]
    print(signed,[(x['full'],x['nontrivial']) for x in packets])
    loop = bands()
    print(len(loop),sum(len(x) for row in loop for x in row['bands']))
    interpolation = [ordinary(x['edges'],x['independent']) for x in graphs[:3]]
    print(g['calls'],g['survivors'],[len(x['counts']) for x in interpolation])
    print(len(rows),sum(x['zero_gauss'] for x in rows),max(x['max_odd'] for x in rows))
    print([(x['values'][1],x['independent']) for x in graphs],h['failed'][-1],h['count'])
    paths = [Path(__file__).resolve(),ROOT/'experiments/split_pairs.py',
             ROOT/'experiments/joint_scalar.py',
             ROOT/'experiments/loop_precision.py',ROOT/'experiments/boundary_cycles.py',
             ROOT/'results/split_pairs.json',ROOT/'paper/pair-gauss.md']
    data = dict(rows=rows,graphs=graphs,hierarchy=h,greedy=g,interpolation=interpolation,loop=loop,
                signed=signed,packets=packets,cycle=cycle,growing=grow,
                sha256={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in paths})
    (ROOT/'results/pair_gauss.json').write_text(json.dumps(data,indent=2)+'\n')
