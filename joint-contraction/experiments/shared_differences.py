"""Exact regressions for paper/shared-differences.md. Run from research root."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product, combinations
from math import prod, comb
import json
from pathlib import Path

from joint_scalar import channel, forward, residue

ROOT = Path(__file__).resolve().parents[1]
MOD = 1 << 256


def v2(x):
    if isinstance(x, Q):
        return v2(x.numerator) - v2(x.denominator)
    return (x & -x).bit_length()-1 if x else 100000


def smith(A):
    A = [[residue(x, MOD) for x in row] for row in A]
    out = []
    while A and A[0]:
        v, i, j = min((v2(x), i, j) for i, row in enumerate(A)
                      for j, x in enumerate(row))
        if v >= 256:
            break
        out.append(v)
        p = A.pop(i)
        inv = pow(p[j] >> v, -1, MOD)
        for row in A:
            c = (row[j] >> v)*inv
            row[:] = [(x-c*y) % MOD for k, (x,y) in enumerate(zip(row,p)) if k != j]
    return out


def pairs(seq):
    if not seq:
        yield ()
    else:
        for i in range(1,len(seq)):
            for rest in pairs(seq[1:i]+seq[i+1:]):
                yield ((seq[0],seq[i]),)+rest


def poles():
    cases = entries = 0
    for L in (4,8):
        for t in range(1-L,L,2):
            W = channel(L,t,1)
            T = t + 2*L
            A = W[0][0]*T
            for matching in pairs(tuple(range(L))):
                C = []
                for x,row in enumerate(W):
                    C.append([row[y]+row[z] for y,z in matching])
                    for y,z in matching:
                        assert (y-z)*row[y] == (T+x-z)*(row[y]+row[z])-2*A
                        entries += 1
                for s in range(2,L+1):
                    I = list(range(s))
                    J = [(t+j)%L for j in I]
                    f = smith([[W[x][y] for y in J] for x in I])
                    g = smith([[C[x][j] for j,p in enumerate(matching)
                                if set(p).intersection(J)] for x in I])
                    assert len(f)==s and len(g)>=s//2
                    assert sum(g[:s//2]) <= sum(f)+(L.bit_length()-2)*s
                    cases += 1
    return dict(minors=cases, identities=entries)


def subsets(mask):
    a = mask
    while True:
        yield a
        if not a:
            return
        a = (a-1)&mask


def mon(f):
    return [1,f[0],f[1],f[0]*f[1]]


def dot(A, X):
    return [sum(x*y for x,y in zip(row,X)) for row in A]


def private(A):
    n = len(A[0])
    values = [mon(dot(A,x)) for x in product(range(2),repeat=n)]
    _, a,b,c = [sum(col)/Q(1<<n) for col in zip(*values)]
    inv = [4,-4*a,-4*b,4*(2*a*b-c)]
    assert all(v2(z)>=0 for z in inv)
    return inv


def eliminate():
    W = channel(4,1,1)
    # Edge numbers of K3,3 in the two relevant packets.
    # Row ownership of an occurrence is the corresponding endpoint.
    left, right = [2,0,5,4], [3,0,7,4]
    assert [x//3 for x in left[1::2]] == [0,1]
    assert [x%3 for x in right[::2]] == [0,1]
    assert set(left)&set(right)=={0,4}
    def sub(I,J):
        return [[W[i][j] for j in J] for i in I]
    U,V = (sub(I,[1,3]) for I in ([1,3],[0,2]))
    A,B = (sub(I,[0,2]) for I in ([1,3],[0,2]))
    assert smith(V)==[0,0] and len(smith(U))==2
    a,b = private(A),private(B)
    T = [[0]*4 for _ in range(4)]
    for X in product(range(2),repeat=9):
        l = mon(dot([W[1],W[3]],[X[i] for i in left]))
        r = mon(dot([W[0],W[2]],[X[i] for i in right]))
        for i,j in product(range(4),repeat=2):
            T[i][j] += 4*l[i]*r[j]
    for i,j in product(range(4),repeat=2):
        lhs = sum(a[h]*b[k]*T[i^h][j^k] for h in subsets(i) for k in subsets(j))
        rhs = (1<<13)*sum(mon(dot(U,x))[i]*mon(dot(V,x))[j]
                            for x in product(range(2),repeat=2))
        assert lhs == rhs
    return dict(assignments=512, entries=16, smith_U=smith(U),smith_V=smith(V))


def lit(bit,x):
    return x if bit else 1-x


def eq(xs):
    return prod(xs)+prod(1-x for x in xs)


def equality(u,v):
    return [1-sum(u)+sum(x*y for x,y in combinations(u,2)),
            sum((-1+sum(u)-x)*y for x,y in zip(u,v)),
            sum(x*y for x,y in combinations(v,2))]


def polmul(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return [x%MOD for x in out]


def vals(t,z,s):
    W = channel(4,t,z)
    def split(bits):
        u,v = [],[]
        for x in range(3):
            p = x%2
            u.append(sum(W[x][y]*b for y,b in enumerate(bits) if y%2 != p))
            dif = forward(W[x][p::2])
            v.append(sum(dif[j]*s**(j+1)*sum(comb(y,j)*b for y,b in
                          enumerate(bits[p::2])) for j in range(2)))
            if s==1:
                assert u[-1]+v[-1] == sum(a*b for a,b in zip(W[x],bits))
        return [[residue(x,MOD) for x in row] for row in (u,v)]
    return [(split(bits),split(bits[::-1])) for bits in product(range(2), repeat=3)]


def batch(t,z,s,sign):
    # Each of three batches has one variable with three distinct Eq2 bits.
    # The two packets read the very same bits, in opposite orders.
    # Labels suppressed. This checks the algebra, not asymptotic load bounds.
    data = vals(t,z,s)
    signs = [[(sign>>(3*i+j))&1 for j in range(3)] for i in range(3)]
    direct = Counter()
    for triple in product(data,repeat=3):
        g = f = [1]
        for p,(u,v) in triple:
            g = polmul(g,[x+y for x,y in zip(pol3(u,v),pol3([1-x for x in u],[-x for x in v]))])
        for i in range(3):
            a = [1]
            for j,((u,v),_) in enumerate(triple):
                b = signs[i][j]
                a = polmul(a,[lit(b,u[i]),(2*b-1)*v[i]])
            f = polmul(f,[1-a[0]]+[-x for x in a[1:]])
        for i,x in enumerate(f):
            for j,y in enumerate(g):
                direct[i,j] += x*y
    cache = {}
    def local(j,F,B):
        key = (j,F,B)
        if key not in cache:
            col = [0]*3
            for (u,v),(a,b) in data:
                factor = 1
                for i in range(3):
                    if F>>i&1:
                        bit = signs[i][j]
                        factor *= (2*bit-1)*v[i] if B>>i&1 else lit(bit,u[i])
                for k,y in enumerate(equality(a,b)):
                    col[k] += y*factor
            cache[key] = col
        return cache[key]
    split = Counter()
    terms = 0
    for F in range(8):
        for masks in product(list(subsets(F)),repeat=3):
            g = [(-1)**F.bit_count()]
            for j,B in enumerate(masks):
                g = polmul(g,local(j,F,B))
            for k,y in enumerate(g):
                split[sum(x.bit_count() for x in masks),k] += y
            terms += 1
    assert len(split)==70 and len(direct)==100 and terms==729
    assert all((direct[k]-split[k])%MOD==0 for k in set(split)|set(direct))
    return dict(t=t,z=z,weight_marker=s,sign=sign,entries=len(split),terms=terms,
                scalar_mod_256_bits=str(sum(split.values())%MOD))


def pol3(a,b):
    p = [1]
    for x,y in zip(a,b):
        p = polmul(p,[x,y])
    return p

def replay_test():
    # Cyclic cubic clauses. Compare forward execution with all guessed lists,
    # including invalid guesses, and a signed sum over the resulting local tests.
    n = 9
    clauses = [{i,(i+1)%n,(i+3)%n} for i in range(n)]
    stats = Counter()
    for cap,ref in product((3,5,7,9),(0,91,511)):
        def run(mask,guess):
            parts = [{i} for i in range(n)]
            merges,free,required,eligible = 0,0,0,0
            for i,C in enumerate(clauses):
                U = set.union(*(p for p in parts if p&C))
                if U in parts:
                    free |= 1<<i
                elif len(U)>cap:
                    eligible |= 1<<i
                elif mask>>i&1:
                    merges |= 1<<i
                    parts = [p for p in parts if not p&C]+[U]
                else:
                    required |= 1<<i
            if guess and merges!=mask:
                return None
            return merges,free,required,eligible
        def score(mask):
            return prod((i+2 if mask>>i&1 else -3) for i in range(n))
        seen = Counter()
        hist = Counter()
        direct = Counter()
        for a in range(1<<n):
            m,_,_,e = run(a,False)
            direct[(a&e).bit_count()] += score(a^ref)
            trial = run(a,True)
            if trial is None:
                continue
            stats["valid_lists"] += 1
            m,f,r,e = trial
            for u in subsets(f):
                for w in subsets(e):
                    y = m|u|w
                    seen[y] += 1
                    hist[w.bit_count()] += score(y^ref)
        assert dict(hist)==dict(direct) and len(seen)==1<<n and set(seen.values())=={1}
        stats["masks"] += len(seen)
    return stats


def inventory():
    count = checks = 0
    letters = range(16)
    L = 16
    for y in range(L):
        targets = set()
        triples = Counter()
        def swap(a,b):
            return a^((a^b)&y)
        for a,b,c,s in product(letters,letters,letters,range(2)):
            d,e,f,h = swap(c,a),swap(b,c),swap(a,b),s^int(not 4<=y<12)
            targets.add((d,e,f,h))
            assert swap(e,d)==swap(b,a) and swap(d,e)==c
            triples[swap(a,b),swap(b,a),swap(d,e)] += 1
            count += 1
            for i in range(2):
                if s or a>>i&1 or not b>>i&1 or not c>>i&1:
                    continue
                shared = not h and (d>>i&1) and (e>>i&1)
                assert bool(shared)==(4<=y<12 and not y>>i&1)
                if shared:
                    for t in range(-4,5):
                        if v2(t)==i:
                            assert 0<=y-t<L and swap(d,e)>>i&1 == swap(e,d)>>i&1
                            checks += 1
        assert len(targets)==8192 and len(triples)==4096 and set(triples.values())=={2}
    return dict(slots=count, shifted=checks)


def coefficient():
    L,t = 8,5
    # 3 packets of 4 rows. Every clause takes one row per packet.
    ct = Q(prod(t-j for j in range(-L,L) if j!=t),
           prod(-j for j in range(-L,L) if j))
    assert v2(ct)==0
    out = {}
    for k in (6,9,12):
        terms = []
        for S in combinations(range(4),k//3):
            def packet(bits):
                return prod(Q(sum(bits[x%2::2]),t+x-x%2) for x in S)
            direct = sum(map(packet,product(range(2),repeat=4)))
            moment = Q(1)
            for p in range(2):
                cnt = sum(x%2==p for x in S)
                moment *= Q(sum(comb(2,j)*j**cnt for j in range(3)),
                            prod(t+x-p for x in S if x%2==p))
            assert moment==direct>0
            terms.append(direct**3)
        vals = [v2(sum(terms[i] for i in range(len(terms)) if mask>>i&1)
                   *(2*L*ct)**k) for mask in range(1,1<<len(terms))]
        assert max(vals)<=4*k+16+36
        out[k] = dict(sets=len(terms), subcollections=len(vals),
                      valuation=vals[-1],maximum=max(vals))
    return out


def graph():
    # All labelled simple cubic inputs through n=5. Check pair matching
    # and the actual pseudoforest components including unused variables.
    cases = Counter()
    for n in (3,4,5):
        choices = list(combinations(range(n),3))
        def visit(rows, deg):
            if len(rows)<n:
                for C in choices:
                    d = [x+int(i in C) for i,x in enumerate(deg)]
                    if max(d)<=3 and min(d)+n-len(rows)-1>=3:
                        visit(rows+[C],d)
                return
            witness = {e:i for i,C in enumerate(rows) for e in combinations(C,2)}
            match = next(m for J in combinations(range(n),n-n%2)
                         for m in pairs(J) if all(e in witness for e in m))
            ids = [witness[e] for e in match]
            assert len(set(ids))==len(ids)
            for a in range(1,1<<len(ids)):
                assert len(set.union(*(set(rows[j]) for i,j in enumerate(ids) if a>>i&1)))>=2*a.bit_count()
            cases[n] += 1
        visit([], [0]*n)
    return cases


def flags(t,z,sign):
    # K3,3. Within each batch the two packets use the same three bits
    # in opposite order. All three clause packets end at clause 2.
    W = channel(16,t,z)
    P = 1 << 8
    hist = Counter()
    local = []
    a = t-8
    A = [[residue(x/4,2*P) for x in row[:3]] for row in W[:3]]
    B = [row[::-1] for row in A]
    assert all((A[x][y]%2)==(z%2 and y==x+a) for x,y in product(range(3),repeat=2))
    compressed = Counter()
    for E in range(8):
        for V in range(7):
            m = E.bit_count()+V.bit_count()
            rows = [[(u-z*int(y==x+a))//2 for y,u in enumerate(A[x])]
                    for x in range(3) if E>>x&1]
            rows += [B[x] for x in range(3) if V>>x&1]
            for dest in product(range(3),repeat=m):
                val = prod(row[y] for row,y in zip(rows,dest))
                if not val:
                    continue
                hits = Counter(dest)
                hist["max_reads"] = max(hist["max_reads"],max(hits.values(),default=0))
                extra = sum(h-1 for h in hits.values())
                F = sum(1<<(y-a) for y in hits if y>=a)
                compressed[E,F] += (-1)**V.bit_count()*val*2**(m+extra)
    for S in range(8):
        value = sum(c*z**(S^E).bit_count()*2**((S^E)&F).bit_count()
                    for (E,F),c in compressed.items() if E&S==E and not (S^E)>>(3-a))
        total = 0
        for X in product(range(2),repeat=3):
            u,v = dot(A,X),dot(B,X)
            total += eq([4*x for x in v])*prod(4*u[i] for i in range(3) if S>>i&1)
        scale = 1<<(3+S.bit_count())
        assert (total-scale*value)%(scale*P)==0
        local.append(value%P)
    # Expand each clause allowing a local constant, or a signed product.
    flagsum = [0]*10
    for masks in product(range(8),repeat=3):
        value = prod(local[m] for m in masks)
        for i in range(3):
            const = int(all(not m>>i&1 for m in masks))
            factor = 1
            for j,m in enumerate(masks):
                b = (sign>>(3*i+j))&1
                factor *= 2*b-1 if m>>i&1 else 1-b
            value *= const-factor
        flagsum[sum(m.bit_count() for m in masks)] += value
    direct = [0]*10
    for X in product(range(2),repeat=9):
        bits = [X[j:j+3] for j in (0,3,6)]
        U = [dot(A,x) for x in bits]
        g = prod(eq([4*y for y in dot(B,x)]) for x in bits)
        poly = [g]
        for i in range(3):
            fail = [1]
            for j,u in enumerate(U):
                b = (sign>>(3*i+j))&1
                fail = polmul(fail,[1-b,(2*b-1)*4*u[i]])
            poly = polmul(poly,[1-fail[0]]+[-x for x in fail[1:]])
        direct = [x+y for x,y in zip(direct,poly)]
    for p,v in enumerate(flagsum):
        scale = 1<<(9+p)
        assert (direct[p]-scale*v)%(scale*P)==0
    assert hist["max_reads"]>=3
    if sign==511 and z%2:
        assert all((local[s]%2)==int(s < 1<<(3-a)) for s in range(8))
    return dict(t=t,z=z,sign=sign,assignments=512,max_reads=hist["max_reads"],
                normalized_mod_256=[v%P for v in flagsum])


def main():
    assert __debug__
    out = dict(poles=poles(), private=eliminate(), inventory=inventory(),
               contraction=[batch(*p) for p in [(1,1,1,0),(-1,2,3,173),(3,-1,1,511)]],
               endpoint=coefficient(),replay=replay_test(),graphs=graph(),
               flags=[flags(*x) for x in product((9,10),(1,-2),(511,0,173))])
    paths = [Path(__file__),ROOT/"experiments/joint_scalar.py",
             ROOT/"paper/shared-differences.md",ROOT/"paper/shared-differences-zh.md"]
    out["sha256"] = {str(p.relative_to(ROOT).as_posix()):sha256(p.read_bytes()).hexdigest()
                     for p in paths if p.is_file()}
    s = json.dumps(out,indent=2)+"\n"
    (ROOT/"results/shared_differences.json").write_text(s,encoding="utf-8")
    print(s)


if __name__=="__main__":
    main()
