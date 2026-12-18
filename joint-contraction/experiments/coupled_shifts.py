"""Arithmetic for coupled-shifts.md. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import comb, prod, lcm, isqrt
from pathlib import Path
import json
from joint_scalar import channel, residue, forward
from joint_row_masks import ONE, MOD, add, times, forms, local, crossing, direct

ROOT = Path(__file__).resolve().parents[1]


def digest(x):
    return sha256(str(x).encode()).hexdigest()


def bits(i,n):
    return [(i>>j)&1 for j in range(n)]


def transform(F,n,head):
    # Boolean coefficients at the head, unnormalized moments at the tail.
    G = F.copy()
    for j in range(n):
        for i in range(1<<n):
            if not (i>>j&1):
                k = i | (1<<j)
                if head:
                    G[k] = add(G[k],G[i],-1)
                else:
                    G[i] = add(G[i],G[k])
    return G


def marked(t):
    W = forms(t)
    tail,head = [],[]
    for i in range(64):
        v = bits(i,6)
        def lin(j,w):
            return add(local(W,j,w),crossing(W,j,w))
        a,b,c,d = [lin(j,v[:4]) for j in range(4)]
        e,f = [lin(j,v[4:]+[0,0]) for j in range(2)]
        eq = lambda x,y:add(times(x,y),times(add(ONE,x,-1),add(ONE,y,-1)))
        tail.append(times(add(ONE,times(add(ONE,a,-1),c),-1),
                          add(ONE,times(b,add(ONE,d,-1)),-1),e,add(ONE,f,-1)))
        head.append(times(eq(a,e),eq(b,f)))
    coeff = transform(head,6,True)
    moments = transform(tail,6,False)
    assert all(not z for i,z in enumerate(coeff) if i.bit_count()>4)
    ans = {}
    for a,b in zip(coeff,moments):
        ans = add(ans,times(a,b))
    assert ans==direct(W)
    return dict(t=t,profile_terms=len(ans),hash=digest(sorted(ans.items())),
                nonzero_subsets=sum(map(bool,coeff)),max_degree=max(i.bit_count() for i,z in enumerate(coeff) if z))


def cross_cycles(t,normalize):
    # Two copies of four physical columns. Clause matchings use slots 0 and 1.
    # Equality matchings at slots 2 and 3, with one permutation on actual columns.
    L = 4
    c = channel(L,t,0)[0][t]
    g = (Q(-1)/c-1)/t if normalize else Q(0)
    assert not g.denominator%2==0
    samples = []
    for z in range(8*(2*4)+1):
        W = channel(L,t,z)
        mat = [[v*(1+g*(t+2*L*z)) for v in row] for row in W]
        # Every slot linear form can be written over one odd denominator.
        d = lcm(*(v.denominator for row in mat for v in row))
        assert d%2
        mat = [[int(v*d) for v in row] for row in mat]
        F = [[sum(a*b for a,b in zip(row,bits(i,4))) for row in mat] for i in range(16)]
        # Two simultaneous cycles on the same pair of copies. The two unary
        # variable rows disappear after summing their outputs.
        def swap(i,j,mask):
            return (i&~mask)|(j&mask),(j&~mask)|(i&mask)
        def rows(i,j):
            a,b = F[i],F[j]
            return prod((d*d-(d-a[k])*(d-b[k])) for k in (0,1))
        def equal(i,j):
            a,b = F[i],F[j]
            return prod(a[k]*b[k]+(d-a[k])*(d-b[k]) for k in (2,3))
        def expansion(v):
            # Direct output assignments, without composed OR / Eq polynomials.
            return [prod(a if y>>k&1 else d-a for k,a in enumerate(F[v])) for y in range(16)]
        for mask in (0,5,12):
            A,B = [],[]
            for u in range(256):
                i,j = u&15,u>>4
                a,b = swap(i,j,mask)
                A.append(rows(i,j))
                B.append(equal(a,b))
            direct_sum = sum(a*b for a,b in zip(A,B))
            if z in (0,1):
                for i,j in ((0,9),(3,10),(6,13)):
                    ai,aj = expansion(i),expansion(j)
                    assert sum(ai[x]*aj[y] for x,y in product(range(16),repeat=2)
                               if (x|y)&3==3)==rows(i,j)*d**4
                    assert sum(ai[x]*aj[y] for x,y in product(range(16),repeat=2)
                               if (x^y)&12==0)==equal(i,j)*d**4
            for k in range(8):
                for u in range(256):
                    if not u>>k&1:
                        A[u]+=A[u|1<<k]
                        B[u|1<<k]-=B[u]
            assert all(not v for u,v in enumerate(B) if u.bit_count()>4)
            assert direct_sum==sum(a*b for a,b in zip(A,B))
            samples.append(residue(Q(direct_sum,d**8),MOD))
    return dict(t=t,normalized=normalize,count=len(samples),samples_hash=digest(samples))


def shift_constant(L,t):
    grid = range(-L,L)
    v = Q(prod(t-j for j in grid if j!=t),prod(-j for j in grid if j))
    assert v==-prod(Q(L+j,L-j) for j in range(1,t+1))
    return v


def discrepancy(L,h,normalized):
    # Two short packets coupled by a binary clause on each of the first h
    # slots and an equality link on every slot. Condition on the leading jet.
    n,t = 2*h,2*h+1
    H = lcm(*range(1,4*h+1))
    K = [[H//(t+i-j) for j in range(n)] for i in range(n)]
    c = shift_constant(L,t)
    if normalized:
        c = Q(-1)
    D = c.denominator
    E = [[int(D*D*((1-c*x)*(1-c*y)+c*c*x*y)) for y in range(2)] for x in range(2)]
    assert E[0][0]*E[1][1]-E[0][1]*E[1][0]==D**4*c*c
    # Fix total weight two per tile. Two possibilities 2e0 and e1.
    # At h=2 the binary clauses can conflict. Enumerate feasible lists exactly.
    def side(p,X):
        a = K[p][p::2]
        b = K[p+2][p::2]
        assert len(a)==2 and h==2
        def row(i,offset):
            val = sum(x*y for x,y in zip(K[i][1-p::2],X[offset+1-p:offset+4:2]))
            return [val]+forward(K[i][p::2])
        r0,r1 = row(p,0),row(p,4)
        u0,u1 = row(p+2,0),row(p+2,4)
        terms = Counter()
        for r in range(2):
            for j,k,l in product(range(3),repeat=3):
                if k+(j if not r else 0)!=2 or l+(j if r else 0)!=2:
                    continue
                terms[int(k==2 or (not r and j==2)),int(l==2 or (r and j==2))]+=(
                    (r0,r1)[r][j]*u0[k]*u1[l])
        return terms
    def source(p,X):
        terms = {}
        for i,j in product(range(2),repeat=2):
            terms[i,j] = prod((X[4*k+p]+X[4*k+p+2])**2 if b==0 else X[4*k+p+2]
                              for k,b in enumerate((i,j)))
        return terms
    codes = [(0,1),(1,0),(1,1)]
    shifts = [0]*16
    diag_ref = 0
    for X in product(range(2),repeat=8):
        Eprod = prod(E[X[j]][X[4+j]] for j in range(n))
        A,B = side(0,X),side(1,X)
        U,V = source(0,X),source(1,X)
        assert not A[0,0] and not B[0,0]
        left = [0]*16
        right = [0]*16
        for i,x in enumerate(codes):
            for j,y in enumerate(codes):
                left[4*i+j] = A[x]*V[y]
                right[4*i+j] = U[x]*B[y]
        for s in range(16):
            shifts[s]+=Eprod*sum(a*right[i^s] for i,a in enumerate(left))
        # Independent bivariate product: use H/(t+i-j) on noncrossing
        # columns and the full marked crossing polynomial, with no private codes.
        def weighted(p):
            def r(i,k):
                v = X[k*4:k*4+4]
                return [sum(a*b for a,b in zip(K[i][1-p::2],v[1-p::2])),
                        K[i][p]*sum(v[p::2]),(K[i][p+2]-K[i][p])*v[p+2]]
            u,v = r(p+2,0),r(p+2,1)
            a,b = r(p,0),r(p,1)
            return sum(a[j]*u[2-j]*v[2]+b[j]*u[2]*v[2-j] for j in range(3))
        diag_ref += Eprod*weighted(0)*weighted(1)
    assert shifts[0]==diag_ref and min(shifts)>0
    errors = [sum((-1)**j*comb(i.bit_count()-1,j)*v for i,v in enumerate(shifts) if i)
              for j in range(4)]
    assert all(v*(-1)**j>0 for j,v in enumerate(errors))
    scale0 = (2*L*c/H)**6*(2**t*(2-c)**(L-t))**2/D**8
    def val(q):
        return (abs(q.numerator)&-abs(q.numerator)).bit_length()-(q.denominator&-q.denominator).bit_length()
    valuations = [val(v*scale0) for v in shifts+errors]
    return dict(L=L,h=h,C=str(c),normalization=str(scale0),equality=E,
                coefficients=shifts,errors=errors,valuations=valuations)


def stock(r,a,n,J):
    L = 1<<a
    t = n+1
    assert t+n<=L
    W = list(product(range(r),repeat=a))
    keys = list(product(W,repeat=2))
    def exch(pair,j):
        return tuple(tuple(pair[k^(j>>l&1)][l] for l in range(a)) for k in range(2))
    hist = Counter()
    used = set()
    for key in keys:
        for j in range(L):
            hist[exch(key,j)] += (4 if j<n else 2)*J
        for j in range(n):
            y = j+t
            dest = exch(key,j^y)
            assert exch(dest,y)==exch(key,j)
            assert (dest,y) not in used
            used.add((dest,y))
    assert len(hist)==r**(2*a) and set(hist.values())=={2*(L+n)*J}
    return dict(r=r,a=a,n=n,J=J,types=len(hist),checked_swaps=len(used))


def budgets():
    results = []
    for u in (16,17,24,32,48,64,128,256):
        L = 1 << (2*u)
        h = 4*isqrt((L**2)//(128**2*u))
        n,t = 2*h,2*h+1
        logu = (u-1).bit_length()
        bound = 24*h*h+n+8*h+n*(2+h.bit_length()+n.bit_length()+18*h)+n*(2*u+1)+t
        assert bound < 128*h*h and 128*h*h*u < 2*(L+n)*L
        assert t+n<=L and L**2<=64**2*h*h*u
        results.append(dict(u=u,h=h,m0=n//logu,valuation_per_bundle=bound))
    return results


def open_block():
    # Evaluate the actual subdivided block with an open leg at each of the
    # three cuts on each of the nine incidences. All 512 clause words are
    # enumerated, with equality constraints on the opposite shore.
    passed = 0
    for i,j,cut in product(range(3),repeat=3):
        table = [[0,0],[0,0]]
        for Y in product(range(2),repeat=9):
            if any(all(Y[3*k:3*k+3]) for k in range(3)):
                continue
            for b in range(2):
                a = Y[3*i+j]
                X = list(Y)
                X[3*i+j] = b
                if not all(len(set(X[k::3]))==1 for k in range(3)):
                    continue
                # Intermediate identity tensors transmit the indicated bit.
                path = [a]*(cut+1)+[b]*(3-cut)
                assert all(path[k]==path[k+1] for k in range(3) if k!=cut)
                table[path[cut]][path[cut+1]] += 1
        assert table==[[4,3],[3,3]]
        assert sum(map(sum,table))==13 and sum(table[k][k] for k in range(2))==7
        passed += 1
    bases = [(a,b,c,d) for a,b,c,d in product(range(2),repeat=4) if a*d!=b*c]
    for a,b,c,d in bases:
        G = [[(a*x+b*y)%2,(c*x+d*y)%2] for x,y in table]
        assert G[0][0]*G[1][1]!=G[0][1]*G[1][0]
    return dict(openings=passed,table=table,bases=len(bases))


def cubic(L=16,J=4):
    # Binary alphabet. Construct complete labels AND actual packet
    # addresses, including the slot-zero exchanges.
    from random import Random
    rng = Random(528)
    def exchange(A,B,y):
        d = (A^B)&y
        return A^d,B^d
    def pools():
        v = list(range(J))
        rng.shuffle(v)
        return v
    owner = [{},{}]
    mate = {}
    for A,B,y in product(range(L),range(L),range(L)):
        x = (y-1)%L
        for i,j in product(range(3),repeat=2):
            left,right = pools(),pools()
            for k,(l,r) in enumerate(zip(left,right)):
                a = (A,B,i,j,l)
                b = (A,B,i,j,r)
                owner[0][a,x] = (A,B,y,k,i)
                owner[1][b,x] = (A,B,y,k,j)
                mate[a,y] = (b,y)
    for A,B,i,j,k in product(range(L),range(L),range(3),range(3),range(J)):
        a = (A,B,i,j,k)
        d = 1+3*i+j
        b = (*exchange(A,B,d),i,j,k)
        mate[a,0],mate[b,d] = mate[b,d],mate[a,0]
    assert len(set(mate.values()))==len(mate)==9*L**3*J
    adj,blocks = {},Counter()
    for (a,x),(b,y) in mate.items():
        assert exchange(*a[:2],x)==exchange(*b[:2],y)
        ca,va = owner[0][a,x],owner[1][b,y]
        adj.setdefault(ca,set()).add(va)
        assert x or y
        if x and y:
            ca,va = owner[0][a,x-1],owner[1][b,y-1]
            assert ca[:4]==va[:4]
            blocks[ca[:4]]+=1
    assert all(len(z)==3 for z in adj.values())
    assert set(Counter(v for row in adj.values() for v in row).values())=={3}
    hist = Counter(blocks.values())
    assert hist=={8:9*L**2*J,9:(L-10)*L**2*J}
    for shore in owner:
        labels = {}
        for (p,x),v in shore.items():
            label = exchange(*p[:2],x)[0]
            assert labels.setdefault(v,label)==label
    for z in (0,1,2,-3):
        W = channel(L,1,z)
        assert all(residue(a,2)==int(j==i+1) for i,row in enumerate(W) for j,a in enumerate(row))
    return dict(L=L,J=J,ports=2*len(mate),clauses=len(adj),blocks=hist)


def graph_code():
    # Sum the subprobability of the graph description in Theorem 7.
    # Use a common two-step predictor with a genuinely missing input bit.
    # Destination frequencies include missing, repeated and singleton words.
    n = 3
    from itertools import permutations
    words = range(4)
    lists = list(product(words, repeat=n))
    w = [1,2,3,4]
    kernel = []
    for p in (1,3,5,7):
        # First output bit: pass through a hidden binary column,
        # with transition probabilities 1/4 and 3/4 for the bit zero.
        q = p+3*(8-p)
        kernel.append([q,2*q,3*(32-q),4*(32-q)])
    # Clear the row denominators 32*(1+2) and 32*(3+4).
    kernel = [[a*(7 if i<2 else 3) for i,a in enumerate(row)] for row in kernel]
    den = 32*21
    assert all(sum(row)==den for row in kernel)
    def mass(x,y):
        val = sum(prod(kernel[a][b] for a,b in zip(x,row)) for row in permutations(y))
        mult = prod(y.count(b) for b in y)
        assert 0<=val<=mult*den**n
        return Q(val,mult*den**n)
    # Independent matching count is cubed before averaging over word lists.
    total = sum(Q(prod(w[i] for i in x+y),10**(2*n))*mass(x,y)**3
                for x in lists for y in lists)
    assert 0<total<1
    # All ternary lists of length <=3 at both ends, with empties.
    short = [x for h in range(4) for x in product(range(3),repeat=h)]
    def matching(a,b):
        if not a or not b:
            return 0
        return max([matching(a[1:],b)]+[1+matching(a[1:],b[:j]+b[j+1:])
                   for j,t in enumerate(b) if t!=a[0]])
    for a,b in product(short,repeat=2):
        ell = matching(a,b)
        edits = min(sum(x!=z for x in a+b) for z in range(3))
        assert edits<=2*ell+abs(len(a)-len(b))
    return dict(word_pairs=len(lists)**2,directed_mass=str(total),edit_pairs=len(short)**2)


def axes(L=64):
    # One initial label pair, D=2. Special mates are paid separately.
    # A packet is indexed by a shore, colour, and four-bit copy number.
    assert L==64
    J = 16
    def axis(y):
        return (y>>1)&3
    def name(y,k,i,j,r):
        flip = ((y>>3)&1) << axis(y)
        f = (j==1) if r==0 else (i!=1)
        return ((9*r+3*i+j)*J)+(k^(flip if f else 0))
    rows,cols = [[] for _ in range(L)],[[] for _ in range(L)]
    for y,k in product(range(L),range(J)):
        x = (y-1)%L
        for i,j in product(range(3),repeat=2):
            a,b = (name(y,k,i,j,r) for r in range(2))
            if j:
                rows[x].append((a,name(y,k,i,0,0)))
            if i:
                rows[x].append((b,name(y,k,0,j,1)))
            if y and y!=1+3*i+j:
                cols[y].append((a,b))
    def check(H,t):
        sizes = []
        for z in range(H):
            ids = list(range(18*J))
            def root(x):
                while ids[x]!=x:
                    ids[x]=ids[ids[x]]
                    x=ids[x]
                return x
            mask = (1<<axis(z+1))|(1<<axis(z+t))
            for x in range(z,L,H):
                for a,b in rows[x]+cols[(x+t)%L]:
                    if H>=8:
                        assert not ((a^b)&(J-1)&~mask)
                    ids[root(a)] = root(b)
            sizes.append(max(Counter(root(n) for n in range(len(ids))).values()))
        return sizes
    halves = check(2,1)
    assert halves==[288,288]
    data = {}
    for t in range(-L,L):
        if t%8:
            data[t]=check(8,t)
    hist = Counter(m for row in data.values() for m in row)
    assert max(hist)==72
    return dict(L=L,D=2,halves=halves,shifts=len(data),histogram=hist,
                sizes_hash=digest(data))


def bridge(L=16,P=15):
    # Check full polynomial coefficients in the common Taylor variable z,
    # reducing only after multiplying out the Cauchy numerator.
    H = 8
    mod = 1<<P
    grid = range(-L,L)
    denom = prod(-j for j in grid if j)
    def poly(t,omit):
        a = [Q(1,denom)]
        for j in grid:
            if j!=omit:
                a = [v*(t-j)+w*2*L for v,w in zip(a+[0],[0]+a)]
        return a
    checks = 0
    def divide(a,s):
        b = []
        last = 0
        for v in a:
            last = (v-2*L*last)/s
            b.append(last)
        return b
    for t in range(-L,L):
        if not t%H:
            continue
        A = poly(t,None)[:2*L]
        direct = {d:[residue(v,mod) for v in poly(t,d)] for d in range(1-L,L)}
        for x0,y0 in product(range(H),repeat=2):
            s = t+x0-y0
            if not s%H:
                continue
            c = divide(A,s)
            powers = []
            for n in range(P):
                row = [residue(v,mod) for v in c]
                assert not any(v%(1<<(n+1)) for v in row)
                powers.append(row)
                c = divide([v*H for v in c],s)
            for j,k in product(range(L//H),repeat=2):
                out = [0]*(2*L)
                for n,row in enumerate(powers):
                    w = sum(comb(n,d)*(-j)**d*k**(n-d) for d in range(n+1))
                    if w:
                        out = [(v+w*b)%mod for v,b in zip(out,row)]
                assert out==direct[y0+H*k-x0-H*j]
                checks+=1
    return dict(L=L,H=H,P=P,entries=checks,coefficients=checks*2*L)


if __name__=='__main__':
    info = dict(stocks=[stock(2,4,4,4),stock(3,3,2,8)],budgets=budgets(),
                cubic=cubic(),opening=open_block(),axes=axes(),bridge=bridge(),code=graph_code(),
                cubes=[discrepancy(L,2,b) for L in (16,32) for b in (False,True)],
                cycles=[cross_cycles(t,b) for t in (1,3) for b in (False,True)],
                marked=[marked(t) for t in (1,-1,3)])
    print(info['stocks'],[(x['L'],x['C'],max(x['valuations'])) for x in info['cubes']])
    print(info['cycles'],info['marked'])
    paths = [Path(__file__).resolve(),ROOT/'experiments/joint_scalar.py',
             ROOT/'experiments/joint_row_masks.py',ROOT/'paper/coupled-shifts.md',
             ROOT/'paper/coupled-shifts-zh.md',ROOT/'paper/shift-window.md',
             ROOT/'sources/openai_quantitative_contraction.tex']
    info['sha256'] = {p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in paths}
    (ROOT/'results/coupled_shifts.json').write_text(json.dumps(info,indent=2)+'\n')
