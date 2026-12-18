"""Integer checks for shift-window.md. Run with python -B."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product, combinations
from math import prod, isqrt
from pathlib import Path
from random import Random
import json
from joint_scalar import channel, residue

ROOT = Path(__file__).resolve().parents[1]


def val(x):
    if isinstance(x, F):
        return val(x.numerator)-val(x.denominator)
    assert x
    return (x & -x).bit_length()-1


def det(A):
    """Independent fraction-free elimination over Q."""
    A = [list(row) for row in A]
    last = F(1)
    for i in range(len(A)-1):
        assert A[i][i]
        for j in range(i+1,len(A)):
            for k in range(i+1,len(A)):
                A[j][k] = (A[i][i]*A[j][k]-A[i][k]*A[j][i])/last
        last = A[i][i]
    return A[-1][-1]


def pivots(A,P):
    """Diagonalize over Z/(2^P) using minimum-valuation pivots."""
    mask = (1<<P)-1
    A = [[v & mask for v in row] for row in A]
    out = []
    while A and A[0]:
        x = min(((val(v),i,j) for i,row in enumerate(A)
                 for j,v in enumerate(row) if v), default=None)
        if x is None:
            break
        d,i,j = x
        out.append(d)
        a = A.pop(i)
        unit = pow(a[j]>>d,-1,1<<P)
        A = [[(v-(row[j]>>d)*unit*a[k]) & mask for k,v in enumerate(row) if k!=j]
             for row in A]
    return out


def minors():
    rng = Random(731)
    stats = Counter()
    for L in (8,16,32):
        a = L.bit_length()-1
        for t in (-3,1,2,4):
            W = channel(L,t,1)
            for h in range(val(t)+1,a+1):
                H = 1<<h
                for aligned in (False,True):
                    for _ in range(20):
                        rows,cols = [],[]
                        residual = repeated = 0
                        for z in rng.sample(range(H if aligned else H//2), min(3,H//2)):
                            target = (z+t+(0 if aligned else H//2))%H
                            n = rng.randint(1,min(4,L//H))
                            repeated += n*(n-1)
                            for x,lst in [(z,rows),(target,cols)]:
                                ids = rng.sample(range(L//H),n)
                                residual += sum(val(w-v) for v,w in combinations(ids,2))
                                lst.extend(x+H*j for j in ids)
                        C = [[W[x][y] for y in cols] for x in rows]
                        v = val(det(C))
                        bound = len(rows)*(a+1-h)+residual
                        if aligned:
                            assert v<=bound
                        else:
                            assert v==bound+len(rows)+repeated
                        ps = pivots([[residue(w,1<<(v+1)) for w in row] for row in C],v+1)
                        assert len(ps)==len(rows) and sum(ps)==v
                        stats["aligned" if aligned else "offset"]+=1
    return dict(stats)


def boolean():
    x = F(4,5)
    assert ((1+x**17/(1-x))/x)**2 < 2
    hist = Counter()
    for a,b,c,d in product(range(-3,4),repeat=4):
        if not a*d-b*c:
            continue
        P = val(a*d-b*c)+1
        forms = [(a*i+b*j+2,c*i+d*j-1) for i,j in product(range(2),repeat=2)]
        E = [[i**k*j**l for i,j in forms] for k,l in
             [(0,0),(1,0),(0,1),(1,1),(2,0),(0,2)]]
        assert len(pivots(E,P))==4
        rank = len(pivots(E[:4],P))
        assert rank**32>=4
        hist[rank]+=1
    assert 3 in hist
    return dict(sorted(hist.items()))


def sat_table():
    """One full 3x3 sign tensor. Two routes: sum clause evaluations
    directly, or undo the sign basis and trust the normalized readout."""
    L,H,P = 16,8,18
    m = 1<<P
    W = [[residue(v,m) for v in row] for row in channel(L,1,1)]
    words = list(product((0,1),repeat=3))
    def affine(l,x):
        return x if l else 1-x
    def clause(z,f):
        return (1-prod(affine(l,x) for l,x in zip(z,f)))%m
    def vals(z):
        return [sum(W[i][j]*z[j] for j in range(3))%m for i in range(3)]
    def left(z):
        return [W[0][0]*z[0]%m]+[sum(W[i][j]*v for j,v in zip((0,9),z[1:]))%m
                                 for i in (0,9)]
    def eq(f):
        return prod((prod(col)+prod(1-w for w in col))%m for col in zip(*f))%m
    # The three occurrence lists are the independent Boolean column bits.
    A = [[0]*64 for _ in words]
    R = [[0]*4 for _ in range(4)]
    for x,y,z in product(words,repeat=3):
        f,g,k = vals(x),vals(y),vals(z)
        a = eq((f,g,k))
        l = [clause(s,left(x)) for s in words]
        r = [clause(s,g)*clause(t,k)%m for s,t in product(words,repeat=2)]
        for i,j in product(range(8),range(64)):
            A[i][j] = (A[i][j]+a*l[i]*r[j])%m
        for j,w in enumerate(words[:4]):
            R[2*x[1]+x[2]][j] += a*affine(w[1],g[0])*affine(w[2],g[1])
    assert all(R[i][j]%16==8*int(i==j) for i,j in product(range(4),repeat=2))
    # J-I inverse is J/7-I. Undo it separately on all three sign axes.
    U = [[(pow(7,-1,m)-int(i==j))%m for i in range(8)] for j in range(8)]
    T = {(i,j,k):A[i][8*j+k] for i,j,k in product(range(8),repeat=3)}
    for axis in range(3):
        T = {key:sum(U[key[axis]][h]*T[key[:axis]+(h,)+key[axis+1:]]
                     for h in range(8))%m for key in T}
    B = [[sum(T[i,j,k] for i,j,k in T if words[i][1]==a and j//2==b)%m
          for b in range(4)] for a in range(2)]
    for i,j in product(range(2),range(4)):
        assert B[i][j]==sum(affine(i,left(w)[1])*R[h][j] for h,w in enumerate(words[:4]))%m
    ps = pivots(A,P)
    assert len(ps)>=2
    return dict(P=P,L=L,H=H,table=A,pivots=ps,projection=B,
                readout=[[v%m for v in row] for row in R])


def wiring(r,u):
    """Construct and check the owner graph of Theorem 14."""
    q = r//2
    n = (1<<(2*u))//16
    m = 2*n+1
    vertices = set(product(range(q),range(q),range(m)))
    triples = []
    for j in range(q):
        v = [(i,j,k) for i in range(q) for k in range(m)]
        d = len(v)//3
        for a in range(d):
            triples.append((q+j,1,(v[2*a],v[2*a+1],v[2*d+a])))
            triples.append((q+j,2,(v[2*a+1],v[(2*a+2)%(2*d)],v[2*d+a])))
    for i in range(q):
        for j in range(q):
            triples.append((i,0,((i,j,0),(i,j,1),(i,(j+1)%q,2))))
            for k in range(3,m,3):
                triples.append((i,0,tuple((i,j,k+l) for l in range(3))))
    adj = {v:set() for v in vertices}
    seen = Counter()
    for g,t,cl in triples:
        assert len(set(cl))==3
        for v in cl:
            assert (v[0] if not t else q+v[1])==g
            seen[v,t]+=1
            adj[v].update(cl)
    assert len(seen)==3*len(vertices) and set(seen.values())=={1}
    todo = [next(iter(vertices))]
    done = set(todo)
    while todo:
        for v in adj[todo.pop()]-done:
            done.add(v)
            todo.append(v)
    assert done==vertices
    cuts = Counter()
    for z in range(1<<r):
        if r<=3*z.bit_count()<=2*r:
            x,y = (z% (1<<q)).bit_count(), (z>>q).bit_count()
            retained = max(x*(q-y),(q-x)*y)
            assert 9*retained>=2*q*q
            cuts[retained]+=1
    return dict(r=r,u=u,variables=len(vertices),cuts=dict(sorted(cuts.items())))


def budgets():
    out = []
    for u in (8,12,16,32,64,100,256,512,1024):
        a = 2*u
        L = 1<<a
        for k in range(3,(u-1).bit_length()+1):
            H = 1<<k
            s,n = L//(2*H),L//16
            l = isqrt(s*s*H//(16*u))
            assert 1<=l<=s
            assert u*(3+H//8*(l*(a+1)+2*l*l)) < 6*(2*n+1)*L
            out.append(dict(u=u,k=k,l=l))
    return out


def scalar_test(sat):
    """Two algorithms on four copies sharing one recovered local tensor."""
    mod = 1<<sat['P']
    signs = list(product((0,1),repeat=3))
    U = [[(pow(7,-1,mod)-int(i==j))%mod for i in range(8)] for j in range(8)]
    T = {(i,j,k):sat["table"][i][8*j+k] for i,j,k in product(range(8),repeat=3)}
    for axis in range(3):
        T = {key:sum(U[key[axis]][h]*T[key[:axis]+(h,)+key[axis+1:]]
                      for h in range(8))%mod for key in T}
    cells = {signs[i]+signs[j]+signs[k]:w for (i,j,k),w in T.items()}
    # For each clause record the three (copy, output-index) ports.
    clauses = []
    for c in range(4):
        clauses.extend([[(c,0),(c,1),(c^1,2)],[(c,3),(c^2,4),(c,5)],
                        [(c,6),(c,7),(c,8)]])
    assert sorted(sum(clauses,[]))==list(product(range(4),range(9)))
    rng = Random(1024)
    out = []
    # Use unnormalized entries in the original modulus.
    for trial in range(5):
        bad = [tuple(rng.randrange(2) for _ in cl) for cl in clauses]
        rows = []
        for c in range(4):
            local = {}
            for j,cl in enumerate(clauses):
                ports = [(i,t) for (j0,i),t in zip(cl,bad[j]) if j0==c]
                if ports:
                    local[j] = ports
            masks = Counter()
            for bits,w in cells.items():
                mask = sum(1<<j for j,p in local.items() if all(bits[i]==t for i,t in p))
                masks[mask]=(masks[mask]+w)%mod
            rows.append((sum(1<<j for j in local),masks))
        # Direct inclusion-exclusion over all 2^12 sets of failed clauses.
        brute = 0
        for subset in range(1<<len(clauses)):
            w = (-1)**subset.bit_count()
            for active,table in rows:
                q = subset&active
                w *= sum(v for key,v in table.items() if key&q==q)
            brute = (brute+w)%mod
        # Transfer of just the unfinished clauses' unsatisfied products.
        state = {0:1}
        width = []
        for c,(active,table) in enumerate(rows):
            done = sum(1<<j for j,cl in enumerate(clauses) if max(z for z,i in cl)==c)
            new = sum(1<<j for j,cl in enumerate(clauses) if min(z for z,i in cl)==c)
            nxt = Counter()
            for old,w in state.items():
                for bits,p in table.items():
                    key = (old|new)&(bits|~active)
                    if not key&done:
                        nxt[key] = (nxt[key]+w*p)%mod
            state = nxt
            width.append(len(state))
        assert set(state)=={0} and state[0]==brute and max(width)<=16
        out.append(dict(bad=bad,direct=brute,transfer=state[0],states=width))
    assert any(t["direct"] for t in out)
    return out


if __name__=='__main__':
    files = [Path(__file__).resolve(),ROOT/'experiments/joint_scalar.py',
             ROOT/'paper/shift-window.md', ROOT/'paper/column-bridge.md',
             ROOT/'paper/seed-radius.md']
    out = dict(minors=minors(),boolean=boolean(),sat=sat_table(),budgets=budgets(),
               wiring=[wiring(r,u) for u in (2,3,4) for r in (4,8,16)],
               sha256={f.relative_to(ROOT).as_posix():sha256(f.read_bytes()).hexdigest()
                       for f in files})
    out['scalar'] = scalar_test(out['sat'])
    print(out['minors'],out['boolean'],out['sat']['pivots'],len(out['budgets']),
          sum(sum(d['cuts'].values()) for d in out['wiring']))
    (ROOT/'results/shift_window.json').write_text(json.dumps(out,indent=2)+'\n')
