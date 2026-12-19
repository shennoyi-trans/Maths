"""Exhaustive cross-checks of chord-cancellation.md with distinct edge identities."""
from pathlib import Path
from hashlib import sha256
from itertools import permutations, product
from math import comb
from collections import Counter, defaultdict
from sympy import Matrix
import json

ROOT = Path(__file__).resolve().parents[1]


def rank(vectors):
    b = {}
    for x in vectors:
        while x:
            i = x.bit_length()-1
            if i not in b:
                b[i] = x
                break
            x ^= b[i]
    return len(b)


def sign(x):
    return 1-2*(x & 1)


def direct(p):
    n = len(p)
    ans = Counter()
    match = set()
    inv = [p.index(i) for i in range(n)]
    for e in product(range(2), repeat=n):
        for start in (0, 1):
            z = start
            excess = 0
            forward = []
            for i in range(n):
                y = 1 ^ z ^ e[inv[i]]
                z = 1 ^ y ^ e[i]
                forward.append(z)
                excess += z*y
            assert z == start
            ans[excess] += 1
            if not excess:
                match.add((e, tuple(forward)))
    assert len(match) == ans[0]
    return [ans[i] for i in range(n+1)], match


def graph_stats(p, keep):
    n = len(p)
    rows = [(i,(i+1)%n,p[i]) for i in range(n)]
    basis = {}
    cycles = []
    for i in range(n):
        if keep >> i & 1:
            for j,r in enumerate(rows[i]):
                v = (1 << i) | (1 << (n+r))
                path = 1 << (3*i+j)
                while v:
                    k = v.bit_length()-1
                    if k not in basis:
                        basis[k] = v,path
                        break
                    a,b = basis[k]
                    v ^= a
                    path ^= b
                if not v:
                    cycles.append(path)
    r = len(cycles)
    d = r-rank(sum(((v&w).bit_count() & 1)<<i for i,v in enumerate(cycles)) for w in cycles)
    union = 0
    space = [0]
    for v in cycles:
        union |= v
        space += [x^v for x in space]
    core = sum(1<<i for i in range(n) if (union>>(3*i))&7)
    g = sum(sign(x.bit_count()//2) for x in space)
    assert not g or g*g == 1 << (r+d)
    return core,r,d,g


def audit(p):
    n = len(p)
    full = (1<<n)-1
    F,match = direct(p)
    C = Counter()
    masks = []
    cols = [0]*n
    for i,r in enumerate(p):
        for j in range((r-i)%n):
            cols[(i+j)%n] |= 1<<i
    dual = set()
    for s in range(1<<n):
        spin = [(s>>i)&1 for i in range(n)]
        b = sum(1<<i for i in range(n) if len({spin[i],spin[(i+1)%n],spin[p[i]]})>1)
        C[b.bit_count()] += 1
        masks.append(b)
        for t in (0,1):
            u = [((s & c).bit_count() ^ t)&1 for c in cols]
            if all(x or y for x,y in zip(spin,u)):
                dual.add((tuple(1-x for x in spin),tuple(1-y for y in u)))
    assert dual == match
    for z in range(-3,n+1):
        val = sum(v*z**j for j,v in enumerate(F))
        assert val<<n == sum(c*(z+3)**(n-i)*(z-1)**i for i,c in C.items())
    cores = defaultdict(int)
    stats = {}
    taylor = Counter()
    for T in range(1<<n):
        U,r,d,g = graph_stats(p,T)
        stats[T] = U,r,d,g
        cores[U] += sign(T.bit_count()-U.bit_count())
        assert g == stats[U][3]
        taylor[n-T.bit_count()] += 1 << r
        w = sum(sign((T&m).bit_count()) for m in masks)
        assert (w<<T.bit_count()) == sign(T.bit_count())*g*(1<<n)
        polar = [masks[1<<j] for j in range(n)]
        # polarization of the phase via pair evaluations
        rows = [sum((((masks[(1<<i)^(1<<j)]^polar[i]^polar[j])&T).bit_count()&1)<<j
                    for j in range(n)) for i in range(n)]
        assert rank(rows)==2*T.bit_count()-r-d
    assert [taylor[j] for j in range(n+1)] == [sum(comb(i,j)*v for i,v in enumerate(F)) for j in range(n+1)]
    groups = [sign(U.bit_count())*stats[U][3]*v for U,v in cores.items()]
    assert sum(groups)==F[0]
    r,d,g = stats[full][1:]
    assert sign(n)*g==sum(sign(j)*x for j,x in enumerate(F))
    signed_taylor = [sum(comb(i,j)*sign(i-j)*x for i,x in enumerate(F))
                     for j in range(n+1)]
    assert all(x % (1 << max(0, n//2+1-j)) == 0 for j,x in enumerate(signed_taylor))
    A = Matrix(n,n,lambda i,j:int(i==j)+int((i+1)%n==j)+int(p[i]==j))
    J = Matrix.eye(n)+A.T*A
    assert d == n-1-rank([sum((int(J[i,j])%2)<<j for j in range(n)) for i in range(n)])
    det = [int(x)%2 for x in J.charpoly().all_coeffs()]+[0]*n
    for j in range(n+1):
        assert det[2*(n-j)] == signed_taylor[j]%2
    assert not any(det[1::2])
    return dict(p=p, F=F, C=[C[i] for i in range(n+1)], radical=d,
                signed_taylor=signed_taylor, det=det[:n+1],
                signed=sign(n)*g, cores=len(groups), nonzero=sum(x!=0 for x in groups),
                toggled=sum(x==0 for x in cores.values()), absolute=sum(map(abs,groups)))


def run():
    assert __debug__
    rows = []
    for n in range(1,8):
        for p in permutations(range(n)):
            simple = all(x not in (i,(i+1)%n) for i,x in enumerate(p))
            if simple or n<=4:
                rows.append(audit(p))
    extra = audit((2,3,4,6,7,0,1,5))
    assert extra["F"][0]==39 and extra["signed_taylor"][5]%2
    odd = [r for r in rows if r['F'][0]%2 and all(x not in (i,(i+1)%len(r['p'])) for i,x in enumerate(r['p']))]
    src = [Path(__file__), ROOT/'paper/chord-cancellation.md']
    ans = dict(inputs=len(rows), simple_odd=len(odd), cancelled=sum(r['signed']==0 for r in odd),
               local_terms=sum(2**len(r['p']) for r in rows), records=rows, extra=extra,
               hashes={x.name: sha256(x.read_bytes()).hexdigest() for x in src})
    print({k:v for k,v in ans.items() if k!='records'})
    print(odd[:3])
    print(max(odd, key=lambda r:r['toggled']))
    (ROOT/'results/chord_cancellation.json').write_text(json.dumps(ans,separators=(',',':'))+'\n',encoding='utf8')


if __name__=='__main__':
    run()
