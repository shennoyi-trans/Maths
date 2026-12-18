"""Exact joint and averaged Cauchy checks for square-feedback.md."""
from hashlib import sha256
from itertools import product, permutations
from math import prod, lcm
from random import Random
from pathlib import Path
import json
from signed_chains import ROOT, physical, cauchy

W = [[165,0,0,-3],[0,9,9,0],[0,9,9,0],[1,0,0,1]]
U,V,J = (2,1,1,2),(2,3,3,4),(0,1,-1,0)
pairs = list(product(range(2),repeat=2))


def square(x, f, a, b, c, d,den=1):
    i,j,k,l = x
    m,n,o,p = f
    raw = (U,J)[a][2*i+j]*(U,J)[b][2*k+l]*(o-m if c else 2*den+m+o)*(p-n if d else 2*den+n+p)
    return raw*(-1)**(a+c)


def local():
    for a,b,c,d in product(range(2),repeat=4):
        val = sum(square(x,x,a,b,c,d) for x in product(range(2),repeat=4))
        assert val == 2*W[2*a+b][2*c+d]
    for l,k,s,t in product(range(2,7),range(2,7),(-1,1),(-1,1)):
        v,w = 3**(l-2),3**(k-2)
        for i,j in product((1,2),repeat=2):
            assert sum(W[i][x]*W[x][j]*(s if x&2 else v)*(t if x&1 else w)
                       for x in range(4)) == 81*(s*w+t*v)
        assert (s*w+t*v==0) == (l==k and s==-t)


def components(p, broken):
    g = len(p)//2
    # Each external label indexes a t-output. p maps it to an s-input.
    inv = [p.index(e) for e in range(2*g)]
    ids = list(range(2*g))
    for i in range(g):
        if i not in broken:
            for j,k in [(2*i,2*i+1),(inv[2*i],inv[2*i+1])]:
                ids = [ids[j] if a==ids[k] else a for a in ids]
    return [sorted(set(ids)).index(x) for x in ids]


def eval_graph(p, signs, lengths, broken, direct=False):
    g = len(p)//2
    ids = list(range(2*g)) if direct else components(p, broken)
    inv = [p.index(e) for e in range(2*g)]
    total = 0
    for bits in product(range(2), repeat=1+max(ids)):
        x = [bits[i] for i in ids]
        val = prod(signs[i] if bit else 3**(lengths[i]-2) for i,bit in enumerate(x))
        for i in range(g):
            a,b = 2*x[2*i]+x[2*i+1], 2*x[inv[2*i]]+x[inv[2*i+1]]
            if direct or i in broken:
                val *= sum(W[a][j]*W[j][b]*[1,1 if i in broken else -1,1,
                                            1 if i in broken else -1][j] for j in range(4))
            else:
                val *= [[27228,-492],[164,-4]][a//3][b//3]
        total += val
    assert total%4**g == 0
    return total//4**g


def graphs():
    rng = Random(156)
    tests = {}
    examples = {}
    for g in range(1,7):
        ps = list(permutations(range(2*g))) if g<=2 else [rng.sample(range(2*g),2*g) for _ in range(12)]
        for p in ps:
            for bad in [set(),{0}]:
                s = [rng.choice([-1,1]) for _ in p]
                l = [2]*len(p)
                d = 1+max(components(p,bad))
                v = eval_graph(p,s,l,bad)
                assert v == eval_graph(p,s,l,bad,True)
                if not bad and d==1:
                    assert v == 6807**g+(-1)**g*prod(s)
                examples.setdefault(str((g,d,len(bad))),dict(p=p,signs=s,count=v))
                tests[d] = tests.get(d,0)+1
                l = [rng.randrange(2,6) for _ in p]
                assert eval_graph(p,s,l,bad) == eval_graph(p,s,l,bad,True)
                tests[d] += 1
    return dict(frequencies=tests,examples=examples)


def direct_tables():
    r = {s:physical((0 if s==1 else 4,),1) for s in [-1,1]}
    for s in (-1,1):
        assert all(2*r[s][i][j] == U[i]*V[j]+s*J[i]*J[j] for i,j in product(range(4),repeat=2))
    return r


def dense(t, perm, signs, r, broken=False):
    # Two squares. s-output j goes to t-input j. t-output j goes to
    # s-input perm[j]. Signs here are the gauged weights of external edges.
    L = 8
    weights = [[cauchy(L,t,i,j) for j in range(L)] for i in range(L)]
    den = lcm(*(a.denominator for row in weights for a in row))
    assert den%2 == 1
    w = [[int(a*den) for a in row] for row in weights]
    raw = {}
    avg = 0
    # Compute all 16 physical placements by explicit moved column & row ids.
    for x in product(range(2),repeat=L):
        f = [sum(a*b for a,b in zip(row,x)) for row in w]
        def chain(out, inp, eps):
            a,b = out
            u,v = inp
            row = r[eps][2*a+b]
            return row[0]*(den-u)*(den-v)+row[1]*(den-u)*v+row[2]*u*(den-v)+row[3]*u*v
        for h,k in product(range(4),repeat=2):
            z = [x[j^h] for j in range(4)]+[x[4+(j^k)] for j in range(4)]
            y = [f[j^h] for j in range(4)]+[f[4+(j^k)] for j in range(4)]
            term = 1
            for j in range(2):
                term *= chain(z[2*j:2*j+2], (y[4+j],y[6+j]), 1 if broken else (-1)**j)
                u = perm[j]
                term *= chain(z[4+2*j:6+2*j],(y[u],y[2+u]), signs[j]*(-1)**(j+u))
            raw[h,k] = raw.get((h,k),0)+term
        # Independent projection on a single canonical placement.
        def table(offset):
            return [den**2*square(x[offset:offset+4],f[offset:offset+4],a,b,c,d,den)
                    for a,b,c,d in product(range(2),repeat=4)]
        def project(q):
            mid = sum(q[i] for i in (5,6,9,10))
            return [4*v if i in (0,3,12,15) else mid if i in (5,6,9,10) else 0
                    for i,v in enumerate(q)]
        a,b = table(0),table(4)
        pa,pb = project(a),project(b)
        for i,j in (pairs if broken else [(0,0),(1,1)]):
            ab = 2*i+j
            cd = ab if perm[0]==0 else 2*j+i
            val = sum(pa[4*r0+cd]*pb[4*ab+r0]*(1 if broken or not r0&1 else -1)
                      for r0 in (range(4) if broken else (0,3)))
            avg += val*signs[0]**i*signs[1]**j
    # project divides by four per square, chain divides by two per edge.
    assert sum(raw.values())*16 == avg
    if not t:
        assert len(set(raw.values())) == 1
        assert raw[0,0] == eval_graph(perm,signs,[2,2],{0} if broken else set())
    else:
        assert len(set(raw.values()))>1
    return dict(t=t,perm=perm,signs=signs,broken=broken,raw=list(raw.values()),scaled=avg,
                raw_denominator=den**8,divisor=256*den**8)


def low_bits(p,signs):
    ids = components(p,set())
    inv = [p.index(i) for i in range(len(p))]
    edges = [(ids[j],ids[inv[j]]) for j in range(0,len(p),2)]
    d = max(ids)+1
    s = [prod(signs[j] for j,t in enumerate(ids) if t==i) for i in range(d)]
    mat = [int(t==1)<<i for i,t in enumerate(s)]
    for i,j in edges:
        mat[i] ^= 1<<j
        mat[j] ^= 1<<i
    piv = {}
    for x in mat:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    val = eval_graph(p,signs,[2]*len(p),set())
    assert val%(1<<d)==0 and val>>d&1 == int(len(piv)==d)
    k = [sum(i==v for i,j in edges) for v in range(d)]
    a = 6807
    for h in (1,3,7):
        mod = 1<<h
        u = [t*pow(-5043*pow(a,-2,2*mod),deg,2*mod) for t,deg in zip(s,k)]
        eta = 147*pow(1681,-1,mod)
        total = 0
        for mask in range(1<<len(edges)):
            touched = {v for j,e in enumerate(edges) if mask>>j&1 for v in e}
            slack = 2*mask.bit_count()-len(touched)
            if slack>=h:
                continue
            total += (1<<slack)*pow(eta,mask.bit_count(),mod)*prod(
                t if i in touched else (1+t)//2 for i,t in enumerate(u))
        assert (total*a**len(edges)- (val>>d))%mod==0
    return int(len(piv)==d)


def digits():
    rng = Random(20261)
    hist = {}
    for g in range(1,11):
        for j in range(12):
            p = list(range(2*g))
            if j%3==0:
                rng.shuffle(p)
            elif j%3==1:
                p = sorted(p,key=lambda i:(i%2,i))
            else:
                p = p[2:]+p[:2]
            signs = [rng.choice([-1,1]) for _ in p]
            det = low_bits(p,signs)
            key = str((max(components(p,set()))+1,det))
            hist[key]=hist.get(key,0)+1
    return hist


def truth_restrictions():
    # Reader x,x' and supplier y,y' have upstream literals one.
    def sat(x,u,y,v,shared):
        a,b,c = 1,1,1
        return int((not x or u or y) and (not u or x or (v if shared else c))
                   and (not y or v or a) and (not v or y or b))
    for shared in (False, True):
        tests = [[sat(x,0,y,1,shared) for x,y in pairs],
                 [sat(x,u,0,1,shared) for x,u in pairs]]
        assert all(a*d-b0*c==1 for a,b0,c,d in tests)
    return tests


def physical_two_blocks(r):
    # Sum all assignments to the 16 real return wires. The 16 private
    # variables have already been summed by direct clause enumeration.
    results = []
    for p in permutations(range(4)):
        signs = [1,1,1,-1] if p[0]==0 else [1]*4
        edges = []
        for i in range(2):
            for j in range(2):
                k = p[2*i+j]
                edges.append((4*i+j,4*i+2+j,(-1)**j))
                edges.append((4*i+2+j,4*(k//2)+k%2,signs[2*i+j]*(-1)**(k%2+j)))
        n = 0
        for bits in range(1<<16):
            v = 1
            for a,b,e in edges:
                i = 4*(b//2)+b%2
                v *= r[e][(bits>>(2*a))&3][2*((bits>>i)&1)+((bits>>(i+2))&1)]
            n += v
        assert n==eval_graph(p,signs,[2]*4,set())
        results.append(n)
    return results


def cycle_law():
    from fractions import Fraction
    out = []
    for g in range(1,5):
        hist = [0]*(1+g)
        for p in permutations(range(2*g)):
            hist[1+max(components(p,set()))] += 1
        assert Fraction(sum(v*2**i for i,v in enumerate(hist)),sum(hist)) == prod(
            Fraction(2*i,2*i-1) for i in range(1,1+g))
        out.append(hist)
    return out


def butterfly():
    arcs = [(0,1),(0,2)]+[(i,j) for i in (1,2,3,4)
                         for j in (3+2*((i-1)//2),4+2*((i-1)//2))]+[(5,1),(6,2),(5,7),(6,7)]
    assert len({tuple(sorted(e)) for e in arcs}) == 14
    swap = (0,2,1,4,3,6,5,7)
    idx = [arcs.index((swap[i],swap[j])) for i,j in arcs]
    active = []
    for x in product((0,1),repeat=14):
        m = []
        for i in range(8):
            a = [x[j] for j,e in enumerate(arcs) if e[0]==i]
            b = [x[j] for j,e in enumerate(arcs) if e[1]==i]
            m.append((sum(a),sum(b)))
        if all((a+b)%2==0 for a,b in m[1:-1]):
            active.append((x,m))
    assert len(active)==256
    result = [[0]*4 for _ in range(4)]
    row = [0,1,3]
    for x,m in active:
        v = (-1)**x[0]*prod(W[row[a]][row[b]] for a,b in m[1:-1])
        for i,j in product(range(4),repeat=2):
            result[i][j] += v*W[row[m[0][0]]][j]*W[i][row[m[7][1]]]
    assert all(not result[i][j] for i,j in product(range(4),repeat=2)
               if i in (1,2) or j in (1,2))
    det = result[0][0]*result[3][3]-result[3][0]*result[0][3]
    assert det == -1786956867745172213465088
    # Evaluate one projected packet on actual Cauchy column words.
    # Four slots per square, L=32.  No enumeration of 2^32 words.
    mod = 1000000007
    rng = Random(7531)
    w = [[cauchy(32,65,i,j)
          for j in range(32)] for i in range(32)]
    w = [[a.numerator*pow(a.denominator,-1,mod)%mod for a in r] for r in w]
    seen = []
    for _ in range(6):
        bits = [rng.randrange(2) for i in range(32)]
        f = [sum(a*b for a,b in zip(bits,r))%mod for r in w]
        tabs = []
        for v in range(8):
            k = 4*v
            a = [square(bits[k:k+4],f[k:k+4],i,j,r,s)%mod
                 for i,j,r,s in product((0,1),repeat=4)]
            tabs.append({(0,0):4*a[0],(0,2):4*a[3],(2,0):4*a[12],(2,2):4*a[15],
                         (1,1):sum(a[i] for i in (5,6,9,10))})
        odd = [0,0]
        for x,m in active:
            if m[0][0]!=1:
                continue
            assert x[0]!=x[idx[0]] and m[-1][1]==1
            for j,p in enumerate([range(8),swap]):
                odd[j] = (odd[j]+(-1)**x[0]*prod(tabs[p[v]][(1,1) if v in (0,7)
                                                              else m[v]] for v in range(8)))%mod
        assert sum(odd)%mod == 0
        seen.append(odd)
    assert any(a for a,b in seen)
    return dict(arcs=arcs,swap=idx,matrix=result,det=det,mod=mod,conditional_odd=seen)


if __name__=='__main__':
    assert __debug__
    local()
    r = direct_tables()
    data = graphs()
    data['cycle_histograms'] = cycle_law()
    data['restriction_tables'] = truth_restrictions()
    data['physical_two_blocks'] = physical_two_blocks(r)
    data['digits'] = digits()
    data["butterfly"] = butterfly()
    data["dense"] = [dense(t,p,s,r,b) for t in (0,17,-9) for p in [(0,1),(1,0)]
                     for s in [(1,1),(-1,1)] for b in (False,True)]
    print(sum(data["frequencies"].values()),len(data['dense']))
    data["sources"] = {p:sha256((ROOT/'experiments'/p).read_bytes()).hexdigest()
                       for p in ('signed_chains.py','square_feedback.py')}
    (ROOT/'results/square_feedback.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
