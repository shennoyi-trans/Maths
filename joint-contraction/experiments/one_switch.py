"""Connected single-reference prefix reduction. Run from the research root."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import prod, comb
from pathlib import Path
import json
from cycle_pins import two, convolution, direct_polynomial, original, bit

ROOT = Path(__file__).resolve().parents[1]
P = [2, 3, 0, 1]
A = (P, 9, 15)
B = (P, 4, 0)
S = (P, 13, 0)
M = ([2, 0, 1, 5, 3, 4], 2, 19)


def table(block, switch=False, reverse=False, kernel=None):
    p, b, c = block
    n = len(p)
    ts = [1, 0, 3, 4] if switch else list(range(1,n+1))
    ans = [[0]*(n+1) for _ in range(4)]
    for u in product(range(2),repeat=n+1):
        f = [1]
        for i,j in enumerate(p):
            d = int(not u[i] and u[ts[i]]==bit(b,i))
            r = int(reverse and j==1)
            y = u[j] if kernel is None else sum(kernel[i][k]*u[h] for k,h in enumerate(p))
            h = bit(c,i)
            f = convolution(f,[1-d*int(h==r),d*(1-2*h)*(y-r)])
        z = 2*u[2 if switch else 0]+u[-1]
        ans[z] = [v+w for v,w in zip(ans[z],f)]
    while not any(row[-1] for row in ans):
        for row in ans:
            row.pop()
    return ans


def multiply(L,R):
    return [[sum(row) for row in zip(*(convolution(L[i*2+k],R[k*2+j])
             for k in range(2)))] for i,j in product(range(2),repeat=2)]


def inverse(matrix):
    rows = [[Fraction(a) for a in row]+[Fraction(i==j) for j in range(5)]
            for i,row in enumerate(matrix)]
    det = 1
    for i in range(5):
        j = next(j for j in range(i,5) if rows[j][i])
        if i!=j:
            rows[i],rows[j] = rows[j],rows[i]
            det *= -1
        a = rows[i][i]
        det *= a
        rows[i] = [x/a for x in rows[i]]
        for j in range(5):
            if i!=j:
                rows[j] = [x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
    assert det==4160
    return [[int(1040*x) for x in row[5:]] for row in rows]


def gadgets():
    T = table(M)
    assert T==[[10,6,-1],[20,-6,1]]*2
    assert multiply(T,T)==[[30*v for v in row]+[0,0] for row in T]
    assert table(A)==[[8,-3,0],[8,-5,1]]*2
    assert [z[-1] for z in table(B)]==[0,0,1,1]
    sw = [table(S,True,flip) for flip in (False,True)]
    assert sw==[[[2,2,0],[0,3,0],[4,3,0],[2,3,1]],
                [[2,2],[2,1],[4,3],[4,2]]]
    F = []
    for c in range(5):
        G = multiply(table(A),table((P,0,c)))
        assert G[:2]==G[2:]
        F.append([x+y for x,y in zip(G[0],G[1])])
    iv = inverse(F)
    assert [[sum(row[k]*F[k][j] for k in range(5)) for j in range(5)]
            for row in iv]==[[1040*int(i==j) for j in range(5)] for i in range(5)]
    return dict(A=table(A),B=table(B),switch=sw,M=T,F=F,scaled_inverse=iv)


def network(clauses, word):
    pi,tau,b,c = two(clauses)
    i = 0
    assert tau[i]//4==tau[i+2]//4==len(clauses) and b[i]==b[i+2]==1
    end = tau[i]
    def append(block, switch=False):
        nonlocal i
        p,h,t = block
        n = len(pi)
        pi.extend(n+j for j in p)
        tau[i] = n+(2 if switch else 0)
        tau.extend([n+1,n,n+3,n+4] if switch else range(n+1,n+5))
        b.extend(bit(h,j) for j in range(4))
        c.extend(bit(t,j) for j in range(4))
        i = n+3
    append(B)
    k = len(pi)
    append(S,True)
    for v in word:
        append(A)
        append((P,0,v))
    append(A)
    append(B)
    tau[i] = end
    assert len(pi)==8*len(clauses)+16+8*len(word)
    assert sorted(tau)==sorted(pi)==list(range(len(pi)))
    assert all(pi[j]==j^1 for j in range(8*len(clauses)))
    assert all(pi[pi[j]]==j for j in range(len(pi)))
    assert all(len({j,x,y})==3 for j,(x,y) in enumerate(zip(tau,pi)))
    seen = {0}
    while True:
        more = seen | {p[t] for p in (pi,tau) for t in seen}
        if more==seen:
            break
        seen = more
    assert len(seen)==len(pi)
    perm = list(range(len(pi)))
    perm[k],perm[k+1] = k+1,k
    pp = [perm[x] for x in pi]
    a = [int(j==k) for j in range(len(pi))]
    bb = [0 if j in (k,k+1) else t for j,t in enumerate(b)]
    assert sum(a)==1 and perm[a.index(1)]==k+1
    for j in range(len(pi)):
        assert sorted([(j,0),(tau[j],b[j]),(pi[j],c[j])])==sorted(
            [(perm[j],a[j]),(perm[tau[j]],bb[j]),(perm[pp[j]],c[j])])
    return (pi,tau,b,c),(pp,tau,bb,c,a)


def prefix_poly(left,right):
    s = 0
    L = []
    for x,y in zip(left,right):
        s += y-x
        L.append(s)
    assert L[-1]==0
    return L[:-1]


def fixture(N,signs):
    return [[((j+k)%N,bit(signs,3*j+k)) for k in range(3)] for j in range(N)]


def coefficients(q,t,iv):
    # (linear combination for 1)^(q-k) times that for w^4 and a residue.
    rows = [4]*(t//4)+([t%4] if t%4 else [])
    rows += [0]*(q-len(rows))
    out = {(0,)*5:1}
    for j in rows:
        nxt = {}
        for h,v in out.items():
            for k,a in enumerate(iv[j]):
                hh = list(h)
                hh[k] += 1
                hh = tuple(hh)
                nxt[hh] = nxt.get(hh,0)+v*a
        out = nxt
    return out


def examples(g):
    records = []
    for N,signs,q in ((3,73,3),(3,0,1),(3,511,1),(4,317,1),(5,9985,1)):
        cl = fixture(N,signs)
        target = original(cl)
        d = 4*N+7
        net = network(cl,[])
        x,y = [direct_polynomial(v) for v in net]
        assert x[-1]==target and y[-1]==0 and y[-2]==8*target
        H = prefix_poly(x,y)
        assert H[-1]==target
        D = {}
        for h in coefficients(q,0,g['scaled_inverse']):
            word = [k for k in range(5) for _ in range(h[k])]
            z = [direct_polynomial(v) for v in network(cl,word)]
            for base,actual in zip((x,y),z):
                for v in word:
                    base = convolution(base,g['F'][v])
                assert base==actual
            D[h] = prefix_poly(*z)
            assert abs(D[h][-1])==target
        recovered = []
        for t in range(4*q+1):
            a = coefficients(q,t,g['scaled_inverse'])
            total = sum(v*D[h][d+t] for h,v in a.items())
            assert total==target*1040**q
            recovered.append(total//1040**q)
        records.append(dict(N=N,signs=signs,q=q,j0=d,count=target,queries=len(D),
                            recovered=recovered,base=[x,y],witness=net,
                            prefix={str(k):v for k,v in D.items()}))
    return records


if __name__=='__main__':
    g = gadgets()
    cases = examples(g)
    report = dict(gadgets=g,examples=cases)
    report['sha256'] = {p.name:sha256(p.read_bytes()).hexdigest() for p in
                        [Path(__file__),ROOT/'experiments/cycle_pins.py',ROOT/'experiments/joint_scalar.py']}
    (ROOT/'results/one_switch.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
    print([(r['N'],r['q'],r['count'],r['queries']) for r in cases])
