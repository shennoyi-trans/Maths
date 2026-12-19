"""Exact small-state replay for paired-digits.md."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random
import json
from sympy import Matrix

ROOT = Path(__file__).resolve().parents[1]
rng = Random(531)


def finite(a):
    k = len(a)
    v = sum(prod(1 if j != 1 else -2 for j in z) *
            prod(sum(w*x for w, x in zip(row, z))**2 for row in a)
            for z in product(range(3), repeat=k))
    assert v % 2**k == 0
    return v//2**k


def binary(a):
    k = len(a)
    full = list(range(k))
    support = [list(combinations(full, t)) for t in range(k+1)]
    inv = Matrix(a).inv()
    det = int(Matrix(a).det())
    assert det % 2
    from functools import lru_cache
    @lru_cache(None)
    def minor(I, J):
        return (-1)**(len(I)*(len(I)-1)//2)*int(Matrix(a).extract(I,J).det())
    def pf(I, J):
        if not I:
            return 1
        return minor(tuple(I),tuple(J))
    def shuffle(I,J,S,T):
        take = list(S)+[k+j for j in T]
        other = [i for i in I if i not in S]+[k+j for j in J if j not in T]
        return (-1)**sum(x>y for x in take for y in other)
    N = {}
    by_size = Counter()
    total = 0
    for t in range(k+1):
        for I,J in product(support[t],repeat=2):
            N[I,J] = finite([[a[i][j] for j in J] for i in I])
            g = 0
            for q in range(t+1):
                for S,T in product(combinations(I,q),combinations(J,q)):
                    g += (shuffle(I,J,S,T)*N[S,T]*(-1)**(t-q) *
                          pf([i for i in I if i not in S],[j for j in J if j not in T]))
            assert g % (1 << ((t+1)//2)) == 0
            val = pf([i for i in full if i not in I],[j for j in full if j not in J])
            dual = (-1)**((k-t)*(k-t-1)//2+sum(I)+sum(J))*det*inv.extract(J,I).det()
            assert val == dual
            by_size[t] += shuffle(full,full,I,J)*g*val
            total += 1
    target = finite(a)
    assert sum(by_size.values()) == target
    for h in range(1,k+1):
        assert (target-sum(x for t,x in by_size.items() if t<=2*(h-1))) % 2**h == 0
    return [k,total,target,[by_size[t] for t in range(k+1)]]


def reduce3(a, h):
    mod = 3**h
    k = len(a)
    b = [[x%mod for x in row] for row in a]
    L,R = [],[]
    def valuation(x):
        return next((d for d in range(h) if x % 3**(d+1)),h)
    for s in range(k):
        d,i,j = min((valuation(b[i][j]),i,j) for i in range(s,k) for j in range(s,k))
        if d == h:
            break
        if i!=s:
            b[i],b[s] = b[s],b[i]
            L.append(('swap',i,s,0))
        if j!=s:
            for row in b:
                row[j],row[s] = row[s],row[j]
            R.append(('swap',j,s,0))
        coeff = b[s][s]//3**d
        b[s] = [(x*pow(coeff,-1,mod))%mod for x in b[s]]
        L.append(('scale',s,s,coeff))
        for i in range(s+1,k):
            c = b[i][s]//3**d
            b[i] = [(x-c*y)%mod for x,y in zip(b[i],b[s])]
            if c:
                L.append(('add',i,s,c))
        for j in range(s+1,k):
            c = b[s][j]//3**d
            for row in b:
                row[j] = (row[j]-c*row[s])%mod
            if c:
                R.append(('add',s,j,c))
    assert all(not b[i][j] for i,j in product(range(k),repeat=2) if i!=j)
    steps = L+[('scale',i,i,b[i][i]) for i in range(k)]+R[::-1]
    null = sum(b[i][i]%3==0 for i in range(k))
    return steps,null


def ternary(a,h):
    from math import comb
    mod = 3**h
    src = (2,)*len(a)
    tab = {src:1}
    steps,d = reduce3(a,h)
    for op,i,j,c in steps:
        out = Counter()
        for u,w in tab.items():
            if op=='add':
                for l in range(u[i]+1):
                    v = list(u)
                    v[i] -= l
                    v[j] += l
                    if sum(x//3 for x in v)<h:
                        out[tuple(v)] += w*comb(u[i],l)*pow(c,l,mod)
            elif op=='swap':
                v = list(u)
                v[i],v[j] = v[j],v[i]
                out[tuple(v)] += w
            else:
                out[u] += w*pow(c,u[i],mod)
        tab = {x:w%mod for x,w in out.items() if w%mod}
    return tab.get(src,0),d


def run():
    assert __debug__
    tests = 0
    binary_checks = []
    for k in range(1,7):
        for z in range(12):
            if z<4:
                shifts = [[(i+j)%k for j in (0,1,2)] for i in range(k)]
                a = [[row.count(j) for j in range(k)] for row in shifts]
                if z==1:
                    a = [[3*int(i==j) for j in range(k)] for i in range(k)]
                if z==2:
                    a = [[2*int(i==j)+int((i+1)%k==j) for j in range(k)] for i in range(k)]
                if z==3:
                    p,q = rng.sample(range(k),k),rng.sample(range(k),k)
                    a = [[(i,p[i],q[i]).count(j) for j in range(k)] for i in range(k)]
                if Matrix(a).det()%2:
                    binary_checks.append(binary(a))
            else:
                a = [[rng.randint(-5,5) for j in range(k)] for i in range(k)]
                if z==10 and k>1:
                    a[0] = a[-1][:]
            val = finite(a)
            assert (val-Matrix(a).det()**2)%3==0
            for h in range(1,min(4,k)+1):
                residue,d = ternary(a,h)
                assert val % 3**h == residue
                assert val % 3**((2*d+2)//3)==0
                tests += 1
    result = dict(ternary=tests,binary=binary_checks,minor_tests=sum(t[1] for t in binary_checks))
    result['sha256'] = {f:sha256((ROOT/f).read_bytes()).hexdigest()
                       for f in ['paper/paired-digits.md','experiments/paired_digits.py']}
    (ROOT/'results/paired_digits.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print(tests,len(binary_checks),result['minor_tests'])


if __name__ == '__main__':
    run()
