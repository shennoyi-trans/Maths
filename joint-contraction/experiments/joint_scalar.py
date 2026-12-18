"""Exact joint contraction tests. Writes only results/joint_scalar.json.

python -B experiments/joint_scalar.py
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from math import comb, prod
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CAT = ROOT / "formal/certificates/RepairedCatalogue.lean"
SRC = ROOT / "sources/openai_quantitative_contraction.tex"


def residue(q, mod):
    return q.numerator * pow(q.denominator, -1, mod) % mod


def channel(L, t, z):
    grid = range(-L, L)
    T = t + 2*L*z
    return [[Q(prod(T-j for j in grid if j != y-x),
               prod(-j for j in grid if j)) for y in range(L)] for x in range(L)]


def forward(row):
    out = []
    while row:
        out.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    return out


def mul(poly, factor, mod):
    out = Counter()
    for a,v in poly.items():
        for b,w in factor.items():
            k = tuple(x+y for x,y in zip(a,b))
            out[k] = (out[k] + v*w) % mod
    return {k:v for k,v in out.items() if v}


@lru_cache(None)
def ways(n, weight):
    # Exact count with one mode of each weight from 1 to n.
    if n == 0:
        return int(weight == 0)
    return ways(n-1, weight) + (ways(n, weight-n) if weight >= n else 0)


def unrank(n, weight, code):
    if not 0 <= code < ways(n, weight):
        return None
    out = []
    for j in range(n, 0, -1):
        a = 0
        while code >= ways(j-1, weight):
            code -= ways(j-1, weight)
            weight -= j
            a += 1
        out.append(a)
    assert weight == code == 0
    return tuple(reversed(out))


def bit_code(n, w):
    k = ways(n,w)
    return [unrank(n,w,i) for i in range(1 << (k-1).bit_length())]


def direct(W, mod):
    # One physical packet. Columns j and j+4 share an Eq2 bit.
    # Rows 0,2 form (a OR not b); 4,6 form equality.
    # Rows 1,3 form (not a OR b); 5,7 form equality.
    ans = 0
    for bits in product(range(2),repeat=4):
        a,b,c,d,e,f,g,h = [sum(x*y for x,y in zip(row,bits*2)) for row in W]
        ans += (1-(1-a)*c)*(e*g+(1-e)*(1-g))*(1-b*(1-d))*(f*h+(1-f)*(1-h))
    return residue(ans,mod)


def child(W, parity, bits, mod):
    zero = (0,)*4
    var = [tuple(int(i==j) for i in range(4)) for j in range(4)]
    out = Counter()
    for y,z,h in product(range(2),repeat=3):
        if not ((y or not z) if parity==0 else (not y or z)):
            continue
        p = {zero:1}
        for row, val in zip(W[parity::2],(y,z,h,h)):
            constant = sum(c*x for c,x in zip(row[1-parity::2],bits*2))
            f = dict(zip(var,forward(row[parity::2])))
            f[zero] = constant if val else constant-1
            p = mul(p,{k:residue(c if val else -c,mod) for k,c in f.items()},mod)
        out.update(p)
    modes = [sum(comb(j,b)*x for j,x in enumerate(bits*2)) for b in range(4)]
    return out,modes


def oracle(data, incoming, outgoing, mod):
    return sum(table.get(incoming,0)*prod(x**j for x,j in zip(modes,outgoing))
               for table,modes in data) % mod


def blocked_dot(pairs, P, h):
    # Aggregate digit products separately, reconstruct each integer before shifting.
    mask = (1<<h)-1
    q = 2*h + (len(pairs)-1).bit_length()
    ring = 1<<q
    total = 0
    for i in range(0,P,h):
        for j in range(0,P-i,h):
            raw = sum(((a>>i)&mask)*((b>>j)&mask) for a,b in pairs)
            assert 0 <= raw < ring
            total += (raw % ring) << (i+j)
    return total % (1<<P),q


def example(t,z,P):
    W = channel(8,t,z)
    mod = 1<<P
    tables = [[child(W,p,bits,mod) for bits in product(range(2),repeat=2)] for p in range(2)]
    ref = direct(W,mod)
    joint = 0
    largest = words = padded = nonzero = 0
    # Actual w_b=4+b+v2(b!), weaker b+1 also suffices. The degree bound
    # removes weights above 16 in either direction, regardless of P.
    for w in range(min(P,17)):
        for v in range(min(P-w,17)):
            pairs = []
            for i,j in product(bit_code(4,w),bit_code(4,v)):
                if i is None or j is None:
                    pairs.append((0,0))
                    continue
                words += 1
                a = oracle(tables[0],i,j,mod)
                b = oracle(tables[1],j,i,mod)
                assert a%(1<<w) == b%(1<<v) == 0
                pairs.append((a,b))
                nonzero += int((a*b)%mod != 0)
            subtotal,q = blocked_dot(pairs,P,5)
            assert subtotal == sum(a*b for a,b in pairs)%mod
            joint += subtotal
            padded += len(pairs)
            largest = max(largest,q)
    assert joint%mod == ref
    return dict(t=t,z=z,P=P,value=ref,valid_weight_words=words,binary_assignments=padded,
                nonzero_terms=nonzero,max_inner_precision=largest)


def root_family():
    owners = list(map(int,re.search(r"def rowIndex .*?#\[([0-9,]+)\]", CAT.read_text(encoding="utf8"))[1].split(',')))
    deg = Counter(owners)
    assert len(owners)==140 and set(owners)==set(range(49))
    assert [deg[i] for i in range(17)] == [3]*12+[2]*5
    value = 1
    for i,k in sorted(deg.items()):
        # Local count after removing unary neighbours. Equality owners
        # have a positive unary clause at each neighbouring socket.
        for mask in range(1 << k) if i < 17 else (0,):
            n = sum(any(x != y for x,y in zip(bits,sign)) if i < 17 else all(bits)
                    for bits in product((0,1),repeat=k)
                    for sign in [tuple((mask>>j)&1 for j in range(k))])
            assert n == (2**k-1 if i<17 else 1)
        value *= n
    assert value == 7**12*3**5
    return dict(degrees=dict(Counter(deg.values())),unscaled_per_gadget=value,unused_per_gadget=140-49)


def main():
    for n in range(1,6):
        for w in range(13):
            brute = {p for p in product(*(range(w//j+1) for j in range(1,n+1)))
                     if sum(j*x for j,x in enumerate(p,1))==w}
            decoded = [x for x in bit_code(n,w) if x is not None]
            assert len(decoded)==len(brute) and set(decoded)==brute
    cases = [example(t,z,p) for t,z in [(1,0),(1,1),(-3,2),(5,-1)] for p in (9,24,48)]
    data = dict(status="finite checks",root_gadget=root_family(),samples=cases,
                sha256={str(p.relative_to(ROOT).as_posix()):sha256(p.read_bytes()).hexdigest()
                        for p in (Path(__file__).resolve(),CAT,SRC)})
    (ROOT/"results/joint_scalar.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
    print(data["root_gadget"],cases[-1])


if __name__=="__main__":
    main()
