"""Sum both directions of Newton modes on a cycle without a table of child coefficients.

Each slot in each two-slot packet is a real port. Two adjacent packets
share an Eq2 column bit through a group. Each row group tests its two
outputs by a signed clause or an equality. Tests are local fixtures.
"""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from joint_scalar import ROOT, channel, residue


def ok(g, a, b):
    return (a == b, a or not b, not a or b, a or b)[g % 4]


def literal(y, x):
    return x if y else 1-x


def mul(A, B, mod):
    return [[sum(a*b for a,b in zip(row,col)) % mod for col in zip(*B)] for row in A]


def trace_product(matrices, mod):
    it = iter(matrices)
    t = next(it)
    for m in it:
        t = mul(t,m,mod)
    return sum(t[i][i] for i in range(len(t))) % mod


def direct(n, W, mod):
    ans = 0
    for x in product((0,1),repeat=n):
        term = 1
        for g in range(n):
            left = W[1][0]*x[g] + W[1][1]*x[g-1]
            right = W[0][0]*x[(g+1)%n] + W[0][1]*x[g]
            term = term*sum(literal(a,left)*literal(b,right)
                            for a,b in product((0,1),repeat=2) if ok(g,a,b)) % mod
        ans += term
    return ans % mod


def group(g, W, mod):
    # Physical group state is (shared bit, left output, right output).
    states = list(product((0,1), repeat=3))
    idx = list(product((0,1),repeat=2))
    # Incoming mode coefficients of L_y(local + crossing*Z).
    def c(y, x, i, j):
        return (literal(y,W[i][1-i]*x), (2*y-1)*W[i][i])[j]
    # Each edge mode index lists target-left first, target-right second.
    A = [[int(ok(g,a,b))*x**u*c(a,x,1,v) % mod for x,a,b in states] for u,v in idx]
    B = [[x**v*c(b,x,0,u) % mod for u,v in idx] for x,a,b in states]
    return A,B


def audit(n, t, z, P):
    mod = 1<<P
    W = [[residue(x,mod) for x in row] for row in channel(2,t,z)]
    factors = [group(g,W,mod) for g in range(n)]
    # Fuse between neighbours before forming any A_g B_g.
    joint = trace_product((mul(factors[g][1],factors[(g+1)%n][0],mod) for g in range(n)),mod)
    records = dict(n=n,t=t,z=z,P=P,residue=joint,formal_mode_words=str(4**n),
                   dense_fused_scalar_multiplications=256*n+512*(n-1))
    if n<=12:
        assert joint == direct(n,W,mod)
        records["physical_assignments_checked"]=2**n
    if n<=8:
        separate = [mul(a,b,mod) for a,b in factors]
        value = 0
        for word in product(range(4),repeat=n):
            p = 1
            for g in range(n):
                p = p*separate[g][word[g-1]][word[g]] % mod
            value += p
        assert value%mod == joint
        records["mode_assignments_checked"]=4**n
    else:
        # Independent transfer on pairs of neighbouring Eq2 bits.
        bits = list(product((0,1), repeat=2))
        def local(g,a,b,c,d):
            if b!=c:
                return 0
            x,y = W[1][0]*b+W[1][1]*a, W[0][0]*d+W[0][1]*b
            return sum(literal(i,x)*literal(j,y) for i,j in bits if ok(g,i,j)) % mod
        assert joint == trace_product(([[local(g,*p,*q) for q in bits] for p in bits]
                                        for g in range(n)),mod)
        records["physical_transfer_checked"]=True
    return records


if __name__=="__main__":
    out = [audit(n,t,z,p) for n in (3,4,5,8,12,64,256)
           for t,z in [(1,0),(1,1),(-1,-3)] for p in (13,72,1024)]
    data = dict(samples=out, status="finite checks", sha256={
        path.name:sha256(path.read_bytes()).hexdigest()
        for path in (Path(__file__).resolve(),Path(__file__).with_name("joint_scalar.py"))})
    (ROOT/"results/joint_cycle.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
    print(len(out),out[-1])
