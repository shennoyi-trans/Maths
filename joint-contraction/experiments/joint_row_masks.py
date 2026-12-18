"""All Taylor coefficients of a signed CNF fixture, including shared columns.
Run with python -B experiments/joint_row_masks.py in the research directory.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json
from joint_scalar import channel, residue

ROOT = Path(__file__).resolve().parents[1]
MOD = 1 << 96
L = 4
ONE = {(0, 0, 0): 1}
# Polynomial indices are (Taylor degree, cheap weight, crossing-row count).


def add(A, B, c=1):
    D = Counter(A)
    for k, v in B.items():
        D[k] = (D[k]+c*v) % MOD
    return {k:v for k,v in D.items() if v}


def scale(A, c):
    return {k:c*v % MOD for k,v in A.items() if c*v % MOD}


def mul(p,f,mod):
    # In every call one polynomial has relatively small support.
    if not p or not f:
        return {}
    if p==ONE:
        return f
    if f==ONE:
        return p
    if len(f)==1:
        (d,w,k),u=next(iter(f.items()))
        if (d,w,k)==(0,0,0):
            return scale(p,u)
    acc={}
    for (i,j,k),v in p.items():
        for (d,w,m),a in f.items():
            key=(i+d,j+w,k+m)
            acc[key]=acc.get(key,0)+a*v
    return {key:b%mod for key,b in acc.items() if b%mod}


def times(*args):
    p = ONE
    for f in args:
        p = mul(p, f, MOD)
    return p


def cauchy(L, t, x, y):
    # Remove all factors of two before any inversion.
    numer = [1]
    denom = 1
    for j in range(-L,L):
        if j:
            denom *= -j
        if j != y-x:
            numer = [(t-j)*a+2*L*b for a,b in zip(numer+[0],[0]+numer)]
    from fractions import Fraction
    return {(k,0,0):residue(Fraction(v,denom),MOD)
            for k,v in enumerate(numer) if v}


def forms(t):
    W = [[cauchy(L,t,x,y) for y in range(L)] for x in range(L)]
    for z in [0,1,3]:
        raw = channel(L,t,z)
        for x,y in product(range(L),repeat=2):
            assert sum(v*z**k[0] for k,v in W[x][y].items())%MOD == residue(raw[x][y],MOD)
    # All packets use the same two symbols on bit 0 and identical
    # endpoint symbols on bit 1. Paired slots have identical column labels.
    return W


def local(W,x,bits):
    z = {}
    for y in range(1-x%2,L,2):
        if bits[y]:
            z=add(z,W[x][y])
    return z


def crossing(W,x,bits):
    z = {}
    row=W[x][x%2::2]
    for b in range(len(row)):
        moment=sum(comb(j,b)*bit for j,bit in enumerate(bits[x%2::2]))
        c={}
        for j in range(b+1):
            c=add(c,row[j],(-1)**(b-j)*comb(b,j))
        assert not any(k[0]==0 for k in c)
        z=add(z,{(d,b+1,1):v*moment for (d,_,_),v in c.items()})
    return z


def direct(W):
    # Packet 0 carries (x0 OR not x2), (not x1 OR x3). Packet 2
    # has the unit clauses x0 and not x1. Packets 1 and 3 have
    # the variable rows, with two equalities and two unary rows.
    out={}
    for bits in product(range(2),repeat=6):
        b0=bits[:4]
        b2=bits[4:]+(0,0)
        def row(x,b):
            return add(local(W,x,b),crossing(W,x,b))
        a,b,c,d=[row(x,b0) for x in range(4)]
        e,f=[row(x,b2) for x in range(2)]
        # Eq(a,e), Eq(b,f) as polynomials after summing output bits.
        eq=lambda u,v:add(times(u,v),times(add(ONE,u,-1),add(ONE,v,-1)))
        val=times(add(ONE,times(add(ONE,a,-1),c),-1),
                  add(ONE,times(b,add(ONE,d,-1)),-1),
                  e,add(ONE,f,-1),eq(a,e),eq(b,f))
        out=add(out,val)
    return out


def grouped(W):
    # Rows flattened into packets of sizes 4,4,2,2. Slots in the
    # latter two are the real prefix of an L=4 packet.
    slots=[(p,x) for p,n in enumerate([4,4,2,2]) for x in range(n)]
    halves=[]
    for g in range(2):
        rows=[j for j,(_,x) in enumerate(slots) if x%2==g]
        H={}
        for bits in product(range(2),repeat=3):
            X=[0]*6
            X[1-g::2]=bits
            XX=[X[:4],X[:4],X[4:]+[0,0],X[4:]+[0,0]]
            by_output={}
            for ys in product(range(2),repeat=len(rows)):
                a,c,u,v,s,w=ys
                if not ((a or not c) if g==0 else (not a or c)):
                    continue
                if u!=w or s!=1-g:
                    continue
                # v is an unconstrained unary row.
                # Build a sparse table of the incident masks for this test.
                states={0:ONE}
                for j in rows:
                    p,x=slots[j]
                    y=ys[rows.index(j)]
                    l=local(W,x,XX[p])
                    inactive=l if y else add(ONE,l,-1)
                    active=scale(ONE,2*y-1)
                    nxt={}
                    for mask,vv in states.items():
                        for key,term in [(mask,inactive),(mask|1<<j,active)]:
                            z=times(vv,term)
                            if z:
                                nxt[key]=z
                    states=nxt
                for m,vv in states.items():
                    by_output[m]=add(by_output.get(m,{}),vv)
            source={0:ONE}
            for j,(p,x) in enumerate(slots):
                if x%2!=g:
                    a=crossing(W,x,XX[p])
                    if a:
                        source.update({m|1<<j:times(v,a) for m,v in source.items()})
            for a,A in by_output.items():
                if A:
                    for b,B in source.items():
                        H[a|b]=add(H.get(a|b,{}),times(A,B))
        halves.append({k:v for k,v in H.items() if v})
    joint={}
    masks=Counter()
    for m in halves[0].keys() & halves[1].keys():
        term=times(halves[0][m],halves[1][m])
        assert all(d>=k==m.bit_count() for d,w,k in term)
        if term:
            masks[m.bit_count()]+=1
        joint=add(joint,term)
    return joint,masks


def check(t):
    W=forms(t)
    p=direct(W)
    q,hist=grouped(W)
    assert p==q and p
    for z in [0,1,3]:
        A=channel(L,t,z)
        total=0
        for bits in product(range(2),repeat=6):
            a,b,c,d=[sum(v*i for v,i in zip(r,bits[:4])) for r in A]
            e,f=[sum(v*i for v,i in zip(r,bits[4:])) for r in A[:2]]
            total+=(1-(1-a)*c)*(1-b*(1-d))*e*(1-f)*(a*e+(1-a)*(1-e))*(b*f+(1-b)*(1-f))
        assert residue(total,MOD)==sum(v*z**d for (d,w,k),v in p.items())%MOD
    collapsed={}
    for (d,w,k),v in p.items():
        collapsed=add(collapsed,{(d,w):v})
    return dict(t=t,nonzero_triples=len(p),nonzero_pairs=len(collapsed),
                histogram=dict(sorted(hist.items())),
                low_counts=[sum(d<=j for d,w,k in p) for j in range(8)],
                digest=sha256(str(sorted(p.items())).encode()).hexdigest())


if __name__=='__main__':
    result=dict(status="finite mask identity",modulus=str(MOD),
                runs=[check(t) for t in [1,-1,3]])
    result['sha256']={f.relative_to(ROOT).as_posix():sha256(f.read_bytes()).hexdigest()
                      for f in [Path(__file__).resolve(),ROOT/'experiments/joint_scalar.py']}
    print(result)
    (ROOT/'results/joint_row_masks.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
