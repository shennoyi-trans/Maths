"""Grouped signed one-hit sums vs complete integer block contractions."""
from itertools import product
from math import prod
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json

ROOT=Path(__file__).resolve().parents[1]
n=10
# Bipartite prism. The two squares at columns 0,1 and 5,6 have distance four.
E=[(i,(i+t)%n) for i in range(n) for t in (0,1,-1)]
inc=[sum(1<<e for e,(i,j) in enumerate(E) if i==v or j+n==v) for v in range(2*n)]
nbr=[sum(1<<j for j in range(2*n) if j!=v and inc[v]&inc[j]) for v in range(2*n)]
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b


def neighborhood(m):
    a=0
    for i in bits(m):
        a|=nbr[i]
    return a


def touching(a):
    return sum(1<<i for i,r in enumerate(inc) if a&r)


def edge(i):
    return (1<<(3*i+1))|(1<<(3*((i+1)%n)+2))


def square(i):
    return edge(i)|(1<<(3*i))|(1<<(3*((i+1)%n)))


W=[square(0),square(5)]
M=list(map(touching,W))
assert not M[1]&(M[0]|neighborhood(M[0])|neighborhood(neighborhood(M[0]))|
                neighborhood(neighborhood(neighborhood(M[0]))))
whole=(1<<(2*n))-1
rows=[[(n+j,e) for e,(i,j) in enumerate(E) if i==c] for c in range(n)]


def exact(J,b):
    # Sum the three states of variables. Common clause values are summed locally.
    free=whole^touching(J)
    ids=[i for i in bits(free) if i>=n]
    total=0
    for y in product((-1,0,1),repeat=len(ids)):
        val=dict(zip(ids,y))
        a=4**sum(x>=0 for x in y)
        for i,row in enumerate(rows):
            p=[(val[j],b>>e&1) for j,e in row if val.get(j,-1)>=0]
            ok=all(t==u for t,u in p)
            f=8*int(ok)
            if free>>i&1:
                f-=(32>>len(p))*(1+int(len(p)==3 and ok))
            a*=f
            if not a:
                break
        total+=a
    assert total%(8**n)==0
    return (-1)**(n+(b&J).bit_count())*total//(8**n)


def common(F,b):
    # Direct common-spin count after pins.
    pins={}
    for v in bits(F):
        if not nbr[v]&~F:
            continue
        if v<n:
            pins[v]=0
        else:
            a={b>>e&1 for e in bits(inc[v]) if not F>>E[e][0]&1}
            if len(a)>1:
                return 0
            pins[v]=a.pop()
    ids=[i for i in bits(F) if i not in pins]
    total=0
    for word in product((0,1),repeat=len(ids)):
        pins.update(zip(ids,word))
        total+=all(not pins[i] or all(pins[j]==(b>>e&1) for j,e in rows[i])
                   for i in bits(F) if i<n)
    return total


def grouped(a,b,p):
    neg=[(b&w).bit_count()%2 for w in W]
    s=sum(neg)
    free=whole^touching(a)
    available=[(free&m,m&~free&~touching(a^w)) for m,w in zip(M,W)]
    outside=free&~(M[0]|M[1])
    local=[]
    options=[]
    for i,m in enumerate(M):
        h=0
        opt=[(0,0,False)] if not neg[i] else [(0,0,True)]
        for t,U in enumerate(available[i]):
            f=U
            while f:
                if neg[i] and f.bit_count()==1:
                    h+=(-1)**(t+int(f<(1<<n)))*common(f,b)
                else:
                    opt.append((f,t*neg[i],False))
                f=(f-1)&U
        local.append(h)
        options.append(opt)
    total=0
    stats=Counter()
    ext=outside
    while True:
        for A,B in product(*options):
            special=A[0]|B[0]|ext
            pending=[i for i,r in enumerate((A,B)) if r[2]]
            adjacent=[i for i in pending if M[i]&neighborhood(special)]
            singles=[[ (1<<j,t) for t,U in enumerate(available[i]) for j in bits(U)]
                     for i in adjacent]
            for extra in product(*singles):
                F=special|sum(z[0] for z in extra)
                skip=[i for i in pending if i not in adjacent]
                touched=sum(bool(F&m) for m in M)
                u=F.bit_count()-touched
                e=sum((nbr[v]&F).bit_count() for v in bits(F))//2
                d=2*F.bit_count()-e-touched-s+len(skip)
                assert 5*e<=9*u and d>=0
                if d>=p:
                    continue
                assert u<5*p and special.bit_count()<11*p
                t=n+(a&b).bit_count()+A[1]+B[1]+sum(z[1] for z in extra)+(F% (1<<n)).bit_count()
                total+=((-1)**t)*prod(local[i] for i in skip)*common(F,b)*(1<<d)
                stats[len(skip)]+=1
        if not ext:
            break
        ext=(ext-1)&outside
    return total%(1<<p),stats


if __name__=='__main__':
    assert __debug__
    data=[]
    reps=[0,square(2),square(9)^square(4),square(0)^square(2)^square(3)^square(4)^square(8),
          prod([1])*sum(edge(i) for i in range(n)),square(1)^square(4)^square(6)^square(9)]
    for a,b in product(reps,[1|(1<<15),0x19342189,0x10101]):
        assert all((r&a).bit_count()%2==0 for r in inc)
        terms=[exact(a^x,b) for x in [0,W[0],W[1],W[0]^W[1]]]
        div=4<<sum((b&w).bit_count()%2 for w in W)
        assert sum(terms)%div==0
        v=sum(terms)//div
        vals={}
        for p in [1,2,4,7]:
            r,stats=grouped(a,b,p)
            assert r==v%(1<<p),(a,b,p,r,v,terms)
            vals[p]=dict(value=r,independent_hits=stats)
        data.append(dict(a=a,b=b,terms=terms,quotient=v,checks=vals))
    print(len(data),[x['quotient'] for x in data])
    out=dict(edges=E,cycles=W,tests=data,sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    (ROOT/'results/cycle_digits.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
