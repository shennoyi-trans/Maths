"""Signed cancellation on alternating red/blue wire cycles. No external libraries."""
from itertools import combinations,permutations,product
from pathlib import Path
from collections import Counter,defaultdict
from hashlib import sha256
from math import comb
from random import Random
import json
from signed_paths import ROOT,direct
from signed_bins import inv


def cycles(q):
    # Pair 2*i = input (red,blue), 2*i+1 = output (blue,red).
    # A dummy closes both paths, its wires pinned to zero.
    n=len(q)
    blue=(n,)+tuple(q)
    pred={v:blue[i-1] for i,v in enumerate(blue)}
    todo=set(range(n+1))
    out=[]
    for i in range(n+1):
        if i not in todo:
            continue
        u=i
        line=[]
        while u in todo:
            todo.remove(u)
            v=pred[u]
            line.extend([2*u,2*v+1])
            u=(v+1)%(n+1)
        assert u==i
        out.append(line)
    return out


def state(q,S):
    red=blue=x=y=0
    for i in range(len(q)):
        red|=x<<i
        x^=S>>i&1
    for i in q:
        blue|=y<<i
        y^=S>>i&1
    assert x==y==0
    if (red^blue)&S:
        return None
    return red,blue


def markword(C,D):
    return [a for line in C for a in line if D>>(a//2)&1]


def cycle_sign(C,x,y):
    D=x^y
    wrap=sum((x>>(line[0]//2))&1 for line in C)
    return (-1)**(inv(markword(C,D))+y.bit_count()+wrap)


def contracted(C,D):
    # Solve equality/inequality along cycles and same red orientation on
    # the two mismatched pairs. Compute a signed histogram by component.
    n=sum(map(len,C))//2-1
    parent=list(range(2*n+3))
    val=[0]*len(parent)
    def find(a):
        if parent[a]!=a:
            p=parent[a]
            parent[a]=find(p)
            val[a]^=val[p]
        return parent[a]
    def join(a,b,t):
        u=find(a)
        v=find(b)
        s=val[a]^val[b]^t
        if u==v:
            return not s
        parent[u]=v
        val[u]=s
        return True
    # Variable a is the red endpoint of pair a. Blue is red XOR D_i.
    for line in C:
        for a,b in zip(line,line[1:]+line[:1]):
            flip=0 if a%2 else ((D>>(a//2))^(D>>(b//2)))&1
            if not join(a,b,flip):
                return 0,0,0
    for i in range(n):
        if D>>i&1 and not join(2*i,2*i+1,0):
            return 0,0,0
    for a in [2*n,2*n+1]:
        if not join(a,2*n+2,0):
            return 0,0,0
    roots=[find(i) for i in range(len(parent))]
    fixed=roots[-1]
    linear=Counter()
    constant=inv(markword(C,D))+D.bit_count()
    for a in list(range(0,2*n,2))+[line[0] for line in C]:
        linear[roots[a]]+=1
        constant+=val[a]
    constant+=linear[fixed]*val[-1]
    dim=len(set(roots))-1
    odd=sum(c%2 for u,c in linear.items() if u!=fixed)
    return 1<<dim,0 if odd else (-1)**constant*(1<<dim),odd


def audit():
    n_orders=nsets=walks=nonempty=killed=0
    example=None
    for n in range(1,8):
        for q in permutations(range(n)):
            C=cycles(q)
            n_orders+=1
            grouped=defaultdict(list)
            for S in range(0,1<<n):
                if S.bit_count()%2:
                    continue
                a=state(q,S)
                if a is None:
                    continue
                walks+=1
                x,y=a
                sign=(-1)**inv([i for i in q if S>>i&1])
                assert cycle_sign(C,x,y)==sign,(q,S,C,x,y,sign)
                grouped[x^y].append((S,sign))
            for D in range(1<<n):
                nsets+=1
                count,total,odd=contracted(C,D)
                assert (count,total)==(len(grouped[D]),sum(v for _,v in grouped[D]))
                if count:
                    nonempty+=1
                    if odd:
                        killed+=1
                        if D and count>=4 and example is None:
                            example=dict(q=q,C=C,D=D,walks=grouped[D],odd=odd)
    return dict(orders=n_orders,sets=nsets,walks=walks,nonempty=nonempty,
                killed=killed,example=example)


def bins(C,width):
    # Separate long cycles from short ones. Only long cycles can be cut.
    out=[]
    for line in C:
        if len(line)>width:
            out.extend([line[i:i+width] for i in range(0,len(line),width)])
    tail=[]
    for line in C:
        if len(line)<=width:
            if len(tail)+len(line)>width:
                out.append(tail)
                tail=[]
            tail+=line
    if tail:
        out.append(tail)
    return out


def split_sign(groups,D):
    # Canonical order by sorted bin pair then site label, input before output.
    owner={a:j for j,L in enumerate(groups) for a in L}
    cells=defaultdict(list)
    count=Counter()
    for i in range(D.bit_length()):
        if D>>i&1:
            cell=owner[2*i],owner[2*i+1]
            cells[cell].append(i)
            count[cell]+=1
    cross=0
    for i,u in enumerate(sorted(cells)):
        cross+=count[u]*(u[0]>u[1])+comb(count[u],2)*(u[0]!=u[1])
        for v in sorted(cells)[i+1:]:
            cross+=count[u]*count[v]*sum(a>b for a in u for b in v)
    local=0
    for j,line in enumerate(groups):
        a=[x for x in line if D>>(x//2)&1]
        order=[2*i+h for u in sorted(cells) if j in u for i in cells[u]
               for h in range(2) if u[h]==j]
        rank={v:i for i,v in enumerate(order)}
        local+=inv([rank[x] for x in a])
    assert (-1)**(cross+local)==(-1)**inv(markword(groups,D))
    return (-1)**(cross+local)


def polynomial(q):
    # Local bin summation by enumerating all red endpoints at each pair for
    # tiny examples. The incoming and outgoing red bits use one common wire.
    n=len(q)
    C=cycles(q)
    groups=bins(C,3)
    assert len(groups)<=2*sum(map(len,C))//3+2
    owner={a:j for j,L in enumerate(groups) for a in L}
    blue=(n,)+q
    succ={u:blue[(i+1)%len(blue)] for i,u in enumerate(blue)}
    red_succ=lambda i:(i+1)%(n+1)
    roots={line[0] for line in C}
    internal={i for i in range(n) if owner[2*i]==owner[2*i+1]}
    external=set(range(n))-internal
    result=Counter()
    for D in range(1<<n):
        sg=split_sign(groups,D)
        J=D&sum(1<<i for i in external)
        # transfer at every pair via the spin on the red leg
        for x in range(0,1<<n,2):
            if any(((x>>i)^(x>>red_succ(i)))&1 for i in range(n) if D>>i&1):
                continue
            y=x^D
            if any(((y>>succ[i])^(x>>red_succ(i))^(D>>i))&1 for i in range(n+1)):
                continue
            wrap=sum(x>>(a//2)&1 for a in roots)
            sign=sg*(-1)**(wrap+y.bit_count())
            S=x^(x>>1)
            assert state(q,S)==(x,y)
            result[J.bit_count(),S.bit_count()]+=sign
    return result


def run():
    report=audit()
    cases=[]
    for n in range(1,6):
        for q in permutations(range(n)):
            r=polynomial(q)
            z=direct(q)
            assert sum(r.values())==sum(v for (a,b,h),v in z.items() if h==b==0)
            for k in range(0,n+1,2):
                assert sum(v for (j,l),v in r.items() if l==k)==z.get((k,0,0),0)
            if n==5 and len(cases)<5:
                cases.append(dict(q=q,bins=bins(cycles(q),3),rows=[(*key,v) for key,v in sorted(r.items())]))
    random=Random(533)
    big=0
    for n in (11,23,51,103):
        for _ in range(100):
            q=random.sample(range(n),n)
            C=cycles(q)
            D=random.getrandbits(n)
            groups=bins(C,random.randint(3,15))
            if all(sum((D>>(a//2))&1 for a in line)%2==0 for line in C):
                assert split_sign(groups,D)==(-1)**inv(markword(C,D))
            else:
                split_sign(groups,D)
            big+=1
    files=[Path(__file__).resolve(),ROOT/'experiments/signed_bins.py',ROOT/'experiments/signed_paths.py']
    print(report)
    return dict(report=report,examples=cases,extra=big,
                hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/disagreement_cycles.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
