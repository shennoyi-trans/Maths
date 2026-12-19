"""Exact checks of mixed cycle signs, cancellation and first possible coefficient."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
from random import Random

from disagreement_cycles import ROOT, state, markword, inv, bins, split_sign


def routing(q,T):
    n=len(q)
    blue=[n,*q]
    pred={x:blue[i-1] for i,x in enumerate(blue)}
    nxt=[]
    for i in range(n+1):
        a,b=2*((i+1)%(n+1)),2*pred[i]+1
        nxt.extend((b,a) if T>>i&1 else (a,b))
    C=[]
    seen=set()
    for i in range(len(nxt)):
        if i in seen:
            continue
        line=[]
        x=i
        while x not in seen:
            line.append(x)
            seen.add(x)
            x=nxt[x]
        assert x==i
        C.append(line)
    return C


def blue_turn(a,T):
    return (a&1)&(T>>(a//2))


def bad_cycles(C,T,n):
    free=[line for line in C if max(line)<2*n]
    bad=[line for line in free if sum(blue_turn(a,T) for a in line)%2==0]
    return bad,len(free)


def literal(q):
    for S in range(1<<len(q)):
        if S.bit_count()%2:
            continue
        v=state(q,S)
        if v is None:
            continue
        x,y=v
        yield S,x,y,(-1)**inv([i for i in q if S>>i&1])


def contribution(C,T,E):
    # Contract XOR constraints by graph traversal, with an extra pin node.
    n=sum(map(len,C))//2-1
    links=[[] for _ in range(2*n+3)]
    def add(a,b,c):
        links[a].append((b,c))
        links[b].append((a,c))
    for line in C:
        for a,b in zip(line,line[1:]+line[:1]):
            add(a,b,(E>>(a//2))&1)
    for i in range(n):
        if E>>i&1:
            add(2*i,2*i+1,1)
    pin=2*n+2
    add(2*n,pin,0)
    add(2*n+1,pin,0)
    val={}
    start={L[0] for L in C}
    sign=inv(markword(C,E))
    mult=1
    cancel=False
    for root in reversed(range(pin+1)):
        if root in val:
            continue
        val[root]=0
        todo=[root]
        coeff=0
        while todo:
            a=todo.pop()
            k=(a in start)^blue_turn(a,T) if a!=pin else 0
            sign+=k*val[a]
            coeff+=k
            for b,c in links[a]:
                t=val[a]^c
                if b in val:
                    if val[b]!=t:
                        return 0,0
                else:
                    val[b]=t
                    todo.append(b)
        if root!=pin:
            mult*=2
            cancel|=bool(coeff%2)
    return mult,0 if cancel else mult*(-1)**sign


def det(A):
    if not A:
        return 1
    B=[row[:] for row in A]
    prev=s=1
    for i in range(len(B)-1):
        k=next((j for j in range(i,len(B)) if B[j][i]),None)
        if k is None:
            return 0
        if k!=i:
            s=-s
            B[i],B[k]=B[k],B[i]
        p=B[i][i]
        for j in range(i+1,len(B)):
            for k in range(i+1,len(B)):
                num=B[j][k]*p-B[j][i]*B[i][k]
                assert num%prev==0
                B[j][k]=num//prev
        prev=p
    return s*B[-1][-1]


def first(C,T,n):
    bad,r=bad_cycles(C,T,n)
    b=len(bad)
    pos={}
    for j,L in enumerate(bad):
        g=0
        for a in L:
            g^=blue_turn(a,T)
            pos[a]=j,g
    K=[[0]*b for _ in bad]
    M=[[0]*b for _ in bad]
    for a in range(0,2*n,2):
        if a in pos and a+1 in pos:
            i,g=pos[a]
            j,h=pos[a+1]
            if i!=j:
                K[i][j]+=(-1)**(g+h)
                K[j][i]-=(-1)**(g+h)
                M[i][j]+=1
                M[j][i]+=1
    def incl(todo,keep):
        if not todo:
            return det([[K[i][j] for j in keep] for i in keep])
        i,*rest=todo
        return incl(rest,keep+[i])-sum(M[i][j]*incl([t for t in rest if t!=j],keep)
                                     for j in rest if M[i][j])
    return b,r,K,M,0 if b%2 else (1<<(r-b))*incl(list(range(b)),[])


def audit(q,T,walks,full):
    n=len(q)
    C=routing(q,T)
    b,r,K,M,f=first(C,T,n)
    grouped=defaultdict(list)
    layers=Counter()
    boxes=bins(C,3)
    for S,x,y,sg in walks:
        E=((x^y)&T)|(S&~T)
        def head(a):
            return ((y^S if a%2 else x)>>(a//2))&1
        phase=sum(head(L[0]) for L in C)+((y^S)&T).bit_count()
        assert sg==(-1)**(phase+inv(markword(C,E)))
        assert sg==(-1)**phase*split_sign(boxes,E)
        for L in C:
            for a,c in zip(L,L[1:]+L[:1]):
                assert head(a)^head(c)==(E>>(a//2)&1)
        grouped[E].append(sg)
        layers[E.bit_count()]+=sg
    killed=0
    for E in (range(1<<n) if full else list(grouped)):
        size,total=contribution(C,T,E)
        group=grouped.get(E,())
        assert size==len(group) and total==sum(group)
        e=E.bit_count()
        assert not total or (e>=b and total%(1<<max(0,r-e))==0)
        killed+=int(size>0 and total==0)
    assert layers[b]==f,(q,T,C,b,K,M,layers,f)
    return b,killed,len(grouped),dict(q=q,T=T,cycles=C,b=b,r=r,K=K,multiplicity=M,
                                naive=det(K)<<(r-b),first=f,layers=sorted(layers.items()))


def run():
    cases=Counter()
    examples={}
    orders=walk_checks=sets=groups=killed=0
    for n in range(1,6):
        for q in permutations(range(n)):
            walks=list(literal(q))
            orders+=1
            for T in range(1<<(n+1)):
                b,k,g,d=audit(q,T,walks,True)
                cases[b]+=1
                walk_checks+=len(walks)
                sets+=1<<n
                groups+=g
                killed+=k
                if b and d['naive']!=d['first']:
                    examples.setdefault('correction',d)
                if b and d['first']:
                    examples.setdefault('surviving',d)
    rng=Random(713)
    extra=Counter()
    for n in (6,7,8,9,10,11,12):
        for _ in range(100):
            q=rng.sample(range(n),n)
            T=rng.getrandbits(n+1)
            b,k,g,d=audit(q,T,list(literal(q)),False)
            extra[b]+=1
            if b>=4 and d['first']:
                examples.setdefault('four',d)
    for k in (2,3):
        q=[5*j+i for j in range(k) for i in (0,3,2,1,4)]
        b,_,_,d=audit(q,(1<<len(q))-1,list(literal(q)),False)
        assert b==2*k and d['first']==6**k*2**(k-1)
        examples[f"copies_{k}"]=d
    files=[Path(__file__).resolve(),*(ROOT/'experiments'/f for f in
             ['disagreement_cycles.py','signed_bins.py','signed_paths.py'])]
    report=dict(orders=orders,routings=sum(cases.values()),by_b=cases,
                walk_checks=walk_checks,sets=sets,groups=groups,killed=killed,
                extra_by_b=extra)
    print(report)
    print(examples)
    return dict(report=report,examples=examples,
                hashes={f.name:sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/mixed_routing.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
