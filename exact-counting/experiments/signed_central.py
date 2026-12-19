"""Signed integral matched determinants and a CNF compiler on two linear orders."""
from signed_paths import ROOT,direct,extend,span
from itertools import permutations,combinations,product
from math import comb,prod
from pathlib import Path
from hashlib import sha256
import json

Q={'turn':(0,2,1),'A':(2,4,3,1,0),'B':(3,2,1,0),'opp':(0,4,5,3,2,1)}


def determinant(rows):
    A=[r[:] for r in rows]
    s=prev=1
    for j in range(len(A)-1):
        p=next((i for i in range(j,len(A)) if A[i][j]),None)
        if p is None:
            return 0
        if p!=j:
            A[j],A[p]=A[p],A[j]
            s=-s
        for i in range(j+1,len(A)):
            for h in range(j+1,len(A)):
                t=A[j][j]*A[i][h]-A[i][j]*A[j][h]
                assert not t%prev
                A[i][h]=t//prev
        prev=A[j][j]
    return s*A[-1][-1] if rows else 1


def paired(q,T,x):
    n=len(q)
    r=[q.index(i) for i in range(n)]
    M=[[0]*(2*n) for _ in range(2*n)]
    for i in range(n):
        M[i][i]=M[n+i][n+i]=int(i not in T)
        for j in range(n):
            M[i][n+j]=-x*int(i<j)
            M[n+j][i]=int(r[i]<r[j])
    return determinant(M)


def audit():
    orders=terms=checks=0
    for n in range(1,7):
        for q in permutations(range(n)):
            orders+=1
            P={(a//2+b,b):v for (a,b,i),v in direct(q).items() if i==0}
            c={}
            for k in range(n+1):
                sets=list(combinations(range(n),k))
                for A in sets:
                    for D in sets:
                        terms+=1
                        v=determinant([[int(i<j) for j in D] for i in A])
                        if v:
                            v*=determinant([[int(q.index(i)<q.index(j)) for j in D] for i in A])
                            idx=k,len(set(A)&set(D))
                            c[idx]=c.get(idx,0)+v
            assert P=={k:v for k,v in c.items() if v}
            if n<=5:
                for x in (-2,1,3):
                    for j in range(n+1):
                        v=sum(paired(q,T,x) for T in combinations(range(n),j))
                        assert v==sum(z*comb(b,j)*x**k for (k,b),z in P.items())
                        checks+=1
    return dict(orders=orders,terms=terms,integer_evaluations=checks)


def selectors():
    out=[]
    for n,f,b,r in [(4,2,2,[0]),(4,4,0,range(4)),(5,4,1,range(4)),(6,6,0,range(4))]:
        _,solve=span(n)
        d,terms=solve(f,b,r)
        check={}
        for q,u in terms:
            for t,x in direct(q).items():
                check[t]=check.get(t,0)+u*x
        assert {k:v for k,v in check.items() if v}=={(f,b,i):d for i in r}
        out.append(dict(length=n,z=f,w=b,entries=list(r),multiplier=d,terms=terms))
    for q in permutations(range(5)):
        for side in (0,1):
            new=(5,)+q if side else q+(5,)
            assert direct(new)==extend(direct(q),side)
    assert extend({(2,2,0):1},1)=={(2,2,0):1}
    return out


def weights():
    tables={}
    for name,q in Q.items():
        row=direct(q)
        tables[name]=[sum(v for (a,b,h),v in row.items() if b==0 and h==i) for i in range(6)]
    assert tables==dict(turn=[3,0,0,3,3,3],A=[3,-6,-6,3,0,0],
                        B=[1,-4,-4,1,0,0],opp=[0,-6,-6,0,0,0])
    return tables


def build(n,clauses):
    # Real spins 0..t-1. Add their opposites as spins t..2t-1.
    # Logical variable value is its spin. Reference spin 0 is pinned.
    occ=sum(map(len,clauses))
    t=1+n+len(clauses)+3*occ
    edges=[(i,i+t,'opp') for i in range(t)]
    def bar(i):
        return (i+t)%(2*t)
    def field(i,p):
        # Unary at p has values 24 and 3.
        edges.extend([(i,p,'A'),(p,t,'A'),(p,t,'B')])
    p=1+n+len(clauses)
    for y,clause in enumerate(clauses,n+1):
        edges.append((y,0,'A'))
        edges.extend([(y,0,'A'),(y,t,'B')])
        for lit in clause:
            i=abs(lit)
            assert 1<=i<=n
            x=i if lit>0 else bar(i)
            edges.extend([(p,x,'A'),(p,y,'A'),(p,0,'B')])
            field(x,p+1)
            field(y,p+2)
            p+=3
    assert p==t
    # Intervals for spin 0 before the first turn and for the other spins
    # after the preceding turn. The last turn restores pinned 00.
    words=['turn']*(2*t)
    red=[[] for _ in words]
    blue=[[] for _ in words]
    for i,j,w in edges:
        red[i].append(len(words))
        blue[j].append(len(words))
        words.append(w)
    rr=[h for i,L in enumerate(red) for h in L+[i]]
    bb=[h for i,L in enumerate(blue) for h in L+[i]]
    pos={}
    m=0
    for h in rr:
        pos[h]=m
        m+=len(Q[words[h]])
    q=[pos[h]+i for h in bb for i in Q[words[h]]]
    assert sorted(q)==list(range(m))
    assert m==12*t+14*len(clauses)+42*occ
    return dict(t=t,edges=edges,blue=q,m=m,words=words,red_order=rr,blue_order=bb)


def check_case(n,clauses,tab):
    data=build(n,clauses)
    t=data['t']
    occ=sum(map(len,clauses))
    scale=3**(2*t)*(-6)**t*(-36)**len(clauses)*(-15*9*54**2)**occ
    # Recover every spin interval from the recorded path and physical order.
    maps=[]
    for name in ('red_order','blue_order'):
        m={}
        u=0
        for i in data[name]:
            if data['words'][i]=='turn':
                assert i==u
                u+=1
            else:
                m[i]=u
        assert u==2*t
        maps.append(m)
    decoded=[(maps[0][i],maps[1][i],w) for i,w in enumerate(data['words']) if w!='turn']
    assert decoded==data['edges']
    values={}
    for u in product((0,1),repeat=t-1):
        x=(0,)+u
        x+=tuple(1-a for a in x)
        key=''.join(map(str,u[:n]))
        v=3**(2*t)*prod(tab[w][x[i]^x[j]] for i,j,w in decoded)
        values[key]=values.get(key,0)+v
    for key,v in values.items():
        sat=all(any((key[abs(i)-1]=='1')==(i>0) for i in c) for c in clauses)
        assert v==scale*sat,(key,v,scale)
    return dict(n=n,clauses=clauses,values=values,scale=scale,count=sum(values.values())//scale,**data)


def main():
    tab=weights()
    cert=selectors()
    cases=[check_case(n,c,tab) for n,c in [(0,[]),(1,[[]]),(1,[[1]]),(1,[[-1]]),
             (1,[[1],[-1]]),(2,[[-1,2]]),(1,[[1,-1]]),(3,[[-1,2,3]])]]
    a=audit()
    print(a,[(d['count'],d['m']) for d in cases])
    files=[Path(__file__).resolve(),ROOT/'experiments/signed_paths.py']
    return dict(audit=a,selectors=cert,tables=tab,cases=cases,
                hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/signed_central.json').write_text(json.dumps(main(),indent=1)+'\n',encoding='utf8')
