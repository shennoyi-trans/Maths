"""Exact private sums, shared-column and exception checks. No external packages."""
from itertools import product, permutations
from math import prod
from fractions import Fraction
from collections import Counter
from pathlib import Path
from hashlib import sha256
import json
from cycle_pins import cycles,bit,convolution
from joint_scalar import channel,residue
from one_switch import table,A,M

ROOT=Path(__file__).resolve().parents[1]
P=[2,4,5,0,3,1]
MOD=1<<112
# Four rows (z,d), four columns (y,x), d=1 iff the open clause needs f.
def gate(b=12,c=57):
    assert bit(c,2)==0
    T=[[0]*4 for _ in range(4)]
    for u in product(range(2),repeat=7):
        if all(j==2 or u[j] or u[j+1]!=bit(b,j) or u[v]!=bit(c,j)
               for j,v in enumerate(P)):
            d=int(u[2]==0 and u[3]==bit(b,2))
            T[2*u[5]+d][2*u[0]+u[6]]+=1
    return T


def rank(M):
    rows=[list(map(Fraction,r)) for r in M]
    r=0
    for j in range(len(M[0])):
        for h in range(r,len(M)):
            if rows[h][j]:
                rows[r],rows[h]=rows[h],rows[r]
                for k in range(r+1,len(M)):
                    a=rows[k][j]/rows[r][j]
                    rows[k]=[v-a*w for v,w in zip(rows[k],rows[r])]
                r+=1
                break
    return r


def flat(T):
    V=sum(T,[])
    def spread(x,m):
        return sum(bit(x,k)<<i for k,i in enumerate(j for j in range(4) if bit(m,j)))
    return [rank([[V[spread(i,m)+spread(j,15-m)] for j in range(1<<(4-m.bit_count()))]
                  for i in range(1<<m.bit_count())]) for m in range(1,8)]


def change(r):
    a,b,c,d=r
    return [c+d,c,a+b-c-d,a-c]


def line_test(T,edges):
    def det(X):
        (a,b,c),(d,e,f),(g,h,i)=X
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    def unimodular(x,y):
        # first column is primitive, complete it to determinant one.
        from math import gcd
        g=gcd(x,y)
        a,b=x//g,y//g
        if b:
            d=pow(a,-1,abs(b))
            c=(a*d-1)//b
        else:
            c,d=0,a
        return (a,c,b,d)
    for j in range(4):
        X=T[:j]+T[j+1:]
        v=[(-1)**k*det([row[:k]+row[k+1:] for row in X]) for k in range(4)]
        if not any(v):
            continue
        if any(sum(x*y for x,y in zip(v,r)) for r in T):
            return 'full'
        a,b,c,d=v
        if a*d!=b*c:
            return 'rank3_no_line'
        h,k=(a,c) if a or c else (b,d)
        x,y=(a,b) if a or b else (c,d)
        r,s,t,u=unimodular(-k,h)
        p,q,l,m=unimodular(x,y)
        W=[]
        for a,b,c,d in T:
            A,B,C,D=a*p+b*l,a*q+b*m,c*p+d*l,c*q+d*m
            assert -t*A+r*C==0
            W.append((u*A-s*C,-t*B+r*D))
        if all(a*d==b*c for a,b,c,d in zip(*W)):
            def norm(x,y):
                return (x,y) if x>0 or (not x and y>0) else (-x,-y)
            edges[str((norm(r,t),norm(p,l)))]+=1
            return 'rank3_both_split'
        return 'rank3_line_only'
    assert rank(T)==2
    assert T[1:]==[[1]*4,[7]*4,[3]*4]
    a,b,c,d=T[0]
    assert a-b-c+d and 3*(a*d-b*c)!=7*(a-b-c+d)
    return 'rank2'


def shapes():
    T=gate()
    assert T==[[1,6,2,5],[1,2,1,2],[7,7,7,7],[3,3,3,3]]
    assert min(flat(T))==2
    assert list(map(change,T))==[[7,2,0,-1],[3,1,0,0],[14,7,0,0],[6,3,0,0]]
    hits,lines,edges=Counter(),Counter(),Counter()
    for b in range(64):
        for c in range(64):
            if bit(c,2):
                continue
            physical=gate(b,c)
            lines[line_test(physical,edges)]+=1
            W=list(map(change,physical))
            if any(r[2] for r in W):
                continue
            def det(j):
                a,b,c,d=(r[j] for r in W)
                return a*d-b*c
            hits['triangular']+=1
            if det(0)==det(3)==0:
                hits['separable_diagonals']+=1
                if all(min(r[0],1)>0 for r in W) and any(r[3] for r in W):
                    hits['two_live_positive_first']+=1
    return dict(T=T,flattenings=flat(T),transformed=list(map(change,T)),
                fixed_geometry_signings=2048,tests=dict(hits),wire_bases=dict(lines),
                transition_counts=dict(edges))


def matrix_sum(tau,R):
    total=1
    for orbit in cycles(tau):
        a,b,c,d=1,0,0,1
        for i in orbit:
            p,q,r,s=R[i]
            a,b,c,d=a*p+b*r,a*q+b*s,c*p+d*r,c*q+d*s
        total*=a+d
    return total


def raw(tau,W,T):
    n=len(tau)
    ans=0
    for z in product(range(2),repeat=n):
        R=[]
        for i in range(n):
            v=sum(x*y for x,y in zip(W[i],z))
            a=2*z[i]
            R.append([x+v*y for x,y in zip(T[i][a],T[i][a+1])])
        ans+=matrix_sum(tau,R)
    return ans%MOD


def packet_sum(tau,W,packets,T,bad):
    n=len(tau)
    G=[list(map(change,t)) for t in T]
    ans=valid=0
    for s in product(range(2),repeat=n):
        if any(s[i]>s[j] and i not in bad for i,j in enumerate(tau)):
            continue
        valid+=1
        mixed=sorted(bad | {i for i in range(n) if s[i]!=s[tau[i]]})
        for shared in product(range(2),repeat=len(mixed)):
            fixed=dict(zip(mixed,shared))
            term=1
            for rows,columns in packets:
                def left(i,v):
                    k=2*s[i]+s[tau[i]]
                    if i in fixed:
                        a=2*fixed[i]
                        return G[i][a][k]+v*G[i][a+1][k]
                    return 7+3*v if k==0 else -1
                value=0
                free=[i for i in columns if i not in fixed]
                for local in product(range(2),repeat=len(free)):
                    z={**fixed,**dict(zip(free,local))}
                    weights=prod((1+z[i] if not s[i] else 1-z[i]) for i in free)
                    value+=weights*prod(left(i,sum(W[i][j]*z[j] for j in columns)) for i in rows)
                term=term*value%MOD
            ans+=term
    return ans%MOD,valid


def edge_sum(tau,pi):
    C=list(cycles(tau))
    ans=0
    for phases in product(range(2),repeat=len(C)):
        state={i:x for o,x in zip(C,phases) for i in o}
        ans+=prod([[27,7],[-3,-1]][state[i]][state[j]] for i,j in enumerate(pi))
    return ans


def direct(tau,pi):
    n=len(tau)
    ans=0
    for word in range(1<<(6*n)):
        for i in range(n):
            if any(not (bit(word,6*i+j) or
                        bit(word,6*i+j+1 if j<5 else 6*tau[i])!=bit(12,j) or
                        bit(word,6*(pi[i] if j==2 else i)+k)!=bit(57,j))
                   for j,k in enumerate(P)):
                break
        else:
            ans+=1
    return ans


def restrictions():
    # Outside sites fixed to one. Clause 2 and clause 5 are then satisfied.
    def local(u):
        return int(all(i in (2,5) or u[i] or u[i+1]!=bit(12,i) or u[j]!=bit(57,i)
                       for i,j in enumerate(P)))
    tree=[]
    for i,j in [(0,2),(0,3),(0,4),(1,2),(3,5)]:
        for u in product(range(2),repeat=6):
            L=[local([x if k==i else y if k==j else v for k,v in enumerate(u)])
               for x,y in product(range(2),repeat=2)]
            if abs(L[0]*L[3]-L[1]*L[2])==1:
                tree.append([i,j,u,L])
                break
    assert len(tree)==5
    return tree


def checks():
    checks=0
    for n in range(1,5):
        for tau in permutations(range(n)):
            for pi in permutations(range(n)):
                W=[[int(x==j) for j in range(n)] for x in pi]
                t=edge_sum(tau,pi)
                assert t==raw(tau,W,[gate()]*n)
                if n<3:
                    assert direct(tau,pi)==t
                checks+=1
    return checks


def dense():
    out=[]
    for t,z in [(0,0),(1,0),(1,1),(3,-1)]:
        C=channel(8,t,z)
        for tau,packets,bad in [
            ([1,2,3,4,5,0],[([0,2,4],[3,5,1]),([1,3,5],[4,0,2])],set()),
            ([2,3,4,5,0,1],[([0,2,4],[3,5,1]),([1,3,5],[4,0,2])],set()),
            ([1,2,3,4,5,0],[(list(range(6)),[3,5,1,4,0,2])],{1,3}),
            ([1,2,3,4,5,0],[([0,2,4],[3,5,1]),([1,3,5],[4,0,2])],{1,3})]:
            W=[[0]*6 for _ in range(6)]
            for rows,cols in packets:
                slots=[0,2,3,5,6,7]
                for i,x in enumerate(rows):
                    for j,y in enumerate(cols):
                        W[x][y]=residue(C[slots[i]][slots[j]],MOD)
            T=[gate(0,0) if i in bad else gate() for i in range(6)]
            a=raw(tau,W,T)
            b,k=packet_sum(tau,W,packets,T,bad)
            assert a==b
            out.append(dict(t=t,z=z,orbits=len(list(cycles(tau))),bad=sorted(bad),
                            states=k,result=a,packets=packets,tau=tau))
    return out


def loss():
    examples=[]
    for block in (A,M):
        for z in (0,1):
            U=table(block,kernel=channel(8,1,z))
            det=[a-b for a,b in zip(convolution(U[0],U[3]),convolution(U[1],U[2]))]
            assert bool(any(det))==bool(z)
            examples.append(dict(block=block,z=z,linear=str(det[1])))
    return examples


def batches():
    # Two matching-cycle pieces, with the head of each crossing edge fixed once.
    signs=[(b,c) for b,c in product(range(64),repeat=2) if not c&4
           and all(change(row)[2]==0 for row in gate(b,c))]
    assert len(signs)==30
    parts=[([0,1,2],[1,2,3]),([4,5,6],[5,6,7]),([3,7],[4,0])]
    C=channel(8,1,1)
    W=[[0]*8 for _ in range(8)]
    for rows,cols in parts:
        for i,x in enumerate(rows):
            for j,y in enumerate(cols):
                W[x][y]=residue(C[i][j],MOD)
    out=[]
    tau=[(i+3)%8 for i in range(8)]
    for start in range(0,30,3):
        T=[gate(*signs[(i+start)%30]) for i in range(8)]
        total=0
        for phase in (0,1):
            for z0,z4 in product(range(2),repeat=2):
                v=1
                for lo in (0,4):
                    value=0
                    for word in product(range(2),repeat=3):
                        Z={0:z0,4:z4,**dict(zip(range(lo+1,lo+4),word))}
                        a=1
                        for i in range(lo,lo+4):
                            assert all(not w or j in Z for j,w in enumerate(W[i]))
                            f=sum(W[i][j]*x for j,x in Z.items())
                            r=2*Z[i]
                            a*=change(T[i][r])[3*phase]+f*change(T[i][r+1])[3*phase]
                        value+=a
                    v*=value
                total+=v
        assert total%MOD==raw(tau,W,T)
        out.append(total%MOD)
    return dict(signs=signs,parts=parts,tau=tau,results=out)


if __name__=='__main__':
    report=dict(geometry=shapes(),small_pairs=checks(),dense=dense(),loss=loss(),
                internal_tree=restrictions(),batches=batches())
    report['sha256']={p.name:sha256(p.read_bytes()).hexdigest() for p in
                     [Path(__file__),*(ROOT/'experiments'/f'{name}.py' for name in
                                        ('joint_scalar','cycle_pins','one_switch'))]}
    (ROOT/'results/ring_response.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
    print(report['geometry'],report['small_pairs'],len(report['dense']))
