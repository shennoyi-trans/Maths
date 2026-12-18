"""Unit-denominator interpolation on short positive physical paths."""
from functools import cache
from itertools import product
from math import factorial,prod,comb
from hashlib import sha256
import json
from ternary_tour import F,L,I,LETTERS,mul,norm,instructions,program
from ternary_ring import ROOT,matrix,cases,truth,route,inspect
from uniform_ring import cnf_count
from ternary_lift import inverse

FI=(0,1,1,-1)


def simplex(d):
    return sorted(((i,j,k) for i in range(d+1) for j in range(d+1-i)
                   for k in range(d+1-i-j)),key=lambda z:(sum(z),z))


def vp(x):
    assert x
    v=0
    while not x%3:
        v+=1
        x//=3
    return v


def binom_mod(x,n,m):
    f=factorial(n)
    t=3**vp(f)
    v=prod(x-i for i in range(n))
    assert v%t==0
    return (v//t)*pow(f//t,-1,m)%m


@cache
def catalogue(r):
    return instructions(r)


def node(a,r,base):
    m=3**r
    target=(1,*(b+3*x for x,b in zip(a,base)))
    key=norm(mul(FI,target,m),m)
    # Prefix one letter to avoid empty paths, for arbitrary exterior labels.
    u,v,w,z=matrix(LETTERS[0])
    rest=norm(mul((z,-v,-w,u),key,m),m)
    word=(0,)+catalogue(r)[rest]
    t=F
    for i in word:
        u,v,w,z=matrix(LETTERS[i])
        b,c,e,f=t
        t=(b*u+c*w,b*v+c*z,e*u+f*w,e*v+f*z)
    assert norm(t,m)==tuple(x%m for x in target)
    return t,word


def solve(d,h,target=I):
    p=1
    while 3**p<=d:p+=1
    idx=simplex(d)
    assert len(idx)==comb(d+3,3)
    assert target[0]==1 and (target[3]-target[1]*target[2])%3
    base=tuple(x%3 for x in target[1:])
    raw=[node(a,p+1,base) for a in idx]
    m=3**h
    guard=m*3**vp(factorial(d))
    xyz=[]
    for (t,u,v,w),_ in raw:
        xyz.append(tuple(((x-t*b)//3)*pow(t,-1,guard)%guard for x,b in zip((u,v,w),base)))
    mat=[]
    for a in xyz:
        tab=[[binom_mod(x,n,m) for n in range(d+1)] for x in a]
        mat.append([prod(tab[i][t] for i,t in enumerate(b))%m for b in idx])
    assert all(mat[i][i]%3==1 and all(x%3==0 for x in mat[i][i+1:])
               for i in range(len(mat)))
    iv=inverse(mat,m)
    star=[(x-b)//3 for x,b in zip(target[1:],base)]
    at=[prod(binom_mod(x,n,m) for x,n in zip(star,a))%m for a in idx]
    co=[sum(x*y for x,y in zip(at,col))%m for col in zip(*iv)]
    weights=[c*pow(t[0],-d,m)%m for c,(t,_) in zip(co,raw)]
    # Test directly on ordinary monomials of the actual paths.
    for i,j,k in idx:
        val=sum(c*pow(t[0],d-i-j-k,m)*pow(t[1],i,m)*pow(t[2],j,m)*pow(t[3],k,m)
                for c,(t,_) in zip(weights,raw))
        assert val%m == prod(pow(x,r,m) for x,r in zip(target[1:],(i,j,k)))%m
    return dict(d=d,h=h,target=target,precision_for_paths=p+1,dimension=len(idx),
                nonzero=sum(bool(x) for x in weights),max_length=max(len(w) for _,w in raw),
                words=[w for _,w in raw],weights=weights)


def eval_word(word,m):
    t=F
    for i in word:
        t=mul(t,matrix(LETTERS[i]),m)
    return t


def transfer_test(sol):
    d,h=sol['d'],sol['h']
    m=3**h
    # Test an actual scalar with arbitrary matching and five-site probes.
    assert d==4
    probes_raw=('02341','03412','12340','14302')
    probes=[mul(F,matrix(w),m) for w in probes_raw]
    partner=[2,3,0,1]
    def evaluate(t):
        return sum(prod(L[2*x[partner[i]]+y[i]]*t[2*y[i]+x[i]]*
                        probes[i][2*y[i]+x[(i+1)%d]] for i in range(d))
                   for x in product((0,1),repeat=d) for y in product((0,1),repeat=d))%m
    total=0
    checks=[]
    for c,w in zip(sol['weights'],sol['words']):
        rows=[[] for _ in partner]
        for i in range(d):
            for t,path in [(i,[LETTERS[z] for z in w]),((i+1)%d,[probes_raw[i]])]:
                for letter in reversed(path):
                    off=len(rows)
                    rows.extend([[t if x==len(letter) else off+x for x in edge]
                                 for edge in route(letter)])
                    t=off
                rows[partner[i]].append(t)
        ports=inspect(rows,[1]*len(rows))['ports']
        val,width=cnf_count(ports)
        assert val%m==evaluate(eval_word(w,m))
        total+=c*val
        checks.append([len(rows),width,val])
    assert total%m==evaluate(I)
    return total%m,checks


def euler_test(phi,h):
    m=3**h
    walk,links,partner=program(phi,m)
    n=len(walk)
    positions={}
    for i,pair in enumerate(links):
        for j,t in enumerate(pair):
            positions.setdefault(t,[]).append(2*i+j)
    assert (1,1,1,1) not in positions
    solutions=[solve(len(pos),h,t) for t,pos in positions.items()]
    # Expand each block on all boundary settings. For remaining untouched
    # blocks earlier substitutions have already restored their exact entries.
    recovered=[]
    for sol in solutions:
        table={}
        d=sol['d']
        words=[(c,eval_word(w,m)) for c,w in zip(sol['weights'],sol['words'])]
        for key in product(range(4),repeat=d):
            table[key]=sum(c*prod(t[i] for i in key) for c,t in words)%m
            assert table[key]==prod(sol['target'][i] for i in key)%m
        recovered.append(table)
    # Enumerate all X. Triangular matching implies Y_i >= X_partner[i].
    # Test all allowed Y even if an equality will eliminate the setting.
    total=0
    for pairs in product(((0,0),(0,1),(1,1)),repeat=n):
        x=[0]*n
        for i,(v,_) in enumerate(pairs):
            x[partner[i]]=v
        y=[z for _,z in pairs]
        key=[2*y[i]+x[(i+j)%n] for i in range(n) for j in range(2)]
        weight=1
        for pos,table in zip(positions.values(),recovered):
            weight*=table[tuple(key[t] for t in pos)]
            if not weight:break
        if weight:
            total+=weight*prod(L[2*v+z] for v,z in pairs)
    assert total%m==truth(phi)%m
    return dict(phi=phi,h=h,visit_pairs=3**n,answer=total%m,
                formal_query_count=prod(s['dimension'] for s in solutions),
                blocks=solutions)


def main():
    assert __debug__
    rec=[solve(d,32) for d in (2,3,4,6,8)]
    s,raw=transfer_test(rec[2])
    print('physical scalar',s)
    actual=euler_test(next(phi for i,phi in enumerate(cases()) if i==42),32)
    print('Euler',actual['answer'],actual['formal_query_count'])
    for r in rec:
        print({k:v for k,v in r.items() if k not in ('weights','words')})
    scripts=['ternary_interpolate','ternary_tour','ternary_ring','ternary_lift','one_ring_middle','uniform_ring']
    data=dict(scalar=s,raw_sites_width_count=raw,tests=rec,letters=LETTERS,euler=actual,source={
        p:sha256((ROOT/'experiments'/(p+'.py')).read_bytes()).hexdigest() for p in scripts})
    (ROOT/'results/ternary_interpolate.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')


if __name__=='__main__':
    main()
