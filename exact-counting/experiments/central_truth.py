"""Exact reduction to a count by number of all-true clauses on a cubic signed target."""
from itertools import product
from collections import Counter
from hashlib import sha256
from pathlib import Path
from math import comb
from random import Random
import json

ROOT=Path(__file__).resolve().parents[1]
COPY=[[0,2],[1,2],[2,3],[0,4,3],[3,4,1],[1,0,4]]
ZERO=[[1,3],[0,4],[3,2],[2,1,4],[1,0,3],[0,2,4]]
P=(1,0,3,2,5,4)
Q0=(2,3,4,5,0,1)
Q1=(2,3,4,5,1,0)
Q2=(2,4,0,5,1,3)
PADS=([10,18],[8,18],[20,6,3])


def fill(cell,ports):
    return [x for x in product((0,1),repeat=5)
            if all(sum(x[i] for i in row)+(ports[j] if j<3 else 0)==1
                   for j,row in enumerate(cell))]


def gate(a,b,c):
    return [(t,h,k,w,r) for t,h,k,w,r in product((0,1),repeat=5)
            if a+t+h==b+t+k==h+k+w==t+(1-c)+r==1]


def exact_rows(src):
    n=max(abs(i) for c in src for i in c)
    assert set(range(1,n+1))==set(abs(i) for c in src for i in c)
    rows=[]
    for j,(a,b,c) in enumerate(src):
        t,h,k,w,r=range(n+5*j+1,n+5*j+6)
        rows.extend([(a,t,h),(b,t,k),(h,k,w),(t,-c,r)])
    # Create a separate complement only for mixed-polarity symbols.
    present={x for c in rows for x in c}
    labels=sorted(present)
    index={v:i for i,v in enumerate(labels)}
    triples=[[index[x] for x in c] for c in rows]
    zeros=[]
    for i in labels[:]:
        if i>0 and -i in present:
            zeros.append(len(labels))
            triples.append([index[i],index[-i],len(labels)])
            labels.append(None)
    return triples,labels,zeros


def compile_cubic(src):
    rows,labels,zeros=exact_rows(src)
    zeros=set(zeros)
    # Each source socket creates three ports. Use both remaining sockets
    # in three-port equality constraints. The second partition joins triples.
    n=9*len(rows)
    C=[]
    groups=[[] for _ in labels]
    cells=[]
    for j,row in enumerate(rows):
        for a in range(3):
            C.append(tuple(9*j+3*a+b for b in range(3)))
        for b,v in enumerate(row):
            groups[v].append(tuple(9*j+3*a+b for a in range(3)))
    for label,G in enumerate(groups):
        for j,(a,b,c) in enumerate(G):
            for ports,cell in [((a,b,c),ZERO if label in zeros else COPY),
                               ((a,b,G[(j+1)%len(G)][2]),COPY)]:
                cells.append((n,ports,cell))
                C.extend(tuple(n+i for i in row)+((ports[t],) if t<3 else ())
                         for t,row in enumerate(cell))
                n+=5
    assert n==len(C)==39*len(rows)
    assert all(len(c)==len(set(c))==3 for c in C)
    assert Counter(i for c in C for i in c)=={i:3 for i in range(n)}
    return C,labels,groups,cells


def permutations_of_rows(C):
    # Three augmenting-path matchings, with distinct row entries.
    n=len(C)
    left=[list(row) for row in C]
    result=[]
    for _ in range(3):
        owner={}
        def aug(i,seen):
            for v in left[i]:
                if v in seen:
                    continue
                seen.add(v)
                if v not in owner or aug(owner[v],seen):
                    owner[v]=i
                    return True
            return False
        for i in range(n):
            assert aug(i,set())
        m=[None]*n
        for v,i in owner.items():
            m[i]=v
            left[i].remove(v)
        result.append(m)
    a,b,c=result
    at={v:i for i,v in enumerate(a)}
    p,q=[b[at[i]] for i in range(n)],[c[at[i]] for i in range(n)]
    assert sorted(p)==sorted(q)==list(range(n))
    assert all(len({i,p[i],q[i]})==3 for i in range(n))
    assert Counter(tuple(sorted(row)) for row in C)==Counter(tuple(sorted((i,p[i],q[i]))) for i in range(n))
    return p,q


def hist(p,q):
    n=len(p)
    h=Counter()
    for x in product((0,1),repeat=n):
        L=[1-x[i]+x[p[i]]+x[q[i]] for i in range(n)]
        if min(L)>0:
            h[L.count(3)]+=1
            if 3*L.count(3)==n:
                assert all(x[i]+x[p[i]]+x[q[i]]==2 for i in range(n))
    assert max(h)<=n//3
    return [h[i] for i in range(n//3+1)]


def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def central(h):
    k=len(h)-1
    if k%2:
        h=mul(h,[2,3])
        k+=1
    r=k//2
    vals=[]
    for j in range(r+1):
        g=h
        for _ in range(j):
            g=mul(g,[10,18])
        for _ in range(r-j):
            g=mul(g,[8,18])
        vals.append(g[k])
    assert sum((-1)**(r-j)*comb(r,j)*v for j,v in enumerate(vals))==2**r*h[k]
    assert g[3*r]==18**r*h[k]
    return vals


def all_layers(h):
    # 54,54z,54z^2 in the three physical bases.
    L=[(27,-27,0),(-12,15,0),(-156,150,18)]
    for j,row in enumerate(L):
        assert [sum(a*(v[k] if k<len(v) else 0) for a,v in zip(row,PADS))
                for k in range(3)]==[54*int(k==j) for k in range(3)]
    k=len(h)-1
    if k%2:
        h=mul(h,[2,3])
        k+=1
    r=k//2
    values={}
    for a in range(r+1):
        for b in range(r-a+1):
            g=h
            for i,power in enumerate((a,b,r-a-b)):
                for _ in range(power):
                    g=mul(g,PADS[i])
            values[a,b]=g[k]
    for d in range(k+1):
        weights={(0,0):1}
        for i in [2]*(d//2)+[1]*(d%2)+[0]*(r-(d+1)//2):
            W=Counter()
            for (a,b),v in weights.items():
                for j,w in enumerate(L[i]):
                    W[a+(j==0),b+(j==1)]+=v*w
            weights=W
        assert sum(w*values[x] for x,w in weights.items())==54**r*h[k-d]
    return [[a,b,v] for (a,b),v in sorted(values.items())]


def linear_queries(h):
    # A,B span degree <=1. Add one product of each higher degree.
    if len(h)%2==0:
        h=mul(h,[2,3])
    r=(len(h)-1)//2
    real={}
    def query(a,b,c):
        assert a+b+c==r
        pad=[1]
        for power,p in zip((a,b,c),PADS):
            for _ in range(power):
                pad=mul(pad,p)
        real[a,b,c]=mul(h,pad)[2*r]
        return pad
    for j in range(r+1):
        query(j,r-j,0)
    recover=[]
    for d in range(r+1):
        num=sum(comb(d,i)*(-8)**i*10**(d-i)*comb(r-d,j)*(-1)**(r-d-j)*
                real[i+j,r-i-j,0] for i in range(d+1) for j in range(r-d+1))
        den=36**d*2**(r-d)
        assert num%den==0
        recover.append(num//den)
    for k in range(1,r+1):
        pad=query(r-k,0,k)
        num=real[r-k,0,k]-sum(a*b for a,b in zip(pad,recover))
        assert num%pad[-1]==0
        recover.append(num//pad[-1])
    assert recover==h[::-1] and len(real)==2*r+1
    return [[*k,v] for k,v in real.items()]


def check(src,full=False):
    C,labels,G,cells=compile_cubic(src)
    p,q=permutations_of_rows(C)
    n=max(abs(i) for c in src for i in c)
    maps=[]
    for b in product((0,1),repeat=n):
        X=[0,*b]
        def lit(i):
            return X[abs(i)]^(i<0)
        sat=all(any(map(lit,c)) for c in src)
        for c in src:
            a=gate(*map(lit,c))
            if not a:
                break
            assert len(a)==1
            X.extend(a[0])
        assert sat==(len(X)==1+n+5*len(src))
        if not sat:
            continue
        f=[None]*len(C)
        for label,g in zip(labels,G):
            for tri in g:
                for i in tri:
                    f[i]=0 if label is None else lit(label)
        for start,ports,cell in cells:
            completion=fill(cell,[f[j] for j in ports])
            assert len(completion)==1
            f[start:start+5]=completion[0]
        assert all(sum(f[i] for i in c)==1 for c in C)
        L=[2+f[i]-f[p[i]]-f[q[i]] for i in range(len(C))]
        assert min(L)==1 and 3*L.count(3)==len(C)
        maps.append(''.join(map(str,b)))
    data=dict(source=src,size=len(C),solutions=maps)
    if full:
        data.update(p=p,q=q)
    r=(len(C)+5)//6
    data.update(base=6*r,central_index=2*r,quarter_index=3*r,
                target_size=12*r,top_multiplier=3 if len(C)%6 else 1)
    return data


def run():
    rings=[]
    for n in range(3,17):
        h=hist([(i+1)%n for i in range(n)],[(i+2)%n for i in range(n)])
        prediction=[2+2*(n%2==0)]
        for j in range(1,n//3+1):
            count=0
            for k in range(j,(n-j)//2+1):
                num=n*comb(k,j)*comb(n-2*k-1,j-1)
                assert num%k==0
                count+=num//k
            prediction.append(count)
        assert h==prediction
        # All-true clauses in the cyclic instance count isolated false
        # variables with *two* successive true successors.
        rings.append(h)
    tab={}
    for name,F in [('copy',COPY),('zero',ZERO)]:
        tab[name]={}
        for a in product((0,1),repeat=3):
            W=fill(F,a)
            assert len(W)==int(sum(a)==0 or (sum(a)==3 and name=='copy'))
            tab[name][''.join(map(str,a))]=W
    for a,b,c in product((0,1),repeat=3):
        assert len(gate(a,b,c))==int(a or b or c)
    assert hist(P,Q0)==[10,18,0] and hist(P,Q1)==[8,18,0]
    assert hist((1,2,0),(2,0,1))==[2,3]
    assert hist(P,Q2)==PADS[2]
    rng=Random(7645)
    checks=[]
    for n in [3,6,9,12]:
        for _ in range(12):
            p=list(range(n))
            q=list(range(n))
            while True:
                rng.shuffle(p)
                rng.shuffle(q)
                if all(len({i,p[i],q[i]})==3 for i in range(n)):
                    break
            h=hist(p,q)
            checks.append(dict(p=p,q=q,hist=h,queries=central(h),all_layers=all_layers(h),
                               linear=linear_queries(h)))
            if n==6:
                for j,Q in enumerate((Q0,Q1,Q2)):
                    direct=hist(p+[i+6 for i in P],q+[i+6 for i in Q])
                    predicted=mul(h,PADS[j])
                    assert direct==predicted+[0]*(len(direct)-len(predicted))
    sources=[[(1,1,1)],[(1,1,1),(-1,-1,-1)],[(1,-2,3),(-1,-3,2),(1,2,-3)]]
    for n in range(2,7):
        seq=list(range(1,n+1))*3
        rng.shuffle(seq)
        seq=[v*rng.choice([-1,1]) for v in seq]
        sources.append([tuple(seq[i:i+3]) for i in range(0,len(seq),3)])
    samples=[check(src,i<3) for i,src in enumerate(sources)]
    print([(d['size'],len(d['solutions'])) for d in samples])
    return dict(local=tab,tests=checks,compiled=samples,rings=rings,
                sha256=sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/central_truth.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
