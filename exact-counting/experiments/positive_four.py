"""Exact positive-four checks. Run from eth_research with python -B."""
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import prod, isqrt
from pathlib import Path
import json
from random import Random
from square_feedback import eval_graph, components

ROOT = Path(__file__).resolve().parents[1]
P = 2269
B = (6807,123,41,1)
I = (1,0,0,1)
u,v,w = 6807**3,6807*5043,5043
assert all(P%i for i in range(2,isqrt(P)+1))


def mm(x,y,m=0):
    a,b,c,d=x
    e,f,g,h=y
    t=(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
    return tuple(k%m for k in t) if m else t


def apply(x,t,m=0):
    a,b,c,d=x
    y,z=t
    val=(a*y+b*z,c*y+d*z)
    return tuple(k%m for k in val) if m else val


def power(x,k,m):
    ans=I
    while k:
        if k&1:
            ans=mm(ans,x,m)
        x=mm(x,x,m)
        k//=2
    return ans


def adj(x):
    a,b,c,d=x
    return d,-b,-c,a


def diag(y,x):
    return x,0,0,y


def val(edges,x):
    return prod(B[2*x[i]+x[j]] for i,j in edges)


def seed_edges(j):
    return [(i,(i+s)%7) for i in range(7) for s in (1,2)
            if (i,s)!=(0,j)]+[(0,7),(7,j)]


def seed(j):
    return tuple(sum(val(seed_edges(j),x+(t,)) for x in product(range(2),repeat=7))
                 for t in [1,0])


def side(t):
    y,x=t
    return w*x+y, v*x+w*y, v*x+w*y, u*x+v*y


def ratio(t,m):
    return t[0]*pow(t[1],-1,m)%m


seeds=[seed(1),seed(2)]
T=[side(s) for s in seeds]


def word(t,steps,m=0):
    for j in steps:
        t=apply(T[int(j)],t,m)
    return t


def codebook():
    assert [ratio(s,P) for s in seeds]==[143,1418]
    paths={143:""}
    sizes=[1]
    for i in range(14):
        paths={ratio(apply(T[j],(x,1)),P):s+str(j)
               for x,s in paths.items() if x for j in (0,1)}
        sizes.append(len(paths))
    assert len(paths)==P and paths[0]=="11000110000011"
    assert all(ratio(word(seeds[0],steps,P),P)==x for x,steps in paths.items())
    routes={None:""}
    q=deque([None])
    while q:
        x=q.popleft()
        for j in (0,1):
            y,z=apply(T[j],(1,0) if x is None else (x,1),P)
            k=ratio((y,z),P) if z else None
            if k not in routes:
                routes[k]=routes[x]+str(j)
                q.append(k)
    assert len(routes)==P+1
    return paths,sizes,routes


book,sizes,routes=codebook()
special=word(seeds[0],book[0])
assert ratio(special,P**2)==421*P
assert ratio(seeds[0],P**2)==1783577
norm=tuple(k*pow(seeds[0][1],-1,P**2)%(P**2) for k in T[0])
assert power(norm,1135,P**2)==(4224682,2870285,2870285,1136573)
assert all((1265+1361*x-1265*x*x)%P for x in range(P))
norm0=tuple(k*pow(special[1],-1,P**3)%(P**3) for k in side(special))
assert norm0[1]%(P**2)==834*P
assert (norm0[0]*norm0[3]-norm0[1]*norm0[2])%P**3==1707*P**2
calls=Counter()


def lifts(start):
    m=P**2
    def step(x,t):
        a,b,c,d=t
        return (a*x+b)*pow(c*x+d,-1,m)%m
    fw={start:""}
    bw=[(143,I,"")]
    for _ in range(14):
        fw={step(x,t):s+str(k) for x,s in fw.items() if x%P for k,t in enumerate(T)}
        bw=[(ratio(apply(adj(t),(x,1)),P),mm(M,t,m),str(k)+s)
            for x,M,s in bw for k,t in enumerate(T) if (t[2]*x-t[0])%P]
    groups=[[] for _ in range(P)]
    for y in fw:
        groups[y%P].append(y)
    answers={step(y,t):fw[y]+s for x,t,s in bw for y in groups[x]}
    assert len(answers)==P and all(x%P==143 for x in answers)
    for x,s in answers.items():
        assert ratio(word((start,1),s,m),m)==x
    return answers,[start,len(fw),len(bw),sum(len(groups[x]) for x,t,s in bw),len(answers)]


prefix=routes[143]
liftdata=[lifts(ratio(t,P**2)) for t in (seeds[0],word(apply(side(special),(1,1)),prefix,P**2))]


def liftword(z,mode):
    end=book[z%P]
    t=(z,1)
    for j in reversed(end):
        t=apply(adj(T[int(j)]),t,P**2)
    return liftdata[mode][0][ratio(t,P**2)]+end


@lru_cache(None)
def synth(z,h):
    # Instructions are run-length encoded. 2 means append the zero-ratio side.
    m=P**h
    z%=m
    if h<=2:
        seq=tuple((int(j),1) for j in (book[z%P] if h==1 else liftword(z,0)))
    else:
        r=prefix+liftword(z,1)
        tail=((2,1),)+tuple((int(j),1) for j in r)
        a,b,c,d=compose(tail,m)
        assert (d*z-b)%(P**2)==(a-c*z)%(P**2)==0
        target=((d*z-b)//P**2,(a-c*z)//P**2)
        assert target[0]%P
        if not target[1]%P:
            calls["infinity"]+=1
            target=apply(adj(T[0]),target,m)
            tail=((0,1),)+tail
        else:
            calls["finite"]+=1
        seq=synth(ratio(target,P**(h-2)),h-2)+tail
    assert ratio(apply(compose(seq,m),seeds[0],m),m)==z
    return seq


def compose(seq,m):
    t=I
    for j,k in seq:
        t=mm(power((T[0],T[1],side(special))[j],k,m),t,m)
    return t


def realize(R,h):
    m=P**h
    extra=R[0]==0
    n=mm(mm(adj(B),R,m),adj(B),m)
    if extra:
        n=mm(n,adj(B),m)
    a,b,c,d=n
    assert all(t%P for t in n)
    if (a*d-b*c)%P==0:
        y=-T[0][3]*pow(T[0][2],-1,m)%m
        mid=synth(y,h)+((0,1),)
    else:
        def diff(y):
            i,j,k,l=mm(mm(B,diag(y,1),m),B,m)
            return (i*l*b*c-a*d*j*k)%m
        y=5043*b*c*pow(a*d-b*c,-1,P)%P
        for j in range(1,h):
            base=P**j
            delta=(diff(y+base)-diff(y))//base
            y-=base*(diff(y)//base*pow(delta,-1,P)%P)
        assert diff(y)==0
        mid=synth(y%m,h)
    q=diag(*apply(compose(mid,m),seeds[0],m))
    i,j,k,l=mm(mm(B,q,m),B,m)
    x=c*i*pow(k*a,-1,m)%m
    z=b*i*pow(j*a,-1,m)%m
    paths=[synth(x,h),mid,synth(z,h)]+([synth(1,h)] if extra else [])
    eff=B
    for s in paths:
        eff=mm(mm(eff,diag(*apply(compose(s,m),seeds[0],m)),m),B,m)
    scale=eff[R.index(1)]
    assert scale%P and all((v0-scale*v1)%m==0 for v0,v1 in zip(eff,R))
    return paths,eff,scale


def materialize(edges,paths):
    next_id=1+max(max(i,j) for i,j,_ in edges)
    g=[]
    def add_seed(j):
        nonlocal next_id
        g.extend((next_id+i,next_id+k) for i,k in seed_edges(j+1))
        next_id+=8
        return next_id-1
    for a,b,t in edges:
        prev=a
        for s in paths[t]:
            last=add_seed(0)
            for j,k in s:
                assert k==1 and j!=2
                now=add_seed(j)
                g.extend([(last,now),(now,next_id),(next_id,last)])
                last=next_id
                next_id+=1
            g.append((prev,last))
            prev=last
        g.append((prev,b))
    assert len(g)==next_id*2==len({tuple(sorted(e)) for e in g})
    assert all(i!=j for i,j in g)
    assert all(Counter(e[k] for e in g)==Counter({i:2 for i in range(next_id)}) for k in (0,1))
    adj0=[[] for _ in range(next_id)]
    for i,j in g:
        adj0[i].append(j)
        adj0[j].append(i)
    seen={0}
    stack=[0]
    while stack:
        for j in adj0[stack.pop()]:
            if j not in seen:
                seen.add(j)
                stack.append(j)
    assert len(seen)==next_id
    return dict(vertices=next_id,arcs=len(g),sha256=sha256(json.dumps(g).encode()).hexdigest())


targets=[tuple(int(i!=j) for i in range(4)) for j in range(4)]+[(1,-1,1,-1),(1,1,-1,-1)]


def formulas():
    out=[]
    for h in (1,2,3,4,7,16):
        m=P**h
        paths,eff,cost=zip(*(realize(t,h) for t in targets))
        # Cubic K3,3; first two matchings directed variable -> clause.
        # Third and added edges in the reverse direction.
        checks=0
        for signs in range(512) if h==1 else range(0,512,19):
            edges=[]
            for i in range(3):
                for j in range(3):
                    b=1-(signs>>(3*i+j)&1)
                    edges.append((3+j,i,2+b) if i==j else (i,3+j,2*b+1))
                edges.append((3+i,i,5))
            direct=sum(all(any(x[i]!=(signs>>(3*i+j)&1) for i in range(3))
                           for j in range(3)) for x in product((0,1),repeat=3))
            scalar=sum(prod(eff[t][2*x[i]+x[j]] for i,j,t in edges)
                       for x in product((0,1),repeat=6))%m
            scale=prod(cost[t] for i,j,t in edges)%m
            assert scalar*pow(scale,-1,m)%m==direct
            checks+=1
            if h==1 and signs==42:
                graph=materialize(edges,paths)
        out.append(dict(h=h,checks=checks,scales=cost,
                        max_root_size=max(8+sum(k*(9 if j!=2 else 135) for j,k in s)
                                          for path in paths for s in path)))
    return graph,out


def v2(x):
    assert x
    return (x & -x).bit_length()-1


def nullity(d,edges,pins=()):
    rows=[1<<j for j in range(d)]
    for i,j in edges:
        rows[i]^=1<<j
        rows[j]^=1<<i
    piv={}
    for a in rows+[1<<j for j in pins]:
        while a and a.bit_length() in piv:
            a^=piv[a.bit_length()]
        if a:
            piv[a.bit_length()]=a
    return d-len(piv)


def kernel_labels(d,edges):
    rows=[1<<j for j in range(d)]
    for i,j in edges:
        rows[i]^=1<<j
        rows[j]^=1<<i
    piv={}
    for a in rows:
        while a and a.bit_length()-1 in piv:
            a^=piv[a.bit_length()-1]
        if a:
            piv[a.bit_length()-1]=a
    values=[]
    free=0
    for j in range(d):
        if j not in piv:
            values.append(1<<free)
            free+=1
        else:
            x=0
            for i in range(j):
                if piv[j]>>i&1:
                    x^=values[i]
            values.append(x)
    assert free==nullity(d,edges)
    for i in range(d):
        x=values[i]
        for u,v0 in edges:
            if u==i or v0==i:
                x^=values[u^v0^i]
        assert not x
    return free,values


def leading(d,edges):
    nu,labels=kernel_labels(d,edges)
    assert nu%4==0
    attempts=[]
    for order in (list(range(d)),Random(d).sample(range(d),d),list(range(0,d,2))+list(range(1,d,2))):
        pairs=[(i,k,j,l) for (i,j),(k,l) in combinations(sorted(tuple(sorted((order[i],order[j]))) for i,j in edges),2)
               if i<k<j<l]
        code=[0]*d
        for i in range(d):
            code[order[i]]=labels[i]
        # Pack one bit per kernel word. Count marked crossings in bit planes.
        all_bits=(1<<(1<<nu))-1
        z=[]
        for x in code:
            col=0
            for b in range(nu):
                if x>>b&1:
                    step=1<<b
                    col^=(all_bits//((1<<step)+1))<<step
            z.append(col)
        planes=[0]*(nu//4).bit_length()
        for i,k,j,l in pairs:
            carry=z[i]&z[k]&z[j]&z[l]
            for b in range(len(planes)):
                planes[b],carry=planes[b]^carry,planes[b]&carry
        valid=all_bits
        for b,col in enumerate(planes):
            if nu//4>>b&1:
                valid&=col
        out=valid.bit_count()%2
        attempts.append([len(pairs),out])
    assert len({x[1] for x in attempts})==1
    return dict(nu=nu,tests=attempts)


def mixed():
    out=[]
    for f in (2,3):
        A0=[(i,(i+j)%12) for i in range(12) for j in (2,3) if (i,j)!=(0,f)]
        A1=[(i,(i+j)%5) for i in range(5) for j in (1,2) if (i,j)!=(0,1)]
        def cap(E,n,j):
            return [sum(val(E,x)*B[2*x[0]+k] for x in product((0,1),repeat=n)
                        if x[j]==b) for b,k in product((0,1),repeat=2)]
        W=cap(A0,12,f)
        C=cap(A1,5,1)
        mat=C
        for k in range(1,4):
            edges=[(12*i+x,12*i+y) for i in range(k) for x,y in A0]
            edges.extend((12*k+x,12*k+y) for x,y in A1)
            edges.extend((12*i,12*(i+1)+f) for i in range(k-1))
            edges.extend([(12*(k-1),12*k+1),(12*k,f)])
            mat=mm(mat,W)
            z=mat[0]+mat[3]
            d=12*k+5
            check=leading(d,edges)
            assert check['nu']==4*k+4
            assert v2(z)>=d+k+1 and check['tests'][0][1]==(v2(z)==d+k+1)
            if k==1:
                assert sum(val(edges,x) for x in product((0,1),repeat=d))==z
            out.append(dict(k=k,step=f,valuation=v2(z),**check))
    return out


def sharpness():
    # Break 0 -> 2 in C_12(2,3), then reconnect to the next copy.
    E=[(i,(i+j)%12) for i in range(12) for j in (2,3) if (i,j)!=(0,2)]
    assert nullity(12,E+[(0,2)])==6 and nullity(12,E,[0,2])==4
    w0=[0]*4
    for x in product((0,1),repeat=12):
        z=val(E,x)
        for j in (0,1):
            w0[2*x[2]+j]+=z*B[2*x[0]+j]
    a,b,c,d=w0
    t=a+d
    det=a*d-b*c
    assert (v2(t),v2(det))==(16,26)
    records=[]
    prev,cur=2,t
    for k in range(1,65):
        edges=[(12*i+x,12*i+y) for i in range(k) for x,y in E]
        edges.extend((12*i,12*((i+1)%k)+2) for i in range(k))
        s=nullity(12*k,edges)
        assert s==4*k+2
        assert v2(cur)==13*k+(3 if k%2 else 1)
        if k==2:
            # Independent tabulation of the two exposed endpoint bits.
            U=[sum(val(E,x) for x in product((0,1),repeat=12)
                   if x[0]==i and x[2]==j) for i,j in product((0,1),repeat=2)]
            assert sum(U[2*i+j]*U[2*l+r]*B[2*i+r]*B[2*l+j]
                       for i,j,l,r in product((0,1),repeat=4))==cur
        records.append([k,s,v2(cur)])
        prev,cur=cur,t*cur-det*prev
    return dict(matrix=w0,trace=t,det=det,records=records)


def graph_sum(d,edges):
    ans=0
    indep=0
    small=[0]*3
    cut=[0]*3
    for x in product((0,1),repeat=d):
        e=sum(not (x[i] or x[j]) for i,j in edges)
        b=sum(x[i]!=x[j] for i,j in edges)//2
        a=6807**e*5043**b
        assert a==val(edges,x)
        ans+=a
        for t in range(3):
            if d-sum(x)<=t:
                small[t]+=a
            if b<=t:
                cut[t]+=a
        if not e:
            indep+=897**(d-sum(x))
    assert (ans-indep)%P==0
    pt=[-1]*(2*len(edges))
    for i in range(d):
        a,b=[j for j,t in enumerate(edges) if t[0]==i]
        c,f=[j for j,t in enumerate(edges) if t[1]==i]
        pt[2*a:2*a+2]=[2*c,2*f]
        pt[2*b:2*b+2]=[2*c+1,2*f+1]
    assert sorted(Counter(components(pt,set())).values())==[4]*d
    assert ans==eval_graph(pt,[1]*len(pt),[2]*len(pt),set())
    trials=[]
    for t in range(3):
        m3,m7,m41=[p**(2*t+2) for p in (3,7,41)]
        q=(5043*pow(6807,-2,m7))**2%m7
        theta=(6807*pow(5043,-1,m7)-1)%m7
        total=0
        for k in range(t+1):
            for F in combinations(edges,k):
                size=len({i for edge in F for i in edge})
                total+=pow(theta,k,m7)*pow(q,size,m7)*pow(1+q,d-size,m7)
        r=[small[t]%m3,pow(6807,2*d,m7)*total%m7,cut[t]%m41]
        assert r==[ans%m for m in (m3,m7,m41)]
        trials.append(dict(h=t+1,moduli=[m3,m7,m41],residues=r))
    nu=nullity(d,edges)
    assert v2(ans)>=d+(nu+3)//4 and (v2(ans)==d)==(nu==0)
    return dict(d=d,edges=edges,answer=ans,residue=indep%P,truncations=trials,
                nullity=nu,valuation=v2(ans))


def exact_checks():
    c0,c1,c2=u*w-v*v,u-v*w,v-w*w
    assert min(c0,c1,c2)>0 and 4*(c0+c1+c2)<u*u
    assert 2*c0*u*u>(c0+c1+c2)*(u+2*v+w)**2
    assert [(x%101,y%101) for y,x in seeds]==[(4,44),(93,74)]
    q=[apply(T[0],seeds[0])]
    ranks=[]
    for k in range(11):
        assert len({Fraction(*pair) for pair in q})==1<<k
        if k in (1,2,3):
            # Modular full rank gives a rational lower bound on rank.
            deg={1:1,2:3,3:5}[k]
            exps=[(a,b,c,deg-a-b-c) for a,b,c in product(range(deg+1),repeat=3)
                  if a+b+c<=deg]
            mod=1000000007
            base={}
            for xyz in product(q[:deg+1],repeat=3):
                m=B
                for t in xyz:
                    m=mm(mm(m,diag(*t),mod),B,mod)
                row=[prod(pow(a,j,mod) for a,j in zip(m,e))%mod for e in exps]
                for i in range(len(row)):
                    if not row[i]:
                        continue
                    if i not in base:
                        inv=pow(row[i],-1,mod)
                        base[i]=[j*inv%mod for j in row]
                        break
                    row=[(x-row[i]*b)%mod for x,b in zip(row,base[i])]
            assert len(base)==len(exps)
            ranks.append([deg,len(base)])
        q=[apply(t,v0) for t in T for v0 in q]
    return ranks


def special_cases():
    # Pick the third digit that forces the projective infinity branch.
    m=P**3
    t=word(apply(side(special),(1,0),m),prefix+liftword(1,1),m)
    z=ratio(t,m)
    assert z%P**2==1
    before=calls['infinity']
    synth(z,3)
    assert calls['infinity']==before+1
    rng=Random(7265)
    for h in [3,4,5,6,11,19,32]:
        for _ in range(12):
            synth(rng.randrange(P**h),h)
    return z


if __name__=='__main__':
    assert __debug__
    z=special_cases()
    graph,checks=formulas()
    graphs=[graph_sum(n,[(i,(i+j)%n) for i in range(n) for j in (1,2)]) for n in range(5,11)]
    data=dict(seed_YX=seeds,first=sizes,lifts=[a[1] for a in liftdata],prefix=prefix,
              tables=checks,graph=graph,graphs=graphs,forced_infinity=z,calls=calls,
              sharpness=sharpness(),mixed=mixed(),
              exact_grid_ranks=exact_checks(),codebook_sha256=sha256(json.dumps(
                  [book,liftdata[0][0],liftdata[1][0]],sort_keys=True).encode()).hexdigest(),
              sources={f:sha256((ROOT/'experiments'/f).read_bytes()).hexdigest()
                       for f in ['positive_four.py','signed_chains.py','square_feedback.py']})
    print(graph, data['exact_grid_ranks'],calls)
    (ROOT/'results/positive_four.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
