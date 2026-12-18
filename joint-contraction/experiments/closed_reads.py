"""Exact exhaustive pair search and physical closed-read tests. Python + NumPy."""
from pathlib import Path
from itertools import product, permutations, combinations
from hashlib import sha256
import json
from math import prod
import numpy as np
from ring_response import gate, change, rank, raw, MOD
from joint_scalar import channel, residue
from cycle_pins import cycles

ROOT=Path(__file__).resolve().parents[1]
labels=[(b,c) for b,c in product(range(64),repeat=2) if c&4==0]
L,R,B=1965,25,251
h=np.array([0,-2,1,1],dtype=np.int64)


def determinants(A):
    y=np.zeros(len(A),dtype=np.int64)
    for p in permutations(range(4)):
        sign=(-1)**sum(x>v for j,x in enumerate(p) for v in p[j+1:])
        y+=sign*np.prod(A[:,range(4),p],axis=1)
    return y


def reverse_certificate(T,full):
    def det(A):
        return A[...,0,0]*A[...,1,1]-A[...,0,1]*A[...,1,0]
    X=T[full].reshape(-1,2,2,2,2)
    assert all(rank(r[:2].tolist())==2 for r in T[full])
    ranks=[rank(r.tolist()) for r in T[full]]
    assert ranks.count(3)==1586 and ranks.count(2)==16
    A,B=X[:,:,:,0,:],X[:,:,:,1,:]
    assert (B[:,:,:,0]==B[:,:,:,1]).all() and (B>0).all()
    assert (det(B[:,:,:,0])!=0).all()
    d,e=det(A),det(A+B)-det(A)
    assert (det(A+2*B)==d+2*e).all()
    assert (d!=0).any(axis=1).all()
    independent=(d[:,0]*e[:,1]!=d[:,1]*e[:,0])
    assert (d[~independent]*e[~independent]>=0).all()
    # Input-zero slice full rank settles the rank-three one-shortcut case.
    # Other cases have 16 rows indexed by reader export, exporter input, and X.
    U=X.transpose(0,3,1,2,4)
    histogram={}
    for b,r in enumerate(ranks):
        if r!=2:
            continue
        P=np.einsum('blwyx,wars->blaxrys',U,U[b]).reshape(len(U),16,4)
        assert np.array_equal(P[:,:4],np.einsum('bwyx,rws->bxrys',
                              X[:,:,:,0,:],X[b,0]).reshape(len(U),4,4))
        missing=np.arange(len(P))
        for inds in combinations(range(16),4):
            nonzero=determinants(P[missing][:,inds])!=0
            if nonzero.any():
                key=str(inds)
                histogram[key]=histogram.get(key,0)+int(nonzero.sum())
            missing=missing[~nonzero]
            if not len(missing):
                break
        assert not len(missing)
    return dict(independent=int(independent.sum()),same_sign=int((~independent).sum()),
                one_shortcut_minors=histogram,
                rank3=ranks.count(3),rank2=ranks.count(2),input_zero_rank2=len(X))


def transfer(V,rev):
    # At the open row index use its physical input instead of the demand bit.
    W=V.reshape(-1,2,2,2,2).copy()
    W[:,:,1]+=W[:,:,0]
    axes=(0,2,3,1,4) if rev else (0,1,3,2,4)
    return W.transpose(axes).reshape(-1,4,4)


def search(T,full):
    D=T[:,::2]-T[:,1::2]
    C=T.reshape(-1,4,2,2).sum(3)
    count=0
    pairs=[]
    split=[]
    for i in range(0,len(T),64):
        a,b=np.nonzero((D[i:i+64,None]@C[None]==0).all((2,3)))
        count+=len(a)
        for x,y in zip(a+i,b):
            if not (full[x] and full[y]):
                continue
            pairs.append([int(x),int(y)])
            P=(T[x]@T[y]).reshape(2,2,2,2).transpose(0,2,1,3).reshape(4,4)
            U=np.array([change(r) for r in P])
            assert not U[:,2].any() and U[:,3].any()
            if all(a*d==b*c for a,b,c,d in U[:,[0,3]].T):
                split.append([int(x),int(y)])
    return dict(triangular=count,both_full=pairs,split=split)


def all_codes():
    V=np.array([gate(*k) for k in labels],dtype=np.int64)
    assert np.max(V)<=16
    det=determinants(V)
    full=det!=0
    assert int(full.sum())==1602
    assert np.array_equal(det,determinants(transfer(V,False)))
    T=transfer(V,True)
    F=search(transfer(V,False),full)
    G=search(T,full)
    assert F['triangular']==1946 and not F['both_full']
    assert G['triangular']==1406 and len(G['both_full'])==130 and len(G['split'])==10
    D=T[:,::2]-T[:,1::2]
    start=[int(i) for i in np.flatnonzero(full) if any(np.array_equal(D[i],np.stack([x*h]*2)) for x in (1,-1))]
    middle=[int(i) for i in np.flatnonzero(full) if any(np.array_equal(h@T[i],x*h) for x in (1,-1))]
    end=[int(i) for i in np.flatnonzero(full) if any(np.array_equal(h@T[i],[x,-x,0,0]) for x in (1,-1))]
    assert sorted(map(tuple,G['both_full']))==sorted(product(start,end))
    assert (len(start),len(middle),len(end))==(13,15,10)
    assert all(set(a).isdisjoint(b) for a,b in ((start,middle),(start,end),(middle,end)))
    parts=[D[L,:,2*k:2*k+2]@T[R,2*k:2*k+2].reshape(2,2,2).sum(2) for k in (0,1)]
    assert (parts[0]==[[-24,-44]]*2).all() and (parts[0]+parts[1]==0).all()
    return T.astype(object),dict(full_rank=int(full.sum()),equal_determinants=len(det),
                 reverse_certificate=reverse_certificate(T,full),
                 forward=F,reverse=G,start=start,middle=middle,end=end,
                 start_labels=[labels[i] for i in start],middle_labels=[labels[i] for i in middle],
                 end_labels=[labels[i] for i in end],opposite=[p.tolist() for p in parts],
                 examples=[dict(code=i,bc=labels[i],V=V[i].tolist(),det=int(det[i]),T=T[i].tolist())
                           for i in (L,B,R)])


def joined(T,word):
    X=np.eye(4,dtype=object)
    for j in word:
        X=X@T[j]
    U=[[change(X[2*a:2*a+2,2*z:2*z+2].reshape(4)) for z in (0,1)] for a in (0,1)]
    assert all(u[2]==0 for row in U for u in row)
    return U


def expand(words,tau,W):
    first=[];last=[];order=[];back=[];V=[]
    for word in words:
        i=len(order)
        first.append(i)
        last.append(i+len(word)-1)
        order.extend(range(i+1,i+len(word)+1))
        back.extend(range(i-1,i+len(word)-1))
        V.extend(gate(*labels[t]) for t in word)
    M=[[0]*len(order) for _ in order]
    for i,j in enumerate(back):
        if i not in first:
            M[i][j]=1
    for i,j in enumerate(tau):
        order[last[i]]=first[j]
        for k,v in enumerate(W[i]):
            M[first[i]][last[k]]=v
    return raw(order,M,V)


def batch_sum(tables,tau,W,batches,cross):
    C=list(cycles(tau))
    total=0
    for phases in product((0,1),repeat=len(C)):
        s={i:t for o,t in zip(C,phases) for i in o}
        for fixed in product((0,1),repeat=len(cross)):
            val=1
            for batch in batches:
                g=0
                free=sorted(set(batch)-set(cross))
                for u in product((0,1),repeat=len(free)):
                    z=dict(zip(cross,fixed))
                    z.update(zip(free,u))
                    x=1
                    for i in batch:
                        assert all(not w or j in z for j,w in enumerate(W[i]))
                        f=sum(W[i][j]*v for j,v in z.items())
                        a,b=[t[z[i]][3*s[i]] for t in tables[i]]
                        x=x*(a+(b-a)*f)%MOD
                    g+=x
                val=val*g%MOD
            total+=val
    return total%MOD


def audit(T,info):
    pair=joined(T,[L,R])
    assert pair==[[[203,58,0,-1],[392,196,0,0]],[[290,83,0,-1],[560,280,0,0]]]
    long=[L]+info['middle']*8+[R]
    U=joined(T,long)
    cases=[]
    for words,tau in [([[L,R]]*3,[1,2,0]),
                      ([[197,B,R],[L,550,1209],[727,184],[1165,1427]],[2,3,0,1])]:
        n=len(words)
        J=[joined(T,x) for x in words]
        for t,k in [(0,0),(1,0),(1,1),(3,-1)]:
            kernel=channel(8,t,k)
            W=[[0]*n for _ in range(n)]
            if n==3:
                packets=[([0,1,2],[2,0,1])]
                batches=[range(n)]
                cross=[]
            else:
                packets=[([0],[1]),([2],[3]),([1,3],[2,0])]
                batches=[(0,1),(2,3)]
                cross=[0,2]
            for rows,cols in packets:
                for i,x in enumerate(rows):
                    for j,y in enumerate(cols):
                        W[x][y]=residue(kernel[2*i][2*j],MOD)
            actual=expand(words,tau,W)
            pred=batch_sum(J,tau,W,batches,cross)
            assert actual==pred
            if n==3 and (t,k)==(0,0):
                assert actual==763**3-1
            cases.append(dict(t=t,k=k,words=words,tau=tau,packets=packets,total=actual))
    return dict(pair=pair,long_length=len(long),long_table=U,checks=cases)


def patch_tests():
    # Unit certificates for the two path-cut edges and square with one terminal.
    def edge(x,a,b):
        return int(not a or x==b)
    paths=squares=0
    for b in product(range(2),repeat=4):
        path=[]
        for a,d in product(range(2),repeat=2):
            path.append([edge(x,a,b[0])*edge(x,0,b[1])*edge(y,0,b[2])*edge(y,d,b[3])
                         for x,y in product(range(2),repeat=2)])
        assert abs(int(determinants(np.array([path]))[0]))==1
        paths+=1
        # Two possible settings of the side legs on the opposite path of the square.
        rows=[]
        for x in range(2):
            rows.append([(-1)**(a+d)*edge(x,a,b[0])*edge(y,a,b[1])*edge(y,d,b[2])*edge(x,d,b[3])
                         for y,a,d in [(0,0,0),(b[1],1,0)]])
        assert abs(rows[0][0]*rows[1][1]-rows[0][1]*rows[1][0])==1
        squares+=1
    return dict(path=paths,square=squares)


def bundles(T):
    # Empty middle replaced by one full site. Sum the actual matching permutation.
    def block(i,a,z):
        return T[i,2*a:2*a+2,2*z:2*z+2]
    records=[]
    for k in (1,2,3,4):
        words=list(product((0,1),repeat=k))
        left={}
        right={}
        for u,w in product(words,repeat=2):
            A=C=np.eye(2,dtype=object)
            for i in range(k):
                A=A@block(L,u[i],w[i])
                C=C@block(R,w[i],u[i])
            left[u,w]=A
            right[u,w]=C
        for pi in permutations(range(k)):
            for swap in [False,True]:
                rows=[]
                for a,z,u,v in product(range(2),range(2),words,words):
                    X=block(B,a,z)
                    matrix=sum((right[v,tuple(w[j] for j in pi)]@X@left[u,w] if swap else
                                left[u,w]@X@right[v,tuple(w[j] for j in pi)]) for w in words)
                    rows.append(matrix.reshape(4).tolist())
                    if rank(rows)==4:
                        break
                assert rank(rows)==4
                records.append(dict(k=k,pi=pi,readers_first=swap,checked_rows=len(rows)))
    return records


if __name__=='__main__':
    T,info=all_codes()
    out=dict(search=info,arithmetic=audit(T,info),open_ports=patch_tests(),bundles=bundles(T))
    files=[Path(__file__)]+[ROOT/'experiments'/f'{name}.py' for name in
                           ('ring_response','joint_scalar','cycle_pins','one_switch')]
    out['sources']={p.name:sha256(p.read_bytes()).hexdigest() for p in files}
    (ROOT/'results/closed_reads.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(len(info['reverse']['both_full']),len(info['reverse']['split']),
          out['arithmetic']['long_length'],len(out['arithmetic']['checks']),out['open_ports'])
