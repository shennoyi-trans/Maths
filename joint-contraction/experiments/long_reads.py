"""Two exact scalar contractions with genuine long reads. Python + NumPy."""
from itertools import product
from hashlib import sha256
import json
import numpy as np
from closed_reads import gate, transfer, determinants, change, ROOT, raw, MOD, channel, residue

X=((0,0),(23,1))
Y=((0,24),(25,0))
B=((36,0),(8,17))
C=((11,26),(38,11))
A=(63,25)
D=(6,9)
R=(8,56)


def site(k):
    V=np.array([gate(*k)],dtype=np.int64)
    assert determinants(V)[0]
    return transfer(V,True)[0].astype(object)


def cap(keys):
    T=site(keys[0])@site(keys[1])
    return T[:2,:2]+T[2:,2:]


def outer(first,Z):
    terms=[]
    for w in range(2):
        P=site(first)[:,2*w:2*w+2]@Z@site(R)[2*w:2*w+2]
        terms.append(np.array([change(x) for x in
            P.reshape(2,2,2,2).transpose(0,2,1,3).reshape(4,4)],dtype=object))
    T=sum(terms)
    return dict(terms=[x[:,2].tolist() for x in terms],table=T.tolist())


def middle(k):
    H=site(k).reshape(2,2,2,2).transpose(0,2,1,3)
    return np.array([32,37],dtype=object)@H@np.array([69,76],dtype=object)


def physical(tiles,W):
    # Each tile has a repetition count or a nonempty tuple of middle labels.
    nodes=[]
    internal=[]
    reads=[]
    exports=[]
    for key in tiles:
        start=len(nodes)
        reads.append(start)
        outer_port=len(exports)
        nodes.append(A if isinstance(key,int) else D)
        blocks=[X]+[Y]*key if isinstance(key,int) else [w for label in key for w in (B,label,C)]
        for part in blocks:
            i=len(nodes)
            if isinstance(part[0],int):
                reads.append(i)
                exports.append(i)
                nodes.append(part)
            else:
                internal.extend([(i,i+1),(i+1,i)])
                nodes.extend(part)
        internal.append((len(nodes),start))
        exports.insert(outer_port,len(nodes))
        nodes.append(R)
    n=len(nodes)
    F=[[0]*n for _ in range(n)]
    assert len(exports)==len(reads)==len(W)
    assert sorted(reads+[a for a,b in internal])==list(range(n))
    assert sorted(exports+[b for a,b in internal])==list(range(n))
    for a,b in internal:
        F[a][b]=1
    for i,a in enumerate(reads):
        for j,b in enumerate(exports):
            F[a][b]=W[i][j]
    return raw(list(range(1,n))+[0],F,[gate(*k) for k in nodes])


def recurrence(n):
    a,b=(219950,326780,-999),(222494384,330559280,-1012320)
    for _ in range(n):
        a,b=b,tuple(1011*x+568*y for x,y in zip(b,a))
    return a


def reduced(tiles,W):
    total=0
    for phase in [0,1]:
        factors=[]
        for key in tiles:
            g,h,k=recurrence(key) if isinstance(key,int) else (53320,83328,-195)
            factors.append([[g,2*g],[h,2*h]] if phase==0 else [[k,0],[k,0]])
            if not isinstance(key,int):
                factors.extend(middle(label).tolist() for label in key)
        scale=199**sum(len(x)-1 for x in tiles if not isinstance(x,int))
        for z in product(range(2),repeat=len(W)):
            term=scale
            for i,T in enumerate(factors):
                v=sum(a*b for a,b in zip(W[i],z))
                term=term*(T[0][z[i]]+v*(T[1][z[i]]-T[0][z[i]]))%MOD
            total+=term
    return total%MOD


def check():
    U,V=cap(X),cap(Y)
    assert U.tolist()==[[399,534],[547,719]]
    assert V.tolist()==[[467,618],[412,544]]
    assert (V@V==1011*V+568*np.eye(2,dtype=object)).all()
    assert cap(B).tolist()==np.outer([13,18],[32,37]).tolist()
    assert cap(C).tolist()==np.outer([69,76],[7,6]).tolist()
    tables=[outer(A,U),outer(A,U@V),outer(D,np.outer([13,18],[7,6]))]
    for rec,(a,b,c) in zip(tables,[recurrence(0),recurrence(1),(53320,83328,-195)]):
        assert [row[::2]+[row[3]] for row in rec['table']]==[
            [a,0,c],[2*a,0,0],[b,0,c],[2*b,0,0]]
        assert all(rec['terms'][0])
    Z=U.copy()
    for i in range(101):
        T=outer(A,Z)['table']
        a,b,c=recurrence(i)
        assert [row[0] for row in T]==[a,2*a,b,2*b]
        assert [row[3] for row in T]==[c,0,c,0]
        assert not any(row[2] for row in T)
        Z=Z@V
    runs=[]
    for tiles in [[0,1],[(A,),0],[(A,),((4,25),)],[(A,(4,25))]]:
        n=sum(1 if isinstance(x,int) else len(x)+1 for x in tiles)
        for t,k in [(0,0),(1,1),(3,-1)]:
            kernel=channel(8,t,k)
            W=[[residue(kernel[2*i][2*((j+1)%n)],MOD) for j in range(n)] for i in range(n)]
            if t:
                assert all(v for row in W for v in row)
            ans=physical(tiles,W)
            assert ans==reduced(tiles,W)
            if tiles==[0,1] and t==0:
                assert ans==(873510*883612944+999*1012320)%MOD
            runs.append(dict(tiles=tiles,t=t,k=k,W=W,total=ans))
    paths=['long_reads','closed_reads','ring_response','cycle_pins','joint_scalar','one_switch']
    out=dict(tables=tables,recurrence_100=recurrence(100),open=middle(A).tolist(),runs=runs,
             determinants={str(k):int(determinants(np.array([gate(*k)]))[0]) for k in
                           sorted(set(X+Y+B+C+(A,D,R,(4,25))))},
             hashes={k:sha256((ROOT/'experiments'/(k+'.py')).read_bytes()).hexdigest() for k in paths})
    (ROOT/'results/long_reads.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(len(runs),out['open'],runs[0]['total'])


if __name__=='__main__':
    check()
