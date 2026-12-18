"""Exact stationary resets, direct physical sums and matching responses."""
from itertools import product, permutations
from hashlib import sha256
from pathlib import Path
from math import prod, gcd
import json
import numpy as np
from closed_reads import labels, gate, transfer, determinants, raw, MOD, channel, residue
from cycle_pins import cycles

ROOT = Path(__file__).resolve().parents[1]
U, V, D, E, F = (1,56), (3,50), (8,56), (21,56), (53,11)
G = (63,25)
B, C = (63,25), (44,48)


def indicator(m,y,z):
    w = [(m>>j)&1 for j in range(12)]+[y]
    for h,(b,c) in enumerate((U,D)):
        u = w[6*h:]
        for j,k in enumerate((2,4,5,0,3,1)):
            if not u[j] and u[j+1]==(b>>j&1) and (z if h and j==2 else u[k])==(c>>j&1):
                return 0
    return 1


def witnesses():
    tree = [(0,1,176),(0,2,170),(0,3,164),(0,4,132),(1,5,132),(1,6,132),
            (6,7,1540),(6,8,1540),(6,9,1156),(6,10,132),(9,11,132)]
    for i,j,m in tree:
        assert not (m & ((1<<i)|(1<<j)))
        a,b,c,d = [indicator(m+(x<<i)+(v<<j),1,1) for x,v in product(range(2),repeat=2)]
        assert abs(a*d-b*c)==1
    for j,m in [(0,276),(11,388),(8,2180)]:
        assert not (m>>j&1)
        for x,y,z in product(range(2),repeat=3):
            assert indicator(m+(x<<j),y,z) == (True if j==0 else x or (y if j==11 else z))
    for x,y,z in product(range(2),repeat=3):
        assert indicator(260+(x<<11),y,z)==1
    assert sum(indicator(m,m&1,m>>11) for m in range(4096))==969
    return tree


def get_catalogue():
    A = np.array([gate(*k) for k in labels],dtype=np.int64)
    ids = np.flatnonzero(determinants(A))
    T = transfer(A[ids],True)
    H = T[:,:2,:2]+T[:,2:,2:]
    caps = np.flatnonzero(H[:,0,0]*H[:,1,1]==H[:,0,1]*H[:,1,0])
    K = T.reshape(-1,2,2,2,2).transpose(0,1,3,2,4)
    # Entries of T <=32, primitive components <=64, so all products fit.
    assert abs(T).max()<=32 and len(ids)==1602 and len(caps)==40
    options = []
    for i,j in product(caps,repeat=2):
        x = H[i,0]//gcd(*H[i,0])
        y = H[j,:,0]//gcd(*H[j,:,0])
        Q = x@K@y
        ok = np.flatnonzero(Q[:,0,0]*Q[:,1,1]==Q[:,0,1]*Q[:,1,0])
        if len(ok):
            options.append([labels[ids[i]],labels[ids[j]],[labels[ids[p]] for p in ok]])
    assert sum(len(o[2]) for o in options)==4608
    return dict(caps=[[labels[ids[i]],H[i].tolist()] for i in caps],
                split=options,triples=sum(len(o[2]) for o in options),
                same=sum(len(o[2]) for o in options if o[0]==o[1]),
                examples={str(k):dict(det=int(determinants(A)[labels.index(k)]),
                          T=transfer(A[[labels.index(k)]],True)[0].tolist())
                          for k in [U,V,D,E,F,G,B,C]})


def P(k):
    return transfer(np.array([gate(*k)],dtype=np.int64),True)[0].astype(object)


def factors(cap):
    T = P(cap[0]) if len(cap)==1 else P(cap[0])@P(cap[1])
    H = T[:2,:2]+T[2:,2:]
    y = H[:,0]//gcd(*H[:,0])
    x = H[0]//y[0]
    assert np.array_equal(H,np.outer(y,x))
    return y,x


def closed(tau,pi,starts,live,packets,t,z):
    n = len(tau)
    rows = []
    succ = []
    active = []
    cols = []
    offsets = []
    for cap,k in zip(starts,live):
        i = len(rows)
        offsets.append(i)
        rows.extend([*cap,k])
        succ.extend(list(range(i+1,len(rows)))+[None])
        # one cap uses its own local variable, two read each other.
        cols.extend([i] if len(cap)==1 else [i+1,i])
        active.append(i+len(cap))
        cols.append(None)
    N = len(rows)
    W = [[0]*N for _ in rows]
    for i,c in enumerate(cols):
        if c is not None:
            W[i][c] = 1
    for i,r in enumerate(active):
        succ[r] = offsets[tau[i]]
    T = channel(8,t,z)
    for indices in packets:
        for a,i in enumerate(indices):
            for b,j in enumerate(indices):
                W[active[i]][active[pi[j]]] = residue(T[a][b],MOD)
    physical = raw(succ,W,[gate(*k) for k in rows])
    A = [factors(c) for c in starts]
    Q = [A[i][1]@P(k).reshape(2,2,2,2).transpose(0,2,1,3)@A[tau[i]][0]
         for i,k in enumerate(live)]
    def val(i,x,y):
        return Q[i][0,y]+x*(Q[i][1,y]-Q[i][0,y])
    dense = sum(prod(val(i,sum(W[active[i]][active[j]]*word[j] for j in range(n)),word[i])
                     for i in range(n)) for word in product((0,1),repeat=n))%MOD
    assert physical==dense
    if t==0:
        answer = 1
        for cycle in cycles(pi):
            X = np.eye(2,dtype=object)
            for i in cycle:
                X = X@Q[i].T
            answer *= X.trace()
        assert answer%MOD==physical
    split = all(q[0,0]*q[1,1]==q[0,1]*q[1,0] for q in Q)
    if split:
        Y = [q[:,0]//gcd(*q[:,0]) for q in Q]
        X = [q[0]//y[0] for q,y in zip(Q,Y)]
        result = 1
        for indices in packets:
            part = 0
            for word in product((0,1),repeat=len(indices)):
                a = 1
                for i in indices:
                    f = sum(W[active[i]][active[pi[j]]]*x for j,x in zip(indices,word))
                    a *= Y[i][0]+(Y[i][1]-Y[i][0])*f
                part += a*prod(X[pi[j]][x] for j,x in zip(indices,word))
            result = result*part%MOD
        assert result==physical
    return dict(tau=tau,pi=pi,starts=starts,live=live,packets=packets,T=t+16*z,
                Q=[q.tolist() for q in Q],split=split,answer=physical,assignments=1<<N)


def partial(tau,pi,broken,t,z):
    n=len(tau)
    labels0 = [G if i in broken else U for i in range(n)]
    live = [D,E,G,F][:n]
    succ = [j for i in range(n) for j in (2*i+1,2*tau[i])]
    W = [[0]*(2*n) for _ in succ]
    for i in range(n):
        W[2*i][2*i]=1
    kernels = channel(8,t,z)
    packets=list(cycles(pi))
    groups={j:r for r,C0 in enumerate(packets) for j in C0}
    for R in packets:
        for a,i in enumerate(R):
            for b,j in enumerate(R):
                W[2*i+1][2*pi[j]+1] = residue(kernels[a][b],MOD)
    expected=raw(succ,W,[gate(*k) for pair in zip(labels0,live) for k in pair])
    # Edges between whole-cycle packets. Cut each edge outside a spanning forest.
    edges=[(groups[tau.index(i)],groups[i]) for i in broken]
    forest=[[] for _ in packets]
    parent=list(range(len(packets)))
    cut=[]
    def root(x):
        while x!=parent[x]:
            x=parent[x]
        return x
    for i,(a,b) in zip(broken,edges):
        if root(a)==root(b):
            cut.append(i)
        else:
            parent[root(a)] = root(b)
            forest[a].append((b,i))
            forest[b].append((a,i))
    def entry(r,word):
        ids=packets[r]
        def vw(i):
            if i not in broken:
                return factors((U,))
            T=P(G)
            H=T[:2,:2]+T[2:,2:]
            return H[:,word[i]],np.eye(2,dtype=object)[word[i]]
        vals={i:vw(i)[1]@P(live[i]).reshape(2,2,2,2).transpose(0,2,1,3)@vw(tau[i])[0] for i in ids}
        total=0
        for bits in product((0,1),repeat=len(ids)):
            v=1
            for i,x in zip(ids,bits):
                read=sum(W[2*i+1][2*j+1]*b for j,b in zip(ids,bits))
                v*=vals[i][0,x]+(vals[i][1,x]-vals[i][0,x])*read
            total+=v
        return total%MOD
    def message(r,prev,word):
        children=[(a,i) for a,i in forest[r] if a!=prev]
        total=0
        for bits in product((0,1),repeat=len(children)):
            here=dict(word)
            here.update((i,x) for (_,i),x in zip(children,bits))
            total+=entry(r,here)*prod(message(a,r,here) for a,i in children)
        return total%MOD
    answer=1
    for r in range(len(packets)):
        if root(r)!=r:
            continue
        choices=[i for i in cut if root(groups[i])==r]
        answer=answer*sum(message(r,-1,dict(zip(choices,bits)))
                          for bits in product((0,1),repeat=len(choices)))%MOD
    assert answer==expected
    return dict(tau=tau,pi=pi,broken=broken,T=t+16*z,edges=edges,cut=cut,answer=answer)


if __name__=='__main__':
    assert __debug__
    out = get_catalogue()
    out['tree']=witnesses()
    tests = []
    for tau in permutations(range(2)):
        for pi in permutations(range(2)):
            for starts,live in [([(U,)]*2,[D,E]), ([(V,)]*2,[F,F]),
                                ([(U,),(V,)],[E,G]), ([(B,C)]*2,[D,G])]:
                for t,z in [(0,0),(1,1),(3,-1)]:
                    r = closed(tau,pi,starts,live,[[0,1]],t,z)
                    if live==[D,E] and not t:
                        assert r['answer']==(868224 if pi[0]==0 else 878352)
                    tests.append(r)
    for tau in [[0,1,2,3],[1,0,3,2],[1,2,3,0]]:
        for live in [[D,E,D,E],[G,F,D,E],[D]*4]:
            for t,z in [(0,0),(1,1),(3,-1)]:
                r = closed(tau,[2,3,1,0],[(U,)]*4,live,[[0,3],[1,2]],t,z)
                if not t and live==[D]*4:
                    assert r['answer']==969**4
                tests.append(r)
    out['checks']=tests
    out['partial']=[partial([1,2,3,0],pi,b,t,z)
                    for pi in ([0,1,2,3],[1,0,3,2],[1,2,3,0])
                    for b in ([0],[1,2,3],[0,1,2,3]) for t,z in [(0,0),(1,1),(3,-1)]]
    out['hashes']={k:sha256((ROOT/'experiments'/(k+'.py')).read_bytes()).hexdigest()
                   for k in ['reset_cells','closed_reads','ring_response','cycle_pins','joint_scalar']}
    print(len(out['caps']),len(out['split']),out['triples'],out['same'],len(tests),
          sum(r['split'] for r in tests),sum(r['assignments'] for r in tests))
    (ROOT/'results/reset_cells.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
