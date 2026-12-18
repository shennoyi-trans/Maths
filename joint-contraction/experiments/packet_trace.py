"""Exact dense packet trace on matching cycles after stationary contraction."""
from itertools import product
from hashlib import sha256
import json
from closed_reads import ROOT, MOD, channel, residue
from cycle_pins import cycles
from long_reads import middle, A, recurrence


def packing(pi,L,s,words):
    assert s>=2*L and sorted(pi)==list(range(len(pi)))
    n=len(pi)
    short=[]
    segments=[]
    schedule=[]
    for cycle in cycles(pi):
        if len(cycle)<L:
            short.append(cycle)
            continue
        chain=[]
        for i in range(0,len(cycle),s):
            seg=cycle[i:i+s]
            segments.append(seg)
            end=len(seg) if len(cycle)<=s else len(seg)-1
            chain.extend(seg[j:min(j+L,end)] for j in range(0,end,L))
            if end<len(seg):
                chain.append(seg[-1:])
        schedule.append(chain)
    packs=[]
    for cycle in short:
        if not packs or len(packs[-1])+len(cycle)>L:
            packs.append([])
        packs[-1].extend(cycle)
    segments+=packs
    load=[0]*len(words)
    labels=[None]*n
    for seg in segments:
        j=min(range(len(load)),key=load.__getitem__)
        load[j]+=len(seg)
        for i in seg:
            labels[i]=words[j]
    assert max(load)<=n/len(words)+s
    assert sorted(i for p in packs+[p for chain in schedule for p in chain] for i in p)==list(range(n))
    return packs,schedule,labels


def evaluate(pi,F,L,s,words,t,k):
    packs,schedule,labels=packing(pi,L,s,words)
    n=len(pi)
    kernel=channel(L,t,k)
    W=[[0]*n for i in pi]
    mixed=0
    def packet(rows,path):
        nonlocal mixed
        slots=list(range(len(rows)))
        assert len(rows)<=L
        for i in rows:
            if labels[i]!=labels[pi[i]]:
                assert len(rows)==1
                slots=[sum((x>y)<<j for j,(x,y) in enumerate(zip(labels[i],labels[pi[i]])))]
                mixed+=1
        for i,x in zip(rows,slots):
            for j,y in zip(rows,slots):
                W[i][pi[j]]=residue(kernel[x][y],MOD)
        Z=[[0,0],[0,0]]
        for vals in product(range(2),repeat=len(rows)):
            z=dict(zip(map(pi.__getitem__,rows),vals))
            for b in (range(2) if path else [0]):
                if path and rows[0] in z and z[rows[0]]!=b:
                    continue
                acc=1
                for i in rows:
                    x=b if path and i==rows[0] else z[i]
                    f=sum(W[i][j]*v for j,v in z.items())
                    acc=acc*(F[i][0][x]+f*(F[i][1][x]-F[i][0][x]))%MOD
                y=vals[-1] if path else 0
                Z[b][y]=(Z[b][y]+acc)%MOD
        return Z
    ans=1
    for pack in packs:
        ans=ans*packet(pack,False)[0][0]%MOD
    for chain in schedule:
        P=[[1,0],[0,1]]
        for rows in chain:
            Q=packet(rows,True)
            P=[[sum(P[i][b]*Q[b][j] for b in range(2))%MOD for j in range(2)] for i in range(2)]
        ans=ans*(P[0][0]+P[1][1])%MOD
    return ans,W,mixed


def brute(F,W):
    total=0
    for z in product(range(2),repeat=len(W)):
        val=1
        for i,T in enumerate(F):
            f=sum(a*b for a,b in zip(W[i],z))
            val=val*(T[0][z[i]]+f*(T[1][z[i]]-T[0][z[i]]))%MOD
        total+=val
    return total%MOD


if __name__=='__main__':
    tests=[]
    for lengths in [[1,2,3,2],[4,5],[9,1,2],[5,8],[13],[4],[11,3]]:
        pi=[]
        for m in lengths:
            a=len(pi)
            pi+=list(range(a+1,a+m))+[a]
        F=[]
        for i in range(len(pi)):
            g,h,c=recurrence(i)
            F.append([[g+c,2*g],[h+c,2*h]] if i%2 else middle(A).tolist())
        for t,k in [(0,0),(1,1),(3,-1)]:
            ans,W,mixed=evaluate(pi,F,4,8,list(product(range(2),repeat=2)),t,k)
            assert ans==brute(F,W)
            tests.append(dict(lengths=lengths,t=t,k=k,mixed=mixed,total=ans))
    assert any(r['mixed'] for r in tests)
    modules=['packet_trace','long_reads','closed_reads','cycle_pins','joint_scalar','ring_response','one_switch']
    out=dict(tests=tests,hashes={x:sha256((ROOT/'experiments'/(x+'.py')).read_bytes()).hexdigest() for x in modules})
    (ROOT/'results/packet_trace.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(len(tests),sum(r['mixed']>0 for r in tests))
