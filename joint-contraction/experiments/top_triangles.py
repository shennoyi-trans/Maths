"""Install cycles by complete-label orbits at minimum rounded height."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
import json

from balanced_label_audit import root

ROOT=Path(__file__).resolve().parents[1]


def tau(key):
    x,y,z=key
    return y[:-1]+(z[-1],), tuple(i^j for i,j in zip(x[:-1],y[:-1]))+(x[-1],),z[:-1]+(y[-1],)


def blocks(E,p,K):
    adj=[[] for _ in range(p)]
    for j in range(0,len(E),2):
        x,y=E[j][0],E[j+1][0]
        adj[x].append(y)
        adj[y].append(x)
    parent={}
    ids={}
    for x in range(p):
        if x in parent:
            continue
        todo=[x]
        parent[x]=None
        for y in todo:
            for z in adj[y]:
                if z not in parent:
                    parent[z]=y
                    todo.append(z)
        part=defaultdict(list)
        for y in reversed(todo):
            part[y].append(y)
            if len(part[y])>=K or y==x:
                assert len(part[y])<=3*K
                for z in part[y]:
                    ids[z]=y
            else:
                part[parent[y]].extend(part[y])
    return ids


def run(n,r,a,seed,K=0):
    rng=Random(seed)
    clauses,E,p,q=root(n,rng)
    M=len(E)
    L=1<<a
    d=L//2
    words=list(product(range(r),repeat=a))
    F=len(words)
    assert r&(r-1)==0
    group=blocks(E,p,K) if K else {i:i for i in range(p)}
    for trial in range(100):
        A=[rng.choice(words) for _ in range(p)]
        if K:
            A=[x[:-1]+A[group[i]][-1:] for i,x in enumerate(A)]
        B=[rng.choice(words) for _ in range(q)]
        pairs=[(A[x],B[y]) for x,y in E]
        loads=Counter(pairs)
        classes=defaultdict(list)
        internal=defaultdict(list)
        for j in range(q):
            assert E[2*j][1]==E[2*j+1][1]==j
            x,y=E[2*j][0],E[2*j+1][0]
            dest=internal if group[x]==group[y] else classes
            dest[A[x],A[y],B[j]].append(j)
        V2=F**2*sum(i*i for i in loads.values())-M*M
        m=sum(map(len,internal.values()))
        V3=F**3*sum(len(v)**2 for v in [*classes.values(),*internal.values()])-(q-m)**2-r*m*m
        factor=10*K if K else 2
        if factor*V2*F+V3<=6*factor*M*F**3:
            break
    assert factor*V2*F+V3<=6*factor*M*F**3
    H=((max(loads.values())+L-1)//L)*L
    assert H*F**2<=3*M
    # Allocate two-slot cells (row/column at x and x+d).
    slots=[]
    cells=defaultdict(list)
    layout=[]
    for typ in product([(i,j) for i in range(r) for j in range(i,r)],repeat=a):
        copies=1<<sum(i==j for i,j in typ)
        for _ in range(H//copies):
            offset=len(slots)
            for s in range(L):
                row=tuple(t[(s>>i)&1] for i,t in enumerate(typ))
                col=tuple(t[1-((s>>i)&1)] for i,t in enumerate(typ))
                layout.append((row,col))
                slots.append(None)
            for j in range(offset,offset+d):
                cells[tuple(sorted((layout[j],layout[j+d])))].append(j)
    assert len(slots)==H*F**2
    seen=set()
    triangles=0
    doubles=0
    remaining=[]
    def install(b,c):
        pos=cells[tuple(sorted((pairs[b],pairs[c])))].pop()
        if layout[pos]!=pairs[b]:
            b,c=c,b
        assert slots[pos] is None and slots[pos+d] is None
        slots[pos],slots[pos+d]=b,c
    for k in sorted(internal):
        x,y,z=k
        assert x[-1]==y[-1]
        h=x[:-1]+z[-1:],y[:-1]+z[-1:],z[:-1]+x[-1:]
        while internal[k] and internal[h] and (k!=h or len(internal[k])>=2):
            b,c=internal[k].pop(),internal[h].pop()
            install(2*b,2*c)
            install(2*b+1,2*c+1)
            doubles+=1
        remaining.extend(internal[k])
        internal[k].clear()
    for k in sorted(classes):
        if k in seen:
            continue
        orbit=[k,tau(k),tau(tau(k))]
        assert tau(orbit[2])==k
        seen.update(orbit)
        m=(len(classes[k])//3 if k==orbit[1] else min(len(classes[h]) for h in orbit))
        for _ in range(m):
            u,v,w=[classes[h].pop() for h in orbit]
            for i,j in [(u,v),(v,w),(w,u)]:
                install(2*i+1,2*j)
            triangles+=1
        for h in sorted(set(orbit)):
            remaining.extend(classes[h])
    assert q==3*triangles+2*doubles+len(remaining)
    spare=defaultdict(list)
    for i,x in enumerate(slots):
        if x is None:
            spare[layout[i]].append(i)
    for j in remaining:
        for b in (2*j,2*j+1):
            slots[spare[pairs[b]].pop()]=b
    assert sorted(x for x in slots if x is not None)==list(range(M))
    assert all(x is None or pairs[x]==layout[i] for i,x in enumerate(slots))
    for level in range(a):
        for side in (0,1):
            assert r*max(Counter(k[side][level] for k in pairs).values())<=3*M
    # Reconstruct components independently via the two column endpoints.
    # Each cell is a vertex in the multigraph.
    endpoint=[None]*M
    for j,x in enumerate(slots):
        if x is not None:
            endpoint[x]=j//L*d+j%d
    adj=defaultdict(list)
    for x,y in zip(endpoint[::2],endpoint[1::2]):
        adj[x].append(y)
        adj[y].append(x)
    cycles=Counter()
    seen=set()
    for x in adj:
        if x in seen:
            continue
        stack=[x]
        size=0
        closed=True
        while stack:
            v=stack.pop()
            if v in seen:
                continue
            seen.add(v)
            size+=1
            closed &= len(adj[v])==2
            stack.extend(adj[v])
        if closed:
            cycles[size]+=1
    assert cycles[3]>=triangles and cycles[2]>=doubles
    return dict(n=n,r=r,a=a,M=M,trial=trial,seed=seed,height=H,padded=len(slots),
                K=K,triangles=triangles,doubles=doubles,leftover=len(remaining),columns=q,
                actual_cycles=dict(sorted(cycles.items())),certified_bits=sum(cycles.values()),
                slot_digest=sha256(str(slots).encode()).hexdigest())


if __name__=='__main__':
    tests=[run(*cfg) for cfg in [(2048,2,2,41),(16384,2,2,41),(16384,2,3,51),(4096,4,1,71),
                               (16384,2,2,41,16),(16384,2,3,51,16)]]
    out=dict(status="finite complete-label inventory installation",tests=tests,
             sha256={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest()
                     for p in [Path(__file__).resolve(),ROOT/'experiments/balanced_label_audit.py']})
    print([(t['M'],t['triangles'],t['doubles'],t['certified_bits']) for t in tests])
    (ROOT/'results/top_triangles.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
