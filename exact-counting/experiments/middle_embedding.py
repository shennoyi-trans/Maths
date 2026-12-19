"""Rejected copy construction. The slack matrix can be singular. See monotone_middle.py."""
from collections import Counter
from signed_central import determinant

# Fano minus one line, where the missing line has labels 1,2,3.
CELL=[(1,4,5),(1,6,7),(2,4,6),(2,5,7),(3,4,7),(3,5,6)]


def bits(x,c):
    return [((x>>(abs(i)-1))&1)^(i<0) for i in c]


def valid(x,C):
    return all(0<sum(bits(x,c))<3 for c in C)


def base_cells():
    assert Counter(x&7 for x in range(128) if valid(x,CELL))=={0:5,7:5}
    # For every a,b,c use z=not(a or b) and allow c OR (not z).
    gates=[(1,2,4),(-1,-4,5),(-2,-4,5),(-4,3,5)]
    for x in range(8):
        matches=[z for z in range(2) if valid(x+8*z,gates)]
        assert matches==([int(x&3==0)] if x else []),(x,matches)
    return gates


def compile_cubic(source):
    """Use one equality cell per terminal linked by a directed implication cycle."""
    n=len(source)
    rows=[]
    top=[]
    size=0
    def fresh(k):
        nonlocal size
        size+=k
        return list(range(size-k+1,size+1))
    def copy():
        v=fresh(7)
        rows.extend(tuple(v[i-1] for i in c) for c in CELL)
        return v[:3]
    zeros=[]
    def zero():
        if not zeros:
            a,b,c=fresh(3)
            top.append((a,b,c))
            zeros.extend([-a,-a,-b,-b,-c,-c])
        return zeros.pop()
    def terminals(k):
        L=[copy() for _ in range(k)]
        for i in range(k):
            rows.append((-L[i][0],L[(i+1)%k][1],zero()))
        return [u[2] for u in L]
    # Each input is used once or twice per original occurrence.
    demand=Counter(abs(a) for c in source for a in (c[0],c[0],c[1],c[1],c[2]))
    pools={v:terminals(k) for v,k in sorted(demand.items())}
    def take(v):
        return pools[abs(v)].pop()*(1 if v>0 else -1)
    for a,b,c in source:
        z=terminals(4)
        rows.extend([(take(a),take(b),z[0]),(-take(a),-z[1],zero()),
                     (-take(b),-z[2],zero()),(-z[3],take(c),zero())])
    assert not zeros
    assert len(top)==2*n and size==len(rows)+len(top)==69*n
    return rows,top


def analyze(rows,top):
    C=rows+top
    n=len(C)
    assert all(len(set(map(abs,c)))==3 for c in C)
    assert Counter(abs(i) for c in C for i in c)=={i:3 for i in range(1,n+1)}
    neg=Counter(-v for c in C for v in c if v<0)
    S=[[0]*n for _ in C]
    M=[[] for _ in C]
    for j,c in enumerate(C):
        for v in c:
            a=abs(v)
            m=(v<0)^(neg[a]>=2)
            S[j][a-1]=1-2*m
            if m:
                M[j].append(a-1)
    K=[[2*(i==j)+sum(S[i][a] for a in M[j]) for j in range(n)] for i in range(n)]
    t0=sum(neg[a] in (0,3) for a in range(1,n+1))
    return dict(N=n,U=len(top),pure=t0,d=n+t0-sum(2+len(m) for m in M[len(rows):]),
                det=determinant(K))


if __name__=='__main__':
    base_cells()
    result=analyze(*compile_cubic([(1,2,3)]*3))
    assert result['det']==0
    print(result)
