"""One specified bit of the actual marked switch coefficient. Python 3.10+."""
from itertools import permutations, product
from hashlib import sha256
import json
from pathlib import Path
from two_track_band import transform, matrices, ROOT, add, mul

PAD = (1, 2, 6, 5, 3, 7, 0, 4)
TURN = '1111110111'
PHASE = '1100'
# t=1+X modulo X^3+X+1, in low-to-high binary coordinates.
T = (1, 3, 5, 4, 7, 2, 6)


def fm(x, y):
    v = 0
    while y:
        if y & 1:
            v ^= x
        y >>= 1
        x = (x << 1) ^ (11 if x & 4 else 0)
    return v


def nested(word):
    q = []
    for i, ch in enumerate(word):
        q.insert(0 if ch == '1' else len(q), i)
    return tuple(q)


def paths(q, closed=False):
    # integer counts by the two boundary pairs and degree
    n = len(q)
    out = [[0]*(n+1) for _ in range(16)]
    for S in range(1 << n):
        first = {}
        x = 0
        for i in range(n):
            if S >> i & 1:
                first[i] = x
                x ^= 1
        if closed and x:
            continue
        for init in (0, 2):
            y = init >> 1
            for i in q:
                if i in first:
                    if first[i] != y:
                        break
                    y ^= 1
            else:
                k = 4*init + x + 2*y
                out[k][len(first)] += 1
                out[15-k][len(first)] += 1
    return out


def table(a, b, c):
    return [a,0,0,c, 0,b,0,0, 0,0,b,0, c,0,0,a]


def at_t(P):
    s = 0
    for a in P[::-1]:
        s = fm(s, 3) ^ (a & 1)
    return s


def local_data():
    assert [fm(v, 3) for v in T] == list(T[1:]+T[:1])
    assert [v ^ fm(v,v) ^ fm(fm(v,v),fm(v,v)) for v in T] == [1,1,1,0,1,0,0]
    assert [T[4*k % 7] ^ T[(12-2*k) % 7] for k in (0,1,2)] == [3,3,0]
    rows = {}
    for w, triple in [(TURN,(1,0,1)), (PHASE,(4,4,0)), ('11',(1,4,0)),
                      ('10',(4,1,0)), ('1111',(1,6,0)), ('1000',(6,1,0))]:
        a,b,c = 1,1,0
        for i in w:
            a,b,c = (a ^ fm(3,c),b,c ^ fm(3,a)) if i=='0' else (a,b ^ fm(3,c),c ^ fm(3,b))
        count = paths(nested(w))
        assert (a,b,c)==triple and list(map(at_t,count))==table(*triple)
        rows[w] = dict(blue=nested(w), triple=triple, integer_paths=count)
    P = paths(PAD)
    assert [sum((v&1)<<i for i,v in enumerate(r)) for r in P]==table(81,81,0)
    rows["pad"]=dict(blue=PAD,integer_paths=P)
    return rows


def scalar_check():
    w = transform(matrices()[0],4,1024)
    W = [(x//(4 if i%5 else 1)%4,y//(4 if i%5 else 1)%4)
         for i,(x,y) in enumerate(w)]
    assert all(not (x%4 or y%4) for i,(x,y) in enumerate(w) if i%5)
    assert W == [(2,3) if i==3 else (3,1) if i==12 else (int(i%5==0),0) for i in range(16)]
    orders = 0
    audit = []
    for n in range(1,7):
        for perm in permutations(range(1,n)):
            q=(0,)+perm
            succ=dict(zip(q,q[1:]+q[:1]))
            counts=paths(q, True)
            expected=[sum(counts[i][d] for i in (0,10)) for d in range(n+1)]
            direct=[(0,0)]*(n+1)
            for x in product(range(4),repeat=n):
                v=(1,0)
                d=0
                for i,j in enumerate(x):
                    k=(x[(i+1)%n]&1)+(x[succ[i]]&2)
                    v=mul(v,W[4*j+k],4)
                    if v==(0,0):
                        break
                    d+=j!=k
                else:
                    direct[d]=add(direct[d],v,4)
            by_ranks=[0]*(n+1)
            by_ranks[0]=2
            for S in range(1,1<<n):
                if S.bit_count()%2:
                    continue
                seq=[i for i in q if S>>i&1]
                if len({(j+(S%(1<<i)).bit_count())%2 for j,i in enumerate(seq)})==1:
                    by_ranks[len(seq)]+=1
            assert direct==[(2*x%4,0) for x in expected] and expected==by_ranks
            orders+=1
            if n==6 and len(audit)<5:
                audit.append([q,expected,direct])
    return dict(residues=w, normalized=W, orders=orders, examples=audit)


def parameters(m, e):
    assert m%2==0
    L=1
    while 4*L<m+84:
        L*=2
    for h in range(21):
        N=m+4*h+8*(L-1)
        if N%6==0 and (1-N//3+e+3*h)%7==0:
            d=N//3
            assert m+4*h<=d<4*L and N<5*m+408
            return L,h,N,d
    raise AssertionError


def compile_orders(n, clauses):
    # reference vertex 0, variables 1..n, then clauses, then edge spins
    edges=[]
    size=1+n+len(clauses)
    e=0
    for j,clause in enumerate(clauses,n+1):
        for lit in clause:
            i=abs(lit)
            assert 1<=i<=n
            # The variable spin x denotes Boolean value 1-x.
            # Literal truth is x if lit<0, its complement otherwise.
            edges.extend([(size,i,'10' if lit>0 else '11'), (size,j,'11'),
                          (size,0,'1111'), (i,0,'1111' if lit>0 else '1000'),
                          (j,0,'1000')])
            size+=1
            e+=1+6+6
    m=10*size+16*(size-1-n-len(clauses))
    L,h,N,d=parameters(m,e)
    red=[[] for _ in range(size)]
    blue=[[] for _ in range(size)]
    words=[TURN]*size
    for u,v,w in edges:
        red[u].append(len(words))
        blue[v].append(len(words))
        words.append(w)
    red_order=[a for i in range(size) for a in [i]+red[i]]
    blue_order=[a for i in range(size) for a in [i]+blue[i]]
    assert sum(map(len,words))==m
    for w,num in [(PHASE,h),(None,L-1)]:
        for _ in range(num):
            red_order.append(len(words))
            blue_order.append(len(words))
            words.append(w)
    offsets={}
    t=0
    for i in red_order:
        offsets[i]=t
        t+=len(words[i]) if words[i] else 8
    q=[offsets[i]+j for i in blue_order for j in (nested(words[i]) if words[i] else PAD)]
    assert t==N and sorted(q)==list(range(N))
    return dict(m=m,e=e,L=L,h=h,N=N,d=d,blue=q,spins=size,edges=edges,
                red_blocks=red_order,blue_blocks=blue_order,words=words)


def truth(n, clauses):
    return sum(all(any(bool(x[abs(i)-1])==(i>0) for i in c) for c in clauses)
               for x in product(range(2),repeat=n))


def spin_check(data,local,n,clauses):
    # Actual contracted tables, after turns, fixing the reference spin.
    total=0
    # Decode the physical permutation. Union input and output wires according
    # to the evaluated block instead of assuming the desired spin graph.
    words=data['words']
    loc={}
    pos=0
    for k in data['red_blocks']:
        loc[pos]=k
        pos+=len(words[k] or PAD)
    assert pos==data['N']
    order=[]
    for path in [list(range(pos)),data['blue']]:
        seq=[]
        start=0
        while start<pos:
            endpos=next(p for p in range(start+1,min(start+11,pos+1))
                        if min(path[start:p]) in loc and
                        len(words[loc[min(path[start:p])]] or PAD)==p-start and
                        max(path[start:p])-min(path[start:p])==p-start-1)
            offset=min(path[start:endpos])
            k=loc[offset]
            seq.append(k)
            q=tuple(i-offset for i in path[start:endpos])
            assert q==((nested(words[k]) if words[k] else PAD) if order else tuple(range(len(q))))
            start=endpos
        assert sorted(seq)==list(range(len(words)))
        order.append(seq)
    parent=list(range(4*len(words)))
    def find(i):
        while i!=parent[i]:
            parent[i]=parent[parent[i]]
            i=parent[i]
        return i
    def join(i,j):
        parent[find(i)]=find(j)
    for c,seq in enumerate(order):
        for i,j in zip(seq,seq[1:]+seq[:1]):
            join(4*i+2+c,4*j+c)
    for k,w in enumerate(words):
        a=4*k
        if w==TURN:
            join(a,a+1)
            join(a+2,a+3)
        else:
            join(a,a+2)
            join(a+1,a+3)
    index={find(4*i+2):i for i in range(data['spins'])}
    assert len(index)==data['spins'] and set(map(find,parent))==set(index)
    actual=[(index[find(4*k)],index[find(4*k+1)],w)
            for k,w in enumerate(words) if w not in (TURN,PHASE,None)]
    assert actual==data['edges']
    E=[(i,j,local[w]['triple']) for i,j,w in actual]
    by_assignment = {}
    for values in product((0,1),repeat=data['spins']-1):
        v=1
        x=(0,)+values
        for i,j,(a,b,_) in E:
            v=fm(v,a if x[i]==x[j] else b)
        total^=v
        bits=tuple(1-z for z in values[:n])
        by_assignment[bits]=by_assignment.get(bits,0)^v
    for bits,v in by_assignment.items():
        sat=all(any(bool(bits[abs(lit)-1])==(lit>0) for lit in c) for c in clauses)
        assert v==(T[data['e']%7] if sat else 0)
    return total, {''.join(map(str,k)):v for k,v in by_assignment.items()}


def pad_check(m,e):
    L,h,N,d=parameters(m,e)
    # Compute the full polynomial, not via its period.
    v=1
    for _ in range(L-1):
        v ^= (v<<4) ^ (v<<6)
    for j in range(0,m+4*h+1,2):
        a=T[(1-d+j)%7]
        assert (v>>(d-j))&1 == a ^ fm(a,a) ^ fm(fm(a,a),fm(a,a))
    return N


def polynomial_bit(data,local):
    # Compute the pinned closed coefficient directly in F2[z].
    # Restricted to the examples. No evaluation in F8 or substitution of
    # perfect turns. Each wire entering the extra common suffix is preserved.
    def times(a,b):
        v=0
        while b:
            v^=a<<(b.bit_length()-1)
            b^=1<<(b.bit_length()-1)
        return v
    A={w:[sum((v&1)<<j for j,v in enumerate(col)) for col in row['integer_paths']]
       for w,row in local.items()}
    for w,R in A.items():
        if w!=TURN:
            assert R==table(R[0],R[5],0)
    for w in (PHASE,'pad'):
        assert A[w][0]==A[w][5]
    R=A[TURN]
    assert R==table(R[0],R[5],R[3])
    s=data['spins']
    # The exact polynomial turn preserves track disagreement. When unequal,
    # the two outgoing bits are forced unchanged, so only one pinned walk.
    v=0
    for bits in product((0,1),repeat=s-1):
        x=(0,)+bits
        a=1
        for i in range(s):
            a=times(a,R[3*(x[i]^x[i-1])])
        for i,j,w in data['edges']:
            a=times(a,A[w][5*(x[i]^x[j])])
        v^=a
    a=1
    for i in range(s):
        a=times(a,R[5])
    for _,_,w in data['edges']:
        a=times(a,A[w][5])
    v^=a
    for w in data['words']:
        if w in (PHASE,None):
            v=times(v,A[w or 'pad'][0])
    assert v.bit_length()<=data['N']+1
    return (v>>data['d'])&1,hex(v)


def run():
    local=local_data()
    scalar=scalar_check()
    cases=0
    for m in range(2,602,2):
        for e in range(7):
            pad_check(m,e)
            cases+=1
    tests=[]
    for n,clauses in [(1,[[1]]),(1,[[1],[-1]]),(2,[[1,2]]),(3,[[-1,2,3]]),
                      (3,[[1,2,3],[-1,-2,3]]),(3,[[1,2,3],[1,2,3],[1,2,3]])]:
        data=compile_orders(n,clauses)
        cnt=truth(n,clauses)
        s,by_assignment=spin_check(data,local,n,clauses)
        assert s==(T[data['e']%7] if cnt%2 else 0)
        bit,poly=polynomial_bit(data,local)
        assert bit==cnt%2
        tests.append(dict(n=n,clauses=clauses,count=cnt,at_t=s,bit=bit,polynomial=poly,
                          by_assignment=by_assignment,**data))
    files=[Path(__file__).resolve(),ROOT/'experiments/two_track_band.py',
           ROOT/'experiments/two_track_dense.py',ROOT/'results/kernel_two_cycles.json']
    print(scalar['orders'],cases,[(x['count'],x['N'],x['d']) for x in tests])
    return dict(local=local,scalar=scalar,padding_cases=cases,instances=tests,
                hashes={f.relative_to(ROOT).as_posix():sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    assert __debug__
    (ROOT/'results/parity_layer.json').write_text(json.dumps(run(),indent=1)+'\n',encoding='utf8')
