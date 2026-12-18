"""Identical local clauses and fixed length words in the single-cycle reduction."""
from one_ring_middle import inspect, inv, multiply, row, I, powers
from overlap_blocks import ROOT, sha256, Path, product, json
from fractions import Fraction as Q
from math import prod

ROUTES = [
    [(6,1),(2,3),(3,4),(4,5),(5,0),(1,2)],
    [(6,1),(2,3),(4,5),(1,2),(5,0),(3,4)],
    [(6,1),(2,3),(4,5),(5,0),(1,2),(3,4)]
]


def transfer(r):
    # Directly enumerate all assignments of the hidden six-site word.
    return tuple(sum(prod(row(x>>i&1,x>>a&1,x>>b&1,1) for i,(a,b) in enumerate(r))
                     for x in range(y+(t<<6),(1+t)<<6,2))
                 for y,t in product(range(2),repeat=2))


ABC = [transfer(r) for r in ROUTES]


def check():
    a,b,c = ABC
    u,v = multiply(b,inv(a)),multiply(c,inv(a))
    comm = multiply(multiply(u,v),multiply(inv(u),inv(v)))
    assert comm == (1,Q(32,692335),0,1)
    t = (1,32*4154010,0,1)
    r = multiply(multiply(a,t),inv(a))
    assert all(x.denominator == 1 for x in r)
    assert r[0]*r[3]-r[1]*r[2] == 1 and r[0]+r[3] == 2 and r[2]
    return dict(ABC=ABC,comm=list(map(str,comm)),T=t,R=list(map(int,r)))


def word_matrix(word):
    v = I
    for j in word:
        v = multiply(v,ABC[j])
    return v


def sample(d):
    # Pick the same length for all words in this table.
    prime = 1000003
    mon = list(powers(d))
    ranks = []
    for length in range(1,10):
        basis, data = {}, []
        for word in product(range(3),repeat=length):
            m = word_matrix(word)
            a = [prod(x**b for x,b in zip(m,s)) for s in mon]
            v = [t%prime for t in a]
            for i,t in enumerate(v):
                if not t:
                    continue
                if i not in basis:
                    iv = pow(t,-1,prime)
                    basis[i] = [x*iv%prime for x in v]
                    data.append((word,a))
                    break
                v[:] = [(x-t*y)%prime for x,y in zip(v,basis[i])]
            if len(data) == len(mon):
                break
        ranks.append(len(data))
        if len(data) == len(mon):
            return ranks,mon,data
    raise AssertionError(d)


def cnf_count(ports):
    # Bit indices in each cell are A, B, Y. The factors below start
    # from raw three-literal clauses. All intermediate tables are unsigned.
    q = len(ports)//2
    fs = []
    def forbid(scope, bad):
        assert len(set(scope)) == 3
        fs.append((tuple(scope),[int(i!=bad) for i in range(8)]))
    for i in range(q):
        a = 3*i
        forbid((a,a+1,a+2),0)
        forbid((a,a+1,a+2),5)
        forbid((a+1,)+tuple(3*(j//2)+2*(j%2) for j in ports[2*i:2*i+2]),1)
    width = 0
    for _ in range(3*q):
        nb = {}
        for scope,_ in fs:
            for i in scope:
                nb.setdefault(i,set()).update(scope)
        v = min(nb,key=lambda j:(len(nb[j]),j))
        bucket = [(s,t) for s,t in fs if v in s]
        fs = [(s,t) for s,t in fs if v not in s]
        rem = tuple(sorted(nb[v]-{v}))
        width = max(width,len(rem))
        index = {j:i for i,j in enumerate((v,)+rem)}
        a = [1]*(2<<len(rem))
        for s,t in bucket:
            ids = [index[j] for j in s]
            loc = [0]
            for k in range(len(rem)+1):
                dx = 1 << ids.index(k) if k in ids else 0
                loc += [i+dx for i in loc]
            a = [x*t[y] for x,y in zip(a,loc)]
        fs.append((rem,[x+y for x,y in zip(a[::2],a[1::2])]))
    assert all(not s for s,t in fs)
    return prod(t[0] for s,t in fs),width


def query(E, words):
    H = [list(p) for p in E]
    for i,w in enumerate(words):
        t = H[i][0]
        for j in reversed(w):
            first = len(H)
            H.extend([[first+a if a<6 else t,first+b] for a,b in ROUTES[j]])
            t = first
        H[i][0] = t
    routing = inspect(H,[1]*len(H))
    edges = sorted(tuple(sorted(pair)) for pair in H)
    assert not routing['pins']
    # Evaluate the expanded ordinary routing by eliminating connector
    # interiors from the actual rows, grouping by their external bits.
    m = len(E)
    effective = []
    for i,(a,b) in enumerate(H[:m]):
        z = I
        while a >= m:
            sub = H[a:a+6]
            key = [(x-a if x>=a else 6,y-a) for x,y in sub]
            assert key in ROUTES
            z = multiply(z,transfer(key))
            a = sub[0][0]
        assert [a,b] == E[i]
        effective.append(z)
    value = 0
    for x in product((0,1),repeat=m):
        value += prod(sum(row(x[i],y,x[b],1)*effective[i][2*y+x[a]] for y in range(2))
                      for i,(a,b) in enumerate(E))
    direct,width = cnf_count(routing['ports'])
    assert direct == value
    return value,edges,width


def solve(data,mon,sign):
    # Row of the inverse evaluation operator giving substitution
    # diag(1,sign*z). Return polynomial weights per physical query.
    n = len(mon)
    a = [[Q(data[k][1][j]) for k in range(n)]+
         [Q(int(t[1]==t[2]==0 and t[3]==v)*sign**v) for v in range(sum(t)+1)]
         for j,t in enumerate(mon)]
    for i in range(n):
        r = next(j for j in range(i,n) if a[j][i])
        a[i],a[r] = a[r],a[i]
        p = a[i][i]
        a[i] = [x/p for x in a[i]]
        for j in range(n):
            if i!=j:
                p = a[j][i]
                a[j] = [x-p*y for x,y in zip(a[j],a[i])]
    return [(w,a[i][n:]) for i,(w,_) in enumerate(data)]


def recover(extra=False):
    E = [[1,2],[2,3],[3,0],[0,1]] if not extra else [[2,3],[3,4],[4,0],[0,1],[1,2]]
    signs = [1]*len(E)
    signs[2] = -1
    _,mon,pts = sample(2)
    pos = solve(pts,mon,1)
    _,mon,pts = sample(1)
    neg = solve(pts,mon,-1)
    single = pos if extra else solve(pts,mon,1)
    total = [Q(0)]*(len(E)+1)
    first = None
    count = max_width = 0
    digest = sha256()
    for (w,a),(v,b),(u,c) in product(pos,neg,single):
        val,edges,width = query(E,[v,w,w,u,u] if extra else [w,v,w,u])
        max_width = max(width,max_width)
        if first is None:
            first = edges
        assert first == edges
        digest.update(str((w,v,u,val)).encode())
        count += 1
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                for k,z in enumerate(c):
                    total[i+j+k] += val*x*y*z
    ref = [0]*(len(E)+1)
    for x in product(range(2),repeat=len(E)):
        ref[sum(x)] += prod(row(x[i],x[a],x[b],signs[i]) for i,(a,b) in enumerate(E))
    assert ref == total
    return dict(queries=count,sites=len(first),diagonal=ref,ordered_query_sha256=digest.hexdigest(),
                cnf_variables=3*len(first),max_width=max_width)


if __name__ == '__main__':
    assert __debug__
    stats = check()
    print(stats,flush=True)
    interp = [recover(),recover(True)]
    print(interp,flush=True)
    ranks = [sample(d)[0] for d in range(1,10)]
    print(ranks,flush=True)
    hashes = {p:sha256((ROOT/'experiments'/p).read_bytes()).hexdigest()
              for p in ('uniform_ring.py','one_ring_middle.py','overlap_ports.py',
                        'overlap_blocks.py','twist_blocks.py')}
    data = dict(letters=stats,recovery=interp,fixed_length_ranks_mod_1000003=ranks,source=hashes)
    (ROOT/'results/uniform_ring.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
