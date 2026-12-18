"""Exact support, common assignment, and finite-precision marginal tests."""
from collections import Counter
from hashlib import sha256
from itertools import permutations, combinations, product
from pathlib import Path
from random import Random
from fractions import Fraction
from math import comb, factorial
import json

ROOT = Path(__file__).resolve().parents[1]


def certificate(clauses, signs, probes, suppliers):
    n = len(clauses)
    exposed = set(v for j in probes for v in clauses[j])
    if len(exposed) != 3*len(probes) or exposed.intersection(suppliers):
        return None
    removed = set(probes)
    fixed = {}
    for v in suppliers:
        incident = [(j, signs[j][c.index(v)]) for j,c in enumerate(clauses) if v in c]
        fixed[v] = 1 - int(sum(f for j,f in incident) >= 2)
        marked = [j for j,f in incident if f != fixed[v]][:2]
        if removed.intersection(marked):
            return None
        removed.update(marked)
    mates = {}
    def augment(j, seen):
        for v in clauses[j]:
            if v in exposed or v in fixed or v in seen:
                continue
            seen.add(v)
            if v not in mates or augment(mates[v],seen):
                mates[v]=j
                return True
        return False
    for j in range(n):
        if j not in removed and not augment(j,set()):
            return None
    for v,j in mates.items():
        fixed[v] = 1-signs[j][clauses[j].index(v)]
    assert n-len(exposed)-len(fixed)==len(suppliers)-2*len(probes)
    assert all(j in probes or any(fixed.get(v,f)!=f for v,f in zip(c,signs[j]))
               for j,c in enumerate(clauses))
    return fixed


def smith(A,p):
    q = 1<<p
    A = [list(row) for row in A]
    out = []
    while A:
        d,i,j = min(((a&-a),i,j) for i,row in enumerate(A) for j,a in enumerate(row) if a) if any(map(any,A)) else (0,0,0)
        if not d:
            break
        out.append(d.bit_length()-1)
        pivot = A.pop(i)
        inv = pow(pivot[j]//d,-1,q)
        A = [[(a-row[j]//d*inv*b)%q for t,(a,b) in enumerate(zip(row,pivot)) if t!=j] for row in A]
    return out


def audit(c,f,probes,suppliers):
    n,k = len(c),len(probes)
    fix = certificate(c,f,probes,suppliers)
    assert fix is not None
    masks = [sum(1<<v for v in row) for row in c]
    forbidden = [sum(b<<v for b,v in zip(row,cl)) for row,cl in zip(f,c)]
    hist = Counter()
    flag = [[0]*(1<<k) for _ in range(1<<k)]
    rep = [[0]*(1<<k) for _ in range(1<<k)]
    for x in range(1<<n):
        if any(x&m==bad for m,bad in zip(masks,forbidden)):
            continue
        pats = tuple(sum(((x>>v&1)^b)<<i for i,(v,b) in enumerate(zip(c[j],f[j]))) for j in probes)
        hist[pats]+=1
        s = sum(int(not a&1)<<i for i,a in enumerate(pats))
        t = sum(int(a>=2)<<i for i,a in enumerate(pats))
        flag[s][t]+=1
        if all(a<4 for a in pats):
            rep[s][t]+=1
    assert len(hist)==7**k and min(hist.values())>=1<<(len(suppliers)-2*k)
    checks = []
    for M,base in [(rep,1),(flag,3)]:
        assert all(bool(M[i][j])==(i&j==i) for i,j in product(range(1<<k),repeat=2))
        diag = [M[i][i] for i in range(1<<k)]
        assert max(diag)<=base**k << (n-3*k)
        val = sum((d&-d).bit_length()-1 for d in diag)
        sv = smith(M,n+1)
        assert ((1<<k)-len(sv))*(n+1)+sum(sv)<=val
        checks.append(dict(matrix=M,smith=sv,det_v2=val))
    return dict(clauses=c,forbidden=f,probes=probes,suppliers=suppliers,fixed=fix,
                count=sum(hist.values()),min_completions=min(hist.values()),checks=checks,
                lifted=lifted(hist,k,n))


def graph(n,rng):
    c = [[i] for i in range(n)]
    for _ in range(2):
        col = list(range(n))
        while True:
            rng.shuffle(col)
            if all(v not in row for row,v in zip(c,col)):
                break
        for row,v in zip(c,col):
            row.append(v)
    return c


def samples():
    rng = Random(67543)
    out = []
    for n,k,b in [(9,1,2),(12,2,4),(15,2,5),(18,3,6)]:
        for trial in range(4):
            c = graph(n,rng)
            f = [[rng.randrange(2) if trial else 0 for _ in r] for r in c]
            for P in combinations(range(n),k):
                others = set(range(n)).difference(*(c[j] for j in P))
                if len(others)!=n-3*k:
                    continue
                S = next((s for s in combinations(sorted(others),b)
                          if certificate(c,f,P,s) is not None),None)
                if S is not None:
                    out.append(audit(c,f,P,S))
                    break
    return out


def perm_bits(p):
    images=[0]
    for i in p:
        images += [x|(1<<i) for x in images]
    return images


def fixed_points():
    out = []
    for n in range(1,6):
        hist = Counter()
        permutations_n = list(map(perm_bits,permutations(range(n))))
        full=(1<<n)-1
        for p,q in product(permutations_n, repeat=2):
            for s in range(full+1):
                w = full^(p[s]|q[s])
                if not s&~w:
                    hist[s.bit_count(),(w^s).bit_count()]+=1
        counts = []
        for d in range(n+1):
            val = Fraction(0)
            for s in range(n+1):
                e = (Fraction(comb(n-s,d)*comb(s,n-2*s-d)*comb(n-s-d,s),comb(n,s))
                     if 2*s+d<=n else Fraction(0))
                assert e*factorial(n)**2==hist[s,d]
                val+=e
            assert val<=comb((n+d)//2,d)
            counts.append(str(val))
        out.append(dict(n=n,pairs=len(permutations_n)**2,expectations=counts))
    return out


def cycles(p):
    seen=set()
    for i in range(len(p)):
        if i in seen:
            continue
        C=[]
        while i not in seen:
            C.append(i)
            seen.add(i)
            i=p[i]
        yield C


def mult(m,n):
    a,b,c,d=m
    e,f,g,h=n
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h


def gap_weight(cs,S,X):
    weight = (-1)**S.bit_count()
    via_matrix = 1
    for C in cs:
        events = []
        mat = (1,0,0,1)
        length = 0
        for i in C:
            if X>>i&1:
                events.append((length,1))
                mat=mult(mat,(1,0,-1,0))
            if S>>i&1:
                events.append((length,0))
                mat=mult(mat,(-1,-1,0,0))
            else:
                length+=1
                mat=mult(mat,(1,1,0,1))
        via_matrix *= mat[0]+mat[3]
        if not events:
            weight *= 2
        for j,(pos,kind) in enumerate(events):
            if kind:
                prev,last=events[j-1]
                weight *= last-(pos-prev+length*(j==0))
    assert via_matrix==weight and weight>=0
    return weight


def layers(p,q):
    n=len(p)
    full=(1<<n)-1
    a,b=perm_bits(p),perm_bits(q)
    ai,bi=map(lambda m:perm_bits([m.index(i) for i in range(n)]),(p,q))
    cs=list(cycles(p))
    grouped=Counter()
    by_degree=Counter()
    direct=0
    both=0
    fixed=Counter()
    by_start=Counter()
    for z in range(full+1):
        # Variable i true forces the positive disjunction at its matched clause.
        if not z&~(a[z]|b[z]):
            direct+=1
            by_start[z&~a[z]]+=1
        w = full^(ai[z]|bi[z])
        if not z&~w:
            d=(w^z).bit_count()
            j=(ai[z]&bi[z]).bit_count()
            assert (z^ai[z]^bi[z])==(full^((w^z)|(ai[z]&bi[z])))
            both+=(-1)**z.bit_count()*(1<<d)
            if d==0:
                fixed[j]+=1
        X=b[z]
        weight=gap_weight(cs,z,X)
        # Assignment counts are checked after the complete truth table is processed.
        assert bool(weight)==(not (ai[X]&(z|X)))
        if weight:
            by_degree[z.bit_count()]+=weight
            slack1=full^(ai[X]|X)
            slack2=full^(ai[X]|z)
            assert slack1.bit_count()==slack2.bit_count()==n-2*z.bit_count()
            grouped[slack1,slack2]+=weight
    assert direct==both==sum(by_degree.values())
    assert all(gap_weight(cs,bi[x],x)==count for x,count in by_start.items())
    assert direct**5 * 4**n >= 2**(5*len(cs)) * 5**n
    assert direct%2==sum(fixed.values())%2
    return dict(p=p,q=q,count=direct,coefficients=dict(sorted(by_degree.items())),
                slack_pairs=len(grouped),fixed=dict(fixed),positive_sets=len(by_start))


def validate():
    rng = Random(723)
    records=[]
    for n in range(3,6):
        for p,q in product(permutations(range(n)), repeat=2):
            if all(len({i,p[i],q[i]})==3 for i in range(n)):
                records.append(layers(p,q))
    for n in range(6,13):
        for _ in range(4):
            c=graph(n,rng)
            records.append(layers(*list(zip(*c))[1:]))
    for n in [5,10]:
        r=layers([(i+1)%n for i in range(n)],[(i+4)%n for i in range(n)])
        assert r["fixed"]=={n//5:5}
        records.append(r)
    for n in (6,8,12):
        r=layers([(i+1)%n for i in range(n)],[(i+2)%n for i in range(n)])
        assert r["coefficients"][n//2]==2
        records.append(r)
    return records


def demands(p,q,a,b,c):
    n=len(p)
    pi=[p.index(i) for i in range(n)]
    qi=[q.index(i) for i in range(n)]
    ref = [int(a[i]+b[i]+1-c[i]>=2) for i in range(n)]
    minority=[int(a[i]!=ref[i])+int(b[pi[i]]!=ref[pi[i]])+int(c[qi[i]]==ref[qi[i]])
              for i in range(n)]
    t=sum(a[i]==b[i]==1-c[i] for i in range(n))
    t0=sum(a[i]==b[i]==c[i] for i in range(n))
    majority=[int(a[i]+b[i]+c[i]<=1) for i in range(n)]
    pairref=[ref[i]==a[i] and ref[pi[i]]==b[pi[i]] for i in range(n)]
    actual=Counter()
    for x in product(range(2),repeat=n):
        true=[(x[i]!=a[i],x[pi[i]]!=b[pi[i]],x[qi[i]]!=c[qi[i]]) for i in range(n)]
        if not all(map(any,true)):
            continue
        w=sum(sum(v)==1 for v in true)
        high=sum(u!=v for u,v in zip(x,majority))
        assert high<=w+t0 and n-high<=2*(n-w)+t0
        D=[not(l or r) for l,r,s in true]
        actual[tuple(D)]+=1
        gap=2*n+t-3*sum(D)
        assert gap>=0
        assert sum(m if d else 3-m for m,d in zip(minority,D))<=3*gap
        assert sum(d!=e for d,e in zip(D,pairref))<=2*gap
        flip=sum((3 if a[i]==b[i]==1-c[i] else 1) for i in range(n) if x[i]!=ref[i])
        residue=sum(int(not l)+int(not r)+int(s) for l,r,s in true if l or r)
        assert flip+residue==gap
    cs=list(cycles(p))
    for D in product((False,True),repeat=n):
        v=1
        for C in cs:
            mat=(1,0,0,1)
            for i in C:
                edge=tuple(int(((s==b[pi[i]] and z==a[i])==D[i]) and (not D[q[i]] or z!=c[i]))
                           for s,z in product(range(2),repeat=2))
                mat=mult(mat,edge)
            v*=mat[0]+mat[3]
        assert v==actual[D]
    return sum(actual.values()),len(actual),max(actual.values())


def signing_tests():
    p,q=[1,2,0],[2,0,1]
    hist=Counter()
    for row in product((0,1),repeat=9):
        hist[demands(p,q,row[:3],row[3:6],row[6:])]+=1
    rng=Random(1729)
    records=[]
    for n in range(4,11):
        for _ in range(3):
            c=graph(n,rng)
            p,q=list(zip(*c))[1:]
            f=[[rng.randrange(2) for i in range(n)] for j in range(3)]
            records.append(dict(p=p,q=q,signs=f,summary=demands(p,q,*f)))
    # Fano incidence graph, no four-cycle. Exhaust all designations.
    n=7
    clauses=[(i,(i+1)%n,(i+3)%n) for i in range(n)]
    assert all(len(set(a)&set(b))==1 for a,b in combinations(clauses,2))
    sols=[x for x in product(range(2),repeat=n) if all(any(x[i] for i in c) for c in clauses)]
    sizes=Counter()
    for rule in product(range(3),repeat=n):
        weights=Counter(tuple(int(all(not x[i] for j,i in enumerate(c) if j!=r))
                              for c,r in zip(clauses,rule)) for x in sols)
        assert all(0<sum(u for v,u in weights.items() if v[j])<len(sols) for j in range(n))
        sizes[len(weights),max(weights.values())]+=1
    return dict(k33={str(k):v for k,v in sorted(hist.items())},larger=records,
                fano=dict(solutions=len(sols),histogram={str(k):v for k,v in sorted(sizes.items())}))


def transform(T):
    A=[[0]*4 for _ in range(4)]
    for i,(e,o) in enumerate(zip((0,3,5,6),(1,2,4,7))):
        A[i][i]=T[e]
        A[i][(i+1)%4]=T[o]
    return A


def lifted(hist,k,n):
    # Apply the tensor product map to the full marginal. Each word
    # records literal successes, so 000 is the unique local forbidden word.
    D=transform([i+1 for i in range(8)])
    rows=list(product(range(4),repeat=k))
    A=[[hist[tuple(D[i][j]-1 for i,j in zip(r,c))] for c in rows] for r in rows]
    # Peel all rows of degree one and verify the unique matching.
    available=set(range(4**k))
    unused=set(available)
    val=0
    while available:
        deg,r=min((sum(A[i][j]>0 for j in unused),i) for i in available)
        assert deg==1
        j=next(j for j in unused if A[r][j])
        a=A[r][j]
        val+=(a&-a).bit_length()-1
        available.remove(r)
        unused.remove(j)
    sv=smith(A,n+1)
    assert (4**k-len(sv))*(n+1)+sum(sv)<=val<=(n-3*k)*4**k
    return dict(order=4**k,smith=sv,det_v2=val)


def determinant(A):
    total=0
    for p in permutations(range(4)):
        t=(-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
        for i,j in enumerate(p):
            t*=A[i][j]
        total+=t
    return total


def determinant_test():
    rng=Random(788)
    signed=0
    minors=[]
    for i in range(8):
        d=determinant(transform([int(j!=i) for j in range(8)]))
        assert abs(d)==1
        minors.append(d)
    for trial in range((1<<12)+1000):
        edges=[(trial>>j)&1 for j in range(12)] if trial<4096 else [rng.randrange(-20,21) for j in range(12)]
        table=[edges[2*x+y]*edges[4+2*y+z]*edges[8+2*z+x] for x,y,z in product(range(2),repeat=3)]
        assert not determinant(transform(table))
        signed+=trial>=4096
    return dict(clause_dets=minors,binary=4096,signed=signed)


def match_audit():
    # Sum the maximal-matching bound under all restrictions for every
    # labelled simple graph up to five vertices. Clear denominators.
    counts=[]
    for k in range(1,6):
        edges=[(1<<i)|(1<<j) for i,j in combinations(range(k),2)]
        for g in range(1<<len(edges)):
            m=g.bit_count()
            denom=32*(k+m)
            expectation=0
            for U in range(1<<k):
                left=U
                for i,e in enumerate(edges):
                    if g>>i&1 and left&e==e:
                        left^=e
                j=U.bit_count()
                rank=3**left.bit_count()*8**(j-left.bit_count())
                expectation+=rank*4**(k-j)*k**j*(denom-k)**(k-j)
            exact=Fraction(expectation,(4*denom)**k)
            p=Fraction(k,denom)
            assert exact<=(1-p/4)**k*(1+4*p*p)**m<1
        counts.append(1<<len(edges))
    return counts


if __name__=="__main__":
    data = dict(marginals=samples(),fixed_points=fixed_points(),layers=validate(),
                demand=signing_tests(),determinant=determinant_test(),matching=match_audit())
    print(Counter(len(t["probes"]) for t in data["marginals"]))
    print(data["fixed_points"],len(data["layers"]))
    files = [Path(__file__).resolve(),ROOT/'paper/exterior-completion.md',
             ROOT/'paper/hidden-sum.md',ROOT/'paper/loop-interaction.md']
    data["sha256"]={p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in files}
    (ROOT/'results/exterior_completion.json').write_text(json.dumps(data,indent=2)+'\n')
