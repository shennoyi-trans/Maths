"""Direct bit-sliced evaluation of two 27-variable formulas, independent of transfers."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json

ROOT=Path(__file__).resolve().parents[1]


def physical(p):
    a=list(p)
    b=[1,2,3,0]
    for target,(local,other) in enumerate([('1230564','2341605'),('1230','2301'),
                                          ('10325674','23146705'),('1230','2301')]):
        n=len(a)
        a[a.index(target)]=n
        a.extend(n+int(i) if i!='0' else target for i in other)
        b.extend(n+int(i) for i in local)
    assert sorted(a)==sorted(b)==list(range(27))
    assert all(len({i,a[i],b[i]})==3 for i in range(27))
    return a,b


def raw(p,q):
    # One bit per word on the low 17 variables. Loop over all high words.
    d=17
    n=len(p)
    full=(1<<(1<<d))-1
    basis=[full//((1<<(1<<j))+1)<<(1<<j) for j in range(d)]
    hist=Counter()
    for word in range(1<<(n-d)):
        x=basis+[full if word>>j&1 else 0 for j in range(n-d)]
        alive=full
        top=[]
        for i in range(n):
            literal=x[i]^full
            alive &= literal|x[p[i]]|x[q[i]]
            if not alive:
                break
            top.append(literal&x[p[i]]&x[q[i]])
        if alive:
            # Binary counters in parallel for the surviving assignments.
            sums=[]
            for mask in top:
                v=alive&mask
                if not v:
                    continue
                for j,u in enumerate(sums):
                    sums[j],v=u^v,u&v
                    if not v:
                        break
                if v:
                    sums.append(v)
            for k in range(1<<len(sums)):
                m=alive
                for j,s in enumerate(sums):
                    m &= s if k>>j&1 else full^s
                if m:
                    hist[k]+=m.bit_count()
    return [hist[j] for j in range(n//3+1)]


def main():
    tests=[]
    ref=json.loads((ROOT/'results/dense_caps.json').read_text())['cases'][-2:]
    for r in ref:
        a,b=physical(r['p'])
        w=raw(a,b)
        v=list(map(int,r['coeff_by_T'][0]))
        assert w==v+[0]*(len(w)-len(v)) and sum(w)==int(r['total'])
        tests.append(dict(p=a,q=b,words=1<<27,histogram=w,solutions=sum(w)))
    print([(case['histogram'],case['solutions']) for case in tests])
    data=dict(tests=tests,sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
              reference_sha256=sha256((ROOT/'results/dense_caps.json').read_bytes()).hexdigest())
    (ROOT/'results/cap_raw.json').write_text(json.dumps(data,indent=1)+'\n',encoding='utf8')


if __name__=='__main__':
    assert __debug__
    main()
