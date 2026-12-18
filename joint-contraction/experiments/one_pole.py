"""Single high-order residue in the rational packet kernel.

Independent truncated arithmetic modulo 2^p, without using the bound to
discard any degree below the requested residue order.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parents[1]


class Ring:
    def __init__(self,d,p,n):
        self.d,self.p,self.n=d,p,n
        self.mod=1<<p
        self.one=[1]+[0]*(n-1)
        self.z=[0,1]+[0]*(n-2)
        self.zero=[0]*n
        self.cache={}

    def add(self,a,b,c=1):
        return [(x+c*y)%self.mod for x,y in zip(a,b)]

    def mul(self,a,b):
        v=[0]*self.n
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b[:self.n-i]):
                    v[i+j]+=x*y
        return [x%self.mod for x in v]

    def entry(self,e,probe=False):
        key=(e,probe)
        if key in self.cache:
            return self.cache[key]
        d=self.d
        # Formal series division: numerator / (d-e+d*z).
        if e==d:
            assert probe
            val=self.add(self.one,self.z)
        else:
            q=(d-e)&-(d-e)
            assert d%q==0
            inv=pow((d-e)//q,-1,self.mod)
            val=[]
            for j in range(self.n):
                num=(d//q)*(int(j in (0,1))-(val[-1] if val else 0))
                val.append(num*inv%self.mod)
            if probe:
                val=[0]+val[:-1]
        self.cache[key]=val
        return val

    def row(self,i,X,probe=False):
        ans=self.zero
        for j,b in enumerate(X):
            if b:
                ans=self.add(ans,self.entry(j-i,probe))
        return ans

    def pair(self,h):
        total=self.zero
        for bits in product(range(2),repeat=2*h):
            f=self.one
            a,b=bits[:h],bits[h:]
            for lo,hi in [(a,b),(b,a)]:
                X=lo+(0,)*(self.d-h)+hi
                for i in range(h):
                    f=self.mul(f,self.row(i,X,True))
            total=self.add(total,f)
        assert total[0]==1
        return total

    def old(self,signs):
        # Three binary clauses on the triangle x,y,y,z,z,x.
        # Each of the two low-half row packets has three inputs.
        def neg(x):
            return self.add(self.one,x,-1)
        ans=self.zero
        for bits in product(range(2),repeat=6):
            rows=[]
            for indices in [(0,1,2),(3,4,5),(0,2,4),(1,3,5)]:
                X=[bits[j] for j in indices]
                rows.extend(self.row(i,X) for i in range(3))
            f=self.one
            for i,code in enumerate(signs):
                x,y=rows[2*i:2*i+2]
                f=self.mul(f,neg(self.mul(x if code&1 else neg(x),y if code&2 else neg(y))))
            for i,j in [(6,11),(7,9),(8,10)]:
                x,y=rows[i],rows[j]
                f=self.mul(f,self.add(self.mul(x,y),self.mul(neg(x),neg(y))))
            ans=self.add(ans,f)
        return ans


def check(p,half):
    d=8 if half else 4
    rate=2 if half else 5
    k=2*((rate*p+1)//2)
    r=Ring(d,p,k+8)
    basic={h:r.pair(h) for h in [1,2,3,4]}
    assert basic[1]==[1,6%r.mod,6%r.mod]+[0]*(r.n-3)
    Q=r.one
    size=k//2
    while size:
        h=min(4,size)
        Q=r.mul(Q,basic[h])
        size-=h
    for poly in [*basic.values(),Q]:
        assert all(x%(1<<min(p,(i+rate-1)//rate))==0 for i,x in enumerate(poly))
        assert sum((-1)**i*x for i,x in enumerate(poly))%r.mod==1
    trials=[]
    for s in [(0,0,0),(0,1,3),(1,1,1),(0,0,3),(0,1,2)]:
        count=sum(all((X[i]^int(bool(m&1))) or (X[(i+1)%3]^int(bool(m&2)))
                      for i,m in enumerate(s)) for X in product(range(2),repeat=3))
        B=r.old(s)
        assert all(x%(1<<min(p,i))==0 for i,x in enumerate(B))
        C=r.mul(B,Q)
        assert not any(C[k:])
        # Division by 1+z, recurrence in the coefficient ring.
        res=0
        for value in C[:k]:
            res=(value-res)%r.mod
        assert (-res)%r.mod==count
        trials.append(dict(signs=s,count=count,residue=res,active=[i for i,x in enumerate(C) if x]))
    return dict(d=d,p=p,k=k,half=half,probes={h:v[:k] for h,v in basic.items()},tests=trials)


if __name__=='__main__':
    path=Path(__file__).resolve()
    out=dict(status='finite single-pole verification',checks=[check(p,h) for h in (False,True) for p in [4,5,8,12]],
             sha256={path.relative_to(ROOT).as_posix():sha256(path.read_bytes()).hexdigest()})
    (ROOT/'results/one_pole.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print([(t['k'],[x['residue'] for x in t['tests']]) for t in out['checks']])
