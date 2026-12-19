"""Exact small audits of the projected exterior and polynomial-space sums."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb, prod
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
A = 6807
Q = Fraction(5043,A*A)**2
ETA = Fraction(A-5043,4*5043)
M = (1+Q)/2
W = ETA*Q*Q


def red(x,mod):
    return x.numerator*pow(x.denominator,-1,mod)%mod


def subsets(S,bound=None):
    for k in range(1+(len(S) if bound is None else min(bound,len(S)))):
        yield from combinations(S,k)


def edgeset(E):
    return tuple(sorted(tuple(sorted(e)) for e in E))


def direct(d,E):
    counts=Counter()
    for x in range(1<<d):
        k=x.bit_count()
        j=sum((x>>i)&(x>>l)&1 for i,l in E)
        counts[k,j]+=1
    return sum(n*A**j*5043**(2*k-j) for (k,j),n in counts.items())


def nullity(d,E):
    rows=[1<<i for i in range(d)]
    for i,j in E:
        rows[i]^=1<<j
        rows[j]^=1<<i
    base={}
    for x in rows:
        while x and x.bit_length() in base:
            x^=base[x.bit_length()]
        if x:
            base[x.bit_length()]=x
    return d-len(base)


def cross(e,f):
    (i,j),(k,l)=sorted((e,f))
    return i<k<j<l


def gamma(B):
    G={}
    sign={}
    for S in subsets(B):
        sign[S]=(-1)**sum(cross(e,f) for e,f in combinations(S,2))
        if S:
            G[S]=sign[S]-sum(G[(S[0],)+t]*sign[tuple(i for i in S[1:] if i not in t)]
                             for t in subsets(S[1:],len(S)-2))
    assert G[B]%(1<<(len(B)-1))==0
    return G[B]


def multiply(a,b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(len(a))]


def gamma_low(B):
    n=len(B)
    values=[0]*(n+1)
    for T in subsets(B):
        p=[0]*(n+1)
        for S in subsets(T):
            p[len(S)]+=(-1)**sum(cross(e,f) for e,f in combinations(S,2))
        z=[1]+[0]*n
        for j in range(1,n+1):
            z=multiply(z,p)
            values[j]+=(-1)**(n-len(T))*z[n]
    y=sum(Fraction((-1)**(j-1)*comb(n,j)*values[j],j) for j in range(1,n+1))
    assert y.denominator==1
    return int(y)


def partition(B):
    ans=0
    for T in subsets(B):
        a=[1]+[0]*len(B)
        for V in subsets(T):
            if len(V)>=3:
                b=gamma_low(V)
                for i in range(len(B),len(V)-1,-1):
                    a[i]+=b*a[i-len(V)]
        ans+=(-1)**(len(B)-len(T))*a[-1]
    return ans


def skew(n,E,real,mod):
    H=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        v=M*(M if j<real else 1)
        if (i,j) in E:
            v+=(-1)**(j-i-1)*W
        H[i][j]=red(v,mod)
        H[j][i]=-H[i][j]%mod
    return H


def split(H,mod):
    # Return each old generator in the final basis, plus the congruence.
    n=len(H)
    X=[[int(i==j) for j in range(n)] for i in range(n)]
    units=[]
    det=1
    for a in range(0,n,2):
        pos=next(((i,j) for i,j in combinations(range(a,n),2) if H[i][j]%2),None)
        if pos is None:
            break
        b=a+1
        for i,j in zip((a,b),pos):
            if i!=j:
                H[i],H[j]=H[j],H[i]
                for row in H+X:
                    row[i],row[j]=row[j],row[i]
                det=-det
        u=H[a][b]
        units.append(u)
        inv=pow(u,-1,mod)
        for j in range(b+1,n):
            # Replace e_a,e_b by new generators plus multiples of e_j.
            l,r=H[b][j]*inv%mod,-H[a][j]*inv%mod
            for row in H+X:
                row[j]=(row[j]+l*row[a]+r*row[b])%mod
            H[j]=[(x+l*y+r*z)%mod for x,y,z in zip(H[j],H[a],H[b])]
            assert H[a][j]==H[b][j]==H[j][j]==0
    return units,H,X,det


def ceil4(k):
    return (k+3)//4


def dense(N,F,mod):
    # Right exterior multiplication. Factor = (required,valuation,odd part or quotient,forms).
    a={0:1}
    for required,v,q,forms in F:
        b=a
        for form in forms:
            c=Counter()
            for s,y in b.items():
                for i,x in enumerate(form):
                    if x and not s>>i&1:
                        c[s|1<<i]+=x*y*(-1)**((s>>(i+1)).bit_count())
            b={s:x%mod for s,x in c.items() if x%mod}
        if required:
            a={}
        for s,x in b.items():
            k=s.bit_count()
            shift=v+ceil4(k-len(forms))-ceil4(k)
            assert shift>=0
            a[s]=(a.get(s,0)+(q*x<<shift))%mod
    return a.get((1<<N)-1,0)


def component_terms(E,X,limit,low,stats):
    for B in subsets(E,limit):
        j=len(B)
        if j<2:
            continue
        seq=sum(B,())
        if len(set(seq))!=2*j:
            continue
        t=partition(B) if low and j>=3 else gamma(B)
        if not t:
            continue
        v=(2*j+2)//3 if low and j>=3 else j-1
        assert t%(1<<v)==0
        coef=(t>>v)*W**j*(-1)**sum(b-a-1 for a,b in B)
        stats['B'+str(j)]+=1
        yield (low and j>=3,v,coef,[X[i] for i in seq])


def solve(d,edges,h,low=False):
    E=edgeset(edges)
    assert Counter(sum(E,()))==Counter({j:4 for j in range(d)})
    nu=nullity(d,E)
    g=ceil4(nu)
    mod=1<<h
    rho=4*(g+h-1)-nu
    ans=0
    stats=Counter()
    for D in subsets(E,min(2*rho,2*(g+h-1))):
        deg=Counter(sum(D,()))
        if any(deg[i]==deg[j]==1 for i,j in D):
            continue
        c=2*len(D)-len(deg)
        if c>min(rho,g+h-1):
            continue
        stats['D'+str(c)]+=1
        R=[i for i in range(d) if i not in deg]
        idx={i:j for j,i in enumerate(R)}
        J=tuple((idx[i],idx[j]) for i,j in E if i in idx and j in idx)
        n=len(R)+len(R)%2
        units,H,X,det=split(skew(n,J,len(R),2*mod),2*mod)
        r=n-2*len(units)
        assert nu-len(deg)<=r<=nu+len(deg)+1
        for keep in subsets(range(len(units)),(rho-c)//2):
            p=len(keep)
            N=r+2*p
            shift=c+ceil4(N)-g
            assert shift>=0
            if shift>=h:
                continue
            stats['pairs'+str(p)]+=1
            L=[i for i in range(n) if i//2 in keep or i>=n-r]
            Y=[[row[j]%mod for j in L] for row in X]
            F=[]
            for i,j in combinations(range(2*p,N),2):
                val=H[L[i]][L[j]]
                assert val%2==0
                if val:
                    F.append((False,1,val//2,[[int(k==l) for k in range(N)] for l in (i,j)]))
            extra=(rho-c-2*p)//2
            bound=max(2,3*extra) if low else 2+extra
            if low:
                prec=h-shift
                y=0
                for required,v,q,forms in component_terms(J,Y,min(bound,N//2),True,stats):
                    term=(required,v,red(q,mod),forms)
                    if required:
                        y+=stream(N,F+[term],prec)
                    else:
                        F.append(term)
                y+=stream(N,F,prec)
            else:
                F.extend((False,v,red(q,mod),forms)
                         for _,v,q,forms in component_terms(J,Y,min(bound,N//2),False,stats))
                y=dense(N,F,mod)
            scalar=det*ETA**len(D)*Q**len(deg)*prod(u for i,u in enumerate(units) if i not in keep)
            ans=(ans+(red(scalar,mod)*y<<shift))%mod
    return (ans*pow(A,2*d,mod))%mod,dict(stats)


def stream(N,F,h,explicit=False):
    # Polynomial-space signed scan. Split only on the distinguished positions.
    mod=1<<h
    if N==0:
        return int(not any(t[0] for t in F))
    if sum(len(t[-1]) for t in F)<N:
        return 0
    # State (i,j) next letter j of factor i, j=0 may skip any optional prefix.
    def steps(state,pos,alpha):
        i,j=state
        while i<len(F):
            req,v,q,forms=F[i]
            if j or pos+len(forms)<=N:
                x=sum(forms[j][a] for a in alpha)
                if not j:
                    x*=q<<(v+ceil4(pos)-ceil4(pos+len(forms)))
                if x%mod:
                    yield ((i,j+1) if j+1<len(forms) else (i+1,0)),x%mod
            if j or req:
                break
            i+=1
    def scan(u,lo,hi,S,T,U):
        if len(S)<2:
            vec={u:1}
            for pos in range(lo,hi):
                out=Counter()
                for z,x in vec.items():
                    for y,w in steps(z,pos,T if pos in S else U):
                        out[y]+=x*w
                vec={z:x%mod for z,x in out.items() if x%mod}
            return vec
        cut=len(S)//2
        mid=S[cut-1]+1
        out=Counter()
        for L in combinations(T,cut):
            R=tuple(a for a in T if a not in L)
            sign=(-1)**sum(a>b for a in L for b in R)
            left=scan(u,lo,mid,S[:cut],L,U)
            for z,x in left.items():
                for y,w in scan(z,mid,hi,S[cut:],R,U).items():
                    out[y]+=sign*x*w
        return {z:x%mod for z,x in out.items() if x%mod}
    def grouped(u,lo,hi,T,U,last):
        # Sum all possible positions of T. 'last' requires a T emission at hi-1.
        if len(T)<=1:
            vec={(u,0):1}
            for pos in range(lo,hi):
                out=Counter()
                for (state,used),x in vec.items():
                    if not last or pos<hi-1:
                        for y,w in steps(state,pos,U):
                            out[y,used]+=x*w
                    if T and not used and (not last or pos==hi-1):
                        for y,w in steps(state,pos,T):
                            out[y,1]+=x*w
                vec={z:x%mod for z,x in out.items() if x%mod}
            return {state:x for (state,used),x in vec.items() if used==len(T)}
        cut=len(T)//2
        out=Counter()
        for L in combinations(T,cut):
            R=tuple(a for a in T if a not in L)
            sign=(-1)**sum(a>b for a in L for b in R)
            for mid in range(lo+cut,hi-len(R)+1):
                left=grouped(u,lo,mid,L,U,True)
                for z,x in left.items():
                    for y,w in grouped(z,mid,hi,R,U,last).items():
                        out[y]+=sign*x*w
        return {z:x%mod for z,x in out.items() if x%mod}
    need=max((i+1 for i,t in enumerate(F) if t[0]),default=0)
    L=min(N,2*h-2)
    ans=0
    for k in range(L+1):
        coeff=sum((-1)**j*comb(N-k,j) for j in range(L-k+1))%mod
        if not coeff:
            continue
        for T in combinations(range(N),k):
            for U in subsets(tuple(a for a in range(N) if a not in T)):
                if not U and k<N:
                    continue
                if explicit:
                    vals=Counter()
                    for S in combinations(range(N),k):
                        vals.update(scan((0,0),0,N,S,T,U))
                else:
                    vals=grouped((0,0),0,N,T,U,False)
                ans+=coeff*(-1)**(N-k-len(U))*sum(x for (i,j),x in vals.items() if not j and i>=need)
    return ans%mod


def sign_tests():
    from itertools import permutations
    tests=0
    for n in range(1,8):
        S=list(subsets(range(n)))
        for w in permutations(range(n)):
            vals=Counter()
            for Q0 in S:
                vals[len(Q0)]+=(-1)**sum(w[i]>w[j] for i,j in combinations(Q0,2))
            for h in range(1,6):
                L=min(n,2*h-2)
                ans=sum(vals[k]*sum((-1)**j*comb(n-k,j) for j in range(L-k+1)) for k in range(L+1))
                assert (ans-vals[n])%(1<<h)==0
                tests+=1
    return tests


def audit():
    out=[]
    def check(E,h,low=False):
        n=len(E)//2
        nu=nullity(n,E)
        x=direct(n,E)
        assert x%(1<<(n+ceil4(nu)))==0
        y,stats=solve(n,E,h)
        assert (x>>(n+ceil4(nu)))%(1<<h)==y
        if low:
            assert solve(n,E,h,True)[0]==y
        out.append(dict(n=n,nu=nu,h=h,answer=x,edges=E,digits=y,streamed=low,stats=stats))
    for n in range(5,12):
        E=[(i,(i+j)%n) for i in range(n) for j in (1,2)]
        for h in (1,2,3):
            check(E,h,n<=8)
        p=Random(n).sample(range(n),n)
        check([(p[i],p[j]) for i,j in E],3,n<=6)
    for n,steps,h in [(9,(1,3),2),(12,(2,3),2),(5,(1,2),5),(6,(1,2),5)]:
        check([(i,(i+j)%n) for i in range(n) for j in steps],h,n==5)
    for f in (2,3):
        E=[(i,(i+j)%12) for i in range(12) for j in (2,3) if (i,j)!=(0,f)]
        E.extend((12+i,12+(i+j)%5) for i in range(5) for j in (1,2) if (i,j)!=(0,1))
        check(E+[(0,13),(12,f)],2)
    return out


def factor_tests():
    rng=Random(2026)
    results=[]
    for n in [2,4,6]:
        for h in [1,2,3,4]:
            forms=[[rng.randrange(1<<h) for i in range(n)] for k in range(n)]
            terms=[(True,ceil4(n),1,forms)]
            y=dense(n,terms,1<<h)
            assert y==stream(n,terms,h)
            if n<=4:
                assert y==stream(n,terms,h,True)
            results.append([n,h,y])
    return results


if __name__=='__main__':
    assert __debug__
    B=tuple((i,i+6) for i in range(6))
    assert gamma_low(B)==gamma(B)
    joined=partition(B)
    assert joined==gamma(B)+10*gamma(B[:3])**2
    data=dict(graphs=audit(),sign_tests=sign_tests(),factor_tests=factor_tests(),
              gamma_six=gamma(B),partition_six=joined,
              sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    print(len(data['graphs']),sum(t['streamed'] for t in data['graphs']),data['sign_tests'])
    (ROOT/'results/kernel_digits.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
