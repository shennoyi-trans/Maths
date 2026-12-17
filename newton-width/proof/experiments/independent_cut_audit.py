"""Exact all-cut algebraic checks for independent Newton slot permutations.

The small torus models below check the algebra; they do not implement
the r=64 full-label SAT placement. No small-model scaling is asserted.
"""
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
from math import comb,log2
from fractions import Fraction
import json,random,time
import numpy as np
from succinct_code_probe import rank


def torus(X,Y):
    N=X*Y
    return [(x*Y+y,N+xx*Y+yy) for x in range(X) for y in range(Y)
            for xx,yy in [(x,y),(x,(y+1)%Y),((x+1)%X,y)]]


def cycle_basis(cols):
    piv={};basis=[]
    for j,x in enumerate(cols):
        word=1<<j
        while x:
            b=x.bit_length()-1
            if b not in piv:piv[b]=(x,word);break
            y,z=piv[b];x^=y;word^=z
        if not x:basis.append(word)
    return basis


def words(basis):
    out=[0]
    for v in basis:out += [x^v for x in out]
    return out


def columns(X,flips):
    # F=2, base gadget x, packet role p, local slot j=x; K=X.
    E=torus(X,2);B=[(1<<u)|(1<<v) for u,v in E];cols=[];packets=[]
    for p in range(3):
        for f in range(2):
            slot=[3*(2*j+(f^flips[p][j]))+p for j in range(X)]
            packets.append(slot)
            for b in range(X):
                value=0
                for j,e in enumerate(slot):
                    if j&b==b:value^=B[e]
                cols.append(value)
    return E,B,cols,packets


def all_cuts(cols,K):
    m=len(cols);basis=cycle_basis(cols);k=len(basis)
    counts=np.zeros(1<<m,dtype=np.uint16);counts[words(basis)]=1
    for b in range(m):
        step=1<<b;v=counts.reshape(-1,2*step);v[:,step:]+=v[:,:step]
    log=np.zeros(1<<k|1,dtype=np.int8)
    for j in range(k+1):log[1<<j]=j
    dims=log[counts];cost=k-dims-dims[::-1]
    index=np.arange(1<<m,dtype=np.uint32)
    pop=np.array([x.bit_count() for x in range(65536)],dtype=np.uint8)
    balanced=pop[index&65535]+pop[index>>16]==m//2
    chosen=index[balanced];values=cost[balanced];minimum=int(values.min())
    split=np.zeros(len(chosen),dtype=np.uint8)
    for j in range(m//K):
        mask=((1<<K)-1)<<(j*K);local=chosen&mask;split+=(local!=0)&(local!=mask)
    by_split={str(q):int(values[split==q].min()) for q in set(map(int,split))}
    fiber=[]
    for selected in product(range(2),repeat=3):
        mask=sum(((1<<K)-1)<<((2*p+f)*K) for p,f in enumerate(selected))
        fiber.append(int(cost[mask]))
    hist=Counter(map(int,values));z={str(t):sum(n*(1<<(t*(k-lam))) for lam,n in hist.items()) for t in range(1,9)}
    result={'m':m,'k':k,'all_balanced_cuts':comb(m,m//2),'minimum_balanced_lambda':minimum,
            'minimum_witness':int(chosen[np.argmin(values)]),'minimum_by_partial_packet_count':by_split,
            'fiber_balanced_whole_packet_minimum':min(fiber),'balanced_lambda_histogram':dict(sorted(hist.items())),
            'moments_Z_t':z}
    witness=result['minimum_witness']
    result['witness_shortened_dimensions']=[int(dims[witness]),int(dims[((1<<m)-1)^witness])]
    result['witness_mode_indices_by_packet']=[[b for b in range(K) if witness>>(p*K+b)&1] for p in range(m//K)]
    # Check the zeta transform against direct column ranks on the witness.
    I=[c for j,c in enumerate(cols) if witness>>j&1];J=[c for j,c in enumerate(cols) if not witness>>j&1]
    assert len(I)-rank(I)==result['witness_shortened_dimensions'][0]
    assert len(J)-rank(J)==result['witness_shortened_dimensions'][1]
    assert rank(I)+rank(J)-rank(cols)==minimum
    if m<=12:
        unions=Counter(x|y for x,y in product(words(basis),repeat=2))
        support_Z2=0
        for u,nu in unions.items():
            for v,nv in unions.items():
                a=u.bit_count();b=v.bit_count()
                if not u&v and a<=m//2 and b<=m//2:
                    support_Z2+=nu*nv*comb(m-a-b,m//2-a)
        assert support_Z2==z['2']
        result['independent_support_union_Z2']=support_Z2
        best=[0]*(1<<m)
        for mask in range(1,1<<m):
            bits=mask;v=m
            while bits:
                bit=bits&-bits;bits^=bit;v=min(v,max(best[mask^bit],int(cost[mask])))
            best[mask]=v
        result['exact_minimax_width']=best[-1]
    return result


def poly_mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c


def local_average_numerator(hist,K):
    # q=2 bits encodes the two cycle replicas. Enumerate all 2^K
    # slot permutations, without conditioning on an information set.
    total=[0]*(2*K+1)
    for flip in product(range(2),repeat=K):
        poly=[1]
        for f in range(2):
            z=[hist[j][f^flip[j]] for j in range(K)]
            for b in range(K):
                # Inverse of the transpose Pascal matrix: xor j subset b.
                value=0
                for j in range(K):
                    if j&b==j:value^=z[j]
                if value==3:poly=[0];break
                poly=poly_mul(poly,[1,1] if value==0 else ([0,1] if value==1 else [1]))
        for j,v in enumerate(poly):total[j]+=v
    return total


def moment_histogram_check():
    K=2;E=torus(K,2);B=[(1<<u)|(1<<v) for u,v in E]
    C=words(cycle_basis(B));cache={};total=0
    for x,y in product(C,repeat=2):
        poly=[1]
        for p in range(3):
            hist=tuple(tuple(sorted((x>>(3*(2*j+f)+p)&1)|((y>>(3*(2*j+f)+p)&1)<<1) for f in range(2))) for j in range(K))
            if hist not in cache:cache[hist]=local_average_numerator(hist,K)
            poly=poly_mul(poly,cache[hist])
        total+=poly[len(E)//2] if len(poly)>len(E)//2 else 0
    return Fraction(total,2**(3*K)),len(cache)


def graph_and_rounding_checks():
    E=torus(2,2);B=[(1<<u)|(1<<v) for u,v in E];r=rank(B);maxb=0
    for mask in range(1,1<<len(E)):
        if mask==(1<<len(E))-1:continue
        L=[B[j] for j in range(len(E)) if mask>>j&1];R=[B[j] for j in range(len(E)) if not mask>>j&1]
        u=0;v=0
        for z in L:u|=z
        for z in R:v|=z
        b=(u&v).bit_count();lam=rank(L)+rank(R)-r
        assert 6*lam>=b;maxb=max(maxb,b)
    cases=0
    for K,F in [(2,4),(4,4),(2,6)]:
        for a in product(range(K+1),repeat=F):
            s=sum(a);L=sum(min(x,K-x) for x in a);imb=abs(s-F*K//2)
            D=s+F*K//2-2*sum(sorted(a,reverse=True)[:F//2])
            brute=min(sum(K-a[f] if f in chosen else a[f] for f in range(F)) for chosen in combinations(range(F),F//2))
            assert D==brute and D<=2*L+imb;cases+=1
    eps=1/32;h=-eps*log2(eps)-(1-eps)*log2(1-eps)
    gap=2-3/2-h-eps*log2(3)-2*log2(129)/128
    assert gap>1/8
    return {'graphic_cuts_checked':4094,'rounding_profiles_checked':cases,'worst_bound_exponent_at_K2_F128':gap}


def histogram_tree_bound_check():
    # Genuine two-fold cover of the cubic, 3-connected cube base.
    X,Y0,F=2,2,2;N0=X*Y0;E=torus(X,F*Y0)
    B=[(1<<u)|(1<<v) for u,v in E];C=words(cycle_basis(B))
    fibers=[[3*(x*F*Y0+f*Y0+y)+b for f in range(F)]
            for x in range(X) for y in range(Y0) for b in range(3)]
    types=Counter(tuple(sum(word>>e&1 for e in fiber) for fiber in fibers) for word in C)
    for hist,count in types.items():
        multinomial_product=1
        for h in hist:multinomial_product*=comb(F,h)
        assert count**(3*N0)<=multinomial_product**(N0+1)
    return {'physical_cycle_codewords':len(C),'histograms':len(types),
            'all_half_occupied_histogram_actual_count':types.get((1,)*(3*N0),0),
            'coarse_bound_for_that_histogram':2**(N0+1)}


def main():
    start=time.perf_counter();checks=graph_and_rounding_checks();checks['tree_histogram_bound']=histogram_tree_bound_check();small=[]
    # Fix one slot per packet to identity; this quotients only the
    # irrelevant packet-copy naming, preserving every cut statistic.
    for bits in product(range(2),repeat=3):
        flips=[[0,b] for b in bits];E,B,cols,packets=columns(2,flips)
        row=all_cuts(cols,2);row['slot_flips']=flips;small.append(row)
    mean=Fraction(sum(x['moments_Z_t']['1'] for x in small),len(small))
    from_hist,types=moment_histogram_check();assert mean==from_hist
    rng=random.Random(2026110102);large=[]
    for trial in range(3):
        flips=[[0]+[rng.randrange(2) for _ in range(3)] for p in range(3)]
        E,B,cols,packets=columns(4,flips);row=all_cuts(cols,4);row['slot_flips']=flips;large.append(row)
        print(json.dumps({'K':4,'trial':trial,'minimum':row['minimum_balanced_lambda'],'by_split':row['minimum_by_partial_packet_count']}),flush=True)
    out={'scope':'Algebraic torus models, not full-label SAT layouts. All balanced cuts are exhaustive in each reported model.',
         'checks':checks,'K2_exhaustive_fiber_ensemble':small,'K4_samples':large,
         'histogram_formula_mean_Z1':str(from_hist),'histogram_local_types_evaluated':types,
         'seconds':time.perf_counter()-start}
    root=Path(__file__).resolve().parents[1];(root/'results/independent_cut_audit.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
    print(json.dumps({'checks':checks,'mean_Z1':str(mean),'seconds':out['seconds']}))


if __name__=='__main__':main()
