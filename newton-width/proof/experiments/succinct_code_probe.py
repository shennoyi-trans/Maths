"""Binary cut-connectivity probe for Pascal-transformed equality sources.

No tensor coefficient table is used. The measured lambda is the logarithm
of the mod-two cut rank of the source moment tensor after local restrictions.
Only k<=8 is exhaustive over all balanced cuts. Larger results are heuristic.
"""
from itertools import combinations
from pathlib import Path
import random,json,time


def rank(vectors):
    pivots={}
    for value in vectors:
        while value:
            j=value.bit_length()-1
            if j not in pivots:pivots[j]=value;break
            value^=pivots[j]
    return len(pivots)


def code(k,q,rng):
    columns=[];permutations=[]
    assert q%3==0
    variables=q*k//3
    for layer in range(3):
        permutation=list(range(variables));rng.shuffle(permutation)
        for offset in range(0,variables,k):
            perm=permutation[offset:offset+k];permutations.append(perm)
            for b in range(k-1):
                columns.append(sum(1<<perm[j] for j in range(k) if j&b==b))
    assert rank(columns)==variables-1
    return columns,permutations


def connectivity(columns,left):
    chosen=set(left)
    return rank([v for j,v in enumerate(columns) if j in chosen])+rank([v for j,v in enumerate(columns) if j not in chosen])-rank(columns)


def minimum_balanced(columns,rng,exact=False,restarts=8):
    n=len(columns);half=n//2;best=n;bestleft=None;checks=0
    if exact:
        for left in combinations(range(n),half):
            value=connectivity(columns,left);checks+=1
            if value<best:best=value;bestleft=list(left)
    else:
        for restart in range(restarts):
            left=set(rng.sample(range(n),half))
            value=connectivity(columns,left);checks+=1
            while True:
                improvement=None
                trials=[(a,b) for a in sorted(left) for b in range(n) if b not in left]
                rng.shuffle(trials)
                for a,b in trials:
                    candidate=(left-{a})|{b};v=connectivity(columns,candidate);checks+=1
                    if v<value:
                        improvement=(candidate,v);break
                if improvement is None:break
                left,value=improvement
            if value<best:best=value;bestleft=sorted(left)
    return {'smallest_observed_lambda':best,'left_witness':bestleft,'cut_checks':checks,'all_balanced_cuts_checked':exact}


def moment_identity_audit():
    # k=4, q=2, L=16 full packets, with one repeated filler bit per packet.
    from itertools import product
    import math
    from batch_cauchy_channel import smith_valuations_mod
    k=4;q=2;L=16;perms=[[0,1,2,3],[1,3,0,2]]
    cols=[sum(1<<perm[j] for j in range(k) if j&b==b) for perm in perms for b in range(k-1)]
    # Remove beta_(k-1) from the exposed axes by setting it to one.
    moments={}
    for beta in product([0,1],repeat=q*(k-1)):
        total=0
        for assignment in product([0,1],repeat=k+q):
            term=1
            for packet,perm in enumerate(perms):
                X=[assignment[perm[j]] for j in range(k)]+[assignment[k+packet]]*(L-k)
                for b in range(k):
                    exponent=1 if b==k-1 else beta[packet*(k-1)+b]
                    term*=pow(sum(math.comb(j,b)*X[j] for j in range(L)),exponent,2)
            total^=term%2
        moments[beta]=total
    # The map from U to the projected code has a one-dimensional kernel.
    # Every projected codeword is counted twice, so this naive source is EVEN.
    # Pin one U variable ONLY in the reference computation. Below we remove
    # this pin from the actual source by a mod-four complement-pair argument.
    pinned={}
    for beta in product([0,1],repeat=q*(k-1)):
        total=0
        for assignment_tail in product([0,1],repeat=k-1+q):
            assignment=(0,)+assignment_tail
            term=1
            for packet,perm in enumerate(perms):
                X=[assignment[perm[j]] for j in range(k)]+[assignment[k+packet]]*(L-k)
                for b in range(k):
                    exponent=1 if b==k-1 else beta[packet*(k-1)+b]
                    term*=pow(sum(math.comb(j,b)*X[j] for j in range(L)),exponent,2)
            total^=term%2
        pinned[beta]=total
    assert not any(moments.values()) and any(pinned.values())
    unpinned_halves=[];unpinned_full=[]
    for parity_shift in [0,1]:
        half={};full={}
        for beta in product([0,1],repeat=q*(k-1)):
            total=0
            for assignment in product([0,1],repeat=k+q):
                term=1
                for packet,perm in enumerate(perms):
                    X=[assignment[perm[j]] for j in range(k)]+[assignment[k+packet]]*(L-k)
                    for b in range(k):
                        exponent=(1+parity_shift*(packet==0)) if b==k-1 else beta[packet*(k-1)+b]
                        term*=pow(sum(math.comb(j,b)*X[j] for j in range(L)),exponent)
                total+=term
            assert total%2==0
            full[beta]=total
            half[beta]=(total//2)%2
            assert half[beta]==pinned[beta]*int((sum(beta)+q+parity_shift)%2==0)
        unpinned_halves.append(half)
        unpinned_full.append(full)
    # Physical packet length is 2*L=32, so a=5 and w_b=a+1+b+v2(b!).
    def valuation(value):
        return (value&-value).bit_length()-1
    weights=[6+b+valuation(math.factorial(b)) for b in range(k)]
    budget=q*sum(weights)+weights[-1];precision=budget+2;weighted_checks=0
    for left in combinations(range(len(cols)),len(cols)//2):
        right=[i for i in range(len(cols)) if i not in left]
        matrix=[]
        for a in product([0,1],repeat=len(left)):
            row=[]
            for b in product([0,1],repeat=len(right)):
                beta=[0]*len(cols)
                for i,v in zip(left,a):beta[i]=v
                for i,v in zip(right,b):beta[i]=v
                row.append(pinned[tuple(beta)])
            matrix.append(row)
        actual=sum(e<1 for e in smith_valuations_mod(matrix,1))
        assert actual==2**connectivity(cols,left)
        restricted_ranks=[]
        for half in unpinned_halves:
            mat=[]
            for a in product([0,1],repeat=len(left)):
                row=[]
                for b in product([0,1],repeat=len(right)):
                    beta=[0]*len(cols)
                    for i,v in zip(left,a):beta[i]=v
                    for i,v in zip(right,b):beta[i]=v
                    row.append(half[tuple(beta)])
                mat.append(row)
            restricted_ranks.append(sum(e<1 for e in smith_valuations_mod(mat,1)))
        assert 2*max(restricted_ranks)>=actual
        for shift,full in enumerate(unpinned_full):
            mat=[]
            for a in product([0,1],repeat=len(left)):
                row=[]
                for b in product([0,1],repeat=len(right)):
                    beta=[0]*len(cols)
                    for i,v in zip(left,a):beta[i]=v
                    for i,v in zip(right,b):beta[i]=v
                    weight=(q+shift)*weights[-1]+sum(weights[j%(k-1)]*v for j,v in enumerate(beta))
                    row.append(full[tuple(beta)]*2**weight%(1<<precision))
                mat.append(row)
            weighted_rank=sum(e<precision for e in smith_valuations_mod(mat,precision))
            assert weighted_rank>=restricted_ranks[shift]
            weighted_checks+=1
    return {'k':k,'q':q,'L':L,'unpinned_mod_two_source':'identically zero',
            'reference_pinned_source_cut_rank_identity_verified':True,
            'unpinned_mod_four_parity_filters_verified':True,
            'unpinned_rank_bound_verified_at_all_balanced_cuts':True,
            'weighted_precision':precision,'weighted_smith_checks':weighted_checks,
            'caveat':'Full equality-source packet identity; the asymptotic source packing schedule and a large-k all-order bound remain unproved.'}


def main():
    rng=random.Random(2026103002);results=[]
    for k,q in [(4,3),(8,3),(16,3),(32,3),(8,6),(8,12)]:
        start=time.perf_counter();cols,perms=code(k,q,rng)
        out=minimum_balanced(cols,rng,k<=8 and q==3,restarts=6)
        out.update(k=k,packets=q,mode_bits=len(cols),code_dimension=rank(cols),
                   permutations=perms,seconds=time.perf_counter()-start)
        results.append(out);print(json.dumps(out),flush=True)
    data={'seed':2026103002,'cases':results,'moment_audit':moment_identity_audit(),
          'scope':'Candidate equality-source code obstruction. No large-k all-order bound or asymptotic packing embedding.'}
    (Path(__file__).resolve().parents[1]/'results'/'succinct_code_probe.json').write_text(json.dumps(data,indent=2),encoding='utf-8')


if __name__=='__main__':main()
