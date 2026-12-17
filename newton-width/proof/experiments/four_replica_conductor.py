"""Joint four-replica compatibility, retaining every physical cycle equation.

The legal probe uses the saved GF(4) packet layout. It samples one or
more four-dimensional subspaces; probability tails are not inferred.
"""
from pathlib import Path
from collections import Counter
from itertools import product,combinations
from math import comb,prod
import random,json,time,argparse
from succinct_code_probe import rank
from independent_cut_audit import columns,cycle_basis,words
from repetition_width_obstruction import load_base


def subspaces(k,r):
    # Canonical reduced-row-echelon generators, lowest pivot first.
    for piv in combinations(range(k),r):
        free=[(i,j) for i,p in enumerate(piv) for j in range(p+1,k) if j not in piv]
        for bits in range(1<<len(free)):
            rows=[1<<p for p in piv]
            for z,(i,j) in enumerate(free):
                if bits>>z&1:rows[i]|=1<<j
            yield rows


def encode(v,basis):
    out=0
    while v:
        bit=v&-v;v^=bit;out^=basis[bit.bit_length()-1]
    return out


def conductor(cols,W):
    m=len(cols);r=len(W)
    # Pack the tensor column S_j tensor (w_j^1,...,w_j^r).
    tcols=[];zeros=[]
    for j,col in enumerate(cols):
        q=sum(((w>>j)&1)<<a for a,w in enumerate(W));value=0
        if not q:zeros.append(j)
        while col:
            bit=col&-col;col^=bit;value^=q<<(r*(bit.bit_length()-1))
        tcols.append(value)
    kernel=cycle_basis(tcols)
    assert rank(W)==r
    for w in W:
        syndrome=0
        bits=w
        while bits:
            bit=bits&-bits;bits^=bit;syndrome^=cols[bit.bit_length()-1]
        assert syndrome==0
    total=0
    for x in tcols:total^=x
    assert total==0 # the all-one coloring always preserves W
    signatures=[0]*m
    for b,word in enumerate(kernel):
        while word:
            bit=word&-word;word^=bit;signatures[bit.bit_length()-1]|=1<<b
    groups=Counter(signatures);largest=max(groups.values())
    result={'conductor_dimension':len(kernel),'zero_coordinates':len(zeros),
            'largest_rigid_class':largest,'active_coordinates':m-len(zeros),
            'excess_over_zero_plus_constant':len(kernel)-len(zeros)-1,
            'balanced_cuts_excluded_by_rigid_class':2*largest>m}
    zero_mask=sum(1<<j for j in zeros);active_mask=((1<<m)-1)^zero_mask
    active_kernel=[w for w in kernel if w&active_mask]
    assert all(not(w&zero_mask) for w in active_kernel)
    assert len(active_kernel)==len(kernel)-len(zeros)
    if len(active_kernel)<=20:
        weights=Counter(v.bit_count() for v in words(active_kernel))
        result['active_kernel_weight_histogram']=dict(sorted(weights.items()))
        result['balanced_colorings_exact']=sum(n*comb(len(zeros),m//2-w) for w,n in weights.items() if 0<=m//2-w<=len(zeros))
    if len(kernel)<=20:
        balanced=[x for x in words(kernel) if x.bit_count()==m//2]
        result['balanced_colorings']=len(balanced)
        result['balanced_witnesses']=balanced
    return result


def exact_small():
    root=Path(__file__).resolve().parents[1]
    reference=json.loads((root/'results/independent_cut_audit.json').read_text())['K2_exhaustive_fiber_ensemble']
    out=[];g4=prod(16-2**j for j in range(4))
    for old in reference:
        E,B,cols,packets=columns(2,old['slot_flips']);basis=cycle_basis(cols);assert len(basis)==5
        records=[]
        for rows in subspaces(5,4):
            W=[encode(v,basis) for v in rows];row=conductor(cols,W)
            # Verify every accepted coloring directly against all four words.
            for mask in row['balanced_witnesses']:
                for w in W:
                    value=0
                    bits=w&mask
                    while bits:
                        bit=bits&-bits;bits^=bit;value^=cols[bit.bit_length()-1]
                    assert value==0
            records.append(row)
        assert len(records)==31
        z=old['moments_Z_t']
        primitive=z['4']-15*z['3']+70*z['2']-120*z['1']+64*comb(12,6)
        direct=g4*sum(x['balanced_colorings'] for x in records)
        assert primitive==direct
        out.append({'slot_flips':old['slot_flips'],'primitive_fourth_moment':primitive,
                    'rank4_subspaces':len(records),'subspaces_admitting_balanced_cut':sum(x['balanced_colorings']>0 for x in records),
                    'balanced_coloring_total':sum(x['balanced_colorings'] for x in records),
                    'largest_class_histogram':dict(sorted(Counter(x['largest_rigid_class'] for x in records).items())),
                    'zero_count_histogram':dict(sorted(Counter(x['zero_coordinates'] for x in records).items()))})
    assert sum(x['primitive_fourth_moment'] for x in out)==8*40320
    return out


def legal_probe(F,seed,aligned=False,conditioned=False):
    E0,tiles,P0,Q0,wraps=load_base();n0=len(P0);N=F*n0;m=3*N
    rng=random.Random(seed)
    P=[];Q=[];E=[]
    for f in range(F):
        for z in range(n0):
            P.append(((f+1)%F if z in wraps else f)*n0+P0[z])
            Q.append(f*n0+Q0[z])
    for z in range(N):E.extend([(z,N+z),(z,N+P[z]),(z,N+Q[z])])
    assert all(P[Q[z]]==Q[P[z]] for z in range(N))
    # Random face labels plus both winding labels sample the cycle code.
    q=[0]*m
    for z in range(N):
        value=rng.randrange(16)
        for e in [3*z+1,3*P[z],3*P[z]+2,3*Q[z]+1,3*Q[z],3*z+2]:q[e]^=value
    for perm,b in [(P,1),(Q,2)]:
        value=rng.randrange(16);z=0
        while True:
            q[3*z+b]^=value;q[3*perm[z]]^=value;z=perm[z]
            if z==0:break
    if conditioned:
        assert aligned and F%2==0
        q=[0]*m
        for part in range(2):
            ids=list(range(part*m//2,(part+1)*m//2))
            localcols=[sum(1<<v for v in E[e]) for e in ids]
            cb=cycle_basis(localcols);assert len(cb)==N//2-len(wraps)+1
            localwords=[0]*4
            for v in cb:
                choices=rng.randrange(16)
                for a in range(4):
                    if choices>>a&1:localwords[a]^=v
            for a,w in enumerate(localwords):
                while w:
                    bit=w&-w;w^=bit;q[ids[bit.bit_length()-1]]^=1<<a
    physical_syndrome=[0]*(2*N)
    for e,(x,y) in enumerate(E):physical_syndrome[x]^=q[e];physical_syndrome[y]^=q[e]
    assert not any(physical_syndrome)
    cols=[];modes=[]
    for e0,e1 in tiles:
        permutation=list(range(F))
        if not aligned:rng.shuffle(permutation)
        for f in range(F):
            x=f*3*n0+e0;y=permutation[f]*3*n0+e1
            bx=sum(1<<v for v in E[x]);by=sum(1<<v for v in E[y])
            cols.extend([bx^by,by]);modes.extend([q[x],q[x]^q[y]])
    W=[sum(((v>>b)&1)<<j for j,v in enumerate(modes)) for b in range(4)]
    assert rank(W)==4
    started=time.perf_counter();result=conductor(cols,W)
    result.update({'F':F,'K':2,'N0':n0,'m':m,'seed':seed,'seconds_for_conductor':time.perf_counter()-started})
    result.update({'aligned_control':aligned,'conditioned_on_hidden_cut':conditioned})
    if conditioned:
        mask=sum(3<<((p*F+f)*2) for p in range(len(tiles)) for f in range(F//2))
        assert mask.bit_count()==m//2
        for w in W:
            syn=0;bits=w&mask
            while bits:
                bit=bits&-bits;bits^=bit;syn^=cols[bit.bit_length()-1]
            assert syn==0
        assert result['balanced_colorings_exact']>0
        result['hidden_cut_lambda']=2*len(wraps)-1
    return result


def main():
    p=argparse.ArgumentParser();p.add_argument('--large',action='store_true');args=p.parse_args()
    start=time.perf_counter();small=exact_small();large=[]
    for F in ([1,2,4] if args.large else [1,2]):
        row=legal_probe(F,2026110104+F);large.append(row);print(json.dumps(row),flush=True)
    controls=[legal_probe(4,2026110110,aligned=True),legal_probe(4,2026110110,aligned=True,conditioned=True)]
    for row in controls:print(json.dumps({k:v for k,v in row.items() if k!='balanced_colorings_exact'}),flush=True)
    out={'small_exact':small,'legal_samples':large,'aligned_controls':controls,'seconds':time.perf_counter()-start,
         'scope':'Exact compatibility checks. Large records sample one joint layout/four-subspace per F and are not a tail estimate.'}
    root=Path(__file__).resolve().parents[1]
    (root/'results/four_replica_conductor.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
    print(json.dumps({'small_primitive_mean':40320,'seconds':out['seconds']}))


if __name__=='__main__':main()
