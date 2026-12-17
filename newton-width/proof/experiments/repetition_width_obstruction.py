"""Exact order certificates for connected legal repeated torus layouts.

Replicate the existing GF(4) full-label core. At the wrap of the Y-cycle,
port-1 edges move to the next repetition block. The graph stays connected
and has invertible adjacency for power-of-two repetition counts.
Aligned tiles preserve labels; independently permuting repetitions at
the second slot is another legal choice. Reported order widths are upper
bounds, not optimized all-order lower bounds.
"""
from pathlib import Path
from collections import Counter
import json,random,time
from succinct_code_probe import rank


def prefix_ranks(cols,order):
    pivots={};out=[0]
    for i in order:
        x=cols[i]
        while x:
            p=x.bit_length()-1
            if p not in pivots:pivots[p]=x;break
            x^=pivots[p]
        out.append(len(pivots))
    return out


def profile(cols,order):
    forward=prefix_ranks(cols,order);backward=prefix_ranks(cols,order[::-1]);n=len(cols);r=forward[-1]
    costs=[forward[j]+backward[n-j]-r for j in range(n+1)]
    return costs,r


def load_base():
    root=Path(__file__).resolve().parents[1]
    data=json.loads((root/'results/legal_newton_torus_graphs.json').read_text())['0']
    E=data['edges'];tiles=data['tile_edges'];n=len(E)//3
    P=[E[3*z+1][1]-n for z in range(n)];Q=[E[3*z+2][1]-n for z in range(n)]
    assert all(E[3*z][1]==n+z and P[Q[z]]==Q[P[z]] for z in range(n))
    wraps=[]
    for z in range(n):
        tie=z%2;word=z//2;digits=[0]*5
        for j in range(4,-1,-1):digits[j]=word%4;word//=4
        Y=tie+2*sum(digits[j]*4**p for p,j in enumerate([0,2,3,4]))
        if Y==511:wraps.append(z)
    assert len(wraps)==4
    return E,tiles,P,Q,set(wraps)


def main():
    start=time.perf_counter();root=Path(__file__).resolve().parents[1]
    E,base_tiles,P,Q,wraps=load_base();n=len(P);m0=3*n;X=len(wraps)
    # Every elementary face gives a cycle, independent of slot wiring.
    faces=[]
    for z in range(n):
        f=sum(1<<e for e in [3*z+1,3*P[z],3*P[z]+2,3*Q[z]+1,3*Q[z],3*z+2])
        assert f.bit_count()==6
        syndrome=0
        for e in range(m0):
            if f>>e&1:
                a,b=E[e];syndrome^=(1<<a)|(1<<b)
        assert syndrome==0;faces.append(f)
    assert rank(faces)==n-1
    edge_modes={}
    for t,(e0,e1) in enumerate(base_tiles):edge_modes[e0]=(1<<(2*t))|(1<<(2*t+1));edge_modes[e1]=1<<(2*t+1)
    transformed=[]
    for f in faces:
        y=0
        while f:
            bit=f&-f;f^=bit;y^=edge_modes[bit.bit_length()-1]
        transformed.append(y)
    assert rank(transformed)==n-1 and max(x.bit_count() for x in transformed)<=12
    # Two noncontractible cycles complete the torus cycle space.
    for perm,role in [(P,1),(Q,2)]:
        z=0;cycle=0
        while True:
            cycle^=(1<<(3*z+role))|(1<<(3*perm[z]))
            z=perm[z]
            if z==0:break
        y=0
        while cycle:
            bit=cycle&-cycle;cycle^=bit;y^=edge_modes[bit.bit_length()-1]
        transformed.append(y)
    assert rank(transformed)==n+1
    cases=[];rng=random.Random(2026103107)
    for F in [1,2,4,8]:
        B=[]
        for block in range(F):
            for z in range(n):
                for b,target in enumerate([z,P[z],Q[z]]):
                    nextblock=(block+1)%F if b==1 and z in wraps else block
                    B.append((1<<(block*n+z))|(1<<(F*n+nextblock*n+target)))
        assert rank(B)==2*F*n-1
        for rule in ['aligned','local_pairs','global']:
            if F==1 and rule!='aligned':continue
            if rule=='local_pairs' and F<4:continue
            if rule=='global' and F>4:continue
            perms=[]
            for _ in base_tiles:
                p=list(range(F))
                if rule=='global':rng.shuffle(p)
                if rule=='local_pairs':
                    for block in range(0,F,2):
                        if rng.randrange(2):p[block],p[block+1]=p[block+1],p[block]
                perms.append(p)
            cols=[];tile_edges=[]
            for block in range(F):
                for t,(e0,e1) in enumerate(base_tiles):
                    x=block*m0+e0;y=perms[t][block]*m0+e1
                    cols.extend([B[x]^B[y],B[y]]);tile_edges.append((x,y))
            assert len(set(e for pair in tile_edges for e in pair))==F*m0
            costs,r=profile(cols,list(range(len(cols))))
            macro=[costs[j*m0] for j in range(F+1)]
            if rule=='aligned':
                assert all(v==2*X-1 for v in macro[1:-1])
                assert max(costs)<=2*X-1+m0//2
            # Independent direct-rank checks of selected cuts.
            for at in sorted({0,m0//2,len(cols)//2,len(cols)-m0//2,len(cols)}):
                assert costs[at]==rank(cols[:at])+rank(cols[at:])-r
            if F==1:
                for word in transformed:
                    syndrome=0
                    while word:
                        bit=word&-word;word^=bit;syndrome^=cols[bit.bit_length()-1]
                    assert syndrome==0
                for at in [m0//4,m0//2,3*m0//4]:
                    mask=(1<<at)-1;full=(1<<m0)-1
                    assert rank([x&mask for x in transformed])+rank([x&(full^mask) for x in transformed])-(n+1)==costs[at]
            row={'repetitions':F,'slot_rule':{'aligned':'within each repetition','global':'independent repetition permutations','local_pairs':'only adjacent repetition pairs'}[rule],
                'modes':len(cols),'column_rank':r,'certified_order_max_connectivity':max(costs),
                'macro_cut_connectivities':macro,'order':'block, then base tile, then its two Newton modes',
                'aligned_uniform_upper_bound':2*X-1+m0//2 if rule=='aligned' else None}
            cases.append(row);print(json.dumps(row),flush=True)
    out={'base_gadgets_per_side':n,'base_modes':m0,'seam_edges_per_side':X,
        'elementary_face_cycles':len(faces),'face_cycle_span_dimension':rank(faces),
        'transformed_face_word_weight_histogram':dict(Counter(x.bit_count() for x in transformed[:-2])),
        'complete_cycle_code_dimension':rank(transformed),'cycle_duality_cut_checks':3,
        'cases':cases,'seconds':time.perf_counter()-start,
        'scope':'All repetition/slot choices reuse exactly the legal full labels. The listed widths are verified particular-order upper bounds. The theoretical aligned-family bound is independent of repetition count.'}
    (root/'results/repetition_width_obstruction.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
    print(json.dumps({k:v for k,v in out.items() if k!='cases'}),flush=True)


if __name__=='__main__':main()
