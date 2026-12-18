"""Actual SAT root subdivision, certified labels, and full packet packing.

Small-r experiments test the packing identities. They do not instantiate
the asymptotic r=64 size regime. Labels are sampled with a fixed seed and
accepted only after the exact conditional-expectation target is checked.
"""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
import json,random,math


def root(n,rng):
    # Three permutation matchings, resampled to avoid repeated variables
    # within clauses. Every variable has three occurrences.
    while True:
        permutations=[]
        for _ in range(3):
            p=list(range(n));rng.shuffle(p);permutations.append(p)
        clauses=[[permutations[j][i] for j in range(3)] for i in range(n)]
        if all(len(set(c))==3 for c in clauses):break
    # Old rows: n clause tensors and n trivalent equality tensors.
    # New columns: one binary equality tensor for each original edge.
    edges=[]
    for c,variables in enumerate(clauses):
        for v in variables:
            col=len(edges)//2
            edges.extend([(c,col),(n+v,col)])
    return clauses,edges,2*n,3*n


def labels_and_packets(n,r,a,seed):
    rng=random.Random(seed);clauses,edges,nrows,ncols=root(n,rng)
    labels=list(product(range(r),repeat=a));N=len(labels);D=N*N;L=1<<a;M=len(edges)
    assert M>=2*D*D*3 and M>=L*D
    for trial in range(1000):
        rowlabels=[rng.choice(labels) for _ in range(nrows)]
        collabels=[rng.choice(labels) for _ in range(ncols)]
        loads=Counter((rowlabels[u],collabels[v]) for u,v in edges)
        # D*variance = D*sum X^2-M^2, avoiding rational arithmetic.
        scaled_variance=D*sum(v*v for v in loads.values())-M*M
        if scaled_variance<=2*M*3*D:break
    else:raise AssertionError('no certified labeling')
    H=((max(loads.values())+L-1)//L)*L
    assert H*D<=3*M
    buckets=defaultdict(list)
    for eid,(u,v) in enumerate(edges):buckets[rowlabels[u],collabels[v]].append(eid)
    types=defaultdict(list)
    for x in labels:
        for y in labels:
            typ=tuple(tuple(sorted(pair)) for pair in zip(x,y))
            types[typ].append((x,y))
    packets=[]
    for typ,pairs in sorted(types.items()):
        unequal=sum(x!=y for x,y in typ)
        copies=1<<(a-unequal)
        for packet_index in range(H//copies):
            packet=[None]*L;cursor=Counter()
            for slot in range(L):
                x=[];y=[]
                for i,(lo,hi) in enumerate(typ):
                    bit=(slot>>i)&1
                    if lo==hi:x.append(lo);y.append(lo)
                    elif bit==0:x.append(lo);y.append(hi)
                    else:x.append(hi);y.append(lo)
                key=(tuple(x),tuple(y));index=packet_index*copies+cursor[key];cursor[key]+=1
                if index<len(buckets[key]):packet[slot]=buckets[key][index]
            assert all(v==copies for v in cursor.values())
            packets.append((typ,packet))
    observed=[e for _,p in packets for e in p if e is not None]
    assert sorted(observed)==list(range(M))
    assert len(packets)==H*D//L
    for typ,packet in packets:
        for slot,e in enumerate(packet):
            if e is None:continue
            u,v=edges[e]
            for i,(lo,hi) in enumerate(typ):
                assert sorted([rowlabels[u][i],collabels[v][i]])==[lo,hi]
                if lo!=hi:assert (rowlabels[u][i]==hi)==bool((slot>>i)&1)
    degrees=Counter(v for _,v in edges)
    assert set(degrees.values())=={2}
    group_ports=[]
    for i in range(a):
        rr=Counter(rowlabels[u][i] for u,_ in edges)
        cc=Counter(collabels[v][i] for _,v in edges)
        assert max(rr.values())<=3*M/r and max(cc.values())<=3*M/r
        group_ports.append({'row':[rr[g] for g in range(r)],'column':[cc[g] for g in range(r)]})
    # For coordinate zero, compile the exact binary linear moment map of
    # column equality tensors, omitting local tiles. Account for its fibers.
    from succinct_code_probe import rank
    groups=[]
    for g in range(r):
        variables=[v for v in range(ncols) if collabels[v][0]==g]
        index={v:j for j,v in enumerate(variables)}
        per_packet=[];visible=set()
        for typ,packet in packets:
            if typ[0][0]==typ[0][1] or g not in typ[0]:continue
            parity=0 if typ[0][1]==g else 1
            tile=[packet[parity+2*j] for j in range(L//2)]
            cols=[]
            for b in range(L//2):
                vector=0
                for j,e in enumerate(tile):
                    if e is not None and j&b==b:
                        v=edges[e][1]
                        assert v in index
                        vector ^= 1<<index[v]
                        visible.add(v)
                cols.append(vector)
            per_packet.append(cols)
        profiles=[]
        for k in sorted({1,max(1,L//4),L//2}):
            columns=[v for block in per_packet for v in block[:k]]
            image_rank=rank(columns);fibers=len(variables)-image_rank
            profiles.append({'modes_per_tile':k,'mode_axes':len(columns),'active_variables':len(variables),
                             'binary_map_rank':image_rank,'fiber_dimension':fibers,
                             'exact_unused_variables':len(variables)-len(visible),
                             'fiber_after_removing_unused':len(visible)-image_rank,
                             'raw_moment_mod_two_zero':fibers>0})
        groups.append({'group':g,'profiles':profiles})
    return {'n':n,'r':r,'a':a,'edges':M,'max_degree':3,'label_pair_classes':D,
            'sample_trials':trial+1,'scaled_load_variance':scaled_variance,
            'scaled_variance_bound':2*M*3*D,'padding_height':H,
            'packets':len(packets),'packet_slots':L,'all_slots_and_labels_verified':True,
            'group_ports':group_ports,'source_moment_maps':groups,
            'scope':'Certified packing of subdivided 3-CNF root; moment maps are source marginals, not complete children.'}


def main():
    cases=[labels_and_packets(16,2,1,2026103003),
           labels_and_packets(256,2,2,2026103004),
           labels_and_packets(256,4,1,2026103005)]
    out={'cases':cases,'label_selection':'fixed-seed sampling plus exact potential certification; not a replay of the deterministic labeling algorithm'}
    (Path(__file__).resolve().parents[1]/'results'/'balanced_label_audit.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
    for c in cases:print(json.dumps(c),flush=True)


if __name__=='__main__':main()
