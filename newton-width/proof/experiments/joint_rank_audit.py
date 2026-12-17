"""Exact rank branches and scalar-reference cuts. Small tori are algebra tests.

Constructed witnesses are explicitly conditioned fixtures, not random samples
from the target full-label layout. Every certificate includes actual matrices.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import hashlib
import json
import random

from independent_cut_audit import columns, cycle_basis, words, all_cuts, torus
from four_replica_conductor import conductor, encode
from succinct_code_probe import rank

ROOT = Path(__file__).resolve().parents[1]


def symbols(frame, m):
    return [sum(((w >> j) & 1) << a for a, w in enumerate(frame)) for j in range(m)]


def branch(q, cut):
    left = rank([x for j, x in enumerate(q) if cut >> j & 1])
    right = rank([x for j, x in enumerate(q) if not cut >> j & 1])
    joint = rank([x | ((x if cut >> j & 1 else 0) << 4) for j, x in enumerate(q)])
    assert joint == left + right
    return left, right, joint


def connectivity(cols, cut):
    return (rank([c for j, c in enumerate(cols) if cut >> j & 1])
            + rank([c for j, c in enumerate(cols) if not cut >> j & 1]) - rank(cols))


def to_physical(q, packets):
    out = [0]*len(q)
    K = len(packets[0])
    for p, packet in enumerate(packets):
        for b, edge in enumerate(packet):
            for j in range(K):
                if j & b == j:
                    out[edge] ^= q[p*K+j]
    return out


def assert_cycle(values, incidence):
    syndrome = 0
    for x, col in zip(values, incidence):
        while col:
            bit = col & -col
            col ^= bit
            syndrome ^= x << (4*(bit.bit_length()-1))
    assert syndrome == 0


def witness_record(frame, cut, cols, incidence, packets):
    m = len(cols)
    q = symbols(frame, m)
    assert rank(frame) == 4 and cut.bit_count() == m//2
    t = [x if cut >> j & 1 else 0 for j, x in enumerate(q)]
    v, u = to_physical(q, packets), to_physical(t, packets)
    assert_cycle(v, incidence)
    assert_cycle(u, incidence)
    ranks = branch(q, cut)
    assert rank([x | (y << 4) for x, y in zip(v,u)]) == ranks[2]
    k = m-rank(cols)
    lam = connectivity(cols, cut)
    assert ranks[2] <= k-lam
    active = sum(1 << j for j, x in enumerate(q) if x)
    K = len(packets[0])
    counts = [((cut & active) >> (p*K) & ((1<<K)-1)).bit_count() for p in range(len(packets))]
    ac = [(active >> (p*K) & ((1<<K)-1)).bit_count() for p in range(len(packets))]
    dist = sum(counts)+sum(sorted(a-2*b for a,b in zip(ac,counts))[:len(packets)//2])
    z = m-active.bit_count()
    return {'frame':frame,'cut':cut,'ranks':ranks,'lambda':lam,
            'physical_full':v,'physical_partial':u,'zero_coordinates':z,
            'active_packet_distance':dist,'active_far':4*z<m and 340*dist>m}


def all_symbols():
    hist = Counter()
    for I in combinations(range(16),8):
        hist[branch(list(range(16)),sum(1<<j for j in I))] += 1
    assert hist == {(3,4,7):15,(4,3,7):15,(4,4,8):12840}
    return {str(k):v for k,v in sorted(hist.items())}


def old_audit():
    previous = json.loads((ROOT/'results/active_far_pool_count.json').read_text())
    hist = Counter()
    for rec in previous['records']:
        for s in rec['joint_strata']:
            pairs = [xy for role in s['pool_histograms'] for pool in role for xy in pool]
            a,b = rank([y for x,y in pairs]),rank([x^y for x,y in pairs])
            c = rank([x|(y<<4) for x,y in pairs])
            assert a+b==c
            hist[a,b,c] += s['count']
    assert sum(hist.values()) == 128 and max(k[2] for k in hist)==4
    return {str(k):v for k,v in sorted(hist.items())}


def shortened_basis(cols, mask):
    ids = [j for j in range(len(cols)) if mask >> j & 1]
    return [sum(((x>>j)&1)<<edge for j,edge in enumerate(ids))
            for x in cycle_basis([cols[e] for e in ids])]


def main():
    rng = random.Random(20261104)
    layouts = [((0,0,0,0),)*3]
    while len(layouts)<16:
        layout = tuple(tuple(rng.randrange(2) for _ in range(4)) for _ in range(3))
        if layout not in layouts:
            layouts.append(layout)
    records = []
    for layout in layouts:
        edges,B,S,packets = columns(4,layout)
        cb = cycle_basis(S)
        assert len(cb)==9
        scalar = Counter()
        scalar_min = None
        full = (1<<24)-1
        for w in words(cb)[1:]:
            J = full ^ w
            value = connectivity(S,J)
            scalar[J.bit_count(),value] += 1
            if scalar_min is None or value<scalar_min['lambda']:
                scalar_min={'scalar_word':w,'zero_set':J,'lambda':value}
        samples=[]
        for _ in range(4):
            coeff=[]
            while len(coeff)<4:
                x=rng.randrange(1<<9)
                if rank(coeff+[x])>len(coeff):coeff.append(x)
            frame=[encode(x,cb) for x in coeff]
            result=conductor(S,frame)
            samples.append({'coefficient_frame':coeff,'frame':frame,
                            'witnesses':[witness_record(frame,c,S,B,packets)
                                         for c in result.get('balanced_witnesses',[])]})
        records.append({'layout':layout,'edges':edges,'incidence_columns':B,
                        'mode_columns':S,'packets':packets,'mode_cycle_basis':cb,
                        'scalar_reference_histogram':[[a,b,n] for (a,b),n in sorted(scalar.items())],
                        'scalar_minimum':scalar_min,'samples':samples})
    base=records[0]
    exhaustive=all_cuts(base['mode_columns'],4)
    cut=exhaustive['minimum_witness']
    A=shortened_basis(base['mode_columns'],cut)
    B=shortened_basis(base['mode_columns'],((1<<24)-1)^cut)
    assert [len(A),len(B)]==[5,3] and exhaustive['minimum_balanced_lambda']==1
    fixtures=[]
    # The minimum cut has shortened dimensions 5+3, not 4+4.
    frame=[A[j]^(B[j] if j<3 else 0) for j in range(4)]
    for mask in [cut,((1<<24)-1)^cut]:
        row=witness_record(frame,mask,base['mode_columns'],base['incidence_columns'],base['packets'])
        row['model']='4x2'
        fixtures.append(row)
    # A 4x4 torus permits a half cut inside every K=4 packet, with side
    # dimensions 9+5. Use it to cover the active-far rank-eight branch.
    E8=torus(4,4);B8=[(1<<a)|(1<<b) for a,b in E8]
    P8=[[3*(j*4+f)+p for j in range(4)] for p in range(3) for f in range(4)]
    S8=[]
    for packet in P8:
        for b in range(4):
            col=0
            for j,e in enumerate(packet):
                if j&b==b:col^=B8[e]
            S8.append(col)
    I8=sum(3<<(4*p) for p in range(12))
    A8=shortened_basis(S8,I8);C8=shortened_basis(S8,((1<<48)-1)^I8)
    assert [len(A8),len(C8)]==[9,5]
    fixture_rng=random.Random(2026110408)
    for attempt in range(128):
        sides=[];coefficients=[]
        for basis in [A8,C8]:
            coeff=[]
            while len(coeff)<4:
                v=fixture_rng.randrange(1<<len(basis))
                if rank(coeff+[v])>len(coeff):coeff.append(v)
            sides.append([encode(v,basis) for v in coeff]);coefficients.append(coeff)
        W8=[x^y for x,y in zip(*sides)]
        row=witness_record(W8,I8,S8,B8,P8)
        if row['active_far']:break
    else:raise AssertionError('No active-far rank-eight fixture')
    assert row['ranks']==(4,4,8)
    row.update({'model':'4x4','mode_columns':S8,'incidence_columns':B8,'packets':P8,
                'side_dimensions':[9,5],'side_coefficients':coefficients,
                'search_seed':2026110408,'search_attempt':attempt})
    fixtures.append(row)
    source_names=['joint_rank_audit.py','independent_cut_audit.py','four_replica_conductor.py','succinct_code_probe.py']
    out={'scope':'Exact small-torus algebra; full-label SAT realization is a separate obligation.',
         'all_symbols':all_symbols(),'old_witness_ranks':old_audit(),
         'sample_seed':20261104,'layout_count':16,'random_frames_per_layout':4,
         'scalar_words_per_layout':511,'records':records,
         'constructed_fixtures':fixtures,'base_all_balanced_cuts':exhaustive,
         'source_sha256':{n:hashlib.sha256((ROOT/'experiments'/n).read_bytes()).hexdigest() for n in source_names},
         'prior_certificate_sha256':hashlib.sha256((ROOT/'results/active_far_pool_count.json').read_bytes()).hexdigest()}
    (ROOT/'results/joint_rank_audit.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
    print(json.dumps({'layouts':16,'sample_frames':64,'scalar_references':16*511,
                      'fixture_ranks':[r['ranks'] for r in fixtures],
                      'fixture_active_far':[r['active_far'] for r in fixtures],
                      'sample_witnesses':sum(len(s['witnesses']) for r in records for s in r['samples']),
                      'all_symbols':out['all_symbols']}),flush=True)


if __name__=='__main__':
    main()
