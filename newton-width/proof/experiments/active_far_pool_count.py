"""Compare joint paired-symbol pool counts with direct four-space enumeration.

The audit torus has six labeled two-mode packets. Every one of the six
two-element pools is independently permuted, including the first slot.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import hashlib
import json

from four_replica_conductor import conductor, encode, subspaces
from independent_cut_audit import columns, cycle_basis


ROOT = Path(__file__).resolve().parents[1]
WHOLE = [sum(3 << (2*p) for p in chosen) for chosen in combinations(range(6), 3)]
LAYOUTS = tuple(product(product(range(2), repeat=2), repeat=3))


def statistics(packet_counts):
    selected = sum(a for a, _ in packet_counts)
    active = sum(a+b for a, b in packet_counts)
    deltas = sorted(b-a for a, b in packet_counts)
    return 12-active, selected, selected+sum(deltas[:3])


def mask_counts(active, selected):
    return tuple((((selected >> (2*p)) & 3).bit_count(),
                  (((active ^ selected) >> (2*p)) & 3).bit_count()) for p in range(6))


def check_all_support_patterns():
    total = 0
    for active in range(1 << 12):
        selected = active
        while True:
            z, size, distance = statistics(mask_counts(active, selected))
            assert distance == min(((selected ^ ref) & active).bit_count() for ref in WHOLE)
            assert (6-z <= size <= 6) == any(size+j == 6 for j in range(z+1))
            total += 1
            if not selected:
                break
            selected = (selected-1) & active
    return total


def local_options(x):
    return (0, x) if x else (0,)


def possible_partial_flows(flow):
    # Only produce candidates here. Multiplicities are computed independently below.
    candidates = set()
    for first, second in product(permutations(range(2)), repeat=2):
        options = []
        for i, j in zip(first, second):
            q0, q1 = flow[i], flow[i] ^ flow[2+j]
            options.append([(i, j, w0, w0 ^ w1)
                            for w0, w1 in product(local_options(q0), local_options(q1))])
        for assignment in product(*options):
            partial = [0]*4
            for i, j, x, y in assignment:
                partial[i], partial[2+j] = x, y
            candidates.add(tuple(partial))
    return candidates


def pool_arrangements(symbols):
    distinct = set(permutations(symbols))
    return [(word, 2//len(distinct)) for word in distinct]


def pool_key(pairs):
    return tuple(sorted(pairs[:2])), tuple(sorted(pairs[2:]))


def conditional_orbit(pool_histograms):
    # A pool of size two has orbit size two exactly in this case.
    return prod(2 if a == c and b != d else 1
                for role in pool_histograms for ((a, b), (c, d)) in role)


def role_terms(flow, endpoints):
    terms = defaultdict(Counter)
    for partial in possible_partial_flows(flow):
        syndrome = 0
        for value, (left, right) in zip(partial, endpoints):
            syndrome ^= (value << (4*left)) ^ (value << (4*right))
        pairs = tuple(zip(flow, partial))
        for (first, m0), (second, m1) in product(pool_arrangements(pairs[:2]),
                                                 pool_arrangements(pairs[2:])):
            counts = []
            for (x, y), (xx, yy) in zip(first, second):
                modes = ((x, y), (x ^ xx, y ^ yy))
                if any(w and w != v for v, w in modes):
                    break
                counts.append((sum(bool(w) for _, w in modes),
                               sum(bool(v) and not w for v, w in modes)))
            if len(counts) == 2:
                terms[syndrome][pool_key(pairs),tuple(counts)] += m0*m1
    return terms


def stratified_counts(flow, edges):
    roles = [role_terms(flow[p::3], edges[p::3]) for p in range(3)]
    counts = Counter()
    for s0, first in roles[0].items():
        for s1, second in roles[1].items():
            third = roles[2].get(s0 ^ s1)
            if not third:
                continue
            for pieces in product(first.items(), second.items(), third.items()):
                histograms = tuple(key[0] for key, _ in pieces)
                packets = tuple(cell for key, _ in pieces for cell in key[1])
                z, a, _ = statistics(packets)
                if 6-z <= a <= 6:
                    counts[histograms,tuple(sorted(packets))] += prod(n for _, n in pieces)
    return counts


def direct_counts(flow):
    counts = Counter()
    multiplicities = Counter()
    for flips in LAYOUTS:
        _, _, S, packets = columns(2, flips)
        q = [v for i, j in packets for v in (flow[i], flow[i] ^ flow[j])]
        frame = [sum(((v >> bit) & 1) << i for i, v in enumerate(q)) for bit in range(4)]
        active = sum(1 << i for i, v in enumerate(q) if v)
        cuts = conductor(S, frame)['balanced_witnesses']
        witnesses = {cut & active for cut in cuts}
        far = 0
        for selected in witnesses:
            partial = [0]*12
            for p, (i, j) in enumerate(packets):
                w0 = q[2*p] if selected >> (2*p) & 1 else 0
                w1 = q[2*p+1] if selected >> (2*p+1) & 1 else 0
                partial[i], partial[j] = w0, w0 ^ w1
            histograms = tuple(pool_key(tuple(zip(flow[p::3],partial[p::3]))) for p in range(3))
            cells = tuple(sorted(mask_counts(active, selected)))
            z, _, distance = statistics(cells)
            counts[histograms,cells] += 1
            far += 4*z < 12 and 340*distance > 12
        multiplicities[far] += 1
    return counts, multiplicities


def main():
    patterns = check_all_support_patterns()
    edges, B, _, _ = columns(2, ((0, 0),)*3)
    cycles = cycle_basis(B)
    records = []
    histogram = Counter()
    for reps in subspaces(len(cycles), 4):
        vectors = [encode(w, cycles) for w in reps]
        flow = tuple(sum(((w >> i) & 1) << bit for bit, w in enumerate(vectors))
                     for i in range(12))
        direct, multiplicities = direct_counts(flow)
        joint = stratified_counts(flow, edges)
        assert joint == direct
        histogram.update(multiplicities)
        records.append({'physical_basis':vectors,'witness_multiplicities':dict(multiplicities),
                        'joint_strata':[{'pool_histograms':hist,'conditional_orbit':conditional_orbit(hist),
                                         'packet_counts':cells,'count':count}
                                        for (hist,cells),count in sorted(joint.items())]})
    total = sum(histogram.values())
    assert len(records) == 31 and len(LAYOUTS) == 64 and patterns == 3**12
    summary = {'support_patterns':patterns,'layout_space_pairs':total,
               'far_probability':str(Fraction(total-histogram[0],total)),
               'far_first_moment':str(Fraction(sum(k*v for k,v in histogram.items()),total)),
               'far_witness_multiplicities':dict(sorted(histogram.items()))}
    source_names = ['active_far_pool_count.py','four_replica_conductor.py','independent_cut_audit.py',
                    'succinct_code_probe.py']
    hashes = {n:hashlib.sha256((ROOT/'experiments'/n).read_bytes()).hexdigest() for n in source_names}
    result = {'scope':'Exact K=2 algebraic torus, independent two-element slot pools.',
              'summary':summary,'edges':edges,'records':records,'source_sha256':hashes}
    (ROOT/'results/active_far_pool_count.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
    print(json.dumps(summary),flush=True)


if __name__ == '__main__':
    main()
