"""Exact effective crossing and principal-minor audit of the two-by-two torus."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path

from independent_cut_audit import columns
from succinct_code_probe import rank


ROOT = Path(__file__).resolve().parents[1]


def apply(rows, word):
    return sum(((v & word).bit_count() % 2) << i for i, v in enumerate(rows))


def audit(flags):
    edges, _, newton, _ = columns(2, flags)
    adjacency = [0] * 8
    for i, j in edges:
        adjacency[i] ^= 1 << j
        adjacency[j] ^= 1 << i
    # Exact inverse lookup on the eight physical row bits.
    inverse = {apply(adjacency, v): v for v in range(256)}
    assert len(inverse) == 256
    effective = [apply(newton, inverse[c]) for c in newton]
    assert all(not (row >> i & 1) for i, row in enumerate(effective))
    assert all((effective[i] >> j & 1) == (effective[j] >> i & 1)
               for i in range(12) for j in range(12))
    total = rank(newton)
    histogram = Counter()
    witness = None
    for left in combinations(range(12), 6):
        right = tuple(sorted(set(range(12)) - set(left)))
        conn = rank([newton[i] for i in left]) + rank([newton[i] for i in right]) - total
        cross = rank([effective[i] & sum(1 << j for j in right) for i in left])
        assert conn <= cross + 1
        histogram[conn, cross] += 1
        if witness is None or cross < witness[0]:
            witness = cross, left, right
    cross, left, right = witness
    # Every principal determinant is obtained from a separate binary elimination.
    def selected(side, bits):
        return [j for i, j in enumerate(side) if bits >> i & 1]

    sides = [[selected(side, x) for x in range(64)] for side in (left, right)]
    flat = []
    for left_set in sides[0]:
        word = 0
        for j, right_set in enumerate(sides[1]):
            both = left_set + right_set
            mask = sum(1 << x for x in both)
            if rank([effective[x] & mask for x in both]) == len(both):
                word |= 1 << j
        flat.append(word)
    assert rank(flat) == 2**cross
    return dict(layout=flags, newton=newton, effective=effective,
                counts=[[a, b, n] for (a, b), n in sorted(histogram.items())],
                minimum_cross=cross, left=left, right=right, flattening_rows=flat,
                flattening_rank=rank(flat))


def main():
    rows = [audit(flags) for flags in product(product((0, 1), repeat=2), repeat=3)]
    sources = [Path(__file__), ROOT/'experiments/independent_cut_audit.py',
               ROOT/'experiments/succinct_code_probe.py']
    result = dict(fixture='2x2 torus with two-slot packets', balanced_per_layout=924,
                  layouts=rows, sources={p.name: sha256(p.read_bytes()).hexdigest() for p in sources})
    (ROOT/'results/ordered_crossing.json').write_text(json.dumps(result, indent=2), encoding='utf8')
    print(f'{len(rows)*924} balanced crossings and {len(rows)*4096} original principal determinants')


if __name__ == '__main__':
    main()
