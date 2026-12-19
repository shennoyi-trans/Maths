"""Independent finite checks for the half-turn note. Standard library only."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import comb
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]


def neighbours(m):
    n = 2 * m
    return [(i, (i + m) % n, (i + 1) % n) for i in range(n)]


def capacities(m, h):
    # Assign each labelled unit separately, with no folding or state symmetry.
    rows = neighbours(m)
    n = len(rows)

    @lru_cache(None)
    def visit(pos, left):
        if pos == n * h:
            return int(not any(left))
        i = pos // h
        if pos % h == 0 and any(left[t] for t in expired[i]):
            return 0
        ans = 0
        for j in rows[i]:
            if left[j]:
                ans += visit(pos + 1, left[:j] + (left[j] - 1,) + left[j + 1:])
        return ans

    expired = [set(range(n)).difference(*rows[i:]) for i in range(n)]
    return visit(0, (h,) * n)


def eigenvalues(h):
    return [sum(comb(h, a) * comb(h, s - a) * comb(2*h - s, h - a)
                for a in range(max(0, s-h), min(h, s)+1))
            for s in range(2*h + 1)]


def counts(m, h):
    value = sum(v**m for v in eigenvalues(h))
    if h == 1:
        assert value == 2**(m+1) + 1
    if h == 2:
        assert value == 6**m + 12**m + 10**m + 4**m + 1
    return value


def cycles(adj):
    # Start at source 0, retain one of the two traversal directions.
    def extend(path, left):
        if not left:
            if path[0] in adj[path[-1]] and path[1] < path[-1]:
                yield path
            return
        for v in sorted(adj[path[-1]] & left):
            yield from extend(path + [v], left - {v})

    yield from extend([0], set(range(1, len(adj))))


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def completed(rows, d):
    return rank(x ^ (d & (1 << i)) for i, x in enumerate(rows))


def check_graph(m):
    n = 2*m
    adj = [set() for _ in range(2*n)]
    for i, row in enumerate(neighbours(m)):
        for j in row:
            adj[i].add(n+j)
            adj[n+j].add(i)
    assert all(len(a) == 3 for a in adj)
    types = Counter()
    minima = Counter()
    checks = 0
    witness = {}
    for path in cycles(adj):
        pos = {v: i for i, v in enumerate(path)}
        assert len(pos) == 2*n
        match = []
        for i in range(n):
            k = pos[i]
            j, = adj[i] - {path[k-1], path[k+1]}
            match.append(j-n)
        assert sorted(match) == list(range(n))
        forward = [int(match[i] != (i+1) % n) for i in range(n)]
        t, = {forward[i] + forward[i+m] for i in range(m)}
        assert t in (1, 2)
        types[t] += 1
        chords = [sorted((pos[i], pos[n+j])) for i, j in enumerate(match)]
        rows = [sum(1 << j for j, (c, d) in enumerate(chords) if (a<c<b) ^ (a<d<b))
                for a, b in chords]
        if t == 2:
            mask = (1 << n) - 1
            assert all(row == mask ^ (1 << i) ^ (1 << ((i+m) % n))
                       for i, row in enumerate(rows))
            best = m - m % 2
            assert rank(row >> m for row in rows[:m]) == best
            choice = 0
        else:
            internal = sorted((i for i in range(n) if forward[i]), key=lambda i: i % m)
            other = sorted((i for i in range(n) if not forward[i]), key=lambda i: i % m)
            assert len(internal) == len(other) == m
            for i, a in enumerate(internal):
                assert rows[a] == (1 << other[i]) | (1 << other[i-1])
            for i, b in enumerate(other):
                expected = (1 << internal[i]) | (1 << internal[(i+1) % m])
                expected ^= (1 << other[i-1]) ^ (1 << other[(i+1) % m])
                assert rows[b] == expected
            assert rank(rows[a] for a in internal) == m-1
            best = m
            choice = sum(1 << i for i in internal)
        assert completed(rows, choice) == best
        if m <= 5:
            minimum = min(completed(rows, d) for d in range(1 << n))
            assert minimum == best
            minima[minimum] += 1
            checks += 1 << n
        witness.setdefault(t, dict(cycle=path, matching=match, binary_rows=rows,
                                   diagonal=choice, attained=best))
    assert types == {1: 2**m, 2: 2**(m-1)}
    return dict(m=m, cycles_by_type=dict(types), examples=witness, diagonals_tried=checks,
                exhaustive_minimum_histogram=dict(minima))


def run():
    small = []
    for m in range(2, 5):
        for h in range(1, 6):
            total = capacities(m, h)
            assert total == counts(m, h)
            small.append(dict(m=m, h=h, capacities=total, bases=eigenvalues(h)))
    large = []
    sweep = json.loads((ROOT / "results/folded_chords.json").read_bytes())["large"]
    assert [row["k"] for row in sweep] == [64, 128, 256, 512, 1024]
    for row in sweep:
        k = row["k"]
        totals = [counts(k//2, h) for h in (1, 2)]
        assert totals == [entry[0] for entry in row["counts"]]
        large.append(dict(k=k, single=totals[0], double=totals[1]))
    graphs = [check_graph(m) for m in range(2, 9)]
    paths = ["experiments/half_turn.py", "paper/half-turn.md", "results/folded_chords.json"]
    return dict(capacity_checks=small, folded_checks=large, graphs=graphs,
                cycles=sum(sum(g["cycles_by_type"].values()) for g in graphs),
                diagonal_tests=sum(g["diagonals_tried"] for g in graphs),
                sources={p: sha256((ROOT / p).read_bytes()).hexdigest() for p in paths})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    record = run()
    print(record["cycles"], record["diagonal_tests"])
    (ROOT / "results/half_turn.json").write_bytes((json.dumps(record, indent=2)+"\n").encode())
