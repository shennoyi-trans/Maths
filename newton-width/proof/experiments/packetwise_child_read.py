"""Two-packet exact check with shared Eq2 bits, a signed clause and an equality row."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
L = 4
T = 1 + 2*L
NORM = F(prod(T-j for j in range(-L, L)), prod(-j for j in range(-L, L) if j))
BITS = tuple(product(range(2), repeat=2))
STATES = tuple((y, z, same) for y, z, same in product(range(2), repeat=3) if y or not z)


def row(x, y):
    return NORM / (T+x-y)


def line(q, which, bits):
    x = 2*which + 1
    cols = bits if q == 0 else bits[::-1]
    local = sum(row(x, 2*j)*b for j, b in enumerate(cols))
    return (local, row(x, 1), row(x, 3)-row(x, 1))


def literal(bit, v):
    return v if bit else 1-v


def multiply(lines, outputs):
    result = {(0, 0): F(1)}
    for (constant, a, b), bit in zip(lines, outputs, strict=True):
        sign = 2*bit-1
        coeffs = ((0, 0, literal(bit, constant)), (1, 0, sign*a), (0, 1, sign*b))
        nxt = {}
        for (i, j), value in result.items():
            for di, dj, c in coeffs:
                key = i+di, j+dj
                nxt[key] = nxt.get(key, 0)+value*c
        result = nxt
    return result


# Coefficients of a quadratic from its values at 0, 1, 2.
INTERPOLATE = ((1, 0, 0), (F(-3, 2), 2, F(-1, 2)), (F(1, 2), -1, F(1, 2)))


def interpolated(values):
    current = values
    for axis in range(4):
        nxt = {}
        for point in current:
            d = point[axis]
            nxt[point] = sum(c*current[point[:axis]+(i,)+point[axis+1:]]
                             for i, c in enumerate(INTERPOLATE[d]) if c)
        current = nxt
    return current


def specialized(bits, ys):
    # Reconstruct the crossing linear form independently in the two physical slots.
    # Inverting (s0,s1)=(X1+X3,X3) gives (s0-s1,s1).
    values = []
    for q in range(2):
        s0, s1 = ys[2*q:2*q+2]
        b0, b1 = bits if q == 0 else bits[::-1]
        cols = (b0, s0-s1, b1, s1)
        values.append([sum(row(x, j)*cols[j] for j in range(4)) for x in (1, 3)])
    return sum(literal(y, values[0][0])*literal(z, values[1][0])*
               literal(same, values[0][1])*literal(same, values[1][1]) for y, z, same in STATES)


def audit():
    grid = tuple(product(range(3), repeat=4))
    whole = {bits: interpolated({pt: specialized(bits, pt) for pt in grid}) for bits in BITS}
    local = {}
    for bits in BITS:
        terms = []
        for y, z, same in STATES:
            terms.append([multiply([line(q, i, bits) for i in range(2)], (b, same))
                          for q, b in enumerate((y, z))])
        local[bits] = {pt: sum(a.get(pt[:2], 0)*b.get(pt[2:], 0) for a, b in terms) for pt in grid}
        assert local[bits] == whole[bits]
    checked = nonzero = 0
    encoded = sha256()
    for powers in product(range(2), repeat=4):
        for pt in grid:
            def read(table):
                return sum(prod(v**d for v, d in zip(
                    (sum(bits), bits[1], sum(bits), bits[0]), powers, strict=True))*table[bits][pt] for bits in BITS)
            a, b = read(local), read(whole)
            assert a == b and a.denominator % 2 == 1
            encoded.update(f"{powers} {pt} {a}\n".encode())
            checked += 1
            nonzero += bool(a)
    return {"status": "finite audit", "packet_length": L, "shared_column_bits": 2, "source_patterns": 16,
            "target_patterns": len(grid), "entries": checked, "nonzero_entries": nonzero,
            "rational_entries_sha256": encoded.hexdigest(),
            "files": {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in
                      [Path(__file__), ROOT / "formal/certificates/Packetwise.lean",
                       ROOT / "formal/certificates/PhysicalChildArray.lean"]}}


if __name__ == "__main__":
    result = audit()
    (ROOT / "results/packetwise_child_read.json").write_text(json.dumps(result, indent=2), encoding="utf8")
    print(f"{result['entries']} exact entries, {result['nonzero_entries']} nonzero")
