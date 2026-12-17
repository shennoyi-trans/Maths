"""Check finite Newton differences of the original rational interpolation row."""
import json
from fractions import Fraction
from hashlib import sha256
from math import comb, factorial, prod
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def valuation(n):
    return (abs(n) & -abs(n)).bit_length() - 1


def audit():
    rows = []
    for e in range(3):
        length = 1 << (e + 9)
        point = 1 + 2 * length
        roots = range(-length, length)
        numerator = Fraction(prod(point - t for t in roots), prod(-t for t in roots if t))
        for shift in (-5, 0, 11):
            values = [numerator / (point + 2 * (shift - j)) for j in range(33)]
            layer = values
            expected = []
            for degree in range(len(values)):
                denominator = prod(point + 2 * (shift - i) for i in range(degree + 1))
                coefficient = numerator * (2**degree * factorial(degree)) / denominator
                assert layer[0] == coefficient
                assert valuation(coefficient.numerator) - valuation(coefficient.denominator) == (
                    e + 10 + degree + valuation(factorial(degree)))
                expected.append(coefficient)
                layer = [y - x for x, y in zip(layer, layer[1:])]
            for j, direct in enumerate(values):
                assert sum(comb(j, d) * expected[d] for d in range(j + 1)) == direct
            rows.append({"e": e, "tile_shift": shift, "degree_max": 32,
                         "degree_32_valuation": valuation(expected[-1].numerator) -
                         valuation(expected[-1].denominator)})
    return rows


if __name__ == "__main__":
    rows = audit()
    sources = [Path(__file__), ROOT / "formal/certificates/CrossingRowRead.lean",
               ROOT / "formal/certificates/CauchyDiagonal.lean"]
    result = {"status": "finite audit", "rows": rows, "exact_coefficients": 33 * len(rows),
              "sources": {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in sources}}
    (ROOT / "results/source_row_read.json").write_text(json.dumps(result, indent=2), encoding="utf8")
    print(f"Verified {result['exact_coefficients']} exact rational Newton coefficients.")
