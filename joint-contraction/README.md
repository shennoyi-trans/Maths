# Joint contraction and exact SAT counting

[中文导读](README.zh-CN.md) · [Results and limitations](RESEARCH_STATUS.md) · [Reading index](INDEX.md) · [Archived outputs](results/)

Research notes from 14–18 December 2026. The [Newton-width theorem](../newton-width/proof/formal/certificates/CountingThetaWidth.lean#L96) asks how wide a recurrence must be to return each requested coefficient. Here the objective is a single integer, the number of satisfying assignments. Different terms can cancel when shared variables are summed consistently.

## Three starting points

- **An example you can calculate.** In [Hidden sum](paper/hidden-sum.md), two pieces read the same bit with opposite signs. After internal summation their combined contribution is either $6\cdot5=30$ or $4\cdot3=12$, independent of that bit. [Square feedback](paper/square-feedback.md) gives a family with large ranks at every balanced variable cut and just two terms in its final count.
- **A reduction.** [Ternary ring](paper/ternary-ring.md) maps cubic SAT counting modulo three to one cycle with a fixed local table. For the [full integer reduction](paper/one-ring-middle.md), the number and sizes of queries matter. [Joint digits](paper/joint-digits.md) quantifies that tradeoff.
- **An algorithmic question.** Can one evaluate the entire sum for any allowed reader permutation? The notes give algorithms for structured inputs and partial precision. This general step remains open.

The mathematical arguments here are research drafts. The [status register](RESEARCH_STATUS.md) distinguishes written proofs, a computer-assisted minimum, finite observations and open targets. The formal Lean project in the parent repository covers the earlier width paper.

## Reproduce

Run these commands from the repository root with Python 3.13. The first checks the archive and the sources cited by the Python records. The second replays four core checks in temporary directories. No packages or downloads are required for these two commands.

```sh
python joint-contraction/verify.py
python joint-contraction/verify.py --experiments
```

To replay particular records, pass their script stems. For example, the following checks the two parts of the full-count reduction and the C++ search underlying the 13-site minimum.

```sh
python joint-contraction/verify.py --run one_ring_middle uniform_ring
python joint-contraction/verify.py --run joint_paths joint_digits
```

The full suite requires NumPy, SymPy, NetworkX and a C++17 compiler available as `g++`. The [pinned source instructions](SOURCES.md) identify the external TeX file needed for ten provenance checks. Replace the last argument with its local path.

```sh
python -m pip install -r joint-contraction/requirements.txt
python joint-contraction/verify.py --all --jobs 3 --source /path/to/quantitative-contraction.tex
```

The full run compares 77 regenerated JSON records and two C++ outputs. It may take several minutes or longer. Each replay reads its own copy of the archived inputs. A downstream test can therefore run on its own. For example, `joint_digits` checks the saved witnesses and `joint_paths` repeats the search. Python checks compare parsed data, including hashes. C++ comparisons ignore platform-specific line endings. See [provenance](SOURCES.md) for the one superseded record.

## Scope and reuse

The repository [MIT license](../LICENSE) covers original programs and verification data. The mathematical notes under [paper/](paper/) follow the earlier manuscript's [rights notice](../newton-width/paper/NOTICE.md) and are reserved by their rights holders. The cited literature remains with its respective authors.
