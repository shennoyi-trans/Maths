# Maths

[中文说明](README.zh-CN.md) · [Paper (PDF)](newton-width/paper/newton-width.pdf) · [Lean theorem](newton-width/proof/formal/certificates/CountingThetaWidth.lean#L96) · [Half-turn proof](exact-counting/paper/half-turn.md)

**How much information can we discard if we only need the number of satisfying assignments?** The first project bounds the width of a linear recurrence that answers every coefficient query. The second studies which contributions cancel when we sum over shared variables. The third turns exact counting into a routing problem on a circle.

| Project | Main question | Evidence |
| --- | --- | --- |
| 1. [Newton width](newton-width/proof/README.md) | Can changing the mode order reduce the width of an exact linear recurrence? | [Matching bounds verified in Lean 4](newton-width/proof/results/counting_theta_kernel_receipt.json) |
| 2. [Joint contraction](joint-contraction/README.md) | Which dependencies disappear when computing a single total? | [Written proofs, computer-assisted arguments and finite tests](joint-contraction/RESEARCH_STATUS.md) |
| 3. [Exact counting on Hamiltonian cubic networks](exact-counting/README.md) | Which permutations let us count all valid routings efficiently? | [Written proofs, finite certificates and open problems](exact-counting/RESEARCH_STATUS.md) |

Lean verification covers the first project. The other two collections distinguish mathematical arguments from computations on specific inputs.

## 1. Newton coefficients and all-order width

**Manuscript of 14 November 2026** · [TeX source](newton-width/paper/main.tex) · [Mathematical provenance](newton-width/proof/sources/quantitative-provenance.md)

For the constructed family of signed CNF networks, a single legal packing works for **every mode order** $\pi$. With $M$ root edges and $u=\lfloor\lceil\log_2 M\rceil/131072\rfloor$, the minimum width at counting precision is $d_\pi=2^{\Theta(M/\sqrt u)}$. The recurrence must return the correct Newton coefficient for every feasible exponent tuple of the specified child at one interpolation value. Width measures the number of ring elements in its state.

<details>
<summary>Explicit bounds and Lean proof map</summary>

For every integer $u\ge 2^{72}$ the construction gives a root network with $M$ edges and

$$
2^{3M/(35\cdot 2^{85}\sqrt{u})}
\le d_\pi \le
2^{136M/\sqrt{u}}.
$$

The recurrence reads each mode once in a fixed order. The bounds concern that representation. The running time of unrestricted SAT algorithms lies outside their scope.

| Step | Lean source |
| --- | --- |
| Bound the probability that any balanced mask is compatible with four random cycles | [BalancedCycleTail](newton-width/proof/formal/certificates/BalancedCycleTail.lean) |
| Select one packing with large rank at every balanced cut of the retained modes | [AllMaskRank](newton-width/proof/formal/certificates/AllMaskRank.lean) |
| Connect shared ports and finite-precision minors to the lower bound | [SATPortContraction](newton-width/proof/formal/certificates/SATPortContraction.lean), [PrecisionMinor](newton-width/proof/formal/certificates/PrecisionMinor.lean), [SquareRootWidth](newton-width/proof/formal/certificates/SquareRootWidth.lean) |
| Count feasible Newton words and construct the matching recurrence | [NewtonWordBound](newton-width/proof/formal/certificates/NewtonWordBound.lean) |
| Combine both bounds on the same minimum width (Corollary 2) | [CountingThetaWidth.counting](newton-width/proof/formal/certificates/CountingThetaWidth.lean#L96) |

</details>

## 2. Joint contraction and exact SAT counting

**14–18 December 2026** · [Overview](joint-contraction/README.md) · [Index of 46 notes](joint-contraction/INDEX.md) · [Claims and open problems](joint-contraction/RESEARCH_STATUS.md)

When the output is one integer, we can sum over shared variables before storing every intermediate value. In [square feedback](joint-contraction/paper/square-feedback.md), some formulas have a satisfaction table of exponential rank across every balanced **variable** cut, yet their total count reduces to two terms. These cuts split Boolean variables, whereas the first project splits Newton modes.

The [single-ring reduction](joint-contraction/paper/one-ring-middle.md) encodes a cubic SAT instance by permuting which sites read each neighbouring pair. The local table stays fixed. [Joint digits](joint-contraction/paper/joint-digits.md) tracks how the required precision affects the size and number of queries. The third project studies the same difficulty in a routing model. How can we enforce agreement at the two ends of a long connection while summing over all choices?

## 3. Exact counting on Hamiltonian cubic networks

**19 December 2026** · [Overview](exact-counting/README.md) · [Index of 20 notes](exact-counting/INDEX.md) · [Claims and open problems](exact-counting/RESEARCH_STATUS.md)

The [one-cycle reduction](exact-counting/paper/cube-residue.md) turns a 3-CNF count into a series of routing counts. Place $K$ sources and $K$ targets alternately around a circle. Each source sends two labelled units. Each unit from source $i$ can go to either neighbour ($i$ or $i+1$ modulo $K$) or to a third target specified by a permutation. Both units may take the same route. Every target must receive exactly two units.

**Half-turn example.** For $K=2m$ with $m\ge2$, let the third route go from source $i$ to target $i+m$ modulo $2m$. [Pairing opposite sites](exact-counting/paper/half-turn.md) gives the full count

$$
N_2=6^m+12^m+10^m+4^m+1.
$$

On the same graph, choose any Hamiltonian cycle and draw the unused edges as chords. Even after optimizing both the cycle and the binary diagonal, the minimum rank of the chord crossing matrix is exactly $2\lfloor m/2\rfloor$. The formula shows how a direct count can stay simple when [the crossing-rank method](exact-counting/paper/chord-cancellation.md) has a large rank parameter.

A separate [central-layer reduction](exact-counting/paper/central-truth.md) recovers the full 3-CNF count using a linear number of queries. Each query counts only satisfying assignments with exactly $N/6$ of the $N$ clauses having all three literals true.

**Open problem.** Can we compute the full routing count for arbitrary permutations in the reduction in polynomial space and time $2^{O(K/(\log K)^{3/5})}$?

## Reproduce the results

From the repository root, use Python 3.13 to check the three archives and replay the [half-turn experiment](exact-counting/results/half_turn.json). These commands use only the standard library.

```sh
python -B newton-width/verify.py
python -B joint-contraction/verify.py
python -B exact-counting/verify.py
python -B exact-counting/verify.py --run half_turn
```

For full experiment suites, see [Newton width](newton-width/proof/README.md), [joint contraction](joint-contraction/SOURCES.md) and [exact counting](exact-counting/SOURCES.md).

<details>
<summary>Newton-width experiments, Lean replay and paper build</summary>

The Newton-width verifier checks 345 proof files with Python 3.10 or newer. With NumPy and SymPy installed, this command also replays five finite experiments in a temporary directory.

```sh
python -B newton-width/verify.py --experiments
```

To build the formalization and replay Corollary 2 in an empty Lean environment, install Lean via elan and run the following from the repository root. The project pins Lean 4.35.0 and the [dependency revisions](newton-width/proof/formal/lake-manifest.json).

```sh
cd newton-width/proof/formal
lake -f lakefile.release.toml build
lake -f lakefile.release.toml env leanchecker --fresh certificates.CountingThetaWidth
```

The [two-sided theorem receipt](newton-width/proof/results/counting_theta_kernel_receipt.json) records 3,563 project declarations and the axioms `propext`, `Classical.choice` and `Quot.sound`. The [isolated rebuild summary](newton-width/proof/results/verification-summary.json) covers the four earlier lower-bound statements. See the [proof guide](newton-width/proof/README.md) for their replay commands.

To typeset the paper, run `xelatex main.tex` twice in [newton-width/paper](newton-width/paper/) with the Fandol fonts installed.

</details>

## License

The [MIT License](LICENSE) covers the original software, Lean formalization, verification data and supporting documentation. The rights holders reserve the [Newton manuscript and PDF](newton-width/paper/NOTICE.md) and the research notes in [joint contraction](joint-contraction/paper/) and [exact counting](exact-counting/paper/). External dependencies retain their own licenses.
