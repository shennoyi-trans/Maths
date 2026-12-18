# Maths

[中文说明](README.zh-CN.md) · [Paper (PDF)](newton-width/paper/newton-width.pdf) · [Lean theorem](newton-width/proof/formal/certificates/CountingThetaWidth.lean#L96) · [Reproduction guide](newton-width/proof/README.md)

This repository collects mathematical research with reproducible computations. Each project identifies the evidence for its results.

## Joint contraction and exact SAT counting

**Research notes, 14–18 December 2026** · [Overview](joint-contraction/README.md) · [Claims and open problems](joint-contraction/RESEARCH_STATUS.md) · [Index of 46 notes](joint-contraction/INDEX.md)

What can cancel when the computation needs only a total count? This collection studies reductions to a single ring, precision costs and exact algorithms for structured signed networks. It separates written proofs, computer-assisted arguments and finite tests. The Lean verification below applies to the Newton-width project.

## An all-order width lower bound for Newton coefficients in Boolean tensor contraction

**Manuscript of 14 November 2026** · [TeX source](newton-width/paper/main.tex) · [Mathematical provenance](newton-width/proof/sources/quantitative-provenance.md)

How much memory can a linear recurrence save by changing the order in which it reads the exponents of a Newton coefficient array? For the family constructed here, every order requires the same asymptotic width in the exponent.

For each integer $u \ge 2^{72}$, the construction gives a signed CNF network with $M$ root edges and one legal packing that works for **every** mode order $\pi$. At counting precision, the minimum width $d_\pi$ satisfies

$$
2^{3M/(35\cdot 2^{85}\sqrt{u})}
\le d_\pi \le
2^{136M/\sqrt{u}}.
$$

Here $u=\lfloor\lceil\log_2 M\rceil/131072\rfloor$. Width counts ring elements in the state of an exact linear recurrence. The recurrence reads each mode once in a fixed order and must give the correct coefficient on every feasible exponent tuple of the specified child. The bound concerns this representation at one interpolation value. The running time of unrestricted SAT algorithms lies outside its scope.

### Proof map

| Step | Lean source |
| --- | --- |
| Bound the probability that any balanced mask is compatible with four random cycles | [BalancedCycleTail](newton-width/proof/formal/certificates/BalancedCycleTail.lean) |
| Select one packing with large rank at every balanced cut of the retained modes | [AllMaskRank](newton-width/proof/formal/certificates/AllMaskRank.lean) |
| Connect shared ports and finite-precision minors to the lower bound | [SATPortContraction](newton-width/proof/formal/certificates/SATPortContraction.lean), [PrecisionMinor](newton-width/proof/formal/certificates/PrecisionMinor.lean), [SquareRootWidth](newton-width/proof/formal/certificates/SquareRootWidth.lean) |
| Count feasible Newton words and construct the matching recurrence | [NewtonWordBound](newton-width/proof/formal/certificates/NewtonWordBound.lean) |
| Combine both bounds on the same minimum width (Corollary 2) | [CountingThetaWidth.counting](newton-width/proof/formal/certificates/CountingThetaWidth.lean#L96) |

### Reproduce the results

From the repository root, check all 345 files in the archived proof manifest with Python 3.10 or newer. The optional second command requires NumPy and SymPy. It runs five finite experiments in a temporary directory and compares the results with the archived certificates.

```sh
python newton-width/verify.py
python newton-width/verify.py --experiments
```

To build the formalization and replay Corollary 2 in an empty Lean environment, install Lean via elan and run the following from the repository root. The project pins Lean 4.35.0 and the [dependency revisions](newton-width/proof/formal/lake-manifest.json).

```sh
cd newton-width/proof/formal
lake -f lakefile.release.toml build
lake -f lakefile.release.toml env leanchecker --fresh certificates.CountingThetaWidth
```

The [two-sided theorem receipt](newton-width/proof/results/counting_theta_kernel_receipt.json) records 3,563 project declarations and the axioms `propext`, `Classical.choice` and `Quot.sound`. The [isolated rebuild summary](newton-width/proof/results/verification-summary.json) covers the four earlier lower-bound statements. See the [proof guide](newton-width/proof/README.md) for their replay commands.

To typeset the paper, run `xelatex main.tex` twice in [newton-width/paper](newton-width/paper/) with the Fandol fonts installed.

## License

The [MIT License](LICENSE) covers the original software, Lean formalization, verification data and supporting documentation. The [manuscript and PDF](newton-width/paper/NOTICE.md) are reserved by their rights holders. External dependencies retain their own licenses.
