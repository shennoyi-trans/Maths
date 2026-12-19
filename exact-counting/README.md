# Exact counting on Hamiltonian cubic networks

[中文导读](README.zh-CN.md) · [Status by claim](RESEARCH_STATUS.md) · [Notes and experiments](INDEX.md) · [Provenance](SOURCES.md)

A circle has $K$ sources and $K$ targets. Source $i$ can send each of its two labelled units to target $i$, target $i+1$ (cyclically), or target $p(i)$ for a permutation $p$. Each target must receive two units. How many assignments are there?

For the matrix $A$ of route multiplicities the answer is

$$
N(A)=[x_1^2\cdots x_K^2]\prod_i (Ax)_i^2.
$$

Sending just one unit gives the permanent. Both counts occur in reductions from SAT counting. The full double count for an arbitrary permutation at the proposed time bound remains open.

## Start with the half-turn

Take $K=2m$ with $m\ge 2$ and send the third route halfway around the circle. [Theorems 1 and 2](paper/half-turn.md) give a closed form and a sharp rank calculation for the same graph.

$$
N(A)=6^m+12^m+10^m+4^m+1,\qquad
\min_{C,d}\operatorname{rank}_{\mathbb F_2}(A_C+\operatorname{diag}d)=2\lfloor m/2\rfloor.
$$

Here $C$ ranges over **every Hamiltonian cycle**. Two remaining edges contribute a one to $A_C$ when their endpoints alternate along $C$. Pairing opposite sites gives the count by conserving the load between blocks. Even the best choice of cycle and binary diagonal leaves linear rank in this particular calculation.

## Three routes through the notes

1. [Central truth](paper/central-truth.md) recovers a full 3-CNF count using only queries that specify the number of all-true clauses. [Expanding truth](paper/expanding-truth.md) preserves the central layer on connected expanding wirings.
2. [Paired transport](paper/paired-transport.md) separates explicit uniform averages of squared signed determinants from direct evaluation on a connected family. [Cube residue](paper/cube-residue.md) derives the one-cycle queries, including a simple graph construction for two units.
3. [Chord cancellation](paper/chord-cancellation.md) gives full algorithms for structured permutations, a low-digit algorithm and a diagonal correction for the ordinary matching count. [Half-turn](paper/half-turn.md) shows why the choice of representation matters even on easy inputs.

These are research notes with written arguments and finite checks. The Lean verification in [Newton width](../newton-width/proof/README.md) covers the earlier project. The [joint contraction archive](../joint-contraction/README.md) provides background and three pinned Python helpers.

## Verify from the repository root

The first two commands use only the Python standard library. The second reruns the new count and rank checks. Each replay gets its own temporary directory.

```sh
python -B exact-counting/verify.py
python -B exact-counting/verify.py --run half_turn
```

For a full replay use Python 3.13, install the two pinned packages and supply the [external TeX input](SOURCES.md). The complete run includes a long enumeration in `protected_turns`.

```sh
python -m pip install -r exact-counting/requirements.txt
python -B exact-counting/verify.py --all --jobs 3 --source /path/to/quantitative-contraction.tex
```

The [repository license](../LICENSE) covers original programs and verification data. The notes in [paper/](paper/) follow the earlier [manuscript rights notice](../newton-width/paper/NOTICE.md).
