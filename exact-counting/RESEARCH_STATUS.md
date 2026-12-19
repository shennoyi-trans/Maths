# Research status · 结论与证据

[Guide](README.md) · [中文导读](README.zh-CN.md) · [Index](INDEX.md) · [Replay](SOURCES.md)

The status applies to the named claim. A **written proof** is a mathematical argument in the linked research draft under its stated hypotheses. A **finite certificate** supplies a specific computation used by an argument. A **finite test** compares values on listed inputs. These notes have no Lean certification. The earlier width theorem has its own [verification project](../newton-width/proof/README.md).

“书面证明”指对应研究稿给出了适用条件下的数学推导。“计算证书”指论证中用到的特定有限计算。“有限实验”指指定输入上的交叉核验。以下按命题标注，实验通过与一般证明分别记录。新稿尚未接入 Lean。

## Written proofs · 书面证明

| Result | Claim and hypotheses |
| --- | --- |
| [Half-turn, Theorem 1](paper/half-turn.md) | For $2m$ sources, $m\ge2$, with shifts $0,m,1$, every positive integer load $h$ gives a sum of $2h+1$ powers for labelled units. At $h=2$ the bases are $6,12,10,4,1$. |
| [Half-turn, Theorem 2](paper/half-turn.md) | Over every Hamiltonian cycle and binary diagonal the minimum crossing rank is exactly $2\lfloor m/2\rfloor$. This concerns the crossing matrix of the unused matching. The same family admits the short formula above. |
| [Central truth, Theorem 1](paper/central-truth.md) | For $m\ge1$ signed three-literal clauses on $n$ occurring variables, $N\le78(4m+n)+6$. Count satisfying assignments of permutation clauses with exactly $N/6$ all-true clauses. At most $N/12+1$ such queries suffice. The separate one-query result uses $N/4$. |
| [Expanding truth, Theorem 2](paper/expanding-truth.md) | The $N/6$ reduction also admits $O(m)$ queries of size $O(m)$ on connected uniformly expanding wirings. Expansion uses the two arcs per site with undirected multiplicities and the cited expander construction. |
| [Signed central, Theorem 1](paper/signed-central.md) | Integer CNF counting reduces to polynomially many queries at the single signed paired-minor layer $L_{2H,H}$ on $12H$ sites of linear size. The [parity reduction](paper/parity-layer.md) instead recovers a bit on two cyclic orders. |
| [Protected turns, Theorem 2](paper/protected-turns.md) | Recovering all counts from the specified protected-query scalars and sizes alone requires $\sum_j 2^{c(\pi_j)}\ge2^n$. The adaptive version concerns the all-zero transcript of deterministic procedures in this model. |
| [Paired transport, Theorem 7 and §10](paper/paired-transport.md) | For $k\ge3$, $3\nmid k$, there are connected simple cubic bipartite graphs with $6k$ vertices per shore where an explicit equal-weight average of $R$ squared signed determinants giving the exact permanent requires $2^k\mid R$. Unrestricted rational weights yield a denominator condition. A nine-state transfer counts this cyclic family directly. |
| [Cube residue, §§7–9](paper/cube-residue.md) | For $2\le b\le s$ the reduction uses $2^{O(s\log(2+b)/b)}$ queries on graphs with $O(s\log(2+b))$ vertices per shore, one residual Hamiltonian cycle and odd permanent. In the zero-or-two sector $D(1)=\operatorname{per}(I+H)+2^K$ on one cycle. Theorem 8 concerns the full two-copy scalar with singles included and permits simple graphs. |
| [Cube residue, Theorem 2](paper/cube-residue.md) and [Chord cancellation, Theorem 6](paper/chord-cancellation.md) | For $1\le h\le K$, polynomial space and time $2^{O(h\log(2+K/h))}$ times a polynomial suffice for the $h$ low ternary digits of the two-copy scalar, or the $h$ low binary digits of the ordinary-sector polynomial under the respective hypotheses. |
| [Chord cancellation, Theorems 4, 7 and Corollary 8](paper/chord-cancellation.md) | Folding handles both scalars with the supplied bounded shift/reflection description and exception costs. For the ordinary sector, a supplied diagonal of completed rank $r$ gives $2^r$ times polynomial cost. The polynomial-time choice has rank at most three times the optimum for that cycle. |
| [Chord cancellation, §§9 and 13](paper/chord-cancellation.md) | There are arbitrarily large simple odd graphs with a linear edge frontier in every vertex order and linear completed rank for the **specified** cycle. The half-turn theorem covers **all** cycles on a different family, where folding is easy. |

三个容易混淆的范围如下。正中层结果需要多次查询，单次查询版本取四分之一层。等权平均下界约束一种求和方式。原交叉秩障碍中同时具有大前沿的图固定了一条圈，新增半圈定理允许任选圈，但该图族本身可以折叠。

## Finite certificates and tests · 计算证书与有限实验

| Evidence | Coverage |
| --- | --- |
| [Two-track tables](results/two_track_dense.json) and [change coefficients](results/change_leading.json) | Exact finite matrix calculations accompany the switch constructions. The asymptotic arguments in [two tracks](paper/two-track-dense.md) and [change filter](paper/change-filter.md) also invoke the cited super-approximation theorem. |
| [Collision paths](results/collision_paths.json) and [replay](results/collision_replay.json) | Finite path identities used by [alternating minors](paper/alternating-minors.md), followed by small-instance replay. The growing-size compression uses a separate induction. |
| [Central truth](results/central_truth.json), [expanding truth](results/expanding_truth.json) and [raw cap checks](results/cap_raw.json) | Local truth tables and cancellation checks, including direct histograms of two 27-site instances. The larger expanding examples use structural checks. |
| [Cycle interpolation](results/cube_cycle.json) | Checks the two paths, small matching counts, selected interpolation degrees and signed layouts. These are component tests. The full growing SAT interpolation grid is handled in the proof. |
| [Diagonal correction](results/chord_diagonal.json) | 8,410 diagonals across 131 layouts. Ninety layouts permit lower rank. |
| [Half-turn](results/half_turn.json) | 15 direct labelled counts for $m=2,3,4$ and $1\le h\le5$. Five [folded sweep](results/folded_chords.json) sizes from 64 through 1,024 sources for $h=1,2$. Independent traversal of 762 undirected Hamiltonian cycles for $2\le m\le8$. For $2\le m\le5$ all 90 cycles and all 56,160 cycle/diagonal pairs were checked. At larger sizes the test checks the crossing blocks and an attaining diagonal. |

The [index](INDEX.md) lists every note, program and output. The replay tool checks source bindings and regenerates the requested computations. It does not evaluate proof validity.

## Open targets · 仍在探索

- Obtain a polynomial-space, full-precision algorithm on **arbitrary** promised single-cycle inputs at time $2^{O(K/(\log K)^{3/5})}$. With $b$ of order $\log s$ the reduction would yield exponent $O(s\log\log s/(\log s)^{3/5})$. This implication is conditional on the algorithm.
- Sum the central layer on general expanding wirings when linearly many full-rank read rows remain. The extraction identities specify what to query.
- Control the reference-edge loads jointly for distant endpoints. Neither a low-digit computation nor the special half-turn formula covers those general permutations.

一般排列下的全精度目标时间、扩展接线上的正中层求和，以及远端共享人数的联合消去仍待解决。
