# Research status · 研究状态

Snapshot of 18 December 2026 · [English guide](README.md) · [中文导读](README.zh-CN.md) · [Index](INDEX.md)

The labels describe the evidence included with each claim. **Written proof** means that the linked note supplies a mathematical argument under its stated hypotheses. **Computer-assisted** means that a finite search is part of the argument. **Finite test** refers to particular instances. **Open** identifies work left by these notes. No result in this collection carries the earlier project's Lean verification.

下表按具体命题标注证据。“书面证明”指原笔记给出了带适用条件的数学论证。“计算辅助”表示论证依赖有限搜索。“有限实验”只覆盖列出的输入。尚待解决的问题单独列出。所有新结论均未纳入 Lean 工程。

## Written proofs · 有书面证明的结论

| Question | Result in the notes | Scope |
| --- | --- | --- |
| [Precision recovery, Theorems 3 and 3a](paper/relay-packing.md) | The exact threshold for recovery is $d<N_*$, including nonincreasing local precision profiles. | The polynomial class obeys a local integrality promise. An indistinguishable pair in that class need not come from SAT. |
| [Full count on a single ring, Theorems 1, 2 and 4](paper/one-ring-middle.md) | The middle coefficient at order $42n$ on $102n$ sites encodes the count with factor $2^{42n}$. Extraction uses $2^{O(n\log b/b)}$ ordinary queries on $O(n\log b)$ sites for $2\le b\le n$. | Cubic incidence, three distinct variables per clause. The fixed table permits varying reader permutations. The coefficient and the ordinary scalar are different queries. |
| [One ternary digit, Theorem 1](paper/ternary-ring.md) | One physical ring of $12n+u$ sites gives the count modulo three, where $u$ counts variables whose three signs agree. | The reduction chooses the permutation from the input. Here $u$ is local to this note. |
| [Precision and query cost, Theorems 2, 4 and Corollary 5](paper/joint-digits.md) | At $h\ge\alpha b$, universal replacements with bounded group size and $O(b)$ inserted sites require exponentially many queries. A separate construction reduces the count modulo $3^h$ to $\exp(O(n/t))$ queries on $O(n\log t)$ sites. | The lower bound quantifies over exterior probes. The reduction allows $2\le t$ with $t\log(2+t)\le n$. Integer recovery takes $h=\lfloor n\log_3 2\rfloor+1$. |
| [Signed pair chains, Theorems 1 and 4](paper/signed-chains.md) | After cancellation, $c$ non-tree bonds give an exact counting time of $\operatorname{poly}(n)2^{O(c/\sqrt{\log(2+c)})}$. | The bound uses the surviving graph in the signed pair-chain model. The residual deformation also pays for packet length. |
| [Square feedback, Corollary 2 and Theorem 5](paper/square-feedback.md) | For sufficiently large $g$, some connected families have satisfaction-table rank at least $2^{g/200000}$ over every field for **every** variable cut with at least $n/3$ variables on each side. Their final count has only two terms. | The shortest parallel-chain family with one alternating cycle gives $6807^g\pm1$. These cuts are on Boolean variables. The earlier paper studies Newton modes. |
| [Square feedback, Theorems 3 and 6](paper/square-feedback.md) | Averaging legal placements permits an exact $2^{O(L+d)}\operatorname{poly}(n)$ calculation. The shortest parallel case has $2^d\mid Z$, with the next bit given by a binary determinant. | The first claim concerns a symmetrized deformation. The second uses the integer counting point and $d$ remaining cycles. |

## Computer-assisted minimum · 计算辅助证明

[Joint digits, Proposition 1](paper/joint-digits.md) considers two distinct readers and targets, legal insertion preserving a single cycle, and a common nonzero multiplier modulo three. The minimum size for simultaneous copying in this model is 13 sites. The argument combines the structural lower bound through 11 sites with the [12 and 13 site enumeration](experiments/joint_paths.cpp) and [independent integer evaluation](experiments/joint_digits.py). The search reports zero successes at 12 and 56 at 13. These are labelled witnesses from the specified enumeration. See [search output](results/joint_paths.jsonl) and [matrices](results/joint_digits.json).

双线同时复制的最小规模 13 依赖结构论证与程序穷举。只重算 56 个见证可以核对可行性，排除 12 个位置还需复跑搜索。

## Finite tests · 有限实验

| Record | What was checked |
| --- | --- |
| [Single ring](results/one_ring_middle.json) and [fixed table](results/uniform_ring.json) | Six coefficient embeddings and 560 ordinary interpolation queries on two small examples. These test different stages separately. |
| [Modulo three](results/ternary_ring.json) | 518 formulas, including all 512 signings of one three-by-three incidence graph. Seven cases also use direct elimination on the underlying CNF. |
| [Higher precision](results/ternary_interpolate.json) | Degrees 2, 3, 4, 6 and 8 modulo $3^{32}$, including 35 direct physical queries in the four-visit test. |
| [Square feedback](results/square_feedback.json) | All 24 permutations for two blocks and 24 dense tests. The eight-square dense check evaluates six conditional words. |

## Open · 仍在探索

1. Can one evaluate the **whole** fixed-table ring sum for arbitrary allowed permutations in time $2^{O(m/(\log m)^{3/5})}$? The reduction would transfer this exponent with a double-logarithmic overhead. [Remaining scalar](paper/one-ring-middle.md)
2. Can growing groups or substitutions tailored to the actual exterior avoid the universal bounded-group obstruction? [Literal changes](paper/literal-slice.md)
3. Can the method handle large numbers of interacting cycles and general networks without the local symmetries used in the two-term construction? [Residual interaction](paper/square-feedback.md)
4. Can dense crossing layers and full counting precision be handled simultaneously? [Shared differences](paper/shared-differences.md)

任意排列下的快速完整求和、大组联合接线、一般接线的抵消机制，以及稠密项的全精度处理，仍需进一步证明。一般三正则 SAT 完整计数的目标时间界保留为研究问题。
