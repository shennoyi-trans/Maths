# Maths

[English](README.md) · [论文 PDF](newton-width/paper/newton-width.pdf) · [Lean 主声明](newton-width/proof/formal/certificates/CountingThetaWidth.lean#L96) · [半圈配对证明](exact-counting/paper/half-turn-zh.md)

**如果只求满足公式的赋值总数，计算过程中可以少记多少信息？** 第一批研究要求递推能回答每一个系数查询。第二批研究转向最终解数，考察共享变量求和时哪些贡献可以抵消。第三批研究把精确计数化成圆桌上的路线分配问题。

| 研究项目 | 核心问题 | 证据与进展 |
| --- | --- | --- |
| 1. [Newton 系数的全顺序宽度](newton-width/proof/README.md) | 改变模式读取顺序，能否降低精确线性递推的宽度？ | [Lean 4 验证的匹配上下界](newton-width/proof/results/counting_theta_kernel_receipt.json) |
| 2. [联合收缩与 SAT 精确计数](joint-contraction/README.zh-CN.md) | 只求总数时，哪些依赖可以在求和中消去？ | [书面证明、计算辅助论证与有限实验](joint-contraction/RESEARCH_STATUS.md) |
| 3. [哈密顿三正则网络上的精确计数](exact-counting/README.zh-CN.md) | 哪些配对排列允许快速算出全部合法安排的数量？ | [书面证明、有限证书与开放问题](exact-counting/RESEARCH_STATUS.md) |

Lean 验证覆盖第一批研究。后两批的研究状态表分别列出一般性数学论证和特定输入上的计算核验。

## 1. Newton 系数的全顺序宽度

2026 年 11 月 14 日稿 · [论文源码](newton-width/paper/main.tex) · [原始文献及版本](newton-width/proof/sources/quantitative-provenance.md)

对所构造的带符号 CNF 网络族，**同一个合法布局适用于所有模式顺序** $\pi$。记根网络边数为 $M$，令 $u=\lfloor\lceil\log_2 M\rceil/131072\rfloor$。在计数精度下，最小宽度为 $d_\pi=2^{\Theta(M/\sqrt u)}$。递推必须在指定插值点上，对指定子网络的每个可行指数元组给出正确的 Newton 系数。宽度是状态向量中系数环元素的个数。

<details>
<summary>展开查看显式上下界与 Lean 证明思路</summary>

对每个整数 $u\ge 2^{72}$，构造给出根网络边数 $M$，且

$$
2^{3M/(35\cdot2^{85}\sqrt{u})}\le d_\pi\le 2^{136M/\sqrt{u}}.
$$

递推按预先选定的顺序读取每个模式的指数一次。上下界适用于这种表示模型，一般 SAT 算法的运行时间是另一个问题。

1. [四副本联合尾界](newton-width/proof/formal/certificates/BalancedCycleTail.lean)控制存在兼容平衡切分的概率，从而选出一个布局，让[保留模式的每个平衡切分](newton-width/proof/formal/certificates/AllMaskRank.lean)都有大二元秩。
2. 沿任意顺序读取全部模式，总会读到恰好一半的保留模式。证明利用[共享端口](newton-width/proof/formal/certificates/SATPortContraction.lean)和[有限精度下的子式](newton-width/proof/formal/certificates/PrecisionMinor.lean)，将这个位置的秩转化为[宽度下界](newton-width/proof/formal/certificates/SquareRootWidth.lean)。
3. [统计可行 Newton 指数元组](newton-width/proof/formal/certificates/NewtonWordBound.lean)并构造对角递推，得到匹配上界。[推论 2](newton-width/proof/formal/certificates/CountingThetaWidth.lean#L96)合并同一最小宽度的两个界。

</details>

## 2. 联合收缩与 SAT 精确计数

2026 年 12 月 14 至 18 日 · [中文导读](joint-contraction/README.zh-CN.md) · [46 篇研究稿索引](joint-contraction/INDEX.md) · [结论与开放问题](joint-contraction/RESEARCH_STATUS.md)

只求一个整数时，可以先对共享变量求和，省去一部分中间结果。[双链抵消](joint-contraction/paper/square-feedback-zh.md)给出了一族公式，其满足性表在每个平衡变量切分上都有指数秩，最终解数却只需两项相加。这里切分的是布尔变量，第一批研究切分的是 Newton 模式。

[单环归约](joint-contraction/paper/one-ring-middle-zh.md)固定局部表，只改变环上每对相邻位置由谁读取，就能编码三正则 SAT 计数问题。[联合复制](joint-contraction/paper/joint-digits-zh.md)进一步分析所需精度怎样影响查询规模和次数。第三批研究接着追问，同一条连线的两端相距很远时，怎样把两端的贡献一起算完？

## 3. 哈密顿三正则网络上的精确计数

2026 年 12 月 19 日 · [中文导读](exact-counting/README.zh-CN.md) · [20 篇研究稿索引](exact-counting/INDEX.md) · [结论与开放问题](exact-counting/RESEARCH_STATUS.md)

[单环加配对线的归约](exact-counting/paper/cube-residue-zh.md)把一般 3-CNF 计数转化为一系列圆桌计数问题。沿圆桌交替摆放 $K$ 个出发点和 $K$ 个接收点。每个出发点 $i$ 派出两个可区分的人。每人可以走向相邻的接收点 $i$ 或 $i+1$（下标模 $K$），也可以走向由排列指定的第三个接收点。两人可以选同一条路线。每个接收点必须恰好收到两个人。共有多少种合法安排？

**半圈配对。** 当 $K=2m$、$m\ge2$ 时，让出发点 $i$ 的第三条路线通向接收点 $i+m$，下标模 $2m$。[把相对的两个位置合为一组](exact-counting/paper/half-turn-zh.md)，可以直接算出完整答案

$$
N_2=6^m+12^m+10^m+4^m+1.
$$

在同一张图里，任选一条哈密顿圈，把剩余边画成弦。即使同时优化圈和交叉矩阵的二元对角线，最小秩也恰好是 $2\lfloor m/2\rfloor$。这解释了为什么[交叉秩方法](exact-counting/paper/chord-cancellation-zh.md)遇到线性秩障碍时，直接计数仍可能有简短闭式。

另一条路线是[正中层归约](exact-counting/paper/central-truth-zh.md)。对含 $N$ 条子句的公式，每次只统计满足公式且恰好让 $N/6$ 条子句的三个文字全部为真的赋值。恢复一般 3-CNF 的完整解数所需的查询次数随输入规模线性增长。

**开放问题。** 对归约允许的任意配对排列，能否在多项式空间和 $2^{O(K/(\log K)^{3/5})}$ 时间内算出完整的圆桌计数？

## 复现

在仓库根目录使用 Python 3.13 运行下列命令，依次校验三批存档并复算[半圈配对实验](exact-counting/results/half_turn.json)。这些命令只需标准库。

```sh
python -B newton-width/verify.py
python -B joint-contraction/verify.py
python -B exact-counting/verify.py
python -B exact-counting/verify.py --run half_turn
```

完整复现步骤见 [Newton 宽度](newton-width/proof/README.md)、[联合收缩](joint-contraction/SOURCES.md)和[精确计数](exact-counting/SOURCES.md)。

<details>
<summary>展开查看 Newton 宽度实验、Lean 重放与论文编译</summary>

Newton 宽度校验程序支持 Python 3.10 及以上版本，检查 345 个证明文件。安装 NumPy 和 SymPy 后，以下命令还会在临时目录中重跑五项有限实验。

```sh
python -B newton-width/verify.py --experiments
```

安装 elan 后，从仓库根目录运行以下命令，使用 Lean 4.35.0 和[锁定的依赖版本](newton-width/proof/formal/lake-manifest.json)构建工程，在空环境中重放双边界定理。

```sh
cd newton-width/proof/formal
lake -f lakefile.release.toml build
lake -f lakefile.release.toml env leanchecker --fresh certificates.CountingThetaWidth
```

[双边界验证记录](newton-width/proof/results/counting_theta_kernel_receipt.json)列出 3,563 项项目内声明和三条基础公理。[隔离重建记录](newton-width/proof/results/verification-summary.json)覆盖此前四个下界声明，重放命令见[证明指南](newton-width/proof/README.md)。安装 Fandol 字体后，在 [paper 目录](newton-width/paper/)运行两次 `xelatex main.tex` 即可编译论文。

</details>

## 许可

原创程序、Lean 形式化证明、验证数据和配套说明采用 [MIT 许可证](LICENSE)。[Newton 论文源码和 PDF](newton-width/paper/NOTICE.md)、[联合收缩研究稿](joint-contraction/paper/)和[精确计数研究稿](exact-counting/paper/)由相应权利人保留版权。外部依赖沿用各自的许可证。
