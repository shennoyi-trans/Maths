# Maths

[English](README.md) · [论文 PDF](newton-width/paper/newton-width.pdf) · [Lean 主声明](newton-width/proof/formal/certificates/CountingThetaWidth.lean#L96) · [复现说明](newton-width/proof/README.md)

本仓库收录数学研究成果、形式化证明和可复现实验。

## 联合收缩与 SAT 精确计数

2026 年 12 月 14 至 18 日研究笔记 · [中文导读](joint-contraction/README.zh-CN.md) · [结论与开放问题](joint-contraction/RESEARCH_STATUS.md) · [46 份笔记索引](joint-contraction/INDEX.md)

当目标是最终解数时，哪些中间信息可以在求和时抵消？这批笔记研究单环归约、精度成本和特殊接线上的精确算法，分别标明书面证明、计算辅助论证和有限核验。下文的 Lean 验证范围限于 Newton 宽度项目。

## 布尔张量收缩中 Newton 系数的全顺序宽度下界

2026 年 11 月 14 日稿 · [论文源码](newton-width/paper/main.tex) · [原始文献及版本](newton-width/proof/sources/quantitative-provenance.md)

如果可以自行选择读取顺序，一个线性递推需要记住多少信息，才能精确给出指定子网络的 Newton 系数？我们构造了一族实例，证明任何读取顺序所需的最小宽度在指数上都具有相同的量级。

对每个整数 $u\ge 2^{72}$，构造给出根网络边数 $M$ 和一个合法布局。**同一个布局适用于所有模式顺序** $\pi$。在计数精度下，最小宽度满足

$$
2^{3M/(35\cdot2^{85}\sqrt{u})}\le d_\pi\le 2^{136M/\sqrt{u}}.
$$

这里 $u=\lfloor\lceil\log_2 M\rceil/131072\rfloor$。递推按预先选定的顺序读取每个模式的指数一次，宽度是状态向量中系数环元素的个数。定理要求递推在指定插值点上对该子网络的所有可行指数元组精确求值，讨论范围限于这种表示模型。

### 证明思路

1. [四副本联合尾界](newton-width/proof/formal/certificates/BalancedCycleTail.lean)控制存在兼容平衡切分的概率，从而选出一个布局，让[保留模式的每个平衡切分](newton-width/proof/formal/certificates/AllMaskRank.lean)都有大二元秩。
2. 沿任意顺序读取全部模式，总会读到恰好一半的保留模式。证明利用[共享端口](newton-width/proof/formal/certificates/SATPortContraction.lean)和[有限精度下的子式](newton-width/proof/formal/certificates/PrecisionMinor.lean)，将这个位置的秩转化为[宽度下界](newton-width/proof/formal/certificates/SquareRootWidth.lean)。
3. [统计可行 Newton 指数元组](newton-width/proof/formal/certificates/NewtonWordBound.lean)并构造对角递推，得到匹配上界。[推论 2](newton-width/proof/formal/certificates/CountingThetaWidth.lean#L96)合并同一最小宽度的两个界。

### 复现

在仓库根目录执行以下命令。第一条用 Python 3.10 及以上版本检查 345 个文件的 SHA-256。第二条需要 NumPy 和 SymPy，会在临时目录中重跑五项有限实验并与存档逐项比较。

```sh
python newton-width/verify.py
python newton-width/verify.py --experiments
```

安装 elan 后，从仓库根目录运行以下命令，使用锁定的 Lean 4.35.0 和 mathlib 版本构建工程，在空环境中重放双边界定理。

```sh
cd newton-width/proof/formal
lake -f lakefile.release.toml build
lake -f lakefile.release.toml env leanchecker --fresh certificates.CountingThetaWidth
```

[双边界验证记录](newton-width/proof/results/counting_theta_kernel_receipt.json)列出 3,563 项项目内声明和三条基础公理。[隔离重建记录](newton-width/proof/results/verification-summary.json)覆盖此前四个下界声明。安装 Fandol 字体后，在 [paper 目录](newton-width/paper/)运行两次 `xelatex main.tex` 即可编译论文。

## 许可

原创程序、Lean 形式化证明、验证数据和配套说明采用 [MIT 许可证](LICENSE)。[论文源码和 PDF](newton-width/paper/NOTICE.md) 由相应权利人保留版权。外部依赖沿用各自的许可证。
