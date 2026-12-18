# 联合收缩与 SAT 精确计数

[English](README.md) · [结论与开放问题](RESEARCH_STATUS.md) · [分类索引](INDEX.md) · [实验记录](results/)

这批笔记整理了 2026 年 12 月 14 至 18 日的研究。此前的 [Newton 宽度论文](../newton-width/paper/newton-width.pdf)要求递推能回答每一个可行的系数查询。现在我们只求最终解数。只要让共享变量的两端始终使用同一个值，某些局部贡献就能在求和时抵消。

## 推荐阅读顺序

1. **先看一个能手算的例子。** [隐藏求和](paper/hidden-sum-zh.md)里，两个子网络读取同一个变量，两次读取的文字符号相反。合并后的贡献只有 $6\times5=30$ 或 $4\times3=12$ 两种，都与该变量取值无关。[双链抵消](paper/square-feedback-zh.md)进一步给出了满足性表在所有平衡变量切分上都有指数秩、最终解数却只需要两项的实例族。
2. **再看问题怎样缩到一条环。** [单环归约](paper/one-ring-middle-zh.md)固定局部表，让读取位置的排列携带输入信息。[模三归约](paper/ternary-ring-zh.md)只需一次查询就能恢复第一位。[联合复制](paper/joint-digits-zh.md)讨论更多位数下的规模和查询次数。
3. **最后看还缺哪一步。** [带符号链与树上求和](paper/literal-slice-zh.md)给出了特殊接线下的完整计数算法。如何快速算完任意合法读取排列的单环总和，仍是开放问题。

英文笔记包含数学推导，中文说明提供阅读指引。[研究状态表](RESEARCH_STATUS.md)区分书面证明、计算辅助证明、有限实验和研究目标。本目录尚未进行 Lean 形式化。

## 复现

在仓库根目录中使用 Python 3.13。第一条命令校验文件和来源哈希，第二条在临时目录复跑四项核心实验，只需要标准库。

```sh
python joint-contraction/verify.py
python joint-contraction/verify.py --experiments
```

按名称复跑单环归约、最小接线搜索及见证检查时，可以执行以下命令。第二条需要支持 C++17 的 `g++`。

```sh
python joint-contraction/verify.py --run one_ring_middle uniform_ring
python joint-contraction/verify.py --run joint_paths joint_digits
```

完整核验包含 77 份 Python 输出和两项 C++ 搜索。请先按[来源说明](SOURCES.md)取得锁定版本的外部 TeX 文件，将下方示例路径换成本地路径。

```sh
python -m pip install -r joint-contraction/requirements.txt
python joint-contraction/verify.py --all --jobs 3 --source /path/to/quantitative-contraction.tex
```

每个程序在独立目录读取冻结的上游输入。单独执行 `joint_digits` 会重新核对已存见证，执行 `joint_paths` 才会重新搜索。原始记录不受复算影响。完整核验可能需要数分钟或更久。

## 许可

原创程序与验证数据采用仓库的 [MIT 许可证](../LICENSE)。[数学研究笔记](paper/)沿用此前的[论文版权安排](../newton-width/paper/NOTICE.md)，由相应权利人保留版权。
