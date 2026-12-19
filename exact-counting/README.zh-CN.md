# 哈密顿三正则网络上的精确计数

[English](README.md) · [结论与证据](RESEARCH_STATUS.md) · [研究稿和实验索引](INDEX.md) · [复现来源](SOURCES.md)

圆桌旁有 $K$ 个出发点和 $K$ 个接收点。每个出发点派出两个可区分的人，各自可选左邻、右邻或一条专属路线。专属路线由一个排列给出，每个接收点必须恰好收到两个人。总共有多少种安排？

这批研究整理了三个问题。如何把一般 SAT 计数转到这样的圆桌上？哪些排列能快速得到完整整数？一种求和方法代价很高时，换一种方法能否直接算出答案？

## 先看一个能算到底的例子

有 $2m$ 个出发点，$m\ge2$，每条专属路线都向前平移 $m$ 个位置。把相对的两个位置合成一组，各组向下一组送出的人数相同。这个人数有五种可能，恰好对应五个幂。

$$
N_2=6^m+12^m+10^m+4^m+1.
$$

同一张图里，任取哈密顿圈，把剩余边画成弦。即使自由选择圈并任意补全交叉矩阵的二元对角线，最小秩也恰好是 $2\lfloor m/2\rfloor$。这个例子说明了交叉秩方法的局限。

[中文证明](paper/half-turn-zh.md) · [英文证明](paper/half-turn.md) · [独立核验](experiments/half_turn.py) · [记录](results/half_turn.json)

## 建议阅读顺序

1. [正中层归约](paper/central-truth-zh.md)和[扩展图版本](paper/expanding-truth-zh.md)说明，只问恰好有 $N/6$ 条子句三个文字全真的解数，通过线性多次查询便能恢复一般三文字公式的完整解数。
2. [共享端点](paper/paired-transport-zh.md)给出一种等权行列式平均的指数下界。[单环归约](paper/cube-residue-zh.md)进一步把计数目标缩小到单环加配对线，区分单份、双份和限制配对线人数的三种计数。
3. [配对线消去](paper/chord-cancellation-zh.md)讨论几何折叠、低位计算及交叉矩阵补全。任意合法排列下以目标时间算出完整整数，仍是开放问题。

本目录收录 20 篇英文稿、18 份中文说明和 48 份实验记录。一般结论的证明和有限实验分别列在[研究状态表](RESEARCH_STATUS.md)。本批研究尚未接入 Lean。

## 复现

在仓库根目录运行。前两条仅需 Python 标准库。

```sh
python -B exact-counting/verify.py
python -B exact-counting/verify.py --run half_turn
```

全量复算还需要两项依赖和一份[指定版本的外部 TeX 文件](SOURCES.md)。将最后一个参数替换为本地文件路径。

```sh
python -m pip install -r exact-counting/requirements.txt
python -B exact-counting/verify.py --all --jobs 3 --source /path/to/quantitative-contraction.tex
```

复算程序会为各项实验创建独立的临时目录。原始程序会写入结果文件，请从上述入口运行。原创程序和验证数据沿用[仓库许可证](../LICENSE)，研究文稿沿用[文稿权利说明](../newton-width/paper/NOTICE.md)。
