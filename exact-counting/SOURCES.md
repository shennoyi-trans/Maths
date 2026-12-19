# Sources and replay · 来源与复现

This snapshot contains 19 English drafts, 17 Chinese guides and 47 experiment records from the 19 December 2026 research batch. The added [half-turn note](paper/half-turn.md), [Chinese proof](paper/half-turn-zh.md), [program](experiments/half_turn.py) and [record](results/half_turn.json) bring the totals to 38 documents, 50 Python sources (two shared modules) and 48 outputs. See the [claim register](RESEARCH_STATUS.md) for their roles.

## Byte provenance

- [SHA256SUMS](SHA256SUMS) covers all 136 files in `paper/`, `experiments/` and `results/`. The local [.gitattributes](.gitattributes) preserves bytes, including historical line endings. Documentation and the verifier outside those directories are tracked by Git.
- The 47 original JSON records and their Python sources retain their historical bytes. In the older drafts this edition uses GitHub math delimiters, redirects cross-project links to the previous release and points the old local TeX link to its pinned public version. [verify.py](verify.py) reverses those presentation changes in memory for historical hashes. The new half-turn record binds the public English proof directly.
- Three exact source files from the [previous release](../joint-contraction/README.md) are copied to each temporary experiment image. The verifier checks their byte digests. They are [joint_scalar.py](../joint-contraction/experiments/joint_scalar.py), [signed_chains.py](../joint-contraction/experiments/signed_chains.py) and [square_feedback.py](../joint-contraction/experiments/square_feedback.py).
- The offline check validates the manifest, the helper hashes and 153 file references in the 48 records. One reference is an external identifier. Supplying the file also validates its bytes. Hashes of generated mathematical objects are compared when the corresponding results are replayed.

## External input for paired_transport

Only [paired_transport](experiments/paired_transport.py) needs the pinned TeX file, solely to record its digest. Download the [raw TeX](https://raw.githubusercontent.com/openai/math/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex) from revision `4eaee87548250b2682affda7d05d947c05554bae` and pass its path with `--source`. The verifier accepts the upstream bytes or the historical copy with one extra final LF as documented in the [source comparison](../newton-width/proof/sources/quantitative-provenance.md). The latter has SHA-256 `10914f7bc5895eb94048adecded34229865b63e7fe4914abd4d5482c59e6d952`. The verifier does not use the network.

## Running the experiments

Run from the repository root. Keep the sibling projects available. Use the verifier in place of the direct script invocations quoted inside the historical drafts. The original programs expect their research directory layout and can overwrite their own output.

```sh
python -B exact-counting/verify.py
python -B exact-counting/verify.py --run half_turn central_truth
python -m pip install -r exact-counting/requirements.txt
python -B exact-counting/verify.py --all --jobs 3 --source /path/to/quantitative-contraction.tex
```

Tested with Python 3.13.5. Use stems from the [index](INDEX.md) with `--run`. The standard-library checks include `half_turn` and `central_truth`. The full suite includes exact computations with NumPy and SymPy. The long `protected_turns` check alone visits 6,291,456 leaves in its two-variable equality test.

Each subprocess runs with assertions enabled and a private temporary directory. The verifier supplies the prior records used as inputs, including an import-time dependency on `kernel_two_cycles.json`, while withholding the requested output. It compares the regenerated and archived JSON as data with sorted keys, normalizing separators in file-reference keys. Mathematical comparisons in the half-turn checker use integers. To inspect a rank witness, read the examples in [half_turn.json](results/half_turn.json). For $n=2m$ the vertices $0,\ldots,n-1$ are sources and the next $n$ are targets. Row and bit $i$ index the unused chord incident to source $i$, with bit zero least significant.

## 中文提示

只有 `paired_transport` 在复算时需要外部 TeX，下载上面的原始文件并保持字节不变即可。默认校验使用记录中的外部标识，提供文件时还会核验其哈希。程序会临时还原旧稿的数学定界符和相对链接，复制上一批的三个已锁定脚本，在独立目录中生成并比较各项结果。仓库内的存档保持不动。

半圈实验的记录按规模保存每类圈的一个样例，含顶点顺序、剩余匹配、交叉矩阵的行和达到最小秩的对角线。前 $2m$ 个顶点是出发点，后 $2m$ 个是接收点。二进制第 $i$ 位对应出发点 $i$ 的剩余弦，最低位编号为零。
