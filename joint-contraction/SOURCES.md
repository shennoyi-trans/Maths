# Provenance and replay

The snapshot contains 46 English notes, 38 Chinese guides, 77 Python checks, two C++ searches and one imported Python helper. [SHA256SUMS](SHA256SUMS) covers those files, 79 current outputs and one historical record. It hashes the exact bytes checked into Git. The verifier and navigation documents are outside that manifest.

## External source

Ten historical Python records include a hash of OpenAI's [quantitative contraction source](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex). Obtain the [raw TeX file](https://raw.githubusercontent.com/openai/math/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex) at the pinned revision. Save the bytes unchanged outside the checkout. Use its path with `--source`. The verifier never fetches remote content.

| Identifier | Value |
| --- | --- |
| Source revision | `4eaee87548250b2682affda7d05d947c05554bae` |
| Upstream Git blob | `51ba54efc29f51bbc0426f848003030da484f354` |
| SHA-256 with the archive's additional final LF | `10914f7bc5895eb94048adecded34229865b63e7fe4914abd4d5482c59e6d952` |

The extra LF is documented in the [earlier source comparison](../newton-width/proof/sources/quantitative-provenance.md). The verifier accepts either exact version. Without the file, the offline check compares the recorded identifier to this pin. With the file, it also hashes the supplied bytes. The scripts only use this external file for provenance. The affected checks are `joint_scalar`, `dense_common_cauchy`, `relay_precision`, `shared_label_budget`, `column_bridge`, `coupled_shifts`, `alternating_reads`, `near_reads`, `paired_requests` and `cycle_pins`.

The original notes used a relative link to that TeX file. The published notes link to the pinned source on GitHub. In memory the verifier restores the original link before checking the historical source hashes. The [catalogue](../newton-width/proof/formal/certificates/RepairedCatalogue.lean) used by `joint_scalar` is read directly from the width release. The new code does not alter that release.

## Files and commands

Use [verify.py](verify.py) from the repository root as described in the [guide](README.md). The original notes use paths relative to the historical research directory. Directly running a script can overwrite its output, and some scripts require inputs staged by the verifier. The public directory retains the singular name `paper/` to preserve those paths.

- Pass a program stem to `--run`. For Python the matching output is `results/<stem>.json`, except that `boundary_cycles` writes [boundary_cycles_strip.json](results/boundary_cycles_strip.json).
- [The older boundary record](history/boundary_cycles.json) predates the current strip comparison. Its ball statistics differ. Its embedded hashes alone cannot establish which run produced those statistics. The manifest preserves its bytes for context. The replay and the index use the strip record.
- The [two-port search](experiments/pair_search.cpp) emits tables on stdout and a diagnostic count on stderr. The [two-path search](experiments/joint_paths.cpp) takes bounds 12 and 13. The verifier compiles both locally with C++17 and compares stdout line by line.
- The optional `--jobs` argument sets the number of concurrent checks. The default is one. Keep Python assertions enabled. The standard-library quick run and full suite are separate commands.
- The scripts use upstream JSON records as immutable inputs. Replaying every script tests both the recorded inputs and their consumers. For the path hashes in `ring_free_paths`, Windows and POSIX path separators are normalized before comparison.

## 中文复现提示

完整复算需要上方链接中的原始 TeX 文件。将其保存在仓库外，保持原始字节，使用 `--source` 指向该文件。脚本识别原始版本和末尾多一个换行的历史版本。默认离线校验只核对记录中的外部文件标识。旧版边界统计仅供追溯，当前判据采用 [strip 记录](results/boundary_cycles_strip.json)。
