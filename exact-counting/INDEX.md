# Reading index · 分类索引

[Research status](RESEARCH_STATUS.md) · [Replay](SOURCES.md) · [中文导读](README.zh-CN.md)

Each experiment links to its program and frozen output. Use the program stem with the verifier. The two shared modules [signed_paths](experiments/signed_paths.py) and [middle_embedding](experiments/middle_embedding.py) have no separate result file.

每项实验的两个链接分别指向原始程序和记录。复算时使用程序名，省去扩展名。表内的实验只覆盖有限实例，证明及前提见对应研究稿。

## Closed forms and counting on one cycle · 闭式与单环计数

| Research note | 中文说明 | Program and output · 程序与记录 |
| --- | --- | --- |
| [Half-turn wiring under every Hamiltonian cycle](paper/half-turn.md) | [半圈配对的闭式与所有哈密顿圈的最小交叉秩](paper/half-turn-zh.md) | [folded_chords](experiments/folded_chords.py) [↗](results/folded_chords.json), [half_turn](experiments/half_turn.py) [↗](results/half_turn.json) |
| [Summing distant chords by parity and by connected supports](paper/chord-cancellation.md) | [圆桌计数里的两种压缩](paper/chord-cancellation-zh.md) | [chord_cancellation](experiments/chord_cancellation.py) [↗](results/chord_cancellation.json), [chord_diagonal](experiments/chord_diagonal.py) [↗](results/chord_diagonal.json), [chord_pfaffian](experiments/chord_pfaffian.py) [↗](results/chord_pfaffian.json), [folded_chords](experiments/folded_chords.py) [↗](results/folded_chords.json) |
| [Eliminating the intermediate states of the ternary expansion](paper/cube-residue.md) | [一条大环上的联合计数](paper/cube-residue-zh.md) | [cube_cycle](experiments/cube_cycle.py) [↗](results/cube_cycle.json), [cube_residue](experiments/cube_residue.py) [↗](results/cube_residue.json), [cube_support](experiments/cube_support.py) [↗](results/cube_support.json) |
| [Two local expansions of the six-port sum](paper/paired-digits.md) | — | [paired_digits](experiments/paired_digits.py) [↗](results/paired_digits.json) |
| [An exterior deformation with shared endpoints](paper/paired-transport.md) | [只求总数时，哪些跨组选择可以一起消掉？](paper/paired-transport-zh.md) | [paired_transport](experiments/paired_transport.py) [↗](results/paired_transport.json) |

## Central coefficients and shared reads · 正中层与共享读取

| Research note | 中文说明 | Program and output · 程序与记录 |
| --- | --- | --- |
| [A single interior truth count carries the complete scalar](paper/central-truth.md) | [只算正中间一层，就能恢复完整解数](paper/central-truth-zh.md) | [central_truth](experiments/central_truth.py) [↗](results/central_truth.json), [commuting_bins](experiments/commuting_bins.py) [↗](results/commuting_bins.json), [monotone_middle](experiments/monotone_middle.py) [↗](results/monotone_middle.json) |
| [Exact compression and central extraction on expanding wiring](paper/expanding-truth.md) | [图很难切开，求和时仍能少传信息](paper/expanding-truth-zh.md) | [cap_raw](experiments/cap_raw.py) [↗](results/cap_raw.json), [dense_caps](experiments/dense_caps.py) [↗](results/dense_caps.json), [expanding_truth](experiments/expanding_truth.py) [↗](results/expanding_truth.json) |
| [Closed paths from four joint SAT reads](paper/four-passage.md) | [四条线一起求和，怎样让转弯的贡献抵消](paper/four-passage-zh.md) | [four_passage](experiments/four_passage.py) [↗](results/four_passage.json), [passage_placements](experiments/passage_placements.py) [↗](results/passage_placements.json) |
| [Exact messages on the saturated triangle layer](paper/triangle-kernel.md) | [把一批边界选择放进同一个矩阵](paper/triangle-kernel-zh.md) | [triangle_kernel](experiments/triangle_kernel.py) [↗](results/triangle_kernel.json) |

## Signs, routing and recovery · 符号、接线与恢复

| Research note | 中文说明 | Program and output · 程序与记录 |
| --- | --- | --- |
| [Complete CNF counts from one signed paired-minor layer](paper/signed-central.md) | [从解数的奇偶性走到完整整数](paper/signed-central-zh.md) | [paired_obstruction](experiments/paired_obstruction.py) [↗](results/paired_obstruction.json), [signed_basis](experiments/signed_basis.py) [↗](results/signed_basis.json), [signed_bins](experiments/signed_bins.py) [↗](results/signed_bins.json), [signed_central](experiments/signed_central.py) [↗](results/signed_central.json), [signed_replay](experiments/signed_replay.py) [↗](results/signed_replay.json) |
| [Mixed wire cycles and exact signed sums around dense patterns](paper/disagreement-cycles.md) | [让子网络先抵消，再计算跨组联系](paper/disagreement-cycles-zh.md) | [disagreement_cycles](experiments/disagreement_cycles.py) [↗](results/disagreement_cycles.json), [mixed_routing](experiments/mixed_routing.py) [↗](results/mixed_routing.json), [routing_balls](experiments/routing_balls.py) [↗](results/routing_balls.json) |
| [Full signed contraction after summing local paths](paper/routing-blocks.md) | — | [routing_blocks](experiments/routing_blocks.py) [↗](results/routing_blocks.json), [routing_windows](experiments/routing_windows.py) [↗](results/routing_windows.json) |
| [Which counts survive a shuffle of the actual SAT turns?](paper/protected-turns.md) | [固定接线后，哪些抵消能保住原答案？](paper/protected-turns-zh.md) | [clause_slack](experiments/clause_slack.py) [↗](results/clause_slack.json), [clause_support](experiments/clause_support.py) [↗](results/clause_support.json), [protected_turns](experiments/protected_turns.py) [↗](results/protected_turns.json), [sixth_boundary](experiments/sixth_boundary.py) [↗](results/sixth_boundary.json), [spin_fugacity](experiments/spin_fugacity.py) [↗](results/spin_fugacity.json) |

## Two orders and the middle layer · 两种顺序与中间层

| Research note | 中文说明 | Program and output · 程序与记录 |
| --- | --- | --- |
| [Complete counts behind two orders of the same two blocks](paper/two-track-dense.md) | [两种接法能保留多少信息？](paper/two-track-dense-zh.md) | [kernel_two_cycles](experiments/kernel_two_cycles.py) [↗](results/kernel_two_cycles.json), [two_track_band](experiments/two_track_band.py) [↗](results/two_track_band.json), [two_track_dense](experiments/two_track_dense.py) [↗](results/two_track_dense.json) |
| [Recovering the exact overlap of two changing cyclic words](paper/overlap-window.md) | [两条环交错时，怎样少传信息又把答案算准](paper/overlap-window-zh.md) | [overlap_window](experiments/overlap_window.py) [↗](results/overlap_window.json) |
| [The high-change remainder alone recovers the full scalar](paper/change-filter.md) | [只看恰好三分之一的位置发生变化，能恢复多少信息？](paper/change-filter-zh.md) | [change_filter](experiments/change_filter.py) [↗](results/change_filter.json), [change_leading](experiments/change_leading.py) [↗](results/change_leading.json), [change_replay](experiments/change_replay.py) [↗](results/change_replay.json) |
| [A single bit of the one-third change coefficient encodes CNF parity](paper/parity-layer.md) | [只读三分之一变化层的一位，就能读出 SAT 解数的奇偶性](paper/parity-layer-zh.md) | [parity_layer](experiments/parity_layer.py) [↗](results/parity_layer.json) |
| [Summing alternating subsets by determinants and isolating the central correction](paper/alternating-minors.md) | [两条环线可以一起算到哪一步](paper/alternating-minors-zh.md) | [alternating_minors](experiments/alternating_minors.py) [↗](results/alternating_minors.json), [collision_paths](experiments/collision_paths.py) [↗](results/collision_paths.json), [collision_replay](experiments/collision_replay.py) [↗](results/collision_replay.json), [paired_minors](experiments/paired_minors.py) [↗](results/paired_minors.json) |

## Positive weights and binary digits · 正权与二进制低位

| Research note | 中文说明 | Program and output · 程序与记录 |
| --- | --- | --- |
| [A single positive four-regular sum after square cancellation](paper/positive-four.md) | [环与环之间，还能省掉多少信息？](paper/positive-four-zh.md) | [positive_four](experiments/positive_four.py) [↗](results/positive_four.json) |
| [Several consecutive binary digits after the kernel cancellation](paper/kernel-digits.md) | [从一位到多位，跨组接线什么时候会改变答案？](paper/kernel-digits-zh.md) | [kernel_digits](experiments/kernel_digits.py) [↗](results/kernel_digits.json), [kernel_two_cycles](experiments/kernel_two_cycles.py) [↗](results/kernel_two_cycles.json) |
