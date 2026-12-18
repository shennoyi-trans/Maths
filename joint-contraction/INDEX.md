# Reading index · 分类索引

[Status and assumptions](RESEARCH_STATUS.md) · [Reproduction](README.md) · [中文导读](README.zh-CN.md)

The 46 English notes are grouped by question. The 38 Chinese guides sometimes cover several related notes. Each record links to the output of a finite check. Read the corresponding note for hypotheses, proofs and unresolved cases. Dates in the notes refer to the research sequence.

英文笔记按问题分组，中文说明有时合并介绍多篇笔记。实验列只列出有限核验。点击记录名查看输出，按同名脚本复算的方式见[来源说明](SOURCES.md)。

## Cauchy deformation and precision · 变形与精度

| Note | 中文说明 | Finite checks |
| --- | --- | --- |
| [Joint contraction after a packet deformation](paper/joint-contraction.md) | — | [joint_cycle](results/joint_cycle.json), [joint_orbits](results/joint_orbits.json), [joint_profiles](results/joint_profiles.json), [joint_scalar](results/joint_scalar.json) |
| [Joint contraction with a common Cauchy parameter](paper/dense-common-cauchy.md) | [均匀稠密模式的联合收缩](paper/dense-common-cauchy-zh.md) | [dense_common_cauchy](results/dense_common_cauchy.json), [joint_invisible_jets](results/joint_invisible_jets.json), [joint_row_masks](results/joint_row_masks.json), [joint_shift_matching](results/joint_shift_matching.json), [joint_shift_window](results/joint_shift_window.json) |
| [Simultaneously breaking up shifted components](paper/shift-packing.md) | [同时打散所有非零移位，以及固定极点的计数归约](paper/shift-packing-zh.md) | [fixed_pole_count](results/fixed_pole_count.json), [one_pole](results/one_pole.json), [shift_packing](results/shift_packing.json), [shift_residues](results/shift_residues.json) |
| [What remains at the highest valuation levels](paper/top-annulus.md) | [最高估值层的合法接线与联合消去](paper/top-annulus-zh.md) | [merged_top](results/merged_top.json), [top_annulus](results/top_annulus.json), [top_triangles](results/top_triangles.json) |
| [Sign dependence in the merged top coefficient](paper/sign-jets.md) | [两份公式的最高层大段相同，答案却一奇一偶](paper/sign-jets-zh.md) | [sign_jets](results/sign_jets.json) |
| [Exact precision thresholds for Cauchy recovery and simultaneous relay deformations](paper/relay-packing.md) | [为了恢复原始计数，各组究竟需要算到多少位](paper/relay-packing-zh.md) | [relay_precision](results/relay_precision.json) |
| [How many group bits can a shared column carry?](paper/shared-label-budget.md) | [同一条连接上的标签，能复用多少次](paper/shared-label-budget-zh.md) | [shared_label_budget](results/shared_label_budget.json) |
| [How far must correlations travel in a Cauchy packet layout?](paper/column-bridge.md) | [同一份跨组数据能否只传一次](paper/column-bridge-zh.md) | [column_bridge](results/column_bridge.json) |
| [How much coordination does a prefix layout need?](paper/seed-radius.md) | [共享随机数据要传多远](paper/seed-radius-zh.md) | [seed_radius](results/seed_radius.json) |
| [Grouping by the shift beyond its valuation](paper/shift-window.md) | [分组切得更细，究竟要多传多少信息](paper/shift-window-zh.md) | [shift_window](results/shift_window.json) |

## Boundary information and joint sums · 边界与联合求和

| Note | 中文说明 | Finite checks |
| --- | --- | --- |
| [When two SAT boundaries cancel and when a permutation prevents it](paper/boundary-cycles.md) | [把外部接线一起算进去，能省掉多少边界信息？](paper/boundary-cycles-zh.md) | [boundary_cycles_strip](results/boundary_cycles_strip.json) |
| [A simultaneous 2-adic and 5-adic loop expansion on the SAT boundary](paper/loop-precision.md) | [让边界上的线自己抵消](paper/loop-precision-zh.md) | [loop_precision](results/loop_precision.json) |
| [Conditioning the loops and an exact expansion of the remaining return](paper/loop-interaction.md) | [哪些跨组信息必须保留，哪些可以一起求和](paper/loop-interaction-zh.md) | [loop_interaction](results/loop_interaction.json), [return_defects](results/return_defects.json), [return_twists](results/return_twists.json) |
| [Exact cancellation across a linear number of unfinished clauses](paper/hidden-sum.md) | [连着的子网络，什么时候求完和就能分开](paper/hidden-sum-zh.md) | [hidden_sum](results/hidden_sum.json) |
| [What remains after summing the exterior of a cubic SAT network?](paper/exterior-completion.md) | [先把外部变量求完和，边界信息还剩多少](paper/exterior-completion-zh.md) | [exterior_completion](results/exterior_completion.json) |
| [An exact middle coefficient on cubic SAT networks with paired ports](paper/paired-boundary.md) | [一位接线信息怎样改变整个 SAT 解数](paper/paired-boundary-zh.md) | [paired_boundary](results/paired_boundary.json) |
| [A local tensor test for summing all sparse corrections](paper/sliding-channels.md) | — | [sliding_channels](results/sliding_channels.json) |
| [Can regrouping expose a common boundary operator?](paper/grouped-sliding.md) | [把小块重新分组，能自动找到上一轮的抵消吗？](paper/grouped-sliding-zh.md) | [grouped_sliding](results/grouped_sliding.json) |
| [Passing low digits through weakly connected regions](paper/phase-bins.md) | [先筛选，再让跨组信息抵消](paper/phase-bins-zh.md) | [phase_bins](results/phase_bins.json) |
| [A hierarchy of exact tests for low-cut spin sums](paper/multiscale-filter.md) | [先分层筛选，再把成组的解一起消掉](paper/multiscale-filter-zh.md) | [multiscale_filter](results/multiscale_filter.json), [start_cancellation](results/start_cancellation.json) |
| [An exact zero-field sum for split pairs of SAT variables](paper/split-pairs.md) | [两条线分开走以后，怎样一起算完整解数](paper/split-pairs-zh.md) | [split_pairs](results/split_pairs.json) |
| [A quadratic sum over the active inputs of a paired formula](paper/pair-gauss.md) | [保留真实接线，怎样少检查一些冲突](paper/pair-gauss-zh.md) | [pair_gauss](results/pair_gauss.json) |

## Shared reads and cycle closure · 共享读取与闭环

| Note | 中文说明 | Finite checks |
| --- | --- | --- |
| [Joint discrepancy sums, shift-dependent contraction and the cost of small groups](paper/coupled-shifts.md) | [当每种跨组差异都有贡献，还能加快最终求和吗？](paper/coupled-shifts-zh.md) | [coupled_shifts](results/coupled_shifts.json) |
| [Putting both ends back into the Cauchy sum](paper/shared-differences.md) | [直接求和时，哪些跨组信息可以省下来？](paper/shared-differences-zh.md) | [shared_differences](results/shared_differences.json) |
| [How much precision survives a signed sum of cubic SAT instances?](paper/alternating-reads.md) | [跨组求和时，每次读取都可以选更省的一头](paper/alternating-reads-zh.md) | [alternating_reads](results/alternating_reads.json) |
| [Summing the prefix and suffix on the same physical assignment](paper/near-reads.md) | [哪些连接可以留在组内，剩下的要传多少信息？](paper/near-reads-zh.md) | [near_reads](results/near_reads.json) |
| [Summing both ends of a matching before sending a message](paper/paired-requests.md) | [把共享位两端一起算，再决定要传什么](paper/paired-requests-zh.md) | [paired_requests](results/paired_requests.json) |
| [Deform a matching and retain the exact cycle responses](paper/cycle-pins.md) | [把环上的选择先加完，可以省下什么？](paper/cycle-pins-zh.md) | [cycle_pins](results/cycle_pins.json) |
| [One reference bit at any interior density](paper/one-switch.md) | — | [one_switch](results/one_switch.json), [ring_response](results/ring_response.json) |
| [Exact ring sums with exported variables and shared Cauchy reads](paper/ring-response.md) | [把一整圈跨组联系压成一个二选一](paper/ring-response-zh.md) | [ring_response](results/ring_response.json) |
| [What a joint sum must close before an exact ring compression](paper/open-ports.md) | — | — |
| [Closing one matching read can create an exact cancellation between full-rank tables](paper/closed-reads.md) | [先把哪条真实连线算进去，决定了抵消能不能发生](paper/closed-reads-zh.md) | [closed_reads](results/closed_reads.json) |
| [Long reads in the reverse order preserve all four entries](paper/reverse-reads.md) | — | [closed_reads](results/closed_reads.json), [reverse_reads](results/reverse_reads.json) |
| [A long physical read with exact cancellation and live interior ports](paper/long-reads.md) | [跨过一长段仍能抵消，而且中间站能继续和外面通信](paper/long-reads-zh.md) | [long_reads](results/long_reads.json), [packet_trace](results/packet_trace.json) |
| [Removing all stationary cycle choices by summing a physical bit](paper/reset-cells.md) | [让一整圈都不用再记那一位](paper/reset-cells-zh.md) | [reset_cells](results/reset_cells.json) |
| [Balancing the two incident requirements in the cycle expansion](paper/signed-balance.md) | — | [destination_lists](results/destination_lists.json), [offset_contraction](results/offset_contraction.json), [signed_balance](results/signed_balance.json) |
| [No exact local product on a thin open network](paper/unsplit-ports.md) | — | [unsplit_ports](results/unsplit_ports.json) |
| [Pairing two complete sums on arbitrary signed cubic incidence graphs](paper/double-spin.md) | [把整圈的选择一起相加，能省下多少信息](paper/double-spin-zh.md) | [connected_digits](results/connected_digits.json), [cycle_digits](results/cycle_digits.json), [double_spin](results/double_spin.json), [negative_rings](results/negative_rings.json), [twist_blocks](results/twist_blocks.json), [zero_ordinary](results/zero_ordinary.json) |
| [Joint low digits on overlapping cycles, and where the final carry lives](paper/overlap-blocks.md) | [把跨组信息一起求和，能省掉哪些计算](paper/overlap-blocks-zh.md) | [overlap_blocks](results/overlap_blocks.json), [overlap_ports](results/overlap_ports.json), [twist_blocks](results/twist_blocks.json) |

## One ring and precision tradeoffs · 单环与精度权衡

| Note | 中文说明 | Finite checks |
| --- | --- | --- |
| [A complete cubic count inside the middle of one shared-source cycle](paper/one-ring-middle.md) | [一条环、一个排列，能装下整个三正则 SAT 计数问题](paper/one-ring-middle-zh.md) | [one_ring_middle](results/one_ring_middle.json), [uniform_ring](results/uniform_ring.json) |
| [Contracting long runs on the single-ring instance](paper/ring-runs.md) | [让跨组冲突在求和时自己消掉](paper/ring-runs-zh.md) | [ring_free](results/ring_free.json), [ring_free_paths](results/ring_free_paths.json), [ring_runs](results/ring_runs.json) |
| [A single-ring oracle at ternary precision](paper/ternary-ring.md) | [一条环里，第一位已经能装下什么](paper/ternary-ring-zh.md) | [ternary_joint](results/ternary_joint.json), [ternary_lift](results/ternary_lift.json), [ternary_ring](results/ternary_ring.json), [ternary_tour](results/ternary_tour.json) |
| [Two simultaneous copies and a bound on reusing small replacements](paper/joint-digits.md) | [两条线能共享接线，但整张网还得省多少](paper/joint-digits-zh.md) | [joint_digits](results/joint_digits.json), [joint_paths](results/joint_paths.jsonl), [ternary_interpolate](results/ternary_interpolate.json) |
| [A scalar lower bound using only genuine changes of literal signs](paper/literal-slice.md) | [固定一份公式，能让多少跨组信息消失？](paper/literal-slice-zh.md) | [literal_slice](results/literal_slice.json), [signed_chains](results/signed_chains.json) |

## Signed chains and cancellation · 带符号链与抵消

| Note | 中文说明 | Finite checks |
| --- | --- | --- |
| [Exact cancellation in signed pair chains, including dense residual reads](paper/signed-chains.md) | — | [signed_chains](results/signed_chains.json), [signed_tree](results/signed_tree.json) |
| [Cancelling the odd sector of two parallel chains](paper/square-feedback.md) | [第二次抵消，让一大圈连线只传一位](paper/square-feedback-zh.md) | [square_feedback](results/square_feedback.json) |

The independent [two-port search](experiments/pair_search.cpp) lists [20 symmetric tables](results/pair_search.txt). The script [balanced_label_audit.py](experiments/balanced_label_audit.py) supplies the earlier packing helper used by two checks.
