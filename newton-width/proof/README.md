# Proof and reproducibility files

Corollary 2 is `ElevenTwenty.CountingThetaWidth.counting` in
`formal/certificates/CountingThetaWidth.lean`. Its upper bound uses
`NewtonWordBound.upper` and `NewtonWordBound.diagonal` in
`formal/certificates/NewtonWordBound.lean`. Its lower bound is
`ElevenTwenty.SquareRoot.counting` in `formal/certificates/SquareRootWidth.lean`.
At prescribed precision the square-root
specification is `ElevenTwenty.SquareRoot.OriginalChildStatement.Statement`, proved by
`ElevenTwenty.SquareRoot.AllOrderSAT.lower_bound`.
Each name in the paper's theorem table is relative to the namespace `ElevenTwenty`.

With the official Lean toolchain named in `formal/lean-toolchain`, run from `formal/`:

```text
lake -f lakefile.release.toml build
lake -f lakefile.release.toml env lean FamilyAudit.lean
lake -f lakefile.release.toml env leanchecker --fresh certificates.AllOrderSAT
lake -f lakefile.release.toml env leanchecker --fresh certificates.CountingSATWidth
lake -f lakefile.release.toml env leanchecker --fresh certificates.SquareRootWidth
lake -f lakefile.release.toml env leanchecker --fresh certificates.CountingThetaWidth
```

Lake reads the bundled manifest to obtain the locked dependency sources. The source
rebuild drivers `isolated_sources.py` and `rebuild_all_order.py` use the official
Windows toolchain at `formal/toolchains/lean-4.35.0-windows/bin`. After the Lake
build has populated the package checkouts, run `python -B isolated_sources.py --root certificates.AllOrderSAT`
and then `python -B rebuild_all_order.py` from `formal/`.
`results/verification-summary.json` records the completed isolated rebuild
and the fresh kernel replays. `results/width_dependency_locations.json` gives the
source locations of the project declarations used by the four width statements.
Lean-generated declarations without a recorded line identify their owning module.
The additional record `results/counting_theta_kernel_receipt.json` contains the
two-sided theorem's project dependencies, module hashes, axiom list and fresh
replay command. The isolated rebuild results above concern the four earlier roots.

To reproduce the numerical examples from the paper, install Python 3, NumPy and
SymPy. From the root of this archive run:

```text
python -B experiments/source_row_read.py
python -B experiments/packetwise_child_read.py
python -B experiments/ordered_crossing.py
python -B experiments/active_far_pool_count.py
python -B experiments/joint_rank_audit.py
```

The scripts write their certificates into `results/`. The torus and four-symbol
examples are finite checks. The asymptotic tail used by the proof is
`ElevenTwenty.BalancedCycleTail.bound`. The external mathematical source is
identified by commit and file hashes in `sources/quantitative-provenance.md`.
`SHA256SUMS` records the SHA-256 digest of every other file in this archive.
