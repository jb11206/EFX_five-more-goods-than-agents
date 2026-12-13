# Verification record

| Item | Checked value |
| --- | --- |
| Lean | 4.36.0 |
| Mathlib revision | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Final declaration | `EFXNPlusFive.excess_five` |
| Reachable project source files | 622, including the package import root |
| Definitive theorem source SHA-256 | `320a6159271ac626ff59ed37a34a600af3587d407161e870504d3317efed41a9` |
| Package import source SHA-256 | `8c5d4c0a333204d161f4f5ee5885214edc946202cb78fae055065a8e5a3436ed` |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` |

An independent rebuild started with no pre-existing project objects and compiled every reachable module using ordinary Lean with `--trust=0`. A separate consumer imported only the package root, expanded EFX to owner-filtered finite sums, and checked the unconditional statement. The project does not add an axiom or use a proof placeholder, native decision tactic, or solver certificate.

A second, proof-term-only replay of the final declaration also succeeded in an empty Lean kernel environment. It used the standard Lean exporter and checker; this is distinct from recompiling the source.

See [the source checksums](audit/sources.sha256). On a POSIX system, `sha256sum -c audit/sources.sha256` validates the proof sources. See [README](README.md#verify-locally) for the build and literal statement check. Compiled objects and local caches are not deliberately included in this repository.
 
For a replay from the locked sources, see [the audit instructions](audit/README.md).

[GitHub Actions replay](https://github.com/jb11206/EFX_five-more-goods-than-agents/actions/runs/49159759453) rebuilt all 622 project modules and checked the literal owner-map statement on proof-source commit `44c13853522e469993dada8a3d480de8b8a2d5ee`. Manuscript-only changes do not rerun the check and do not change those Lean sources.
