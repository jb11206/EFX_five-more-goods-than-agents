# Replaying the proof

The package theorem is `EFXNPlusFive.excess_five` in
[`EFXNPlusFive/Theorem.lean`](../EFXNPlusFive/Theorem.lean). It asserts existence,
not uniqueness or a count. The clients here are downstream checks; the theorem
does not import them.

## Run

Use an installation of Lean with Lake and the toolchain in
[`lean-toolchain`](../lean-toolchain), plus Git and Python 3.9 or newer.
Run from the **package root**, not from `audit/`. Keep
[`lake-manifest.json`](../lake-manifest.json) in place.

```sh
lake exe cache get
lake env python3 audit/replay.py --jobs 2 --receipt receipt.json
```

The first command fetches Mathlib's dependency cache. It can be omitted if
the locked dependencies have already been built or their cache is present.
The second command makes a new temporary project build. It does not require
a prior build of the EFX proof. Use `--jobs 1` for a lighter run.
`--receipt` is optional and must name a new file. To repeat the run, choose
another file name or omit that option.

For an additional check, include `--fresh` in the second command. After the
source check, Lean's bundled `leanchecker --fresh` replays the exact literal
client and its imports in an empty environment. This uses the **same** Lean
kernel, not an external verifier.

## What is checked

* The script checks the pinned toolchain, package configuration, dependency
  revisions, [source manifest](sources.sha256) and both client files. The
  manifest refers to the 622 project modules reachable from `EFXNPlusFive`.
  Source hashes use LF line endings.
* It reads the library paths from Lake, excludes the project build directory,
  and runs `lean --trust=0 -j1` on each project file. It checks direct imports
  with `lean --deps` and never takes a project object from a previous run.
  The dependency builds and Lean's installed standard library are reused.
* [LiteralAudit.lean](LiteralAudit.lean) imports only `EFXNPlusFive`. It proves
  that the project's EFX predicate is equivalent to the explicit inequality
  between the observer's own value and the value after deleting any one good
  owned by the other agent. It then proves the result in raw sums for
  nonempty finite agent sets, exactly five more goods, and nonnegative real
  prices. There is no positive-price restriction on the good deleted.
* [LiteralCorollary.lean](LiteralCorollary.lean) derives the result for
  **at most** five more goods by padding with zero-valued goods. It also
  proves a regression example where testing only positively valued deletions
  would accept an allocation that fails literal EFX.
* The script checks the printed axioms for these statements and the main
  theorem. The permitted set is `propext`, `Classical.choice`, `Quot.sound`.
  A successful run ends in `PASS` followed by a JSON report. A receipt records
  this local run, not independent peer review. The object digest is diagnostic;
  it need not be identical across platforms.

## Smaller dependency download

As an alternative to fetching the full Mathlib cache, the following command
requests precisely the direct Mathlib imports and their dependencies:

```sh
lake exe cache get \
  Mathlib.Algebra.BigOperators.Group.Finset.Basic \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Basic.Real.Basic Mathlib.Combinatorics.Colex \
  Mathlib.Combinatorics.Hall.Finite Mathlib.Data.Finset.Image \
  Mathlib.Data.Finset.Max Mathlib.Data.Finset.Powerset \
  Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.EquivFin \
  Mathlib.Data.Fintype.Perm Mathlib.Data.Fintype.Pi \
  Mathlib.Data.Fintype.Powerset Mathlib.Data.Fintype.Prod \
  Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Tauto
```
