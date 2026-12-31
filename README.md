**DOI:** `10.13140/RG.2.2.15886.80965` · [ResearchGate preprint](https://www.researchgate.net/doi/10.13140/RG.2.2.15886.80965)

# EFX with Five More Goods than Agents

[![Lean verification](https://github.com/jb11206/EFX_five-more-goods-than-agents/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/jb11206/EFX_five-more-goods-than-agents/actions/workflows/lean.yml)

**Theorem.** For every positive integer \(n\), every instance with \(n\) labelled agents, \(n+5\) labelled indivisible goods, and nonnegative additive real valuations admits a complete allocation that is envy-free up to any good (EFX).

The statement includes ties, zero-valued goods and empty bundles. For each ordered pair of agents, the EFX inequality is checked after deleting **each physical good** in the other agent's bundle, including a good worth zero to the observer. This is an existence result, not a claim about the number of EFX allocations or about an efficient algorithm.

## Read the proof

- [Mathematical proof outline and file map](PROOF.md)
- [Companion manuscript](paper/EFX-Five-More-Goods.pdf)
- [Exact theorem](EFXNPlusFive/Theorem.lean): `EFXNPlusFive.excess_five`
- [Literal owner-map check](audit/LiteralAudit.lean): expands the conclusion into sums over the labelled goods, with no project predicates in the statement
- [Definitions](EFXNPlusFive/Core.lean)
- [Reproducibility and trust record](VERIFICATION.md)

All source files can be read here in a browser. You only need the commands below to check them yourself.

## Verify locally

With [Elan](https://github.com/leanprover/elan) and Git installed, run these commands from the repository root. The toolchain file pins Lean **4.36.0**; the Lake configuration pins Mathlib to an exact commit.

```sh
lake build
lake env lean -j1 --trust=0 audit/LiteralAudit.lean
```

The final declaration and its literal restatement use only `propext`, `Classical.choice` and `Quot.sound`. The proof does not rely on an external solver or a finite-case certificate.
