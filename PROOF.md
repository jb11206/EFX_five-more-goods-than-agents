# Proof architecture

## 1. The exact claim

An owner map is a total function from the finite set of physical goods to the finite set of labelled agents. Let \(B_j\) be the set of goods mapped to agent \(j\). For a row of nonnegative prices \(v_i\), the required inequality is
\[
\sum_{g\in B_j\setminus\{x\}}v_i(g)\;\le\;\sum_{g\in B_i}v_i(g)
\quad\text{for every }i,j\text{ and every }x\in B_j.
\]
No strict or positive-price test is imposed on the deleted good. [Core.lean](EFXNPlusFive/Core.lean) defines this literally; [LiteralAudit.lean](audit/LiteralAudit.lean) also states it using only the owner map and ordinary finite sums.

## 2. Positive generic prices and the first split

[The perturbation](EFXNPlusFive/Perturbation.lean) adds one sufficiently small positive binary-coded bonus to the price of each physical good. The bonus splits ties between distinct subsets, and its total is smaller than the least positive gap among the finitely many original strict comparisons. Every original strict comparison therefore remains strict. If the resulting allocation violated a physical-deletion inequality at the original prices, that same strict violation would hold after perturbation. This contradiction transfers the very same labelled owner map back to the original weak prices, including zero-valued goods.

In the generic argument a maximal paid partial allocation yields, unless it already completes, either four pairs with a spare or a triple and two pairs with a spare. Here a paid inventory means each receipt covers each individual core good at that row's own prices. This pays the heads consisting of a single good. Partial EFX separately pays the pair heads of a triple. The reduction distinguishes these inventories and does not assume that a core used later is the first core selected.

## 3. Completing a paid four-pair entrance

In the four-pair entrance on nine core labels, [SupportMenu.lean](EFXNPlusFive/SupportMenu.lean) treats the case with no large group sharing a favourite by leaving a nominated row vacant through an actual exchange on the envy graph. Compare candidate packets at the row's largest core atom, increasing the threshold if needed to pay the exposed deletion heads. Either an alternating assignment fills the vacancy, or a minimal Hall obstruction pins down the unpaid side. Repeating the argument with a vacancy on the other side forces the two distinct obstructions to cover the full instance and restricts their common scope to two top labels. Consequently the remaining funded pairs must cross the same two disjoint pairs, on a support of four physical labels. A fresh Pareto comparison on this support forces a complete allocation. An exceptional common-favourite remount is handled separately. The final [PaidFour.complete](EFXNPlusFive/PaidFourClose.lean) combines the cases and returns the literal owner-map conclusion.

## 4. From a triple and two pairs

The entry and rank argument separates the common-top case from the deficiency-two case with distinct top labels. The latter is reduced to two real vacancy entrances; [DocketClosed.lean](EFXNPlusFive/DocketClosed.lean) discharges both, depending on whether the displaced distinguished label was the actual spare.

In the common-top case the selected triple \(T\), another pair and the pair containing the common top are kept as physical objects. The proof first resolves the cases outside the original triple's envy cone. For an inside case it tests whether any pair consisting of the spare and one good of \(T\) is strictly wanted relative to the initial receipts of the selected perturbed allocation. If one is, the proof uses an actual shifted assignment, retains the same private singleton on each restricted rerun, and establishes the required prices of the complementary triples without installing an overlapping pair and triple. If all these spare pairs are paid, it checks the remaining mixed demands relative to those same initial receipts. The last branch uses independently funded rival starts, a disjoint second supplier and two crossed remounts. Its three endings distinguish no positive inside start, a positive start that buys the mixed ticket at the first centre, and a positive start that does not. At each move one slot is replaced rather than duplicated.

The exhaustive joins and their implemented endpoints are:
- [CommonResidual.lean](EFXNPlusFive/CommonResidual.lean): inside/outside, disputed/paid spare-pair dispatch;
- [CommonRivalEntry.lean](EFXNPlusFive/CommonRivalEntry.lean), [CommonRivalReady.lean](EFXNPlusFive/CommonRivalReady.lean) and [CommonRivalJoin.lean](EFXNPlusFive/CommonRivalJoin.lean): the actual rival starts and final split;
- [CommonRivalNoStart.lean](EFXNPlusFive/CommonRivalNoStart.lean), [CommonThreePaid.lean](EFXNPlusFive/CommonThreePaid.lean), [CommonThreeExpensive.lean](EFXNPlusFive/CommonThreeExpensive.lean): the three unconditional terminal dischargers;
- [Theorem.lean](EFXNPlusFive/Theorem.lean): assembles them with the paid-four and other-top alternatives to prove `EFXNPlusFive.excess_five` without auxiliary hypotheses.

The displayed Lean source is the complete checkable proof. This overview describes the route through it rather than replacing the local price and matching arguments.
