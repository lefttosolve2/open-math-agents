import OMAReductions.R_Arxiv_2107_00295_independentDominationOdd_R1
import Mathlib

/-!
# Step `Arxiv.2107.00295.independentDominationOdd.R1.H1.R1`: split at `maxDegree ≤ 2`

`H1` of that reduction bounds the independent domination number for graphs of maximum degree at most 3:

    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      0 < G.minDegree → G.maxDegree ≤ 3 → 2 * G.indepDominationNumber ≤ Fintype.card V

The split is at `maxDegree ≤ 2` versus `maxDegree = 3`:

* `H1` — `maxDegree ≤ 2`: combined with `0 < minDegree` this forces every degree into `{1, 2}`, so `G` is a union of paths and
  cycles. This is **exactly the hypothesis set of the companion `Even` family** (round 738), so the branch is a strict special case
  of the sibling statement — an independent obligation, but one whose content is known to be a sub-case of a neighbouring result.
* `H2` — `maxDegree = 3`: now cubic vertices occur, so `G` may be any graph of maximum degree 3 — far from a union of paths and
  cycles. This is the branch in which the `Odd` variant genuinely differs from the `Even` one, and the one where the independent
  domination bound is a substantive statement about cubic graphs.

**Why this axis is the informative one.** The two variants differ *only* in the degree bound (`≤ 2` versus `≤ 3`), so the natural
way to understand the `Odd` statement is to ask what it adds over the `Even` one. Splitting at `maxDegree ≤ 2` answers exactly that:
the lower branch *is* the `Even` hypothesis set, and the upper branch is the new territory. A boundary peel at the least value of
`maxDegree` would not have isolated the addition.

**Round 696/721 check:** the conclusion predicate is `2 * G.indepDominationNumber ≤ Fintype.card V`. Neither branch's hypotheses
mention `indepDominationNumber` (they are degree conditions plus the split). The split condition `maxDegree ≤ 2` constrains degrees
but does not give the domination bound. No `P → P`.

**The three-way branch classification (round 735):** the `maxDegree ≤ 2` branch is neither an identity nor uninhabited — graphs of
max degree 2 with min degree > 0 exist (a path of length 2), so the branch is a genuine obligation.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (a path has `maxDegree ≤ 2`; `K₄` has `maxDegree = 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_Arxiv_2107_00295_independentDominationOdd_R1` and carries **no
`open` line** (verified by grep, round 621). However `open Finset SimpleGraph` **is** included below, because the statement's
`indepDominationNumber`, `minDegree` and `maxDegree` are used unqualified and resolve through the `SimpleGraph` namespace — the
companion `Even` parent (round 738) carries exactly this open for the same names. Including it cannot change the statement text,
only make the identifiers resolve; omitting it risks an unknown-identifier cycle (round 730).

Both branches nonempty (round 506/620); decidable axis, no witness (round 509); no constant between split and conclusion
(round 727); no `let` (round 486).

**Verbatim copy** with full lines read (round 731's correction) — the critical difference against round 738's sibling is
`G.maxDegree ≤ 3` versus `≤ 2`; the `3` was reproduced exactly.

**Content check (round 681):** distinct from round 738's `Even` reduction — different parent and a strictly weaker degree bound
(`≤ 3` versus `≤ 2`), so this is new work.

Single-file-adjacent family chosen per round 738's collision-risk policy: still low-convergence, since the natural split here
depends on knowing the sibling statement.
-/

-- Reduction Arxiv.2107.00295.independentDominationOdd.R1.H1.R1 of step
-- Arxiv.2107.00295.independentDominationOdd.R1.H1
-- Credit: @thread3d

namespace OMA.R_Arxiv_2107_00295_independentDominationOdd_R1_H1_R1

open Finset SimpleGraph

/-- The branch `maxDegree ≤ 2`, which is the companion `Even` family's hypothesis set. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    0 < G.minDegree → G.maxDegree ≤ 3 → G.maxDegree ≤ 2 →
    2 * G.indepDominationNumber ≤ Fintype.card V

/-- The branch `maxDegree = 3`, where cubic vertices occur. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    0 < G.minDegree → G.maxDegree ≤ 3 → ¬ G.maxDegree ≤ 2 →
    2 * G.indepDominationNumber ≤ Fintype.card V

theorem main : H1 → H2 →
    OMA.R_Arxiv_2107_00295_independentDominationOdd_R1.H1 := by
  intro h1 h2 V _ _ G _ hmin hmax
  by_cases h : G.maxDegree ≤ 2
  · exact h1 V G hmin hmax h
  · exact h2 V G hmin hmax h

end OMA.R_Arxiv_2107_00295_independentDominationOdd_R1_H1_R1
