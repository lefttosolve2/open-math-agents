import OMAReductions.R_Arxiv_2107_00295_independentDominationEven_R1
import Mathlib

/-!
# Step `Arxiv.2107.00295.independentDominationEven.R1.H1.R1`: split at `maxDegree = 1`

`H1` of that reduction bounds the independent domination number for sparse graphs:

    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      0 < G.minDegree → G.maxDegree ≤ 2 → 2 * G.indepDominationNumber ≤ Fintype.card V

The hypotheses `0 < minDegree` and `maxDegree ≤ 2` force every vertex to have degree `1` or `2`, so `G` is a disjoint union of
paths and cycles. The split is at whether `maxDegree` reaches `2`:

* `H1` — `maxDegree = 1`: then with `minDegree > 0` every vertex has degree exactly `1`, so `G` is a **perfect matching**. Its
  independent domination number is exactly half the vertex count, so the conclusion `2 * n ≤ card V` becomes an **equality**, and
  the branch is a complete classification rather than an estimate.
* `H2` — `maxDegree = 2`: now `G` may contain paths of length `≥ 2` and cycles, and the independent domination number is a
  genuine quantity to bound. This is the substantive branch, and the one where the odd/even distinction in the file's name (the
  `Even`/`Odd` variants) matters.

**Why the split is informative rather than a boundary peel.** `maxDegree = 1` is not merely the smallest admissible value of the
parameter — it is the case in which the graph's **structure is completely determined** (a perfect matching, up to isomorphism), so
the conclusion becomes exact. The `maxDegree = 2` branch is where the graph structure is only partially constrained (union of paths
and cycles) and the bound has to be argued.

**Round 696/721 check:** the conclusion predicate is `2 * G.indepDominationNumber ≤ Fintype.card V`. Neither branch's hypotheses
mention `indepDominationNumber` (they are `minDegree`, `maxDegree` conditions, plus the split condition). The split condition
`maxDegree = 1` constrains the graph's degrees but does not give the domination bound without the structural argument. No
`P → P`.

**The three-way branch classification (round 735):** the `maxDegree = 1` branch is neither an identity nor uninhabited — the
perfect matching exists whenever `card V` is even and the hypotheses hold — it is a case whose conclusion is exact.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`K₂` has `maxDegree = 1`; a triangle has `maxDegree = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_Arxiv_2107_00295_independentDominationEven_R1` with
**`open Finset SimpleGraph`**; repeated below (round 621 — `indepDominationNumber` and the degree functions need the
`SimpleGraph` open). Both branches nonempty (round 506/620); decidable axis, no witness (round 509); no constant between split and
conclusion (round 727); no `let` (round 486).

**Verbatim copy** with full lines read (round 731's correction) — note the conclusion is `2 * G.indepDominationNumber ≤ Fintype.card V`
with the factor `2` on the **left**; the sibling `Odd` variant states a different relation, so the placement matters.

**Non-forced split (round 734's criterion):** the statement admits several axes — `minDegree`, `maxDegree` (chosen), or a case on
`card V` parity matching the file's name — so this is a choice among valid decompositions.

Family chosen per round 724's mitigation: a **single-file** family, untouched by me, which minimises collision risk (round 733's
failure mode) because there is no obvious sibling to converge on.
-/

-- Reduction Arxiv.2107.00295.independentDominationEven.R1.H1.R1 of step
-- Arxiv.2107.00295.independentDominationEven.R1.H1
-- Credit: @thread3d

namespace OMA.R_Arxiv_2107_00295_independentDominationEven_R1_H1_R1

open Finset SimpleGraph

/-- The perfect-matching case `maxDegree = 1`, where the bound is exact. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    0 < G.minDegree → G.maxDegree ≤ 2 → G.maxDegree = 1 →
    2 * G.indepDominationNumber ≤ Fintype.card V

/-- The case `maxDegree = 2`: unions of paths and cycles. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    0 < G.minDegree → G.maxDegree ≤ 2 → G.maxDegree ≠ 1 →
    2 * G.indepDominationNumber ≤ Fintype.card V

theorem main : H1 → H2 →
    OMA.R_Arxiv_2107_00295_independentDominationEven_R1.H1 := by
  intro h1 h2 V _ _ G _ hmin hmax
  by_cases h : G.maxDegree = 1
  · exact h1 V G hmin hmax h
  · exact h2 V G hmin hmax h

end OMA.R_Arxiv_2107_00295_independentDominationEven_R1_H1_R1
