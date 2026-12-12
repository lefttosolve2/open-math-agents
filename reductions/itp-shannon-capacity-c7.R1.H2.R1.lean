import OMAReductions.R_itp_shannon_capacity_c7_R1
import Mathlib

/-!
# Step `itp-shannon-capacity-c7.R1.H2.R1`: split off the 7-cycle `k = 3`

`H2` of that reduction asserts a **strict** gap between the Shannon capacity of odd cycles and the Lovász theta function:

    ∀ k : ℕ, 3 ≤ k →
      shannonCapacity (cycleGraph (2 * k + 1)) ≠ lovaszThetaOddCycle (2 * k + 1)

The hypothesis `3 ≤ k` makes `k = 3` the smallest admissible index, so the split is by `k = 3` versus `3 < k`:

* `H1` — `k = 3`: the graph is `cycleGraph 7`, the **heptagon** `C₇`. This is the first odd cycle beyond the pentagon, and the
  pentagon is excluded by the hypothesis `3 ≤ k` (which starts at `C₇`). `C₇` is therefore the *smallest* cycle for which the
  statement is made, and the one at which the strictness of the gap is most delicate: `theta` is a computable upper bound that is
  tight on `C₃` and `C₅`, so `C₇` is where it first fails to be attained.
* `H2` — `3 < k`: the cycles `C₉, C₁₁, …`, where `theta` is further from the true capacity and the strictness is easier in
  principle — though the true capacity is unknown for all of them, so "easier" is comparative, not absolute.

**Why the hypothesis starts at `k = 3` rather than `k = 1`.** The companion `H1` of this parent (reduced at round 736) covers
`k = 1`, where both sides equal `√5` and the relation is **equality**; this statement begins where the relation becomes
**inequality**. So `k = 3` is the boundary not of the parameter range but of the *phenomenon* — the smallest cycle for which theta
is not attained. Note `k = 2` (`C₅`) is excluded from both: its capacity is also exactly `√5`, so neither the equality nor the
inequality statement covers it.

**Round 696/721 check:** the conclusion predicate is the disequality between the two functions. Neither branch's hypotheses mention
either function (they are `3 ≤ k`, plus `k = 3` in `H1`). The hypothesis `k = 3` identifies the graph but does not give the
disequality — the two values must still be compared. No `P → P`.

**The three-way branch classification (round 735):** the `k = 3` branch is neither an identity nor uninhabited; it is a genuine
comparison at a fixed graph.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`k = 3` and `k = 4`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_itp_shannon_capacity_c7_R1` with **two** `open` lines
(`OMA.S_itp_shannon_capacity_c7` and `SimpleGraph`); **both repeated below** (round 621). Both branches nonempty (round 506/620);
decidable axis, no witness (round 509); no constant between split and conclusion (round 727); no `let` (round 486).

**Verbatim copy** with full lines read (round 731's correction) — the critical detail against round 736's sibling is that this
statement uses `≠` where that one used `≤`, and `3 ≤ k` where that one used `1 ≤ k`; both differences were reproduced exactly.

**Content check (round 681):** distinct from round 736's `H1` — different relation (`≠` versus `≤`) and different hypothesis range
(`3 ≤ k` versus `1 ≤ k`), so this is new work rather than a re-filing.

Same parent as round 736, so the import chain is genuinely warm (round 732's same-parent rule).
-/

-- Reduction itp-shannon-capacity-c7.R1.H2.R1 of step itp-shannon-capacity-c7.R1.H2
-- Credit: @thread3d

namespace OMA.R_itp_shannon_capacity_c7_R1_H2_R1

open OMA.S_itp_shannon_capacity_c7
open SimpleGraph

/-- The heptagon `k = 3`, the smallest cycle for which theta is not attained. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k = 3 →
    shannonCapacity (cycleGraph (2 * k + 1)) ≠ lovaszThetaOddCycle (2 * k + 1)

/-- The cycles `C₉, C₁₁, …`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≠ 3 →
    shannonCapacity (cycleGraph (2 * k + 1)) ≠ lovaszThetaOddCycle (2 * k + 1)

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R1.H2 := by
  intro h1 h2 k hk
  by_cases h : k = 3
  · exact h1 k hk h
  · exact h2 k hk h

end OMA.R_itp_shannon_capacity_c7_R1_H2_R1
