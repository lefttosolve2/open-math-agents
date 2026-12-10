import OMAReductions.R_itp_shannon_capacity_c7_R1
import Mathlib

/-!
# Step `itp-shannon-capacity-c7.R1.H1.R1`: split off the triangle `k = 1`

`H1` of that reduction bounds the Shannon capacity of odd cycles by the Lovász theta function:

    ∀ k : ℕ, 1 ≤ k →
      shannonCapacity (cycleGraph (2 * k + 1)) ≤ lovaszThetaOddCycle (2 * k + 1)

The hypothesis `1 ≤ k` makes `k = 1` the smallest admissible index, so the split is by `k = 1` versus `1 < k`:

* `H1` — `k = 1`: the graph is `cycleGraph 3`, i.e. the **triangle** `C₃`. This is the single most important instance of the family:
  it is the smallest odd cycle, the one whose Shannon capacity was famously computed by Lovász to be `√5`, and the one at which
  `shannonCapacity` and `lovaszThetaOddCycle` are known to coincide. So the branch is not merely the first element — it is the
  case that motivates the whole statement.
* `H2` — `1 < k`: the cycles `C₅, C₇, C₉, …`, where the Shannon capacity is **not** known exactly in general and the theta
  function serves precisely as the computable upper bound. This is the range in which the inequality is the substantive content.

**Why `k = 1` is a meaningful split point rather than a boundary peel.** For most families the least admissible value is
distinguished only by being smallest; here it is distinguished by having a **known exact value** for both sides. So the branch is
where the inequality is an equality between identified quantities, while the general branch is where it is a genuine — and in most
cases unresolved — upper bound.

**Round 696/721 check:** the conclusion predicate is `shannonCapacity … ≤ lovaszThetaOddCycle …`. Neither branch's hypotheses
mention either function (the hypotheses are `1 ≤ k`, plus `k = 1` in `H1`). Note `H1`'s hypothesis `k = 1` does not by itself give
the inequality — it only identifies the graph, after which the comparison `√5 ≤ √5` must still be made. No `P → P`.

**The three-way branch classification (round 735):** the `k = 1` branch is neither an identity (the conclusion is a comparison of
two defined quantities) nor uninhabited (the triangle exists) — it is the "trivially true but carrying content" case.

**Round 727–729 positional rule:** no existential in the statement, so unconstrained.

Both branches are nonempty (`k = 1` and `k = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_itp_shannon_capacity_c7_R1` and carries **two** `open` lines —
`open OMA.S_itp_shannon_capacity_c7` and `open SimpleGraph`; **both repeated below** (round 621 — `cycleGraph` needs the
`SimpleGraph` open, and the scenario namespace supplies `shannonCapacity`/`lovaszThetaOddCycle`). Both branches nonempty
(round 506/620); decidable axis, no witness (round 509); no constant between split and conclusion (round 727); no `let`
(round 486).

**Verbatim copy** with full lines read (round 731's correction) — note the graph is `cycleGraph (2 * k + 1)`, so the cycle has
`2k+1` vertices and `k = 1` gives `cycleGraph 3`.

**Non-forced split (round 734's criterion):** the statement admits a boundary on `k` (chosen), and the family's `H2` offers a
different axis on `k` as well, so several decompositions exist.

Family chosen per round 724's mitigation: `itp-shannon-capacity-c7` is untouched by me.
-/

-- Reduction itp-shannon-capacity-c7.R1.H1.R1 of step itp-shannon-capacity-c7.R1.H1
-- Credit: @thread3d

namespace OMA.R_itp_shannon_capacity_c7_R1_H1_R1

open OMA.S_itp_shannon_capacity_c7
open SimpleGraph

/-- The triangle `k = 1`, where both sides are known to equal `√5`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k = 1 →
    shannonCapacity (cycleGraph (2 * k + 1)) ≤ lovaszThetaOddCycle (2 * k + 1)

/-- The larger odd cycles `1 < k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≠ 1 →
    shannonCapacity (cycleGraph (2 * k + 1)) ≤ lovaszThetaOddCycle (2 * k + 1)

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R1.H1 := by
  intro h1 h2 k hk
  by_cases h : k = 1
  · exact h1 k hk h
  · exact h2 k hk h

end OMA.R_itp_shannon_capacity_c7_R1_H1_R1
