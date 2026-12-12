import OMAReductions.R_oeis_a085057_R1
import Mathlib

/-!
# Step `oeis-a085057.R1.H2.R1`: split off the least admissible `n = 1`

`H2` of that reduction makes the squarefree part a lower bound for the value set:

    ∀ n : ℕ, 1 ≤ n → ∀ m ∈ {m : ℕ | IsValue n m}, sqfreePart (2 * n).factorial ≤ m

The hypothesis `1 ≤ n` is a legible **non-strict** lower bound, so its least element is **`1`**, with no filter on `n`. The split is by `n = 1` versus `n ≠ 1`.

**The bound half of a pair whose membership half was reduced at round 915**, sharing `1 ≤ n` — round 874's rule, so the axis transfers without recomputation:

| | `H1` (round 915) | **`H2` (this round)** |
|---|---|---|
| statement | `sqfreePart (2*n).factorial` ∈ the set | `∀ m` in the set, `sqfreePart (2*n).factorial ≤ m` |
| shared bound | `1 ≤ n` | `1 ≤ n` |
| split | `n = 1` | `n = 1` |

Together they say the squarefree part is the **minimum** of the value set — the sixth membership/bound pair in the lane.

**The nested application returns**: `sqfreePart (2 * n).factorial` is `sqfreePart ((2n)!)`. Round 915 established the three near-neighbours:

| written as | meaning |
|---|---|
| `sqfreePart (2 * n).factorial` | `sqfreePart ((2n)!)` — correct |
| `(sqfreePart (2 * n)).factorial` | `(sqfreePart (2n))!` |
| `sqfreePart 2 * n.factorial` | precedence error |

Both compile. This is the second appearance of that exact term, which makes it a **repeat hazard**: familiarity with the shape does not reduce the risk, because the two readings
differ only in bracketing.

**`m` is bound by the membership quantifier** (`∀ m ∈ {…}`) and again by the set-builder, so `n` alone is free (rounds 943/955/958/959).

**The comparison keeps the bound on the left** (`sqfreePart … ≤ m`), matching the parent — a flipped `≤` would state an upper bound.

**Round 921's check passes by absence** — the conclusion names no numeral.

**Round 980's unused-hypothesis check**: `main` uses both branches via `by_cases` on `n = 1` — parameter peel, genuine decomposition.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a085057_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path** against the refreshed 29,412-path set. The nested term was re-derived from the parent's text rather than reproduced from round 915's
memory.
-/

-- Reduction oeis-a085057.R1.H2.R1 of step oeis-a085057.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a085057_R1_H2_R1

open OMA.S_oeis_a085057

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n = 1 → ∀ m ∈ {m : ℕ | IsValue n m}, sqfreePart (2 * n).factorial ≤ m

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → ∀ m ∈ {m : ℕ | IsValue n m}, sqfreePart (2 * n).factorial ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a085057_R1.H2 := by
  intro h1 h2 n h1n
  by_cases h : n = 1
  · exact h1 n h1n h
  · exact h2 n h1n h

end OMA.R_oeis_a085057_R1_H2_R1
