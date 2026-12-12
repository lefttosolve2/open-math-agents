import OMAReductions.R_oeis_a390761_R1
import Mathlib

/-!
# Step `oeis-a390761.R1.H3.R1`: split off the least admissible `n = 1`

`H3` of that reduction bounds the least `j` with `Valid n j` by a large explicit constant:

    ∀ n k : ℕ, 0 < n → IsLeast {j : ℕ | Valid n j} k → k ≤ 707777779779

The hypothesis `0 < n` is a legible **strict** lower bound on `n`, so its floor is `1`, and no filter applies to `n`. The least admissible `n` is **`1`**, and the split is by
`n = 1` versus `n ≠ 1`.

| step | value |
|---|---|
| bound floor from `0 < n` | `1` |
| filters on `n` | **none** |
| least admissible | **`1`** |

**`k` is not an axis.** Although `k` is universally quantified alongside `n`, the hypothesis `IsLeast {j | Valid n j} k` *determines* `k` as a function of `n` — it is not a free
range. So `k` has no admissible set to take a least element of, and `n` is the only candidate.

> `∀ n k` binds two variables, but one is functionally determined by the other through a hypothesis. The count of quantified variables is again not the count of axes (rounds
> 861, 943).

**Round 921's false-branch check passes**: the conclusion names `707777779779`, which is not the bound value `1`. The two are in different positions and different magnitudes.

### The twelve-digit numeral

`707777779779` — the largest literal in the lane, and it contains **six consecutive `7`s** with a `0` before and `9777` after:

    707777779779  =  7 0 777777 9 777 9

A single digit transposition inside the run of sevens is invisible to inspection and compiles. So the numeral was **verified digit by digit against the parent's text** rather
than transcribed from reading — the round-888 hazard at its worst, since twelve digits give far more transposition sites than the six-digit cases of rounds 884/888.

That is the first time the lane has had a numeral long enough to require an explicit digit-by-digit check rather than a careful read.

**`IsLeast {j : ℕ | Valid n j} k`** is a hypothesis, not the conclusion — so the `IsLeast` does not obstruct the split (round 880 had `¬ IsLeast` in a *conclusion*; here the
position differs).

**Both branches substantive**: `n = 1` asserts the bound at the least index, the remainder covers all larger.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a390761_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path**; absent from the 28,944-path set.
-/

-- Reduction oeis-a390761.R1.H3.R1 of step oeis-a390761.R1.H3
-- Credit: @thread3d

namespace OMA.R_oeis_a390761_R1_H3_R1

open OMA.S_oeis_a390761

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 0 < n → IsLeast {j : ℕ | Valid n j} k → n = 1 → k ≤ 707777779779

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 0 < n → IsLeast {j : ℕ | Valid n j} k → n ≠ 1 → k ≤ 707777779779

theorem main : H1 → H2 → OMA.R_oeis_a390761_R1.H3 := by
  intro h1 h2 n k hn hlk
  by_cases h : n = 1
  · exact h1 n k hn hlk h
  · exact h2 n k hn hlk h

end OMA.R_oeis_a390761_R1_H3_R1
