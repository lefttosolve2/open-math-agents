import OMAReductions.R_OeisA218585_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA218585.conjecture_1.R1.H1.R1`: split off the least admissible `n = 2`

`H1` of that reduction is a positivity claim on a bounded range with an excluded point:

    ∀ n : ℕ, 1 < n → n ≠ 8 → n ≤ 300 → 0 < OeisA218585.a n

Three hypotheses restrict `n`:

| hypothesis | form | role in the minimum |
|---|---|---|
| `1 < n` | strict lower bound | sets the floor: `1 + 1 = 2` |
| `n ≠ 8` | **exclusion** | no effect — `8` is far above `2` |
| `n ≤ 300` | upper bound | confines to a finite range |

So the admissible set is `[2, 300] \ {8}` and its least element is **`2`**. The split is by `n = 2` versus `n ≠ 2`.

**Fourth predictive application of round 904's rule** — strict `1 < n` ⇒ least element `2`. Tenth instance of the strict-lower row.

**Round 828's exclusion check applies and passes trivially**: an exclusion `n ≠ c` affects the minimum only if `c` *is* the least admissible value. Here `c = 8` and the floor
is `2`, so the exclusion is inert for the boundary. It still matters for the *statement* — `n = 8` is not covered by either branch — but not for the split point.

That inertness is worth stating precisely, because it distinguishes this from round 856:

| round | exclusion | floor | exclusion affects minimum? |
|---|---|---|---|
| 856 | `n ≠ 71`, `n ≠ 85` | 3 (after `¬ IsSquare` removed `1`) | no |
| **908** | **`n ≠ 8`** | **2** | **no** |
| 796/797 | exclusion set *at* the floor | the floor | **yes** — that was the split |

So in three instances of exclusion-plus-bound, the exclusion has been inert twice and decisive once, and the check that distinguishes them is simply whether the excluded
value equals the floor.

**The conclusion `0 < OeisA218585.a n` is opaque positivity**, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA218585.a` is written fully qualified.

**Occupancy verified per path**; absent. Eighth family from the two refreshes, all first-pass.

Both branches are nonempty (`n = 2` and `n = 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA218585_conjecture_1_R1` with no open; namespace convention verified by the check (round 856). No
`let`, no `∀ᶠ`; verbatim copy of the three-hypothesis chain.
-/

-- Reduction OeisA218585.conjecture_1.R1.H1.R1 of step OeisA218585.conjecture_1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA218585_conjecture_1_R1_H1_R1

/-- The least admissible `n = 2`; the exclusion `n ≠ 8` is inert at the floor. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≠ 8 → n ≤ 300 → n = 2 → 0 < OeisA218585.a n

/-- The remaining admissible range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n ≠ 8 → n ≤ 300 → n ≠ 2 → 0 < OeisA218585.a n

theorem main : H1 → H2 → OMA.R_OeisA218585_conjecture_1_R1.H1 := by
  intro h1 h2 n h1n h8 h300
  by_cases h : n = 2
  · exact h1 n h1n h8 h300 h
  · exact h2 n h1n h8 h300 h

end OMA.R_OeisA218585_conjecture_1_R1_H1_R1
