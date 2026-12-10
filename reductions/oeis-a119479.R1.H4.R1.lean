import OMAReductions.R_oeis_a119479_R1
import Mathlib

/-!
# Step `oeis-a119479.R1.H4.R1`: split off the least admissible `n = 8`

`H4` of that reduction asserts a run-length bound at multiples of four not divisible by three:

    ∀ n : ℕ, 4 < n → 4 ∣ n → ¬ 3 ∣ n → IsGreatest (runs n) 7

Three hypotheses restrict `n`:

| hypothesis | form | role |
|---|---|---|
| `4 < n` | strict lower bound | floor at `5` |
| `4 ∣ n` | **divisibility filter** | keeps only multiples of 4 |
| `¬ 3 ∣ n` | **exclusion filter** | drops multiples of 3 |

Working through the candidates from the floor:

| candidate | `4 < n` | `4 ∣ n` | `¬ 3 ∣ n` | admissible |
|---|---|---|---|---|
| 5 | ✓ | ✗ | ✓ | no |
| 6 | ✓ | ✗ | ✗ | no |
| 7 | ✓ | ✗ | ✓ | no |
| **8** | ✓ | **✓** | **✓** | **yes** |

So the least admissible `n` is **`8`** — an adjustment of **`+4`** from the bound `4`, the largest in the lane. The split is by `n = 8` versus `n ≠ 8`.

**The largest filter adjustment recorded**, and the first where a **divisibility** hypothesis (rather than a predicate like `Prime` or `Even`) does the filtering:

| filter | form | bound | least | adjustment |
|---|---|---|---|---|
| `Even k` | parity predicate | `0 < k` | 2 | +1 |
| `¬ IsSquare n` | negated predicate | `0 ≤ n` | 3 | +2 |
| `p.Prime` | predicate | `3 < p` | 5 | +2 |
| **`4 ∣ n`** | **divisibility** | **`4 < n`** | **8** | **+4** |

**Round 911's rule holds and is now stressed**: *take the bound, advance past every value the filters reject.* Here three consecutive values (`5`, `6`, `7`) are rejected — by
the divisibility filter, not by the exclusion — so the adjustment is `+3` from the floor and `+4` from the bound.

**The two filters act at different points.** `4 ∣ n` rejects `5`, `6`, `7`; `¬ 3 ∣ n` would reject `6` and `9` but never gets the chance at `6` because divisibility
already excluded it. So the filters are **not independent at the boundary** — the exclusion is redundant for the first three candidates. That is round 908's inertness in a
new form: an exclusion can be inert not only because it sits above the floor but because **another filter excludes the same value first**.

**Round 869's check**: the conclusion names `7`, the claimed greatest run-length, not the index — no false-branch risk (round 911's positional refinement).

**The parent declares `open OMA.S_oeis_a119479`**; repeated below (round 621 — `runs` unqualified).

**Occupancy verified per path**; absent.

Both branches are nonempty (`n = 8` and `n = 12`)... except `12` is divisible by 3, so `¬ 3 ∣ n` fails. The next admissible is `n = 16`. So the branches are `n = 8` and
`n = 16`, both admissible.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a119479_R1` with the single open; namespace convention verified by the check (round 856). No `let`,
no `∀ᶠ`; verbatim copy of `4 < n → 4 ∣ n → ¬ 3 ∣ n → IsGreatest (runs n) 7`.
-/

-- Reduction oeis-a119479.R1.H4.R1 of step oeis-a119479.R1.H4
-- Credit: @thread3d

namespace OMA.R_oeis_a119479_R1_H4_R1

open OMA.S_oeis_a119479

/-- The least admissible `n = 8` — three candidates rejected by `4 ∣ n` before it. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → 4 ∣ n → ¬ 3 ∣ n → n = 8 → IsGreatest (runs n) 7

/-- The remaining admissible `n ≠ 8`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → 4 ∣ n → ¬ 3 ∣ n → n ≠ 8 → IsGreatest (runs n) 7

theorem main : H1 → H2 → OMA.R_oeis_a119479_R1.H4 := by
  intro h1 h2 n h4 hdvd h3
  by_cases h : n = 8
  · exact h1 n h4 hdvd h3 h
  · exact h2 n h4 hdvd h3 h

end OMA.R_oeis_a119479_R1_H4_R1
