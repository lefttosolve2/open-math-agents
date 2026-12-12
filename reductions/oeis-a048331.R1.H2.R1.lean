import OMAReductions.R_oeis_a048331_R1
import Mathlib

/-!
# Step `oeis-a048331.R1.H2.R1`: split off the recurrence's base case `n = 10`

`H2` of that reduction is a second-order **recurrence** with lags `5` and `10`:

    ∀ n : ℕ, 10 ≤ n → (a n : ℤ) = 7 * a (n - 5) - 6 * a (n - 10)

The hypothesis `10 ≤ n` is a legible lower bound with no upper bound, so its least element is `10`. The split is by `n = 10` versus `n ≠ 10`.

**The hypothesis is exactly the tightest bound the lags require.** With lags `5` and `10`, the minimum `n` keeping both `n - 5` and `n - 10`
non-negative is `10`, and `10 ≤ n` says precisely that — no slack. At the boundary `n = 10` the larger lag reaches **zero** exactly, so this is the
case where the boundary *is* the floor for the larger lag while the smaller lag is at `5`.

That is a fifth distinct relationship in the arithmetic table, and it confirms round 848's rule from the opposite direction: there the hypothesis was
tighter than the lags needed (`10 < n` with lags 5, 10 — slack of one) and here it is exact.

| round | lags | hypothesis | relation to lag floor |
|---|---|---|---|
| 845 | 1 | `0 < n` | boundary *is* the floor |
| 848a | 1, 2 | `10 < n` | doubly slack |
| 848b | 1, 2 | `2 < n` | exact |
| 847 | 5, 10 | `11 < n` | just slack |
| **849** | **5, 10** | **`10 ≤ n`** | **exact; larger lag at zero** |

Rounds 847 and 849 have the *same lags* with hypotheses differing by one — and that single difference moves the boundary from `12` to `10`. So the split
point is determined by the lag structure plus the hypothesis's tightness, both of which are readable from the statement.

**The `ℤ` cast is load-bearing for the third consecutive round**: `(a n : ℤ) = 7 * a (n - 5) - 6 * a (n - 10)`. Without it the subtraction would be
`ℕ`-truncated and the recurrence false wherever the value decreases.

**The two coefficients `7` and `6` must be reproduced individually.** They are consecutive integers, so a transposition would compile and state a
different recurrence — the round-791/794/848 literal hazard.

**`open PowerSeries` repeated** though the statement uses no power-series notation (round 779).

Both branches are nonempty (`n = 10` and `n = 11`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a048331_R1` with **two** `open` lines; both repeated (round 621).
**Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of
`10 ≤ n → (a n : ℤ) = 7 * a (n - 5) - 6 * a (n - 10)` with full lines read.
-/

-- Reduction oeis-a048331.R1.H2.R1 of step oeis-a048331.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a048331_R1_H2_R1

open OMA.S_oeis_a048331
open PowerSeries

/-- The recurrence's base case `n = 10`, where the larger lag reaches zero. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n = 10 → (a n : ℤ) = 7 * a (n - 5) - 6 * a (n - 10)

/-- The remaining range `n ≠ 10` — the inductive step. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≠ 10 → (a n : ℤ) = 7 * a (n - 5) - 6 * a (n - 10)

theorem main : H1 → H2 → OMA.R_oeis_a048331_R1.H2 := by
  intro h1 h2 n h10
  by_cases h : n = 10
  · exact h1 n h10 h
  · exact h2 n h10 h

end OMA.R_oeis_a048331_R1_H2_R1
