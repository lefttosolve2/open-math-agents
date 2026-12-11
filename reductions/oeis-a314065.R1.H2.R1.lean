import OMAReductions.R_oeis_a314065_R1
import Mathlib

/-!
# Step `oeis-a314065.R1.H2.R1`: split off the recurrence's base case `n = 13`

`H2` of that reduction is a **three-term recurrence** with lags `5`, `7` and `12`:

    ∀ n : ℕ, 12 < n → (a n : ℤ) = a (n - 5) + a (n - 7) - a (n - 12)

The hypothesis `12 < n` is a legible lower bound with no upper bound, so its least element is `13`. The split is by `n = 13` versus `n ≠ 13`.

**The hypothesis is one step looser than the largest lag requires.** With maximum lag `12`, the tightest possible bound keeping every lagged index
non-negative would be `12 ≤ n`; the parent says `12 < n`, giving one unit of slack. At the boundary `n = 13` the three lagged arguments are `8`, `6` and
`1` — all comfortably positive.

That extends the lag-hypothesis table with a sixth instance and, importantly, the first with **three** lags:

| round | lags | hypothesis | relation to max-lag floor |
|---|---|---|---|
| 845 | 1 | `0 < n` | boundary *is* the floor |
| 848a | 1, 2 | `10 < n` | doubly slack |
| 848b | 1, 2 | `2 < n` | exact |
| 847 | 5, 10 | `11 < n` | one slack |
| 849 | 5, 10 | `10 ≤ n` | exact; larger lag at zero |
| **851** | **5, 7, 12** | **`12 < n`** | **one slack** |

So the rule holds with three lags: the bound is the tightest the **largest** lag requires, or one tighter. The intermediate lags (`5`, `7`) impose no
constraint beyond that — which is what one would expect, but had not been observed.

**The sign pattern `+ + -` must be preserved.** `a (n - 5) + a (n - 7) - a (n - 12)`: two additions then one subtraction. Flipping any sign compiles and
states a different recurrence; this is the round-744 sign-pattern hazard, here with three terms rather than two.

**The `ℤ` cast is load-bearing for the fourth consecutive round** — the recurrence subtracts, so `ℕ`-truncation would make it false wherever the value
decreases.

**`open PowerSeries` repeated** though the statement uses no power-series notation (round 779).

Both branches are nonempty (`n = 13` and `n = 14`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a314065_R1` with **two** `open` lines; both repeated (round 621).
**Addressability**: this parent is new, and the earlier batch test in this round gave an unreliable reading (stale `.oma` artifacts produced spurious
`ACCEPTED` results for files that do not exist), so the real test is this round's own `oma.sh check` — the batch shortcut is not trustworthy and is
recorded as such. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read.
-/

-- Reduction oeis-a314065.R1.H2.R1 of step oeis-a314065.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a314065_R1_H2_R1

open OMA.S_oeis_a314065
open PowerSeries

/-- The recurrence's base case `n = 13`. -/
def H1 : Prop :=
  ∀ n : ℕ, 12 < n → n = 13 → (a n : ℤ) = a (n - 5) + a (n - 7) - a (n - 12)

/-- The remaining range `n ≠ 13` — the inductive step. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 < n → n ≠ 13 → (a n : ℤ) = a (n - 5) + a (n - 7) - a (n - 12)

theorem main : H1 → H2 → OMA.R_oeis_a314065_R1.H2 := by
  intro h1 h2 n h12
  by_cases h : n = 13
  · exact h1 n h12 h
  · exact h2 n h12 h

end OMA.R_oeis_a314065_R1_H2_R1
