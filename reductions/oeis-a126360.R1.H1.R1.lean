import OMAReductions.R_oeis_a126360_R1
import Mathlib

/-!
# Step `oeis-a126360.R1.H1.R1`: split off the recurrence's base case `n = 4`

`H1` of that reduction is a **third-order recurrence**:

    ∀ n : ℕ, 3 < n → a n = 4 * a (n - 1) - 3 * a (n - 2) - a (n - 3)

The hypothesis `3 < n` is a legible lower bound, whose least element is `4`. The split is by `n = 4` versus `n ≠ 4`.

**Third order, and the lag rule holds.** Lags `1`, `2`, `3` — maximum `3` — so the tightest bound keeping every lagged index non-negative is `3 ≤ n`. The parent says
`3 < n`, one unit of slack. That is the round-851 pattern (three lags, one slack) with different lag values:

| round | lags | hypothesis | relation to max-lag floor |
|---|---|---|---|
| 847 | 5, 10 | `11 < n` | one slack |
| 849 | 5, 10 | `10 ≤ n` | exact |
| 851 | 5, 7, 12 | `12 < n` | one slack |
| **879** | **1, 2, 3** | **`3 < n`** | **one slack** |

Four instances, and the rule — bound is the tightest the largest lag requires, or one tighter — has held every time. The lag *values* have ranged from `{1,2}` to
`{5,7,12}` without affecting it.

**The sign pattern `+ - -`.** `4 * a (n - 1) - 3 * a (n - 2) - a (n - 3)` — one addition followed by two subtractions, with coefficients `4`, `3`, and an implicit `1`.
Flipping either sign, or writing `a (n-3)` with a coefficient, would compile and state a different recurrence. This is round-851's `+ + -` pattern with a different
arrangement, so the sign sequence must be read positionally rather than remembered.

**The `a (n - 3)` term has no coefficient**, unlike the other two — a bare `- a (n - 3)`. Supplying a `1 *` would be equivalent but is not the parent's text.

**No `ℤ` cast here**, unlike rounds 847–851. The recurrence is stated directly over `ℕ`, so the subtractions are `ℕ`-truncated and the identity is only claimed where it
does not go negative. That is a real difference from the earlier trio and worth noting: the same recurrence shape with and without a cast says different things.

**Three `open`s repeated** — `OMA.S_oeis_a126360`, `Finset`, `Matrix`, `PowerSeries` — none used by the statement's surface text (round 779's rule).

**Occupancy verified per path**: `oeis-a126360.R1.H1.R1` absent from the 28,705-path set (round 876's lesson). Third consecutive round.

Both branches are nonempty (`n = 4` and `n = 5`), so no empty branch.

**Rules checked before writing:** parent declares the namespace with `open OMA.S_oeis_a126360` and `open Finset Matrix PowerSeries`; both repeated (round 621).
Namespace convention verified by the check (round 856). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no
`Finite`/`Infinite`, no `∀ᶠ`; verbatim copy.
-/

-- Reduction oeis-a126360.R1.H1.R1 of step oeis-a126360.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a126360_R1_H1_R1

open OMA.S_oeis_a126360
open Finset Matrix PowerSeries

/-- The recurrence's base case `n = 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n = 4 → a n = 4 * a (n - 1) - 3 * a (n - 2) - a (n - 3)

/-- The remaining range `n ≠ 4` — the inductive step. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → n ≠ 4 → a n = 4 * a (n - 1) - 3 * a (n - 2) - a (n - 3)

theorem main : H1 → H2 → OMA.R_oeis_a126360_R1.H1 := by
  intro h1 h2 n h3
  by_cases h : n = 4
  · exact h1 n h3 h
  · exact h2 n h3 h

end OMA.R_oeis_a126360_R1_H1_R1
