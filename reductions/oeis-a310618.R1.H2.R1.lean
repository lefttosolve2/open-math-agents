import OMAReductions.R_oeis_a310618_R1
import Mathlib

/-!
# Step `oeis-a310618.R1.H2.R1`: split off the recurrence's base case `n = 12`

`H2` of that reduction is a **recurrence** relating each value to two earlier ones:

    ∀ n : ℕ, 11 < n → (a n : ℤ) = 2 * a (n - 5) - a (n - 10)

The hypothesis `11 < n` is a legible lower bound with no upper bound, so its least element is `12`. The split is by `n = 12` versus `n ≠ 12`.

**The boundary is the recurrence's base case.** For `n = 12` the two lagged arguments are `n - 5 = 7` and `n - 10 = 2` — the earliest pair the
hypothesis admits. So the `n = 12` branch asserts the recurrence at its first applicable index, and the `n ≠ 12` branch is the inductive step. That is
the same role as round 833's `n = 4` on a closed-form claim, but here it is explicit: the hypothesis `11 < n` exists precisely to keep both lagged
indices non-negative.

**Both truncated subtractions are kept off their floor by the hypothesis.** `11 < n` gives `n ≥ 12`, so `n - 5 ≥ 7` and `n - 10 ≥ 2` — neither
saturates. This is round 845's distinction in a stronger form: there the boundary *was* the floor (`n - 1` at `n = 1`); here the hypothesis is tuned
so the boundary is the *first non-saturated* index, for two lagged terms at once.

| round | truncated terms | hypothesis | boundary vs floor |
|---|---|---|---|
| 820 | `n - 2` | `3 < n` | well above |
| 844 | `2*n - 11` | `14 ≤ n` | well above |
| 845 | `n - 1` | `0 < n` | **is** the floor |
| **847** | **`n - 5`, `n - 10`** | **`11 < n`** | **first non-saturated, twice** |

**The `ℤ` cast is load-bearing.** `(a n : ℤ) = 2 * a (n - 5) - a (n - 10)` — the left side is cast to `ℤ` and the right side's subtraction is therefore
`ℤ`-valued. Without the cast the subtraction would be `ℕ`-truncated, which would make the recurrence false wherever it decreases — a different and
much weaker statement. Reproduced exactly, and it is the reason the recurrence is stated over `ℤ` at all.

**`open PowerSeries` is repeated** — the parent carries two opens (`OMA.S_oeis_a310618` and `PowerSeries`), and both are reproduced below (round 621),
even though the statement's surface text mentions no power-series notation.

Both branches are nonempty (`n = 12` and `n = 13`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a310618_R1` with **two** `open` lines; both repeated (round 621).
**Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of
`11 < n → (a n : ℤ) = 2 * a (n - 5) - a (n - 10)` with full lines read.
-/

-- Reduction oeis-a310618.R1.H2.R1 of step oeis-a310618.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a310618_R1_H2_R1

open OMA.S_oeis_a310618
open PowerSeries

/-- The recurrence's base case `n = 12`. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 < n → n = 12 → (a n : ℤ) = 2 * a (n - 5) - a (n - 10)

/-- The remaining range `n ≠ 12` — the inductive step. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 < n → n ≠ 12 → (a n : ℤ) = 2 * a (n - 5) - a (n - 10)

theorem main : H1 → H2 → OMA.R_oeis_a310618_R1.H2 := by
  intro h1 h2 n h11
  by_cases h : n = 12
  · exact h1 n h11 h
  · exact h2 n h11 h

end OMA.R_oeis_a310618_R1_H2_R1
