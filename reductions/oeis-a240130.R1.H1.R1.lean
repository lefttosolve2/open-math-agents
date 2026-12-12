import OMAReductions.R_oeis_a240130_R1
import Mathlib

/-!
# Step `oeis-a240130.R1.H1.R1`: split off the least admissible `p = 2`

`H1` of that reduction asserts that `p² + k²` is prime for some `k`, for every small prime `p`:

    ∀ p : ℕ, p.Prime → p ≤ 500 → ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime

**There is no lower bound** — only the ceiling `p ≤ 500` and the filter `p.Prime`. So the floor is ℕ's minimum (`0`), and the filter advances past `0` and `1` to `2`.

| step | value |
|---|---|
| lower bound on `p` | **none** |
| filter | `p.Prime` |
| least admissible | **`2`** |

**Round 988's configuration, second instance**: upper-bound-only with a primality filter. The absence of a lower bound sets the floor at `0`, and the filter does the whole work of
locating the boundary.

| round | lower bound | filter | least |
|---|---|---|---|
| 812, 862 | none | none | 0 |
| **988** | **none** | **`p.Prime`** | **2** |
| **1002** | **none** | **`p.Prime`** | **2** |

Both instances agree, and the value `2` follows from `0` and `1` being non-prime.

**`p ^ 2 + k ^ 2`** — two squares summed, with `p` the split variable and `k` existentially bound. The `.Prime` is dot notation on the parenthesised sum.

> Note the squares: `p ^ 2` and `k ^ 2` are structurally identical, differing only in the variable. That is round-989's same-shape hazard in a two-term form.

**The `∃ k` is untouched** — both branches retain it with only `p` restricted.

**Round 921's check passes by absence** — the conclusion names no numeral outside the existential.

**Round 980's unused-hypothesis check**: `main` uses both branches via `by_cases` on `p = 2` — parameter peel, genuine decomposition. The `p ≠ 2` branch retains `p.Prime`, so it
ranges over odd primes `≤ 500`.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a240130_R1` with one `open`; repeated (round 621). Namespace convention verified by the check (round 856).
**Occupancy verified per path** via the bulk probe's check.
-/

-- Reduction oeis-a240130.R1.H1.R1 of step oeis-a240130.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a240130_R1_H1_R1

open OMA.S_oeis_a240130

/-- The least admissible `p = 2` — `0` and `1` are not prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≤ 500 → p = 2 → ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime

/-- The remaining primes `p ≠ 2`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p ≤ 500 → p ≠ 2 → ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a240130_R1.H1 := by
  intro h1 h2 p hp h500
  by_cases h : p = 2
  · exact h1 p hp h500 h
  · exact h2 p hp h500 h

end OMA.R_oeis_a240130_R1_H1_R1
