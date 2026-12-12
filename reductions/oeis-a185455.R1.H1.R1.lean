import OMAReductions.R_oeis_a185455_R1
import Mathlib

/-!
# Step `oeis-a185455.R1.H1.R1`: split off the least admissible `M = 0`

`H1` of that reduction asserts that every `M` up to a large bound is eventually exceeded by iterating `f` from `7`:

    ∀ M : ℕ, M ≤ 1000000000000 → ∃ j : ℕ, M < f^[j] 7

**There is no lower bound** — only the ceiling `M ≤ 1000000000000` and no filter. So the floor comes from ℕ's minimum, and the least admissible `M` is **`0`**.

| step | value |
|---|---|
| lower bound on `M` | **none** |
| admissible set | `[0, 10^12]` |
| least admissible | **`0`** |

**Round 949's finding in its extreme form**: an upper bound cannot move the least element, so a ceiling of `10^12` leaves the boundary at `0`. The ceiling's role is to make the range
finite, nothing more.

**At `M = 0` the claim is `0 < f^[j] 7`** for some `j` — satisfied by `j = 0` if `7 > 0`, so the branch is trivially witnessed. That is a favourable boundary: the smallest `M` is the
easiest case, not a degenerate one.

**The iterate notation `f^[j] 7`** — `j`-fold iteration of `f` applied to `7`. Round 937's hazard applies: `f ^ j` would be exponentiation and `f j 7` a two-argument application. The
`^[…]` brackets are what make it iteration.

**The numeral `1000000000000`** — thirteen digits, the longest in the lane. Round 958's discipline: verified against the parent's text rather than transcribed from reading. It is
`10^12`, but written out, so the count of zeros matters.

> `10^12` has **twelve** zeros; the literal has twelve zeros after the `1`. A miscount by one produces `10^11` or `10^13`, both compiling.

**Round 980's unused-hypothesis check**: `main` uses both branches via `by_cases` on `M = 0` — parameter peel, genuine decomposition.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a185455_R1` with one `open`; repeated (round 621). Namespace convention verified by the check (round 856).
**Occupancy verified per path** via the bulk probe's check. The thirteen-digit numeral was checked by counting zeros against the parent.
-/

-- Reduction oeis-a185455.R1.H1.R1 of step oeis-a185455.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a185455_R1_H1_R1

open OMA.S_oeis_a185455

/-- The least admissible `M = 0`. -/
def H1 : Prop := ∀ M : ℕ, M ≤ 1000000000000 → M = 0 → ∃ j : ℕ, M < f^[j] 7

/-- The remaining range `M ≠ 0`. -/
def H2 : Prop := ∀ M : ℕ, M ≤ 1000000000000 → M ≠ 0 → ∃ j : ℕ, M < f^[j] 7

theorem main : H1 → H2 → OMA.R_oeis_a185455_R1.H1 := by
  intro h1 h2 M hM
  by_cases h : M = 0
  · exact h1 M hM h
  · exact h2 M hM h

end OMA.R_oeis_a185455_R1_H1_R1
