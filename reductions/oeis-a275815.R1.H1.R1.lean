import OMAReductions.R_oeis_a275815_R1
import Mathlib

/-!
# Step `oeis-a275815.R1.H1.R1`: split off the least admissible `n = 6`

`H1` of that reduction places a quadratic expression in the set of achievable move counts:

    ∀ n : ℕ, 6 ≤ n → (8*(n-2)^2) ∈ {m : ℕ | ∃ s : Finset (Square n), moves s = m}

The hypothesis `6 ≤ n` is a legible **non-strict** lower bound, so its least element is **`6`**, with no filter on `n`. The split is by `n = 6` versus `n ≠ 6`.

**Round 959's shortcut applies to the subject, not the conclusion.** The membership's *subject* is `8*(n-2)^2`, a function of `n` — but round 959's shortcut was about the
*conclusion's named value*. Here the conclusion is a membership, which names no value at all, so the false-branch check passes for a simpler reason: there is nothing to collide.

| statement form | what the check inspects | result |
|---|---|---|
| relation with a constant (`5 ∣ n`) | the constant | may be false (round 921) |
| relation with a function (`2 * n ≤ …`) | none needed | safe (round 959) |
| **membership** | **nothing — no named value** | **safe** |

So memberships are safe by construction: the check has nothing to evaluate because `x ∈ S` names no numeral outside `S`.

**`8*(n-2)^2` — no spaces around `*`, and the subtraction is inside the square.** The parent writes `8*(n-2)^2`, which parses as `8 * ((n - 2) ^ 2)`. Three near-neighbours:

| written as | meaning |
|---|---|
| `8*(n-2)^2` | `8 · ((n−2)²)` — **correct** |
| `8*(n-2^2)` | `8 · (n − 4)` |
| `(8*(n-2))^2` | `(8(n−2))²` |

All three compile. The parentheses around `n-2` are what keep the squaring outside the subtraction.

**At `n = 6` the expression is `8 · 4² = 128`**, so the branch asserts `128` is an achievable move count on a `6 × 6` board — a concrete instance.

**`∃ s : Finset (Square n)`** — a finite set of squares of order `n`, bound by the existential. `moves s = m` is the move count of that set.

**Three binders, one free variable**: the set-builder binds `m`, the `∃` binds `s`, and `Finset (Square n)` supplies no further variable. `n` alone is free (rounds 943/955/958/959/961).

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a275815_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path** against the refreshed 29,256-path set.
-/

-- Reduction oeis-a275815.R1.H1.R1 of step oeis-a275815.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a275815_R1_H1_R1

open OMA.S_oeis_a275815

/-- The least admissible `n = 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n = 6 → (8*(n-2)^2) ∈ {m : ℕ | ∃ s : Finset (Square n), moves s = m}

/-- The remaining range `n ≠ 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≠ 6 → (8*(n-2)^2) ∈ {m : ℕ | ∃ s : Finset (Square n), moves s = m}

theorem main : H1 → H2 → OMA.R_oeis_a275815_R1.H1 := by
  intro h1 h2 n h6
  by_cases h : n = 6
  · exact h1 n h6 h
  · exact h2 n h6 h

end OMA.R_oeis_a275815_R1_H1_R1
