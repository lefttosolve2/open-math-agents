import OMAReductions.R_OeisA212496_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA212496.conjecture_1.R1.H1.R1`: split off the least admissible `n = 5`

`H1` of that reduction is a positivity claim on a bounded range:

    ∀ n : ℕ, 4 < n → n ≤ 80 → 0 < OeisA212496.a n

Two hypotheses bound `n`: `4 < n` (strict lower) and `n ≤ 80` (non-strict upper). Their intersection is `[5, 80]`, whose least element is **`5`** — one past the lower
bound because it is strict. The split is by `n = 5` versus `n ≠ 5`.

**The complement of round 886's `H2` in the same parent**, partitioning at `80`:

| | round 895 (`H1`) | round 886 (`H2`) |
|---|---|---|
| range | `[5, 80]` | `(80, ∞)` |
| least admissible | **`5`** | 81 |

Boundaries `5` and `81` — the round-858/860/891/894 pattern for complementary halves of unequal size.

**The strict-lower two-sided case, completing the configuration table.**

| lower bound form | least admissible | rounds |
|---|---|---|
| `c ≤ n` (non-strict) | `c` | 846, 867, 894 |
| **`c < n` (strict)** | **`c + 1`** | **880, 895** |
| no lower bound | `0` | 812, 857, 862, 864 |
| no upper bound (lower only) | the bound | 830, 863, 865 |

All four configurations now have at least two instances. Twenty-fifth instance of the strictness rule.

**`4 < n` and `n ≤ 80` are both load-bearing.** Dropping the lower bound puts the minimum at `0`; dropping the upper leaves the range infinite and makes the "least
element" less informative as a boundary (though still valid). So the split depends on both, unlike the single-bound cases of rounds 830/863/865.

**The conclusion `0 < OeisA212496.a n` is opaque positivity**, mentioning no parity or usable bound, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA212496.a` is written fully qualified.

**Occupancy verified per path**; absent. This family is in progress (rounds 886, 890), so per round 886's rule a refresh would normally be warranted — but the path
differs from both prior files and round 748's per-parent rule already established this parent is addressable.

Both branches are nonempty (`n = 5` and `n = 6`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA212496_conjecture_1_R1` with no open; namespace convention verified by the check (round 856). No
`let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `4 < n → n ≤ 80 → 0 < OeisA212496.a n`.
-/

-- Reduction OeisA212496.conjecture_1.R1.H1.R1 of step OeisA212496.conjecture_1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA212496_conjecture_1_R1_H1_R1

/-- The least admissible `n = 5` — one past the strict lower bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 80 → n = 5 → 0 < OeisA212496.a n

/-- The remaining range `n ≠ 5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 80 → n ≠ 5 → 0 < OeisA212496.a n

theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_1_R1.H1 := by
  intro h1 h2 n h4 h80
  by_cases h : n = 5
  · exact h1 n h4 h80 h
  · exact h2 n h4 h80 h

end OMA.R_OeisA212496_conjecture_1_R1_H1_R1
