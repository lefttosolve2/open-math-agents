import OMAReductions.R_OeisA234694_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA234694.conjecture_1.R1.H1.R1`: split off the least admissible `n = 10`

`H1` of that reduction is a positivity claim on a bounded range:

    ∀ n : ℕ, 9 < n → n ≤ 60 → 0 < OeisA234694.a n

Two hypotheses bound `n`: `9 < n` (strict lower) and `n ≤ 60` (upper). Their intersection is `[10, 60]`, whose least element is **`10`** — one past the strict lower
bound. The split is by `n = 10` versus `n ≠ 10`.

**Sixth instance of the strict-lower row**, now with bounds `0`, `1`, `4`, `8`, `9`, `444`:

| lower bound form | least admissible | rounds |
|---|---|---|
| `c ≤ n` (non-strict) | `c` | 846, 867, 894, 901, 902 |
| `c < n` (strict) | `c + 1` | 880, 895, 896, 897, 898, **903** |
| no lower bound | `0` | 812, 857, 862, 864 |
| no upper bound (lower only) | the bound | 830, 863, 865 |

**`9 < n` is a near-miss with the decimal form of the bound.** A `+1` on `9` gives `10` — the one case where the adjustment produces a round number, which makes an
off-by-one error harder to notice: writing the boundary as `n = 9` would give an empty branch (since `9 ≯ 9`), and writing it as `n = 11` would skip a case. Neither
would fail to compile.

That is the round-888 hazard (`100 < n`) with a different mechanism: there the direction could flip; here the **adjustment** could be miscounted, and the result would
still look plausible because `10` is a natural-looking boundary.

**Both bounds load-bearing**: without `9 < n` the minimum is `0`; without `n ≤ 60` the range is infinite.

**The conclusion `0 < OeisA234694.a n` is opaque positivity**, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA234694.a` is written fully qualified.

**Occupancy verified per path**; absent. Second fresh family from round 901's refreshed scan (after `OeisA218656` at round 902).

Both branches are nonempty (`n = 10` and `n = 11`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA234694_conjecture_1_R1` with no open; namespace convention verified by the check (round 856). No
`let`, no `∀ᶠ`; verbatim copy of `9 < n → n ≤ 60 → 0 < OeisA234694.a n`.
-/

-- Reduction OeisA234694.conjecture_1.R1.H1.R1 of step OeisA234694.conjecture_1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA234694_conjecture_1_R1_H1_R1

/-- The least admissible `n = 10` — one past the strict lower bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n ≤ 60 → n = 10 → 0 < OeisA234694.a n

/-- The remaining range `n ≠ 10`. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 < n → n ≤ 60 → n ≠ 10 → 0 < OeisA234694.a n

theorem main : H1 → H2 → OMA.R_OeisA234694_conjecture_1_R1.H1 := by
  intro h1 h2 n h9 h60
  by_cases h : n = 10
  · exact h1 n h9 h60 h
  · exact h2 n h9 h60 h

end OMA.R_OeisA234694_conjecture_1_R1_H1_R1
