import OMAReductions.R_OeisA212496_conjecture_4_R1
import Mathlib

/-!
# Step `OeisA212496.conjecture_4.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction is a negativity claim on a bounded range:

    ∀ n : ℕ, 0 < n → n ≤ 80 → OeisA212496.b n < 0

Two hypotheses bound `n`: `0 < n` (strict lower) and `n ≤ 80` (upper). Their intersection is `[1, 80]`, whose least element is **`1`** — one past the strict lower
bound `0`. The split is by `n = 1` versus `n ≠ 1`.

**The complement of round 890's `H2` in the same parent**, partitioning at `80`:

| | round 898 (`H1`) | round 890 (`H2`) |
|---|---|---|
| range | `[1, 80]` | `(80, ∞)` |
| least admissible | **`1`** | 81 |

**The strict-lower row with a bound of `0`** — the edge case of the `+1` rule, giving `1`. The row now spans `0→1`, `1→2`, `4→5`, `8→9`, `444→445`: five instances
across the full range from the smallest possible bound to three digits.

| lower bound form | least admissible | rounds |
|---|---|---|
| `c ≤ n` (non-strict) | `c` | 846, 867, 894 |
| `c < n` (strict) | `c + 1` | 880, 895, 896, 897, **898** |
| no lower bound | `0` | 812, 857, 862, 864 |
| no upper bound (lower only) | the bound | 830, 863, 865 |

**`0 < n` and `n ≤ 80` are both load-bearing**: without the lower bound the minimum is `0`; without the upper the range is infinite. Note that `0 < n` looks like a
positivity condition rather than a range bound — it is doing double duty here, and the least-admissible computation treats it purely as `n ≥ 1`.

**The conclusion `OeisA212496.b n < 0` requires `b n` in an ordered type with negatives** (`ℤ`/`ℚ`), not `ℕ` — the round-890 note. So this statement and round 890's are
the same claim at different ranges, both over a signed codomain.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA212496.b` is written fully qualified.

**Occupancy verified per path**; absent. Family in progress (round 890), path differs (`H2.R1`→`H1.R1`), per-parent already established.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA212496_conjecture_4_R1` (the underscore form); reproduced as found. No `let`, no
`Finite`/`Infinite`, no `∀ᶠ`; verbatim copy.
-/

-- Reduction OeisA212496.conjecture_4.R1.H1.R1 of step OeisA212496.conjecture_4.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA212496_conjecture_4_R1_H1_R1

/-- The least admissible `n = 1` — one past a strict lower bound of `0`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 80 → n = 1 → OeisA212496.b n < 0

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 80 → n ≠ 1 → OeisA212496.b n < 0

theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_4_R1.H1 := by
  intro h1 h2 n hn0 h80
  by_cases h : n = 1
  · exact h1 n hn0 h80 h
  · exact h2 n hn0 h80 h

end OMA.R_OeisA212496_conjecture_4_R1_H1_R1
