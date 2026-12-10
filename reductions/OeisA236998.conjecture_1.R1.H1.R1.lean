import OMAReductions.R_OeisA236998_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA236998.conjecture_1.R1.H1.R1`: split off the least admissible `n = 9`

`H1` of that reduction is a positivity claim on a bounded range:

    ∀ n : ℕ, 8 < n → n ≤ 100 → 0 < OeisA236998.a n

Two hypotheses bound `n`: `8 < n` (strict lower) and `n ≤ 100` (non-strict upper). Their intersection is `[9, 100]`, whose least element is **`9`** — one past the
strict lower bound. The split is by `n = 9` versus `n ≠ 9`.

**The complement of round 888's `H2` in the same parent**, partitioning at `100`:

| | round 897 (`H1`) | round 888 (`H2`) |
|---|---|---|
| range | `[9, 100]` | `(100, ∞)` |
| least admissible | **`9`** | 101 |

**Fourth instance of the strict-lower row**, now spanning `2` (896), `5` (895), `9` (here), and `445` (880) — three orders of magnitude in the bound and a consistent `+1`:

| lower bound form | least admissible | rounds |
|---|---|---|
| `c ≤ n` (non-strict) | `c` | 846, 867, 894 |
| `c < n` (strict) | `c + 1` | 880, 895, 896, **897** |
| no lower bound | `0` | 812, 857, 862, 864 |
| no upper bound (lower only) | the bound | 830, 863, 865 |

**Both bounds load-bearing**: dropping `8 < n` puts the minimum at `0`; dropping `n ≤ 100` leaves the range infinite.

**The conclusion `0 < OeisA236998.a n` is opaque positivity**, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA236998.a` is written fully qualified.

**Occupancy verified per path**; absent. Family in progress (round 888), but the path differs (`H2.R1`→`H1.R1`) and round 748's per-parent rule already established
addressability.

Both branches are nonempty (`n = 9` and `n = 10`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA236998_conjecture_1_R1` (with the `conjecture_1` underscore form); reproduced as found rather than
regularised (round 856's lesson, fifth naming instance verified). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy.
-/

-- Reduction OeisA236998.conjecture_1.R1.H1.R1 of step OeisA236998.conjecture_1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA236998_conjecture_1_R1_H1_R1

/-- The least admissible `n = 9`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → n ≤ 100 → n = 9 → 0 < OeisA236998.a n

/-- The remaining range `n ≠ 9`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → n ≤ 100 → n ≠ 9 → 0 < OeisA236998.a n

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_1_R1.H1 := by
  intro h1 h2 n h8 h100
  by_cases h : n = 9
  · exact h1 n h8 h100 h
  · exact h2 n h8 h100 h

end OMA.R_OeisA236998_conjecture_1_R1_H1_R1
