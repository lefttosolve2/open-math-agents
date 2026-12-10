import OMAReductions.R_OeisA69004_conjecture1_R1
import Mathlib

/-!
# Step `OeisA69004.conjecture1.R1.H1.R1`: split off the least admissible `n = 2`

`H1` of that reduction is a positivity claim on a bounded range:

    ∀ n : ℕ, 1 < n → n ≤ 300 → 0 < OeisA69004.a n

Two hypotheses bound `n`: `1 < n` (strict lower) and `n ≤ 300` (non-strict upper). Their intersection is `[2, 300]`, whose least element is **`2`** — one past the strict
lower bound. The split is by `n = 2` versus `n ≠ 2`.

**The complement of round 887's `H2` in the same parent**, partitioning at `300`:

| | round 896 (`H1`) | round 887 (`H2`) |
|---|---|---|
| range | `[2, 300]` | `(300, ∞)` |
| least admissible | **`2`** | 301 |

**A near-miss with round 875's `H1`** — not in statement, but in shape: both are two-sided-with-strict-lower yielding `2`. The instances of that configuration now
include `2` (here), `5` (round 895), and `445` (round 880), so the `+1` rule is confirmed across three magnitudes spanning two orders.

**The four-row bound table, third instance of the strict-lower row** (rounds 880, 895, 896):

| lower bound form | least admissible | rounds |
|---|---|---|
| `c ≤ n` (non-strict) | `c` | 846, 867, 894 |
| `c < n` (strict) | `c + 1` | 880, 895, **896** |
| no lower bound | `0` | 812, 857, 862, 864 |
| no upper bound (lower only) | the bound | 830, 863, 865 |

**Both bounds load-bearing**: dropping `1 < n` puts the minimum at `0`; dropping `n ≤ 300` leaves the range infinite.

**The conclusion `0 < OeisA69004.a n` is opaque positivity**, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA69004.a` is written fully qualified.

**Occupancy verified per path**; absent. This family is in progress (round 887), but the path differs (`H2.R1`→`H1.R1`) and round 748's per-parent rule already
established addressability.

Both branches are nonempty (`n = 2` and `n = 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA69004_conjecture1_R1` — note the **underscore-free `conjecture1`**, reproduced rather than
regularised (round 856's lesson, fourth naming variant). Namespace convention verified by the check. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy.
-/

-- Reduction OeisA69004.conjecture1.R1.H1.R1 of step OeisA69004.conjecture1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA69004_conjecture1_R1_H1_R1

/-- The least admissible `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 300 → n = 2 → 0 < OeisA69004.a n

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 300 → n ≠ 2 → 0 < OeisA69004.a n

theorem main : H1 → H2 → OMA.R_OeisA69004_conjecture1_R1.H1 := by
  intro h1 h2 n h1n h300
  by_cases h : n = 2
  · exact h1 n h1n h300 h
  · exact h2 n h1n h300 h

end OMA.R_OeisA69004_conjecture1_R1_H1_R1
