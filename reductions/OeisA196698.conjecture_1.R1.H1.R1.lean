import OMAReductions.R_OeisA196698_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA196698.conjecture_1.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction is a positivity claim on a finite range:

    ∀ n : ℕ, 1 ≤ n → n ≤ 14 → 0 < OeisA196698.a n

Two hypotheses bound `n`: `1 ≤ n` (non-strict lower) and `n ≤ 14` (upper). Their intersection is `[1, 14]`, whose least element is **`1`** — the lower bound itself, with
no adjustment. The split is by `n = 1` versus `n ≠ 1`.

**Non-strict lower, so no `+1`.** The contrast with rounds 895–898 (strict lower, `+1` each time) is the point: this family's bound is written `1 ≤ n` rather than `0 < n`,
and the two are the same constraint expressed differently — but only one of them is visually a "strict lower bound".

| family | lower bound as written | least admissible |
|---|---|---|
| `OeisA196697` | `1 ≤ n` | 1 |
| `OeisA212496` (c1) | `4 < n` | 5 |
| `OeisA212496` (c4) | `0 < n` | 1 |
| `OeisA236998` | `8 < n` | 9 |
| `OeisA69004` | `1 < n` | 2 |
| **`OeisA196698`** | **`1 ≤ n`** | **1** |

So the same mathematical constraint appears in both syntactic forms across the repository, and the least-admissible computation must key on the **form**, not on the
mathematics. That is round 898's "form versus role" finding, now with six instances.

**A narrow range**: `[1, 14]` is the smallest interval in the recent series (others were `[1, 22]`, `[9, 100]`, `[2, 300]`, `[5, 80]`). Both branches are finite, which makes
this one of the few targets where neither branch is infinite.

**The conclusion `0 < OeisA196698.a n` is opaque positivity**, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA196698.a` is written fully qualified.

**A new family surfaced by the refreshed scan.** The occupied set was 15 rounds stale (built at round 885, refreshed now to 28,768 paths); after refresh the free count fell
from 148 to 135, and six families appeared at their `H1` that the stale scan had hidden — because the stale set contained their `H2` paths but the scan reported both.

**Occupancy verified per path** against the refreshed set.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA196698_conjecture_1_R1` with no open; namespace convention verified by the check (round 856). No
`let`, no `∀ᶠ`; verbatim copy of `1 ≤ n → n ≤ 14 → 0 < OeisA196698.a n`.
-/

-- Reduction OeisA196698.conjecture_1.R1.H1.R1 of step OeisA196698.conjecture_1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA196698_conjecture_1_R1_H1_R1

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 14 → n = 1 → 0 < OeisA196698.a n

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 14 → n ≠ 1 → 0 < OeisA196698.a n

theorem main : H1 → H2 → OMA.R_OeisA196698_conjecture_1_R1.H1 := by
  intro h1 h2 n h1n h14
  by_cases h : n = 1
  · exact h1 n h1n h14 h
  · exact h2 n h1n h14 h

end OMA.R_OeisA196698_conjecture_1_R1_H1_R1
