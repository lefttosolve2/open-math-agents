import OMAReductions.R_OeisA233864_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA233864.conjecture_1.R1.H1.R1`: split off the least admissible `n = 4`

`H1` of that reduction is a positivity claim on a bounded range:

    ∀ n : ℕ, 3 < n → n ≤ 150 → 0 < OeisA233864.a n

Two hypotheses bound `n`: `3 < n` (strict lower) and `n ≤ 150` (upper). Their intersection is `[4, 150]`, whose least element is **`4`** — one past the strict lower bound.
The split is by `n = 4` versus `n ≠ 4`.

**Second predictive application of round 904's rule.** Strict bound `3 < n` ⇒ least element `3 + 1 = 4`. No recomputation; the rule supplies the value.

**And the numeral `4` is doing double duty across three rounds now**, which is the sharpest illustration of the form-not-value principle:

| statement | bound | least admissible | round |
|---|---|---|---|
| `OeisA242775` | `4 ≤ n` | **4** | 905 |
| `OeisA212496.c1` | `4 < n` | **5** | 895 |
| **`OeisA233864`** | **`3 < n`** | **4** | **906** |

So `4` appears as a least element twice by different routes, and as a *bound* in two different forms with different results. The number `4` carries no information on its own;
only the bound's form and its numeral together determine the boundary.

**Eighth instance of the strict-lower row**, bounds now `0`, `1`, `1`, `3`, `4`, `8`, `9`, `444`.

**The conclusion `0 < OeisA233864.a n` is opaque positivity**, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA233864.a` is written fully qualified.

**Occupancy verified per path**; absent. Fifth fresh family from round 901's refreshed scan.

Both branches are nonempty (`n = 4` and `n = 5`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA233864_conjecture_1_R1` with no open; namespace convention verified by the check (round 856). No
`let`, no `∀ᶠ`; verbatim copy of `3 < n → n ≤ 150 → 0 < OeisA233864.a n`.
-/

-- Reduction OeisA233864.conjecture_1.R1.H1.R1 of step OeisA233864.conjecture_1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA233864_conjecture_1_R1_H1_R1

/-- The least admissible `n = 4` — one past the strict lower bound `3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 150 → n = 4 → 0 < OeisA233864.a n

/-- The remaining range `n ≠ 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 150 → n ≠ 4 → 0 < OeisA233864.a n

theorem main : H1 → H2 → OMA.R_OeisA233864_conjecture_1_R1.H1 := by
  intro h1 h2 n h3 h150
  by_cases h : n = 4
  · exact h1 n h3 h150 h
  · exact h2 n h3 h150 h

end OMA.R_OeisA233864_conjecture_1_R1_H1_R1
