import OMAReductions.R_OeisA262781_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA262781.conjecture_1.R1.H1.R1`: split off the least admissible `n = 7`

`H1` of that reduction is a positivity claim on a bounded range:

    ∀ n : ℕ, 6 < n → n ≤ 150 → 0 < OeisA262781.a n

Two hypotheses bound `n`: `6 < n` (strict lower) and `n ≤ 150` (upper). Their intersection is `[7, 150]`, whose least element is **`7`** — one past the strict lower bound.
The split is by `n = 7` versus `n ≠ 7`.

**Third predictive application of round 904's rule** — strict `6 < n` ⇒ least element `6 + 1 = 7`.

**Ninth instance of the strict-lower row**, bounds `0`, `1`, `1`, `3`, `4`, `6`, `8`, `9`, `444`.

**A fresh family from the second refresh.** The occupied set was refreshed again this round (28,830 paths after 6 new branches) and the free count fell from 135 to 129, with
`OeisA262781` and `OeisA218585` newly visible. That makes **eight** families surfaced by two refreshes, all at their `H1` — the hypothesis I had been systematically skipping
while taking `H2`s during the stale period.

**The conclusion `0 < OeisA262781.a n` is opaque positivity**, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA262781.a` is written fully qualified.

**Occupancy verified per path**; absent from the refreshed set.

Both branches are nonempty (`n = 7` and `n = 8`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA262781_conjecture_1_R1` with no open; namespace convention verified by the check (round 856). No
`let`, no `∀ᶠ`; verbatim copy of `6 < n → n ≤ 150 → 0 < OeisA262781.a n`.
-/

-- Reduction OeisA262781.conjecture_1.R1.H1.R1 of step OeisA262781.conjecture_1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA262781_conjecture_1_R1_H1_R1

/-- The least admissible `n = 7` — one past the strict lower bound `6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 150 → n = 7 → 0 < OeisA262781.a n

/-- The remaining range `n ≠ 7`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 150 → n ≠ 7 → 0 < OeisA262781.a n

theorem main : H1 → H2 → OMA.R_OeisA262781_conjecture_1_R1.H1 := by
  intro h1 h2 n h6 h150
  by_cases h : n = 7
  · exact h1 n h6 h150 h
  · exact h2 n h6 h150 h

end OMA.R_OeisA262781_conjecture_1_R1_H1_R1
