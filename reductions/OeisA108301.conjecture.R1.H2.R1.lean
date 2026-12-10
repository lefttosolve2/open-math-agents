import OMAReductions.R_OeisA108301_conjecture_R1
import Mathlib

/-!
# Step `OeisA108301.conjecture.R1.H2.R1`: split off the least admissible `n = 12`

`H2` of that reduction asserts a lower bound on the sequence for all large indices:

    ∀ n > 11, 2 ≤ a n

The bound `n > 11` is strict with no upper limit, so its least element is **`12`** — and there is no filter on `n`. The split is by `n = 12` versus `n ≠ 12`.

**Anonymous binder notation.** The hypothesis is written `∀ n > 11, …` rather than `∀ n, 11 < n → …`. Both elaborate to the same term, so this is a genuine surface variation
rather than a semantic one — but it is a form the lane has not reproduced before, and copying it as `∀ n, 11 < n →` would silently change the statement's *text* while leaving its
meaning intact.

> That is the benign inverse of the usual hazard: a difference that is semantically invisible. Most of this lane's copy risks change meaning; this one changes only shape.

**Round 921's false-branch check passes**: the conclusion `2 ≤ a n` names the numeral `2`, but `2` is a lower bound on **`a n`**, not on `n`. The check asks whether the
conclusion names a numeral in the *index's* position (round 911's refinement), and here it does not.

**A numeral coincidence worth noting**: the bound is `11` and the conclusion's numeral is `2`; had the statement been `∀ n > 2, 2 ≤ a n` the check would have needed care, since
`2` would appear in both positions while meaning different things.

**`a n`** is the sequence applied to the index; no other variables.

Only two numerals in the statement (`11`, `2`), both reproduced.

Both branches substantive — the `n = 12` case asserts a specific bound on `a 12`, the remainder covers all larger indices.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA108301_conjecture_R1` with `open OeisA108301` — a **bare** open naming the module rather than the `S_`
prefix used elsewhere; repeated as found (round 621). Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the 28,944-path set.
-/

-- Reduction OeisA108301.conjecture.R1.H2.R1 of step OeisA108301.conjecture.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA108301_conjecture_R1_H2_R1

open OeisA108301

/-- The least admissible `n = 12`. -/
def H1 : Prop := ∀ n > 11, n = 12 → 2 ≤ a n

/-- The remaining range `n ≠ 12`. -/
def H2 : Prop := ∀ n > 11, n ≠ 12 → 2 ≤ a n

theorem main : H1 → H2 → OMA.R_OeisA108301_conjecture_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 12
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_OeisA108301_conjecture_R1_H2_R1
