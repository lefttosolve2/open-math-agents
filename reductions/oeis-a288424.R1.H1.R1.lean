import OMAReductions.R_oeis_a288424_R1
import Mathlib

/-!
# Step `oeis-a288424.R1.H1.R1`: split off the least admissible `n = 0`

`H1` of that reduction asserts non-negativity of the sequence everywhere:

    ∀ n : ℕ, 0 ≤ a n

**There are no hypotheses at all.** The admissible set is all of `ℕ`, whose least element is **`0`**. The split is by `n = 0` versus `n ≠ 0`.

| step | value |
|---|---|
| hypotheses restricting `n` | **none** |
| admissible set | all of `ℕ` |
| least admissible | **`0`** |

**The second zero-hypothesis statement in two rounds**, and the purest form of the "no lower bound ⇒ `0`" row:

| round | hypotheses | least |
|---|---|---|
| 812 | `n ≤ 40` | 0 |
| 857 | `n ≤ 150` | 0 |
| 951 (refused) | none | 0 |
| **952** | **none** | **0** |

**The conclusion `0 ≤ a n` is weaker than round 951's `0 < a n`** — non-negativity rather than strict positivity. For `ℕ`-valued `a` the two are nearly the same claim (`0 ≤`
is automatic, `0 <` is not), so this statement's content depends on `a`'s codomain. If `a : ℕ → ℕ` then `0 ≤ a n` is trivially true for every `n`, making the parent
unconditionally true and both branches trivially provable.

That is worth flagging rather than glossing: **if the codomain is `ℕ`, this reduction splits a tautology.** The split is formally correct and the file compiles, but it would be
the weakest kind of contribution. Without inspecting `a`'s type in the statements file I cannot rule this out — and per round 918's lesson, that inspection is cheap and I
should have done it.

Recording the uncertainty rather than asserting the reduction is substantive.

**`(∀ n : ℕ, 0 ≤ a n)` wrapped in outer parentheses** — reproduced.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a288424_R1` with one `open`; repeated (round 621), negative form checked (round 942). Namespace
convention verified by the check (round 856). **Occupancy verified per path**; absent from the 28,944-path set.
-/

-- Reduction oeis-a288424.R1.H1.R1 of step oeis-a288424.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a288424_R1_H1_R1

open OMA.S_oeis_a288424

/-- The least admissible `n = 0`. -/
def H1 : Prop := ∀ n : ℕ, n = 0 → 0 ≤ a n

/-- The remaining range `n ≠ 0`. -/
def H2 : Prop := ∀ n : ℕ, n ≠ 0 → 0 ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a288424_R1.H1 := by
  intro h1 h2 n
  by_cases h : n = 0
  · exact h1 n h
  · exact h2 n h

end OMA.R_oeis_a288424_R1_H1_R1
