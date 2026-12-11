import OMAReductions.R_OeisA253187_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA253187…conjecture_1.R1.H1.R1`: split off the left endpoint `n = 0`

`H1` of that reduction is a positivity claim over a finite range:

    ∀ n : ℕ, n ≤ 150 → 0 < OeisA253187.a n

The hypothesis is a **single upper bound** with no lower bound, so the admissible set is `[0, 150]` and its least element is **`0`** — the minimal case
of the admissible-set rule (round 812's configuration).

| round | hypotheses | least admissible |
|---|---|---|
| 812 | `n ≤ 40` only | 0 |
| 830 | `7 ≤ B.card` only | 7 |
| **857** | **`n ≤ 150` only** | **0** |

So the rule's two *single-bound* forms are now both exercised: upper-only gives `0`, lower-only gives the bound itself.

**`n = 0` is a legitimate index here**, unlike the recent rounds where `0 < n` excluded it. `OeisA253187.a` is a `ℕ`-indexed sequence, so index `0` exists,
and the statement's silence about a lower bound is what makes it admissible. A habitual "start at 1" would place the boundary at `1` and leave `n = 0`
inside the other branch with no boundary claim for it.

**The conclusion `0 < a n` is opaque positivity**, mentioning no parity and no bound usable as an axis (rounds 825/833). No axis blocked, none
suggested; the parameter split is the only option.

Both branches are nonempty (`n = 0` and `n = 1`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA253187_conjecture_1_R1` with **no `open` line** (verified by grep, round 621),
so `OeisA253187.a` is written fully qualified as the parent does. **Addressability tested, not inferred**: a new parent (round 748's per-parent rule) —
and note this is a *different* parent from the `OeisA253187.conjecture_1.R2` node worked at rounds 796/797, so identity of family gives nothing (round
803). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `n ≤ 150 → 0 < OeisA253187.a n`.

**The target namespace convention is checked explicitly** (round 856's lint lesson): this parent's path is `OeisA253187.conjecture_1.R1` with dots, and the
lint will report the exact target string if the convention differs. Verified by running the check rather than by analogy.
-/

-- Reduction OeisA253187.conjecture_1.R1.H1.R1 of step OeisA253187.conjecture_1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA253187_conjecture_1_R1_H1_R1

/-- The left endpoint `n = 0`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → n = 0 → 0 < OeisA253187.a n

/-- The remaining range `n ≠ 0`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 150 → n ≠ 0 → 0 < OeisA253187.a n

theorem main : H1 → H2 → OMA.R_OeisA253187_conjecture_1_R1.H1 := by
  intro h1 h2 n h150
  by_cases h : n = 0
  · exact h1 n h150 h
  · exact h2 n h150 h

end OMA.R_OeisA253187_conjecture_1_R1_H1_R1
