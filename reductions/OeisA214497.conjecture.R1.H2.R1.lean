import OMAReductions.R_OeisA214497_conjecture_R1
import Mathlib

/-!
# Step `OeisA214497.conjecture.R1.H2.R1`: split off the least admissible `n = 12`

`H2` of that reduction asserts that a sequence value is always defined:

    ∀ n : ℕ, 11 < n → (OeisA214497.a n).isSome

The hypothesis `11 < n` is a legible lower bound with no upper bound, so its least element is `12`. The split is by `n = 12` versus `n ≠ 12`.

**The conclusion is an `Option.isSome` projection — the first of its kind in the lane.** Previous conclusions have been propositions built from relations (`≤`, `=`, `≠`,
`∣`), connectives (`,`, `↔`, `∃`), or named predicates (`Prime`, `Squarefree`, `Expressible`). `isSome` is a **`Bool`-valued projection** on an `Option`, coerced to
`Prop` — so the statement says "the value at `n` is defined" rather than "the value at `n` has property `P`".

That matters for the split taxonomy: none of the structural kinds (conjunction, biconditional, `∃!`, set equality, definitional unfolding) applies, and the round-825
check returns "no axis blocked, none suggested" — so the parameter split is the only option, but for a *new* reason: the conclusion's head is a projection, not a
connective.

| conclusion head | structural split available? | example rounds |
|---|---|---|
| relation | no | 830, 863, 885–888 |
| connective | yes | 775–789, 884 |
| named predicate | no | 839–843, 856 |
| **`Option.isSome` projection** | **no** | **889** |

**Fifth fresh `OeisA*` family this session**, thresholds `22`, `80`, `300`, `100`, and now `11` — so the range is 11–300.

**Twentieth instance of the strictness rule**: `11 < n` gives `12`.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA214497.a` is written fully qualified.

**Occupancy verified per path**; absent. Per round 886's rule, adequate for an untouched family.

Both branches are nonempty (`n = 12` and `n = 13`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA214497_conjecture_R1` (note: `conjecture` with neither underscore-and-1 nor a digit) —
reproduced as found rather than regularised, the third naming variant in five rounds. Namespace convention verified by the check (round 856). **Addressability tested,
not inferred**: a new parent. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `11 < n → (OeisA214497.a n).isSome`.
-/

-- Reduction OeisA214497.conjecture.R1.H2.R1 of step OeisA214497.conjecture.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA214497_conjecture_R1_H2_R1

/-- The least admissible `n = 12`. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 < n → n = 12 → (OeisA214497.a n).isSome

/-- The remaining tail `n ≠ 12`. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 < n → n ≠ 12 → (OeisA214497.a n).isSome

theorem main : H1 → H2 → OMA.R_OeisA214497_conjecture_R1.H2 := by
  intro h1 h2 n h11
  by_cases h : n = 12
  · exact h1 n h11 h
  · exact h2 n h11 h

end OMA.R_OeisA214497_conjecture_R1_H2_R1
