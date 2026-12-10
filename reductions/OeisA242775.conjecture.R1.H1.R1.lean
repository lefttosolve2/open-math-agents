import OMAReductions.R_OeisA242775_conjecture_R1
import Mathlib

/-!
# Step `OeisA242775.conjecture.R1.H1.R1`: split off the least admissible `n = 4`

`H1` of that reduction is a positivity claim on a bounded range:

    ∀ n : ℕ, 4 ≤ n → n ≤ 30 → 0 < OeisA242775.a n

Two hypotheses bound `n`: `4 ≤ n` (non-strict lower) and `n ≤ 30` (upper). Their intersection is `[4, 30]`, whose least element is **`4`** — the lower bound itself, with no
adjustment. The split is by `n = 4` versus `n ≠ 4`.

**A direct test of round 904's corrected rule.** That round established:

> A strict bound `c < n` and its non-strict counterpart `c ≤ n` differ exactly at `n = c`. The least admissible element differs by one whenever `n = c` is otherwise
> admissible.

So `4 ≤ n` should give least element **`4`**, while `4 < n` would give **`5`**. This statement has the non-strict form, and the prediction is `4` — which the split uses. The
rule was stated one round earlier and applied without recomputation.

That is the first time a bound-configuration rule has been **used predictively** rather than confirmed after the fact. Round 904's correction is what made it possible: the
previous "strict → +1" pattern would have left the `4 ≤ n` case ambiguous, since `4` also appears as a strict bound in the table (`OeisA212496.c1` has `4 < n` → `5`).

**The same numeral `4`, two spellings, two least elements** — `4 ≤ n` → `4` (here) and `4 < n` → `5` (round 895). That is the round-904 pair made concrete with an
identical numeral, which is precisely the case that blurred before.

**Fifth instance of the non-strict row**, bounds `1` (×3), `4`, `256`, `58`.

| lower bound form | least admissible | rounds |
|---|---|---|
| `c ≤ n` (non-strict) | `c` | 846, 867, 894, 901, 902, **905** |
| `c < n` (strict) | `c + 1` | 880, 895, 896, 897, 898, 903, 904 |
| no lower bound | `0` | 812, 857, 862, 864 |
| no upper bound (lower only) | the bound | 830, 863, 865 |

**The conclusion `0 < OeisA242775.a n` is opaque positivity**, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA242775.a` is written fully qualified.

**Occupancy verified per path**; absent. Fourth fresh family from round 901's refreshed scan.

Both branches are nonempty (`n = 4` and `n = 5`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA242775_conjecture_R1` — note `conjecture` with neither `_1` nor a digit (round 889's convention);
reproduced as found. Namespace convention verified by the check (round 856). No `let`, no `∀ᶠ`; verbatim copy of `4 ≤ n → n ≤ 30 → 0 < OeisA242775.a n`.
-/

-- Reduction OeisA242775.conjecture.R1.H1.R1 of step OeisA242775.conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA242775_conjecture_R1_H1_R1

/-- The least admissible `n = 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 30 → n = 4 → 0 < OeisA242775.a n

/-- The remaining range `n ≠ 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 30 → n ≠ 4 → 0 < OeisA242775.a n

theorem main : H1 → H2 → OMA.R_OeisA242775_conjecture_R1.H1 := by
  intro h1 h2 n h4 h30
  by_cases h : n = 4
  · exact h1 n h4 h30 h
  · exact h2 n h4 h30 h

end OMA.R_OeisA242775_conjecture_R1_H1_R1
