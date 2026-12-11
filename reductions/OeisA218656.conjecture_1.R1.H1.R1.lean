import OMAReductions.R_OeisA218656_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA218656.conjecture_1.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction is a positivity claim on a finite range:

    ∀ n : ℕ, 1 ≤ n → n ≤ 60 → 0 < OeisA218656.a n

Two hypotheses bound `n`: `1 ≤ n` (non-strict lower) and `n ≤ 60` (upper). Their intersection is `[1, 60]`, whose least element is **`1`** — the lower bound itself. The
split is by `n = 1` versus `n ≠ 1`.

**The third family in the `1 ≤ n` form** (after `OeisA196697` at round 894 and `OeisA196698` at round 901), all with least admissible `1`. Together with the `0 < n` family
(`OeisA212496.c4`, round 898), that is four instances where the same constraint is written two ways and the computation keys on the form.

| lower bound form | least admissible | rounds |
|---|---|---|
| `c ≤ n` (non-strict) | `c` | 846, 867, 894, 901, **902** |
| `c < n` (strict) | `c + 1` | 880, 895, 896, 897, 898 |
| no lower bound | `0` | 812, 857, 862, 864 |
| no upper bound (lower only) | the bound | 830, 863, 865 |

The non-strict row now has five instances and the strict row five — balanced evidence for both.

**The conclusion `0 < OeisA218656.a n` is opaque positivity**, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA218656.a` is written fully qualified.

**Occupancy verified per path** against the freshly-refreshed 28,768-path set (round 901 refreshed it; this round it carries a one-round lag, and per round 886's rule that
is adequate for a family not yet in progress).

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA218656_conjecture_1_R1` with no open; namespace convention verified by the check (round 856). No
`let`, no `∀ᶠ`; verbatim copy of `1 ≤ n → n ≤ 60 → 0 < OeisA218656.a n`.
-/

-- Reduction OeisA218656.conjecture_1.R1.H1.R1 of step OeisA218656.conjecture_1.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA218656_conjecture_1_R1_H1_R1

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 60 → n = 1 → 0 < OeisA218656.a n

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 60 → n ≠ 1 → 0 < OeisA218656.a n

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_1_R1.H1 := by
  intro h1 h2 n h1n h60
  by_cases h : n = 1
  · exact h1 n h1n h60 h
  · exact h2 n h1n h60 h

end OMA.R_OeisA218656_conjecture_1_R1_H1_R1
