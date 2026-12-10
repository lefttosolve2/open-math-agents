import OMAReductions.R_oeis_a113889_R1_H1_R1
import Mathlib

/-!
# Step `oeis-a113889…H1.R1.H1.R1`: split off the least admissible `n = 5`

`H1` of that reduction asserts a property for a range with two exceptions:

    ∀ n : ℕ, 4 < n → n ≤ 100 → n ≠ 62 → n ≠ 87 → OMA.S_oeis_a113889.HasPrime n

The hypotheses admit `[5, 100]` minus `{62, 87}`, and the least element is **`5`** — `4 < n` is strict, so `5` is the first admissible value. The split
is by `n = 5` versus `n ≠ 5`.

**The two exclusions do not affect the boundary, and that is the point worth checking.** Both `62` and `87` lie far above `5`, so the least element
is determined by the *strict lower bound* alone. Had one of the excluded values been `5`, the least admissible would have been `6` instead, and the
split would have been different.

That is a case the admissible-set rule can get wrong if applied reflexively: **exclusions only change the minimum when they contain it.** Comparing
the excluded set against the candidate minimum is a separate step from computing the minimum, and this round is the first in the lane where a
target had exclusions *and* a strict lower bound competing for the boundary.

| round | exclusions | strict lower bound | least admissible |
|---|---|---|---|
| 792 | 14 values (1–10, 16, 34, 76, 229) | none (`1 ≤ n`) | 11 — exclusions decided it |
| **828** | **2 values (62, 87)** | **`4 < n`** | **5 — the bound decided it** |

So the rule's two inputs are genuinely independent, and round 792's instance could not reveal that because its exclusions contained the bound's
successor.

**Why `5` is contentful rather than automatic.** It is the first index at which `HasPrime` is claimed, and the strictness of `4 < n` is what makes it
`5` rather than `4`. A habitual read of `4 < n` as `4 ≤ n` would have produced a split at `4`, whose branch is not in the admissible set at all.

**Both exclusions repeated in both branches**, along with the two range bounds — four hypotheses in each branch.

**Round 825/826/827's conclusion test:** the conclusion `HasPrime n` mentions no parity or bound that could serve as a split condition, so no axis is
blocked and none is suggested, leaving the parameter split as the only option.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, and the split does not settle `HasPrime 5`.

Both branches are nonempty (`n = 5` and `n = 6`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a113889_R1_H1_R1` with **no `open` line** (verified by grep, round 621), and
the statement uses `OMA.S_oeis_a113889.HasPrime` fully qualified — reproduced as written. **Addressability tested, not inferred**: a new parent
(round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the four-hypothesis chain with full lines read (round 731) —
the two exclusion values `62` and `87` were reproduced in order, and both `≠` hypotheses kept separate rather than merged.
-/

-- Reduction oeis-a113889.R1.H1.R1.H1.R1 of step oeis-a113889.R1.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a113889_R1_H1_R1_H1_R1

/-- The least admissible `n = 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 100 → n ≠ 62 → n ≠ 87 → n = 5 → OMA.S_oeis_a113889.HasPrime n

/-- The remaining admissible range `n ≠ 5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 100 → n ≠ 62 → n ≠ 87 → n ≠ 5 → OMA.S_oeis_a113889.HasPrime n

theorem main : H1 → H2 → OMA.R_oeis_a113889_R1_H1_R1.H1 := by
  intro h1 h2 n h4 h100 h62 h87
  by_cases h : n = 5
  · exact h1 n h4 h100 h62 h87 h
  · exact h2 n h4 h100 h62 h87 h

end OMA.R_oeis_a113889_R1_H1_R1_H1_R1
