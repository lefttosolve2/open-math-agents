import OMAReductions.R_oeis_a259788_R1
import Mathlib

/-!
# Step `oeis-a259788.R1.H1.R1`: split off the least admissible `n = 24`

`H1` of that reduction asserts a safe prime in every interval `(n, 2n)` for a bounded range:

    ∀ n : ℕ, n ≤ 300 → 24 ≤ n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p

Only the **lower** bound participates in the minimum:

| hypothesis | kind | effect on least element |
|---|---|---|
| `n ≤ 300` | upper | none |
| `24 ≤ n` | **lower**, non-strict | **sets the floor at `24`** |

So the least admissible `n` is **`24`**, and the split is by `n = 24` versus `n ≠ 24`.

**The reversed hypothesis order again** — upper written before lower, as at rounds 949/973/974/975. Fifth instance, and by now it is a family convention rather than a one-off: the
`a238268`/`a303393`/`a303234`/`a248835`/`a259788` statements all put the ceiling first.

> That is worth recording because it inverts the natural reading: a skim takes `n ≤ 300` as the constraint of interest, when it is the inert one.

**A bound of `24` with no nearby truncation.** Unlike rounds 964/968 where `4` was explained by `n - 3` in a sibling, nothing here suggests why `24`. It may be the smallest `n`
for which the claim is known, or the interval `(24, 48)` may be where a safe prime first appears — but the statement does not say, and I cannot determine it from the text. Flagging
rather than inventing a reason.

**Round 921's check passes by absence**: the conclusion `∃ p, n < p ∧ p < 2 * n ∧ IsSafePrime p` names no numeral outside the existential (round 962's class).

**`p < 2 * n`** — with spaces around `*`, unlike round 949's `2 * n` in a different family. Reproduced as found.

**`IsSafePrime p`** is a named predicate, and it appears **last** in the witness conjunction (after the two inequalities) — the opposite placement from rounds 949/973/977, where the
named predicate came first and the equation last. So witness-conjunct ordering is *not* consistent across families, only within them.

**At `n = 24`** the branch asserts a safe prime in `(24, 48)`.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a259788_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path**; absent from the 29,256-path set (which predates rounds 970–977, so the entry was confirmed fresh by hand against my own filings).
-/

-- Reduction oeis-a259788.R1.H1.R1 of step oeis-a259788.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a259788_R1_H1_R1

open OMA.S_oeis_a259788

/-- The least admissible `n = 24`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 24 ≤ n → n = 24 → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p

/-- The remaining range `n ≠ 24`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 24 ≤ n → n ≠ 24 → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p

theorem main : H1 → H2 → OMA.R_oeis_a259788_R1.H1 := by
  intro h1 h2 n h300 h24
  by_cases h : n = 24
  · exact h1 n h300 h24 h
  · exact h2 n h300 h24 h

end OMA.R_oeis_a259788_R1_H1_R1
