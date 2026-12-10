import OMAReductions.R_oeis_a370500_R1
import Mathlib

/-!
# Step `oeis-a370500.R1.H2.R1`: split the set equality into its two inclusions

`H2` of that reduction identifies the fixed points of the sequence within a bounded range:

    {n : ℕ | 1 ≤ n ∧ n ≤ 3998 ∧ a n = n} = ({1, 2, 4, 56, 72, 138, 200, 438, 500, 540, 590, 3998} : Set ℕ)

A set **equality** decomposes into its two inclusions (rounds 788, 791):

* `H1` — `{n | 1 ≤ n ∧ n ≤ 3998 ∧ a n = n} ⊆ {1, 2, 4, …, 3998}`: every fixed point in the range is one of the twelve listed values. The
  **restrictive** direction.
* `H2` — `{1, 2, 4, …, 3998} ⊆ {n | 1 ≤ n ∧ n ≤ 3998 ∧ a n = n}`: each of the twelve is a fixed point within the range — twelve concrete
  verifications, each needing its own `a n = n` (and the bound, which all twelve satisfy).

Neither implies the other; `main` is `Set.Subset.antisymm h1 h2`.

**Twelve elements — the largest enumerated set in this split kind so far**, extending the progression:

| round | literal size | `H2`'s obligation |
|---|---|---|
| 788 | 4 | 4 evaluations |
| 791 | 6 | 6 evaluations |
| **794** | **12** | **12 evaluations** |

Round 791 predicted that the split's value scales with the literal's size: the restrictive half is a single claim regardless, while the
constructive half grows linearly. At twelve elements the constructive half is now three times the size of the six-element case, and the
restrictive half is unchanged — so the prediction holds across a 3× range.

**The set-builder has a range conjunct that the literal does not.** The left side is `1 ≤ n ∧ n ≤ 3998 ∧ a n = n` — three conjuncts, the middle
one bounding `n`. For the `H2` direction this means each of the twelve values must additionally be checked against `n ≤ 3998`, which they all
satisfy but which a proof must discharge. That is a difference from rounds 788/791, whose set-builders had no range conjunct.

**The largest numeral list the lane has copied** (twelve), and `3998` appears twice — once in the set-builder's bound, once as the literal's
last element. Both were reproduced, and the repetition was checked against the parent's line rather than assumed.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no parameter split, no disjunction.

Both directions are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a370500_R1` with `open OMA.S_oeis_a370500`, repeated below
(round 621). The literal carries an explicit `: Set ℕ` ascription inside parentheses, reproduced. **Addressability tested, not inferred**: a
new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731).
-/

-- Reduction oeis-a370500.R1.H2.R1 of step oeis-a370500.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a370500_R1_H2_R1

open OMA.S_oeis_a370500

/-- Every fixed point in the range is one of the twelve listed values. -/
def H1 : Prop :=
  {n : ℕ | 1 ≤ n ∧ n ≤ 3998 ∧ a n = n} ⊆ ({1, 2, 4, 56, 72, 138, 200, 438, 500, 540, 590, 3998} : Set ℕ)

/-- Each of the twelve listed values is a fixed point in the range. -/
def H2 : Prop :=
  ({1, 2, 4, 56, 72, 138, 200, 438, 500, 540, 590, 3998} : Set ℕ) ⊆ {n : ℕ | 1 ≤ n ∧ n ≤ 3998 ∧ a n = n}

theorem main : H1 → H2 → OMA.R_oeis_a370500_R1.H2 := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a370500_R1_H2_R1
