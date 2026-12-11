import OMAReductions.R_oeis_a100801_R1
import Mathlib

/-!
# Step `oeis-a100801.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction asserts that iterating the digit-sum step eventually returns a multiple of `n`, for a bounded range:

    ∀ n : ℕ, 0 < n → n ≤ 200 → ∃ k : ℕ, 0 < k ∧ n ∣ digitSumStep^[k] n

The lower bound `0 < n` is **strict**, so the floor is `0` and the least admissible `n` is **`1`**. The upper bound `n ≤ 200` does not participate (rounds 949/973/974).

**The complement of round 937's `H2` in the same parent**, partitioning at `200`:

| | **`H1` (this round)** | `H2` (round 937) |
|---|---|---|
| range | `(0, 200]` | `(200, ∞)` |
| binding bound | `0 < n` | `200 < n` |
| least admissible | **`1`** | `201` |

Together they cover all positive `n`. The boundaries `1` and `201` are far apart — the round-858/860/891/894 phenomenon (complementary halves have boundaries at their respective
least elements, near only when the halves are comparable in size).

### The same "redundant" conjunct, in its third role

`0 < n` appears in both hypotheses of this parent. Its role varies:

| branch | `0 < n` status |
|---|---|
| round 936's `H2` (`500 < n`) | **implied**, reproduced redundantly |
| round 937's `H2` (`200 < n`) | **implied**, reproduced redundantly |
| **round 975's `H1`** | **binding** |

> Third instance in three rounds of the same conjunct being decisive in one sibling and decoration in the other. Round 974 named the pattern; this round confirms it in a second
> family.

**`digitSumStep^[k] n`** — the `k`-fold iterate, written with `^[k]`. Round 937 noted that this notation fails loudly if written as `^ k`, so it is one of the few hazards the
elaborator catches.

**`0 < k ∧ n ∣ digitSumStep^[k] n`** is the witness property — a conjunction inside the existential, with `0 < k` filtering the *witness* rather than the split variable
(round 937's distinction).

**At `n = 1`** the branch asserts some positive `k` with `1 ∣ digitSumStep^[k] 1` — trivially true for every `k`, so this branch is easily established. That is not a defect in the
split; it is what the `n = 1` case actually requires.

Both branches substantive.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a100801_R1` with one `open`; repeated (round 621).
Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the refreshed 29,256-path set.
-/

-- Reduction oeis-a100801.R1.H1.R1 of step oeis-a100801.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a100801_R1_H1_R1

open OMA.S_oeis_a100801

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 200 → n = 1 → ∃ k : ℕ, 0 < k ∧ n ∣ digitSumStep^[k] n

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 200 → n ≠ 1 → ∃ k : ℕ, 0 < k ∧ n ∣ digitSumStep^[k] n

theorem main : H1 → H2 → OMA.R_oeis_a100801_R1.H1 := by
  intro h1 h2 n hn0 h200
  by_cases h : n = 1
  · exact h1 n hn0 h200 h
  · exact h2 n hn0 h200 h

end OMA.R_oeis_a100801_R1_H1_R1
