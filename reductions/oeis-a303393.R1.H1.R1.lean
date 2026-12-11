import OMAReductions.R_oeis_a303393_R1
import Mathlib

/-!
# Step `oeis-a303393.R1.H1.R1`: split off the least admissible `n = 2`

`H1` of that reduction asserts every `n` in `(1, 300]` is a sum of two `T` numbers:

    ∀ n : ℕ, n ≤ 300 → 1 < n → ∃ a b : ℕ, T a ∧ T b ∧ n = a + b

Two hypotheses bound `n`, but only the **lower** one participates in the minimum:

| hypothesis | kind | effect on least element |
|---|---|---|
| `n ≤ 300` | **upper** bound | none |
| `1 < n` | **lower** bound, strict | **sets the floor at `2`** |

So the least admissible `n` is **`2`**, and the split is by `n = 2` versus `n ≠ 2`.

**Round 949's finding, second instance**: an upper bound never moves the least element, and a strict lower bound gives `floor + 1`. Here the bound is written `1 < n`, so the floor is
`2`.

| round | lower | upper | least |
|---|---|---|---|
| 949 | `4 ≤ n` | `n ≤ 300` | 4 (non-strict) |
| **973** | **`1 < n`** | **`n ≤ 300`** | **2 (strict)** |

Same upper bound (`300`), same form, different lower bound — and the least element follows the lower bound's strictness. That makes the pair a clean control: the upper bound is
identical and demonstrably irrelevant.

**The hypothesis order is upper-then-lower**, as at round 949 — the reversed order that reads as though the ceiling were the constraint of interest.

**Round 921's false-branch check**: the conclusion is `∃ a b : ℕ, T a ∧ T b ∧ n = a + b` — it names no numeral, so there is nothing to collide with. Membership-like form, safe by
round 962's classification.

**The `∃ a b` is untouched** — both branches retain it with only `n` restricted (round 936).

**`T a ∧ T b ∧ n = a + b`** is the witness property — a two-fold conjunction inside the existential, with `T` a named predicate. Note the equation `n = a + b` is the *last*
conjunct, so the two `T`-conditions come first.

**At `n = 2`** the branch asserts `2 = a + b` with both `T` — a concrete instance.

Both branches substantive.

**Rules checked before writing:** parent's `def` is not wrapped in outer parentheses here. Parent declares `namespace OMA.R_oeis_a303393_R1`; `open` verified by grep and repeated
(round 621). Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the refreshed 29,256-path set.
-/

-- Reduction oeis-a303393.R1.H1.R1 of step oeis-a303393.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a303393_R1_H1_R1

open OMA.S_oeis_a303393

/-- The least admissible `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 1 < n → n = 2 → ∃ a b : ℕ, T a ∧ T b ∧ n = a + b

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 1 < n → n ≠ 2 → ∃ a b : ℕ, T a ∧ T b ∧ n = a + b

theorem main : H1 → H2 → OMA.R_oeis_a303393_R1.H1 := by
  intro h1 h2 n h300 h1n
  by_cases h : n = 2
  · exact h1 n h300 h1n h
  · exact h2 n h300 h1n h

end OMA.R_oeis_a303393_R1_H1_R1
