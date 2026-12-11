import OMAReductions.R_oeis_a303234_R1
import Mathlib

/-!
# Step `oeis-a303234.R1.H1.R1`: split off the least admissible `n = 2`

`H1` of that reduction asserts every `n` in `(1, 300]` is a sum of two terms:

    ∀ n : ℕ, 1 < n → n ≤ 300 → ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = n

The lower bound `1 < n` is **strict**, so the floor is `1` and the least admissible `n` is **`2`**. The upper bound `n ≤ 300` does not participate (rounds 949/973/974/975).

**A third sibling of the same shape across three families**, differing in the predicate name and the equation's direction:

| round | family | predicate | equation |
|---|---|---|---|
| 949 | `a238268` | `PP` | `n = a + b` |
| 973 | `a303393` | `T` | `n = a + b` |
| **977** | **`a303234`** | **`IsTerm`** | **`s + t = n`** |

> The first two write the equation **index-first** (`n = a + b`); this one writes it **sum-first** (`s + t = n`). The two are equivalent but not identical text, and the direction
> is the kind of detail that gets normalised by habit.

That is the round-933 sign-pattern lesson in an additive setting: **an equation's orientation is a copy feature, not a semantic one**, and a reader who has seen two index-first
instances will produce a third index-first one.

**The witness conjunction `IsTerm s ∧ IsTerm t ∧ s + t = n`** puts the equation **last**, as in rounds 949/973 — the ordering of conjuncts is consistent across all three.

**`IsTerm`** is a named predicate, reproduced unqualified under the parent's `open`.

**Round 921's check passes by absence** — the conclusion names no numeral outside the existential (round 962's class).

**The `∃ s t` is untouched** — both branches retain it with only `n` restricted.

**At `n = 2`** the branch asserts `2 = s + t` with both `IsTerm` — a concrete instance.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a303234_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path**; absent from the refreshed 29,256-path set.
-/

-- Reduction oeis-a303234.R1.H1.R1 of step oeis-a303234.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a303234_R1_H1_R1

open OMA.S_oeis_a303234

/-- The least admissible `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 300 → n = 2 → ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = n

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 300 → n ≠ 2 → ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = n

theorem main : H1 → H2 → OMA.R_oeis_a303234_R1.H1 := by
  intro h1 h2 n h1n h300
  by_cases h : n = 2
  · exact h1 n h1n h300 h
  · exact h2 n h1n h300 h

end OMA.R_oeis_a303234_R1_H1_R1
