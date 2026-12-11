import OMAReductions.R_oeis_a096021_R1
import Mathlib

/-!
# Step `oeis-a096021.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction places a list lookup in a filtered level set:

    ∀ n : ℕ, 1 ≤ n → n ≤ 30 → (vals.getD (n - 1) 0) ∈ {m : ℕ | ¬ 4 ∣ m ∧ r m = n}

Only the **lower** bound participates in the minimum:

| hypothesis | kind | effect on least element |
|---|---|---|
| `1 ≤ n` | **lower**, non-strict | **sets the floor at `1`** |
| `n ≤ 30` | upper | none |

So the least admissible `n` is **`1`**, and the split is by `n = 1` versus `n ≠ 1`.

**The truncation `n - 1` is exactly at its floor at the boundary.** At `n = 1`, `n - 1 = 0`, and `vals.getD 0 0` returns the first element (or the default `0` if the list is
empty). So the boundary case **does** exercise the index at zero — unlike rounds 878/913/982 where the hypothesis kept truncations off their floor.

> Here the bound `1 ≤ n` does not push the index above zero; it permits it. So `n = 1` is the case where the truncated index takes its minimum value, and the lookup is
> well-defined because `getD` supplies a default.

That is a fourth category for the truncation check: not "unreachable", not "reachable and dangerous", but **reachable and absorbed by a default**. `getD` is what makes it
safe.

**`(vals.getD (n - 1) 0)` is parenthesised** — round 979/983's class, third instance. A semantically invisible fidelity feature.

**The set-builder's condition `¬ 4 ∣ m ∧ r m = n`** is a two-fold conjunction: a non-divisibility filter and an equation involving `n`. So `n` appears inside the set's
defining predicate, which is what makes the split meaningful (round 983's condition).

**`vals.getD`** — `getD` with a default argument, so the lookup is total. The `0` is the default; a different default would compile and change the meaning only when the list is
too short.

**Round 921's check passes by absence** — the conclusion is a membership, naming no numeral outside the set-builder (round 962's class).

**Round 980's unused-hypothesis check**: `main` uses both branches via `by_cases` on `n = 1` — parameter peel, genuine decomposition.

Both branches substantive.

**Rules checked before writing:** parent's statement is not wrapped in outer parentheses here. Parent declares `namespace OMA.R_oeis_a096021_R1` with one `open`; repeated (round 621).
Namespace convention verified by the check (round 856). **Occupancy verified per path** against the refreshed 29,412-path set.
-/

-- Reduction oeis-a096021.R1.H1.R1 of step oeis-a096021.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a096021_R1_H1_R1

open OMA.S_oeis_a096021

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 30 → n = 1 → (vals.getD (n - 1) 0) ∈ {m : ℕ | ¬ 4 ∣ m ∧ r m = n}

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 30 → n ≠ 1 → (vals.getD (n - 1) 0) ∈ {m : ℕ | ¬ 4 ∣ m ∧ r m = n}

theorem main : H1 → H2 → OMA.R_oeis_a096021_R1.H1 := by
  intro h1 h2 n h1n h30
  by_cases h : n = 1
  · exact h1 n h1n h30 h
  · exact h2 n h1n h30 h

end OMA.R_oeis_a096021_R1_H1_R1
