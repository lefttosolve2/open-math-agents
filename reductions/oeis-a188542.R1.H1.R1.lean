import OMAReductions.R_oeis_a188542_R1
import Mathlib

/-!
# Step `oeis-a188542.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction asserts a prime in each narrow window around a cube:

    ∀ n : ℕ, n ≤ 200 → 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n

Only the **lower** bound participates in the minimum:

| hypothesis | kind | effect on least element |
|---|---|---|
| `n ≤ 200` | upper | none |
| `1 ≤ n` | **lower**, non-strict | **sets the floor at `1`** |

So the least admissible `n` is **`1`**, and the split is by `n = 1` versus `n ≠ 1`.

**The window is `[n³ − n, n³ + n]`** — a truncated subtraction on the left and an addition on the right. At `n = 1` the window is `[0, 2]`, so the branch asserts a prime in `[0, 2]`
— which `2` witnesses. That is a favourable boundary: the case is satisfiable, not vacuous.

**The truncation `n ^ 3 - n` is safe for every `n ≥ 1`**: `n³ ≥ n` for `n ≥ 1`, with equality at `n = 1`. So the subtraction never saturates on the admissible set — and the
boundary `n = 1` is exactly where equality holds, the tightest possible case.

> That is the round-947 situation: the hypothesis excludes precisely the value where the truncated term would saturate (`n = 0`), and the boundary `n = 1` is where the two
> readings coincide rather than diverge.

**The window's asymmetry** — `− n` on the left and `+ n` on the right — means the interval has width `2n`. Reading both signs as `+` would give `[n³ + n, n³ + n]`, a single point;
reading both as `−` would give an empty window. Both mis-readings compile.

**No `open` line.** The parent declares only `namespace OMA.R_oeis_a188542_R1`, so every name is used as written — and `p.Prime` is dot notation needing no open. Round 942's
negative form applies: nothing to repeat, nothing to qualify.

**Round 921's check passes**: the conclusion names no numeral outside the existential (round 962's class).

**`p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n`** — a three-fold witness conjunction: the primality predicate first, then the two window bounds. So `p` is constrained on both sides,
and the *ordering* puts primality before the bounds — the opposite of round 978's family.

**Round 980's unused-hypothesis check**: `main` uses both branches via the `by_cases` on `n = 1` — a parameter peel, so genuine decomposition.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a188542_R1` with **no `open`**; nothing to repeat (round 942). Namespace convention verified by the check
(round 856). **Occupancy verified per path** against the refreshed 29,412-path set.
-/

-- Reduction oeis-a188542.R1.H1.R1 of step oeis-a188542.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a188542_R1_H1_R1

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 → 1 ≤ n → n = 1 → ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 200 → 1 ≤ n → n ≠ 1 → ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n

theorem main : H1 → H2 → OMA.R_oeis_a188542_R1.H1 := by
  intro h1 h2 n h200 h1n
  by_cases h : n = 1
  · exact h1 n h200 h1n h
  · exact h2 n h200 h1n h

end OMA.R_oeis_a188542_R1_H1_R1
